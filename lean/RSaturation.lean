import RCuts
import RNeighbors

noncomputable section
open scoped Classical
namespace Recharge.Layout
variable {W H E : Type} [Fintype H] (D : Layout W H E)

def Balanced [Fintype E] := (∑ e, D.level (D.last e)) =
  (∑ e, D.level (D.first e)) + 2 * D.budget

def Plugs (A : Finset H) := A.image D.Hub

def entrants (A : Finset H) : Finset D.Slot :=
  (A ×ˢ (Finset.univ : Finset Bool)).image D.pin

def exits (A : Finset H) : Finset D.Slot :=
  (A ×ˢ (Finset.univ : Finset Bool)).image D.pout

theorem plug_count (A : Finset H) : (D.Plugs A).card = A.card :=
  Finset.card_image_of_injective _ (by intro a b h; exact Sum.inr.inj (Sum.inr.inj h))

theorem entrant_count (A : Finset H) : (D.entrants A).card = 2 * A.card := by
  rw [entrants,Finset.card_image_of_injective _ D.pin_inj]
  simp [mul_comm]
theorem exit_count (A : Finset H) : (D.exits A).card = 2 * A.card := by
  rw [exits,Finset.card_image_of_injective _ D.pout_inj]
  simp [mul_comm]

variable [Fintype E] [Fintype W]

def gains (f : Equiv.Perm D.Slot) : Finset D.Slot :=
  Finset.univ.filter (fun s => D.level (D.sw s) < D.level (D.tw (f s)))

theorem gain_mem {f : Equiv.Perm D.Slot} {s : D.Slot} :
    s ∈ D.gains f ↔ D.level (D.sw s) < D.level (D.tw (f s)) :=
  Finset.mem_filter.trans (and_iff_right (Finset.mem_univ _))

theorem gain_bound (bal : D.Balanced) {C : Finset D.Node} (cap : C.card ≤ D.budget)
    (f : Equiv.Perm D.Slot) (ok : ∀ s, D.Walk C (D.S s) (D.T (f s))) :
    2 * D.budget ≤ (D.gains f).card := by
  let x := fun s => D.level (D.sw s)
  let y := fun t => D.level (D.tw t)
  have ht : (∑ s, y (f s)) = (∑ s, x s) + 2 * D.budget := by
    rw [Equiv.sum_comp f y,Fintype.sum_sum_type,Fintype.sum_sum_type x]
    simp only [y,x,sw,tw]
    unfold Balanced at bal
    rw [bal,add_assoc]
  have h : (∑ s, y (f s)) ≤ ∑ s, (x s + if x s < y (f s) then 1 else 0) := by
    apply Finset.sum_le_sum
    intro s _
    have e : y (f s) ≤ x s + 1 := D.one_step cap (ok s)
    split <;> omega
  rw [ht,Finset.sum_add_distrib,← Finset.sum_filter] at h
  simpa [gains,x,y] using h

theorem no_start (bal : D.Balanced) {C : Finset D.Node} (cap : C.card ≤ D.budget)
    (f : Equiv.Perm D.Slot) (ok : ∀ s, D.Walk C (D.S s) (D.T (f s))) :
    ∀ z ∈ C, D.notstart z := by
  have lo := D.gain_bound bal cap f ok
  have hi : (D.gains f).card ≤ 2 * (C.filter D.notstart).card := by
    apply D.bound
    intro s hs
    have g := (D.gain_mem.mp hs)
    cases (ok s) with
    | single e =>
      change D.wire s (f s) at e
      exact (ne_of_lt g (congrArg D.level e.1)).elim
    | more e h rest =>
      rename_i z
      refine ⟨z,Finset.mem_filter.mpr ⟨h,?_⟩,e⟩
      rcases z with u|t|a
      · exact False.elim e
      · trivial
      · trivial
  have eq : C.filter D.notstart = C :=
    Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) (by omega)
  intro z hz
  exact (Finset.mem_filter.mp (eq.symm ▸ hz : z ∈ C.filter D.notstart)).2

/-- Every feasible placement is all hubs and uses the entire budget.
    The positive-gain starts are exactly their two input contacts per hub. -/
theorem saturated (bal : D.Balanced) {C : Finset D.Node} (cap : C.card ≤ D.budget)
    (f : Equiv.Perm D.Slot) (ok : ∀ s, D.Walk C (D.S s) (D.T (f s))) :
    ∃ A : Finset H, A.card = D.budget ∧ C = D.Plugs A ∧ D.gains f = D.entrants A := by
  let A := Finset.univ.filter (fun h => D.Hub h ∈ C)
  have sub : D.Plugs A ⊆ C := by
    intro v hv
    obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hv
    exact (Finset.mem_filter.mp hz).2
  have ca := (D.plug_count A).symm.le.trans (Finset.card_le_card sub)
  have es : D.gains f ⊆ D.entrants A := by
    intro s hs
    obtain ⟨a,ha,he⟩ := D.must_hub (D.no_start bal cap f ok) (ok s) (D.gain_mem.mp hs)
    exact Finset.mem_image.mpr ⟨a,Finset.mem_product.mpr ⟨Finset.mem_filter.mpr
      ⟨Finset.mem_univ _,ha⟩,Finset.mem_univ _⟩,he⟩
  have hi := (Finset.card_le_card es).trans (D.entrant_count A).le
  have lo := D.gain_bound bal cap f ok
  refine ⟨A,by omega,(Finset.eq_of_subset_of_card_le sub ?_).symm,
    Finset.eq_of_subset_of_card_le es ?_⟩
  · rw [D.plug_count]; omega
  · rw [D.entrant_count]; omega


#print axioms gain_bound
#print axioms no_start
#print axioms saturated
end Recharge.Layout
