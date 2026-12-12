import RWires

noncomputable section
open scoped Classical
namespace Recharge.Layout
variable {W H E : Type} [Fintype H] (D : Layout W H E)

def notstart : D.Node → Prop
  | .inl _ => False
  | .inr _ => True

def alt : D.Node → ℕ
  | .inl s => D.level (D.sw s)
  | .inr (.inl t) => D.level (D.tw t)
  | .inr (.inr h) => D.floor h + 1

theorem preserve {x y : D.Node} (a : D.notstart x) (b : D.notstart y) (e : D.edge x y) :
    D.alt x = D.alt y := by
  rcases x with s|t|h <;> rcases y with u|v|g <;> simp only [notstart] at a b <;>
    simp only [edge] at e
  · obtain ⟨c,rfl⟩ := e
    exact D.high (g,c)
  · obtain ⟨c,rfl⟩ := e
    exact (D.high (h,c)).symm

theorem preserve_walk {C : Finset D.Node} (ok : ∀ x ∈ C, D.notstart x)
    {x y : D.Node} (p : D.Walk C x y) (a : D.notstart x) (b : D.notstart y) :
    D.alt x = D.alt y := by
  induction p with
  | single e => exact D.preserve a b e
  | more e c _ ih => exact (D.preserve a (ok _ c) e).trans (ih (ok _ c) b)

/-- Without stations on starts, positive gain requires stepping
    immediately onto a charged hub. -/
theorem must_hub {C : Finset D.Node} (ok : ∀ x ∈ C, D.notstart x)
    {s t : D.Slot} (p : D.Walk C (D.S s) (D.T t))
    (gain : D.level (D.sw s) < D.level (D.tw t)) :
    ∃ a : H × Bool, D.Hub a.1 ∈ C ∧ D.pin a = s := by
  cases p with
  | single e =>
    change D.wire s t at e
    exact (ne_of_lt gain (congrArg D.level e.1)).elim
  | more e c r =>
    rename_i z
    have h := D.preserve_walk ok r (ok _ c) (by trivial)
    rcases z with u|v|g
    · exact False.elim e
    · change D.wire s v at e
      exact (ne_of_lt gain ((congrArg D.level e.1).trans h)).elim
    · change ∃ b, D.pin (g,b) = s at e
      obtain ⟨b,hb⟩ := e
      exact ⟨(g,b),c,hb⟩

variable [Fintype W] [Fintype E]

def near (v : D.Node) : Finset D.Slot := Finset.univ.filter fun s => D.edge (D.S s) v

theorem near_bound (v : D.Node) : (D.near v).card ≤ 2 := by
  rcases v with u|t|h
  · have hn : D.near (.inl u) = ∅ := Finset.eq_empty_of_forall_notMem fun _ h => (Finset.mem_filter.mp h).2
    rw [hn,Finset.card_empty]
    omega
  · let bit : D.Slot → Bool := fun s => decide (D.si s = D.ti t)
    have inj : Set.InjOn bit ↑(D.near (D.T t)) := by
      intro x hx y hy he
      have a := (Finset.mem_filter.mp hx).2
      have b := (Finset.mem_filter.mp hy).2
      change D.wire x t at a
      change D.wire y t at b
      apply D.si_inj (a.1.trans b.1.symm)
      have e : D.si x = D.ti t ↔ D.si y = D.ti t := by
        simpa only [bit,decide_eq_decide] using he
      rcases a.2 with ax|ax <;> rcases b.2 with by'|by' <;> omega
    exact (Finset.card_le_card_of_injOn bit (t := Finset.univ)
      (fun _ _ => Finset.mem_univ _) inj).trans (by simp)
  · have sub : D.near (D.Hub h) ⊆ Finset.univ.image (fun b => D.pin (h,b)) := by
      intro s hs
      obtain ⟨b,hb⟩ := show ∃ b, D.pin (h,b) = s from (Finset.mem_filter.mp hs).2
      exact Finset.mem_image.mpr ⟨b,Finset.mem_univ _,hb⟩
    exact (Finset.card_le_card sub).trans (Finset.card_image_le.trans (by simp))

theorem bound {C : Finset D.Node} {X : Finset D.Slot}
    (cover : ∀ s ∈ X, ∃ z ∈ C, D.edge (D.S s) z) : X.card ≤ 2 * C.card := by
  have sub : X ⊆ C.biUnion D.near := by
    intro s hs
    obtain ⟨z,hz,e⟩ := cover s hs
    exact Finset.mem_biUnion.mpr ⟨z,hz,Finset.mem_filter.mpr ⟨Finset.mem_univ _,e⟩⟩
  calc
    _ ≤ _ := Finset.card_le_card sub
    _ ≤ _ := Finset.card_biUnion_le
    _ ≤ ∑ _ ∈ C, 2 := Finset.sum_le_sum (fun v _ => D.near_bound v)
    _ = _ := by simp [mul_comm]


#print axioms preserve_walk
#print axioms must_hub
#print axioms near_bound
#print axioms bound
end Recharge.Layout
