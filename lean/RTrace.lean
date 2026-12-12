import RSaturation

noncomputable section
open scoped Classical
namespace Recharge.Layout
variable {W H E : Type} [Fintype H] (D : Layout W H E)

def Used (A : Finset H) (a : H × Bool) := a.1 ∈ A

def Sends (A : Finset H) (w : W) := ∃ a, Used A a ∧ D.enter a = w

def Receives (A : Finset H) (w : W) := ∃ a, Used A a ∧ D.leave a = w

def Origin (w : W) := ∃ e, D.first e = w
def Finish (w : W) := ∃ e, D.last e = w

def Propagates (A : Finset H) :=
  ∀ w, ¬D.Finish w → D.Origin w ∨ D.Receives A w → D.Sends A w

theorem entrant_mem {A : Finset H} {s : D.Slot} :
    s ∈ D.entrants A ↔ ∃ a, Used A a ∧ D.pin a = s := by
  simp only [entrants,Finset.mem_image,Finset.mem_product,Finset.mem_univ,and_true,Used]

theorem exit_mem {A : Finset H} {t : D.Slot} :
    t ∈ D.exits A ↔ ∃ a, Used A a ∧ D.pout a = t := by
  simp only [exits,Finset.mem_image,Finset.mem_product,Finset.mem_univ,and_true,Used]

theorem isolated {A : Finset H} {s t : D.Slot}
    (p : D.Walk (D.Plugs A) (D.S s) (D.T t)) :
    D.wire s t ∨ (s ∈ D.entrants A ∧ t ∈ D.exits A) := by
  cases p with
  | single e => exact .inl e
  | more e hz rest =>
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨b,hb⟩ := show ∃ b, D.pin (a,b) = s from e
    cases rest with
    | single g =>
      obtain ⟨d,hd⟩ := show ∃ d, D.pout (a,d) = t from g
      exact .inr ⟨D.entrant_mem.mpr ⟨(a,b),ha,hb⟩,D.exit_mem.mpr ⟨(a,d),ha,hd⟩⟩
    | more g hu _ =>
      obtain ⟨u,_,rfl⟩ := Finset.mem_image.mp hu
      exact False.elim g

/-- On a wire with no entry port used and no extra terminal, the regular
    starts already fill all its terminals by direct moves. -/
theorem filled {A : Finset H} (f : Equiv.Perm D.Slot)
    (ok : ∀ s, D.Walk (D.Plugs A) (D.S s) (D.T (f s)))
    (w : W) (ns : ¬D.Sends A w) (nf : ¬D.Finish w) :
    (¬D.Origin w) ∧ ∀ s, D.tw (f s) = w → s ∉ D.entrants A := by
  have no (s) (h : D.sw s = w) : s ∉ D.entrants A := by
    intro hs
    obtain ⟨a,ha,rfl⟩ := D.entrant_mem.mp hs
    exact ns ⟨a,ha,h⟩
  let base := Finset.univ.image (fun j : Fin D.width => (Sum.inl (w,j) : D.Slot))
  have reg (s) (hs : s ∈ base) : D.sw s = w := by
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hs
    rfl
  have endpt (t) (ht : D.tw t = w) : t ∈ base := by
    rcases t with ⟨y,j⟩ | e
    · change y = w at ht
      exact Finset.mem_image.mpr ⟨j,Finset.mem_univ _,by rw [ht]⟩
    · exact (nf ⟨e,ht⟩).elim
  have land (s) (hs : D.sw s = w) : f s ∈ base := by
    have h := (D.isolated (ok s)).resolve_right (fun e => no s hs e.1)
    exact endpt _ (h.1.symm.trans hs)
  have sub : base.image f ⊆ base := by
    intro t ht
    obtain ⟨s,hs,rfl⟩ := Finset.mem_image.mp ht
    exact land s (reg s hs)
  have onto := Finset.eq_of_subset_of_card_le sub
    (Finset.card_image_of_injective base f.injective).symm.le
  have back (s) (hs : f s ∈ base) : s ∈ base := by
    obtain ⟨x,hx,e⟩ := Finset.mem_image.mp (show f s ∈ base.image f by rw [onto]; exact hs)
    exact f.injective e ▸ hx
  constructor
  · rintro ⟨e,he⟩
    obtain ⟨j,_,eq⟩ := Finset.mem_image.mp (back (.inr e) (land _ he))
    contradiction
  · exact fun s h => no s (reg s (back s (endpt (f s) h)))

variable [Fintype E] [Fintype W]

theorem necessity (bal : D.Balanced) {C : Finset D.Node} (sol : D.Solves C) :
    ∃ A : Finset H, A.card = D.budget ∧ C = D.Plugs A ∧ D.Propagates A := by
  obtain ⟨cap,f,ok⟩ := sol
  obtain ⟨A,na,rfl,eq⟩ := D.saturated bal cap f ok
  have sub : (D.entrants A).image f ⊆ D.exits A := by
    intro t ht
    obtain ⟨s,hs,rfl⟩ := Finset.mem_image.mp ht
    rw [← eq,D.gain_mem] at hs
    exact ((D.isolated (ok s)).resolve_left (fun h =>
      ne_of_lt hs (congrArg D.level h.1))).2
  have cover := Finset.eq_of_subset_of_card_le sub (by
    rw [Finset.card_image_of_injective _ f.injective,D.entrant_count,D.exit_count])
  refine ⟨A,na,rfl,?_⟩
  intro w nf h
  by_contra ns
  have p := D.filled f ok w ns nf
  rcases h with u|⟨a,ha,hb⟩
  · exact p.1 u
  · have hmem := D.exit_mem.mpr ⟨a,ha,rfl⟩
    rw [← cover] at hmem
    obtain ⟨s,hs,he⟩ := Finset.mem_image.mp hmem
    exact p.2 s (by rw [he]; exact hb) hs


#print axioms isolated
#print axioms filled
#print axioms necessity
end Recharge.Layout
