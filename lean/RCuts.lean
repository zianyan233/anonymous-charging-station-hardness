import RWires

noncomputable section
open scoped Classical
namespace Recharge.Layout
variable {W H E : Type} [Fintype H] (D : Layout W H E)

def tag : D.Node → ℕ
  | .inl s => D.si s
  | .inr (.inl t) => D.ti t
  | .inr (.inr _) => 0

def Open (C : Finset D.Node) (i : ℕ) :=
  Fintype.card (H × Bool) < i ∧ i ≤ Fintype.card (H × Bool) + D.budget + 1 ∧
  ∀ z ∈ C, D.tag z ≠ i

theorem gap {C : Finset D.Node} (cap : C.card ≤ D.budget) : ∃ i, D.Open C i := by
  let f : Fin (D.budget+1) → ℕ := fun i => Fintype.card (H × Bool) + i.val + 1
  have inj : Function.Injective f := by
    intro a b h
    unfold f at h
    exact Fin.ext (by omega)
  have hc : (C.image D.tag).card < (Finset.univ.image f).card := by
    rw [Finset.card_image_of_injective _ inj,Finset.card_univ,Fintype.card_fin]
    exact Nat.lt_succ_of_le (Finset.card_image_le.trans cap)
  obtain ⟨i,hi,hn⟩ := Finset.exists_mem_notMem_of_card_lt_card hc
  obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hi
  refine ⟨f j,?_,?_,fun z hz h => hn (Finset.mem_image.mpr ⟨z,hz,h⟩)⟩ <;>
    unfold f <;> omega

/-- Add one on the early side of every cut, except at terminal index i,
    which is immediately to the left of start index i. -/
def paint (i : ℕ) : D.Node → ℕ
  | .inl s => D.level (D.sw s) + (if D.si s < i then 1 else 0)
  | .inr (.inl t) => D.level (D.tw t) + (if D.ti t ≤ i then 1 else 0)
  | .inr (.inr h) => D.floor h + 1

theorem pin_color {C : Finset D.Node} {i : ℕ} (o : D.Open C i) (a : H × Bool) :
    D.paint i (D.S (D.pin a)) = D.floor a.1 + 1 := by
  have hi : D.si (D.pin a) < i := (idx_lt a).trans o.1
  change D.level (D.sw (D.pin a)) + (if D.si (D.pin a) < i then 1 else 0) = _
  rw [if_pos hi]
  exact congrArg (· + 1) (D.low a)

theorem pout_color {C : Finset D.Node} {i : ℕ} (o : D.Open C i) (a : H × Bool) :
    D.paint i (D.T (D.pout a)) = D.floor a.1 + 1 := by
  have hi : ¬ D.ti (D.pout a) ≤ i := by
    have h := o.2.1
    simp only [pout,ti]
    omega
  change D.level (D.tw (D.pout a)) + (if D.ti (D.pout a) ≤ i then 1 else 0) = _
  rw [if_neg hi,Nat.add_zero]
  exact D.high a

theorem keep {C : Finset D.Node} {i : ℕ} (o : D.Open C i)
    {x y : D.Node} (hx : x ∈ C) (e : D.edge x y) :
    D.paint i x = D.paint i y := by
  have hi := o.2.2 x hx
  rcases x with s|t|h <;> rcases y with u|v|g <;>
    simp only [edge,wire] at e
  · simp only [tag] at hi
    simp only [paint,e.1]
    rcases e.2 with ha|ha <;> split_ifs <;> omega
  · obtain ⟨b,rfl⟩ := e
    exact D.pin_color o (g,b)
  · simp only [tag] at hi
    simp only [paint,e.1]
    rcases e.2 with ha|ha <;> split_ifs <;> omega
  · obtain ⟨b,rfl⟩ := e
    exact D.pout_color o (g,b)
  · obtain ⟨b,rfl⟩ := e
    exact (D.pin_color o (h,b)).symm
  · obtain ⟨b,rfl⟩ := e
    exact (D.pout_color o (h,b)).symm

theorem keep_walk {C : Finset D.Node} {i : ℕ} (o : D.Open C i)
    {x y : D.Node} (p : D.Walk C x y) (c : x ∈ C) :
    D.paint i x = D.paint i y := by
  induction p with
  | single e => exact D.keep o c e
  | more e h _ ih => exact (D.keep o c e).trans (ih h)

theorem one_step {C : Finset D.Node} (cap : C.card ≤ D.budget)
    {s t : D.Slot} (p : D.Walk C (D.S s) (D.T t)) :
    D.level (D.tw t) ≤ D.level (D.sw s) + 1 := by
  obtain ⟨i,o⟩ := D.gap cap
  cases p with
  | single e =>
    change D.wire s t at e
    rw [e.1]
    omega
  | more e h q =>
    have he := (D.keep o h (D.reverse e)).symm.trans (D.keep_walk o q h)
    simp only [paint] at he
    split_ifs at he <;> omega


#print axioms gap
#print axioms keep
#print axioms keep_walk
#print axioms one_step
end Recharge.Layout
