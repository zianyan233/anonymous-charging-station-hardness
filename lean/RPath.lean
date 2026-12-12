import RWires

noncomputable section
open scoped Classical
namespace Recharge.Layout
variable {W H E : Type} [Fintype H] (D : Layout W H E)

abbrev Link (x y : D.Node) := Relation.ReflTransGen D.edge x y

theorem rev_link {x y : D.Node} (p : D.Link x y) : D.Link y x := by
  induction p with
  | refl => exact .refl
  | tail _ e ih => exact (Relation.ReflTransGen.single (D.reverse e)).trans ih

theorem width_pos : 0 < D.width := by unfold width; omega

def head (w : W) : D.Node := D.S (.inl (w,⟨0,D.width_pos⟩))

theorem reach_regular (w : W) (i : ℕ) (hi : i < D.width) :
    D.Link (D.head w) (D.S (.inl (w,⟨i,hi⟩))) := by
  induction i with
  | zero => exact .refl
  | succ n ih =>
    have lt : n < D.width := by omega
    have p : D.Link (D.head w) (D.T (.inl (w,⟨n,lt⟩))) :=
      (ih lt).tail (show D.wire _ _ from ⟨rfl,.inr rfl⟩)
    exact p.tail (show D.wire _ _ from ⟨rfl,.inl rfl⟩)

theorem reach_S (s : D.Slot) : D.Link (D.head (D.sw s)) (D.S s) := by
  rcases s with ⟨w,i⟩|e
  · exact D.reach_regular w i.val i.isLt
  · let q := D.width - 1
    have p := D.width_pos
    have lt : q < D.width := by unfold q; omega
    have a : D.Link (D.head (D.first e)) (D.T (.inl (D.first e,⟨q,lt⟩))) :=
      (D.reach_regular (D.first e) q lt).tail (show D.wire _ _ from ⟨rfl,.inr rfl⟩)
    apply a.tail
    exact ⟨rfl,.inl (show D.width = q + 1 by unfold q; omega)⟩

theorem reach_T (t : D.Slot) : D.Link (D.head (D.tw t)) (D.T t) := by
  rcases t with ⟨w,i⟩|e
  · apply (D.reach_regular w i.val i.isLt).tail
    exact ⟨rfl,.inr rfl⟩
  · exact Relation.ReflTransGen.single (show D.edge (D.head (D.last e)) (D.T (.inr e)) from
      ⟨rfl,.inl rfl⟩)

theorem link_in (h : H) (b : Bool) : D.Link (D.head (D.enter (h,b))) (D.Hub h) := by
  apply (D.reach_S (D.pin (h,b))).tail
  exact ⟨b,rfl⟩

theorem link_out (h : H) (b : Bool) : D.Link (D.head (D.leave (h,b))) (D.Hub h) := by
  apply (D.reach_T (D.pout (h,b))).tail
  exact ⟨b,rfl⟩


#print axioms reach_regular
#print axioms reach_S
#print axioms reach_T
#print axioms link_in
#print axioms link_out
end Recharge.Layout
