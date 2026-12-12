import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Option
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
noncomputable section
open scoped Classical
namespace Recharge

/-- A wire has an integer level. Each hub has two start contacts at its
    own level and two terminal contacts at the following level. -/
structure Layout (W H E : Type) where
  budget : ℕ
  level : W → ℕ
  floor : H → ℕ
  enter : H × Bool → W
  leave : H × Bool → W
  low (a : H × Bool) : level (enter a) = floor a.1
  high (a : H × Bool) : level (leave a) = floor a.1 + 1
  first : E ↪ W
  last : E ↪ W
  demand : ∀ e, level (first e) ≤ level (last e)

namespace Layout
variable {W H E : Type} [Fintype H] (D : Layout W H E)

def width : ℕ := Fintype.card (H × Bool) * 2 + D.budget + 3
abbrev Slot := (W × Fin D.width) ⊕ E
abbrev Node := D.Slot ⊕ D.Slot ⊕ H
abbrev S (u : D.Slot) : D.Node := .inl u
abbrev T (u : D.Slot) : D.Node := .inr (.inl u)
abbrev Hub (h : H) : D.Node := .inr (.inr h)

def sw : D.Slot → W
  | .inl p => p.1
  | .inr e => D.first e
def tw : D.Slot → W
  | .inl p => p.1
  | .inr e => D.last e

/-- Path order: T₀, S₀, T₁, S₁, ..., T_L, S_L.
    T₀ is present only at a last wire, S_L only at a first wire. -/
def si : D.Slot → ℕ
  | .inl p => p.2.val
  | .inr _ => D.width
def ti : D.Slot → ℕ
  | .inl p => p.2.val + 1
  | .inr _ => 0

theorem si_inj {u v : D.Slot} (hw : D.sw u = D.sw v) (hi : D.si u = D.si v) : u = v := by
  rcases u with ⟨w,i⟩|e <;> rcases v with ⟨z,j⟩|f <;> simp only [sw,si] at hw hi
  · rw [hw,Fin.ext hi]
  · exact (ne_of_lt i.isLt hi).elim
  · exact (ne_of_lt j.isLt hi.symm).elim
  · rw [D.first.injective hw]

theorem ti_inj {u v : D.Slot} (hw : D.tw u = D.tw v) (hi : D.ti u = D.ti v) : u = v := by
  rcases u with ⟨w,i⟩|e <;> rcases v with ⟨z,j⟩|f <;> simp only [tw,ti] at hw hi
  · rw [hw,Fin.ext (Nat.succ.inj hi)]
  · omega
  · omega
  · rw [D.last.injective hw]

def idx (a : H × Bool) : ℕ := (Fintype.equivFin _ a).val

theorem idx_lt (a : H × Bool) : idx a < Fintype.card (H × Bool) :=
  (Fintype.equivFin _ a).isLt

theorem idx_inj : Function.Injective (idx (H := H)) :=
  fun _ _ h => (Fintype.equivFin _).injective (Fin.ext h)

def pin (a : H × Bool) : D.Slot :=
  .inl (D.enter a, ⟨idx a, by unfold width; have := idx_lt a; omega⟩)
def pout (a : H × Bool) : D.Slot :=
  .inl (D.leave a, ⟨Fintype.card (H × Bool) + D.budget + 1 + idx a,
    by unfold width; have := idx_lt a; omega⟩)

theorem pin_inj : Function.Injective D.pin := by
  intro a b h
  exact idx_inj (congrArg D.si h)
theorem pout_inj : Function.Injective D.pout := by
  intro a b h
  have he := congrArg D.ti h
  simp only [pout,ti] at he
  exact idx_inj (by omega)

theorem early (a b : H × Bool) : D.si (D.pin a) < D.ti (D.pout b) := by
  simp only [si,ti,pin,pout]
  have := idx_lt a
  omega

def wire (s t : D.Slot) := D.sw s = D.tw t ∧
  (D.si s = D.ti t ∨ D.si s + 1 = D.ti t)

def edge : D.Node → D.Node → Prop
  | .inl s, .inr (.inl t) => D.wire s t
  | .inr (.inl t), .inl s => D.wire s t
  | .inl s, .inr (.inr h) => ∃ b, D.pin (h,b) = s
  | .inr (.inr h), .inl s => ∃ b, D.pin (h,b) = s
  | .inr (.inl t), .inr (.inr h) => ∃ b, D.pout (h,b) = t
  | .inr (.inr h), .inr (.inl t) => ∃ b, D.pout (h,b) = t
  | _, _ => False

theorem reverse {x y : D.Node} (a : D.edge x y) : D.edge y x := by
  rcases x with s|t|h <;> rcases y with u|v|g <;> exact a

/-- Range one: a positive length walk whose internal vertices are charged.
    All vertices, including starts and terminals, may hold stations. -/
inductive Walk (C : Finset D.Node) : D.Node → D.Node → Prop
  | single {x y} (e : D.edge x y) : Walk C x y
  | more {x z y} (e : D.edge x z) (c : z ∈ C) (rest : Walk C z y) : Walk C x y

def Solves (C : Finset D.Node) :=
  C.card ≤ D.budget ∧ ∃ f : Equiv.Perm D.Slot, ∀ s, D.Walk C (D.S s) (D.T (f s))

#print axioms si_inj
#print axioms ti_inj
#print axioms pin_inj
#print axioms pout_inj
#print axioms early
end Layout
end Recharge
