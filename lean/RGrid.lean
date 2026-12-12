import RComplete

noncomputable section
open scoped Classical
namespace Recharge.Grid
open Layout
variable {X : Type} {k : ℕ} {R : X → X → Prop}

abbrev Square (k : ℕ) := Fin k × Fin k
abbrev Line (k : ℕ) := Bool × Fin k
abbrev Raw (X : Type) (k : ℕ) := Line k × Fin (k+1) × Option X
abbrev Label (X : Type) (k : ℕ) :=
  {w : Raw X k // w.2.2 = none ↔ w.2.1.val = 0 ∨ w.2.1.val = k}
def admissible (R : X → X → Prop) (u : Square k) (z : X × X) :=
  if u.1 = u.2 then z.1 = z.2 else R z.1 z.2
abbrev Tile (R : X → X → Prop) (k : ℕ) :=
  {p : Square k × (X × X) // admissible R p.1 p.2}

def get {A : Type} (b : Bool) (a : A × A) := if b then a.1 else a.2
def pair {A : Type} (b : Bool) (i j : A) : A × A := if b then (i,j) else (j,i)

theorem get_pair {Y : Type} (b : Bool) (i j : Y) : get b (pair b i j) = i ∧
    get (!b) (pair b i j) = j := by cases b <;> exact ⟨rfl,rfl⟩

theorem same_pair {Y : Type} (b : Bool) {a z : Y × Y}
    (h : get b a = get b z) (g : get (!b) a = get (!b) z) : a = z := by
  cases b
  · exact Prod.ext g h
  · exact Prod.ext h g

def cell (h : Tile R k) : Square k := h.val.1
def line (h : Tile R k) (b : Bool) := get b (cell h)
def place (h : Tile R k) (b : Bool) := get (!b) (cell h)
def value (h : Tile R k) (b : Bool) := get b h.val.2

def start (X : Type) (k : ℕ) (e : Line k) : Label X k := ⟨(e,0,none),by simp⟩
def endpt (X : Type) (k : ℕ) (e : Line k) : Label X k := ⟨(e,Fin.last k,none),by simp⟩
def portIn (h : Tile R k) (b : Bool) : Label X k :=
  ⟨((b,line h b),(place h b).castSucc,if (place h b).val = 0 then none else some (value h b)),by
    simp [(place h b).isLt.ne]⟩
def portOut (h : Tile R k) (b : Bool) : Label X k :=
  ⟨((b,line h b),(place h b).succ,if (place h b).val + 1 = k then none else some (value h b)),by
    simp⟩

def net (R : X → X → Prop) (k : ℕ) : Layout (Label X k) (Tile R k) (Line k) where
  budget := k*k
  level w := w.val.1.2.val + w.val.2.1.val
  floor h := (cell h).1.val + (cell h).2.val
  enter a := portIn a.1 a.2
  leave a := portOut a.1 a.2
  low a := by
    rcases a with ⟨h,(_|_)⟩
    · exact Nat.add_comm _ _
    · rfl
  high a := by
    rcases a with ⟨h,(_|_)⟩
    · change (cell h).2.val + ((cell h).1.val + 1) = (cell h).1.val + (cell h).2.val + 1
      omega
    · rfl
  first := ⟨start X k,fun _ _ h => congrArg (fun u => u.val.1) h⟩
  last := ⟨endpt X k,fun _ _ h => congrArg (fun u => u.val.1) h⟩
  demand e := by
    change e.2.val + 0 ≤ e.2.val + k
    omega

theorem balanced (R : X → X → Prop) (k : ℕ) : (net R k).Balanced := by
  change (∑ e : Line k, (e.2.val+k)) = (∑ e : Line k, e.2.val + 0) + 2*(k*k)
  rw [Finset.sum_add_distrib]
  simp [Line, mul_assoc]

def Clique (R : X → X → Prop) (k : ℕ) :=
  ∃ g : Fin k → X, Function.Injective g ∧ ∀ i j, i ≠ j → R (g i) (g j)

theorem next_label {a b : Tile R k} {d e : Bool}
    (step : (place a d).val + 1 < k) (equal : portIn b e = portOut a d) :
    e = d ∧ line b e = line a d ∧ (place b e).val = (place a d).val + 1 ∧
      value b e = value a d := by
  have axis := congrArg (fun u => u.val.1.1) equal
  have pos : (place b e).val = (place a d).val + 1 := congrArg (fun u => u.val.2.1.val) equal
  have v := congrArg (fun u => u.val.2.2) equal
  refine ⟨axis,congrArg (fun u => u.val.1.2) equal,pos,?_⟩
  simpa [portIn,portOut,pos,step.ne] using v

theorem origin_label {h : Tile R k} {b d : Bool} {i : Fin k}
    (equal : portIn h b = start X k (d,i)) :
    b = d ∧ line h b = i ∧ (place h b).val = 0 :=
  ⟨congrArg (fun u => u.val.1.1) equal,congrArg (fun u => u.val.1.2) equal,
    congrArg (fun u => u.val.2.1.val) equal⟩


#print axioms balanced
#print axioms next_label
#print axioms origin_label
end Recharge.Grid
