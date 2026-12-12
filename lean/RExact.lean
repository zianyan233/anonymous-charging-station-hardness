import RDecode
import RReach
import RDegree

noncomputable section
open scoped Classical
namespace Recharge.Layout
variable {W H E : Type} [Fintype H] (D : Layout W H E)
theorem plugs_inj : Function.Injective D.Plugs :=
  Finset.image_injective (fun _ _ e => Sum.inr.inj (Sum.inr.inj e))

theorem physical_size [Fintype W] [Fintype E] :
    Fintype.card D.Node = 2 * (Fintype.card W * D.width + Fintype.card E) + Fintype.card H := by
  simp only [Node, Slot, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
  ring

theorem disjoint_sides (s t : D.Slot) : D.S s ≠ D.T t := by intro e; cases e

theorem loopless (u : D.Node) : ¬ D.edge u u := fun e => D.bichrome e rfl
end Recharge.Layout

namespace Recharge.Grid
open Layout
variable {X : Type} {k : ℕ} {R : X → X → Prop}

variable [Fintype X]

abbrev OrderedClique (R : X → X → Prop) (k : ℕ) :=
  {g : Fin k → X // Function.Injective g ∧ ∀ i j, i ≠ j → R (g i) (g j)}

def placement (f : OrderedClique R k) := (net R k).Plugs (picked f.val f.property.2)

theorem place_works (f : OrderedClique R k) : (net R k).Solves (placement f) :=
  (net R k).sufficiency (ready f.val f.property.2) (pick_size f.val f.property.2).le

theorem all_placements (irr : ∀ x, ¬R x x) (C : Finset (net R k).Node) :
    (net R k).Solves C ↔ ∃ f : OrderedClique R k, placement f = C := by
  constructor
  · intro sol
    obtain ⟨A,na,ec,prop⟩ := (net R k).necessity (balanced R k) sol
    obtain ⟨g,hg,edges,ha⟩ := readback irr prop na
    rw [ha] at ec
    exact ⟨⟨g,hg,edges⟩,ec.symm⟩
  · rintro ⟨f,rfl⟩
    exact place_works f

theorem place_inj : Function.Injective (placement (R:=R) (k:=k)) := by
  intro f g eq
  apply Subtype.ext
  funext i
  let a := chooseTile f.val f.property.2 (i,i)
  have ad : picked f.val f.property.2 = picked g.val g.property.2 :=
    (net R k).plugs_inj eq
  have hb : a ∈ picked g.val g.property.2 := by
    rw [← ad]
    exact Finset.mem_image.mpr ⟨(i,i),Finset.mem_univ _,rfl⟩
  exact pick_value g.val g.property.2 true a hb

def correspondence (irr : ∀ x, ¬R x x) (k : ℕ) :
    OrderedClique R k ≃ {C : Finset (net R k).Node // (net R k).Solves C} :=
  Equiv.ofBijective (fun f => ⟨placement f,place_works f⟩) (by
    constructor
    · intro a b h
      exact place_inj (congrArg Subtype.val h)
    · rintro ⟨C,hC⟩
      obtain ⟨a,ha⟩ := (all_placements irr C).mp hC
      exact ⟨a,Subtype.ext ha⟩)

theorem number (irr : ∀ x, ¬R x x) (k : ℕ) :
    Fintype.card (OrderedClique R k) =
      Fintype.card {C : Finset (net R k).Node // (net R k).Solves C} :=
  Fintype.card_congr (correspondence irr k)

theorem iff_clique (irr : ∀ x, ¬R x x) (k : ℕ) : (∃ C, (net R k).Solves C) ↔ Clique R k := by
  constructor
  · rintro ⟨C,hC⟩
    obtain ⟨f,_⟩ := (all_placements irr C).mp hC
    exact ⟨f.val, f.property⟩
  · rintro ⟨g,hg,he⟩
    exact ⟨_,place_works (R:=R) (k:=k) ⟨g,hg,he⟩⟩



/-- The range-one instance is a connected, simple, two-colourable graph of
    maximum degree at most four. The budget counts stations, not starts. -/
theorem hard_instance (irr : ∀ x, ¬R x x) (sym : ∀ ⦃x y⦄, R x y → R y x)
    (non : ∀ x, ∃ y, R x y) (x : X) (k : ℕ) :
    let D := net R k
    D.budget = k*k ∧
    (∀ u v, D.edge u v → D.edge v u) ∧
    (∀ u, ¬D.edge u u) ∧
    (∀ u, D.shade u < 2) ∧
    (∀ u v, D.edge u v → D.shade u ≠ D.shade v) ∧
    (∀ u, (D.neighbors u).card ≤ 4) ∧
    (∀ u v, D.Link u v) ∧
    (∀ s t, D.S s ≠ D.T t) ∧
    ((∃ C, D.Solves C) ↔ Clique R k) ∧
    (Fintype.card (OrderedClique R k) = Fintype.card {C : Finset D.Node // D.Solves C}) := by
  let D := net R k
  exact ⟨rfl,fun _ _ h => D.reverse h,D.loopless,D.two_colors,
    fun _ _ h => D.bichrome h,D.degree,connected (available sym non k) x,
    D.disjoint_sides,iff_clique irr k,number irr k⟩

#print axioms Layout.physical_size
#print axioms place_works
#print axioms all_placements
#print axioms place_inj
#print axioms number
#print axioms iff_clique
#print axioms hard_instance
end Recharge.Grid
