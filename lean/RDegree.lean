import RNeighbors

noncomputable section
open scoped Classical
namespace Recharge.Layout
variable {W H E : Type} [Fintype H] (D : Layout W H E)

def shade : D.Node → ℕ
  | .inl s => D.level (D.sw s) % 2
  | .inr (.inl t) => (D.level (D.tw t) + 1) % 2
  | .inr (.inr h) => (D.floor h + 1) % 2

theorem bichrome {x y : D.Node} (e : D.edge x y) : D.shade x ≠ D.shade y := by
  rcases x with s|t|h <;> rcases y with u|v|g <;> simp only [edge,wire] at e
  · simp only [shade,e.1]; omega
  · obtain ⟨b,rfl⟩ := e
    change (D.level (D.enter (g,b))) % 2 ≠ (D.floor g+1) % 2
    rw [D.low]
    change D.floor g % 2 ≠ (D.floor g + 1) % 2
    omega
  · simp only [shade,e.1]; omega
  · obtain ⟨b,rfl⟩ := e
    change (D.level (D.leave (g,b)) + 1) % 2 ≠ (D.floor g+1) % 2
    rw [D.high]
    change (D.floor g + 1 + 1) % 2 ≠ (D.floor g + 1) % 2
    omega
  · obtain ⟨b,rfl⟩ := e
    change (D.floor h+1) % 2 ≠ D.level (D.enter (h,b)) % 2
    rw [D.low]
    change (D.floor h + 1) % 2 ≠ D.floor h % 2
    omega
  · obtain ⟨b,rfl⟩ := e
    change (D.floor h+1) % 2 ≠ (D.level (D.leave (h,b))+1) % 2
    rw [D.high]
    change (D.floor h + 1) % 2 ≠ (D.floor h + 1 + 1) % 2
    omega

theorem two_colors (v : D.Node) : D.shade v < 2 := by
  rcases v with v|v|v <;> exact Nat.mod_lt _ (by decide)

def code : D.Node → D.Node → Fin 3
  | .inl s, .inr (.inl t) => if D.si s = D.ti t then 0 else 1
  | .inr (.inl t), .inl s => if D.si s = D.ti t then 0 else 1
  | _,_ => 2

theorem code_inj {x y z : D.Node} (nx : ∀ h, x ≠ D.Hub h)
    (ey : D.edge x y) (ez : D.edge x z) (ec : D.code x y = D.code x z) : y = z := by
  rcases x with s|t|h
  case inr.inr => exact (nx h rfl).elim
  all_goals
    rcases y with a|b|c <;> rcases z with u|v|g <;> simp only [edge,wire] at ey ez
  · apply congrArg D.T
    apply D.ti_inj (ey.1.symm.trans ez.1)
    have := ey.2
    have := ez.2
    simp only [code] at ec
    split_ifs at ec <;> omega
  · simp only [code] at ec; split_ifs at ec <;> omega
  · simp only [code] at ec; split_ifs at ec <;> omega
  · obtain ⟨i,hi⟩ := ey
    obtain ⟨j,hj⟩ := ez
    exact congrArg D.Hub (congrArg Prod.fst (D.pin_inj (hi.trans hj.symm)))
  · apply congrArg D.S
    apply D.si_inj (ey.1.trans ez.1.symm)
    have := ey.2
    have := ez.2
    simp only [code] at ec
    split_ifs at ec <;> omega
  · simp only [code] at ec; split_ifs at ec <;> omega
  · simp only [code] at ec; split_ifs at ec <;> omega
  · obtain ⟨i,hi⟩ := ey
    obtain ⟨j,hj⟩ := ez
    exact congrArg D.Hub (congrArg Prod.fst (D.pout_inj (hi.trans hj.symm)))

variable [Fintype E] [Fintype W]
def neighbors (x : D.Node) := Finset.univ.filter (D.edge x)

theorem degree (x : D.Node) : (D.neighbors x).card ≤ 4 := by
  by_cases h : ∃ a, x = D.Hub a
  · obtain ⟨a,rfl⟩ := h
    let f := fun z : Bool × Bool => if z.1 then D.S (D.pin (a,z.2)) else D.T (D.pout (a,z.2))
    have sub : D.neighbors (D.Hub a) ⊆ Finset.univ.image f := by
      intro y hy
      have e := (Finset.mem_filter.mp hy).2
      rcases y with s|t|g <;> simp only [edge] at e
      · obtain ⟨b,rfl⟩ := e
        exact Finset.mem_image.mpr ⟨(true,b),Finset.mem_univ _,rfl⟩
      · obtain ⟨b,rfl⟩ := e
        exact Finset.mem_image.mpr ⟨(false,b),Finset.mem_univ _,rfl⟩
    exact (Finset.card_le_card sub).trans (Finset.card_image_le.trans (by simp))
  · have inj : Set.InjOn (D.code x) (D.neighbors x : Set D.Node) := by
      intro y hy z hz eq
      exact D.code_inj (fun a ha => h ⟨a,ha⟩) (Finset.mem_filter.mp hy).2
        (Finset.mem_filter.mp hz).2 eq
    exact (Finset.card_le_card_of_injOn (D.code x) (t := Finset.univ)
      (fun _ _ => Finset.mem_univ _) inj).trans (by simp)


#print axioms bichrome
#print axioms two_colors
#print axioms code_inj
#print axioms degree
end Recharge.Layout
