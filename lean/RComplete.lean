import RShift

noncomputable section
open scoped Classical
namespace Recharge.Layout
variable {W H E : Type} [Fintype H] (D : Layout W H E)

def Assign (A : Finset H) (s t : D.Slot) :=
  D.Local A s t ∨ ∃ a, Used A a ∧ D.pin a = s ∧ D.pout a = t

variable {A : Finset H}

theorem exists_pair (P : D.Ready A) (s : D.Slot) : ∃ t, D.Assign A s t := by
  by_cases h : s ∈ D.entrants A
  · obtain ⟨a,ha,he⟩ := D.entrant_mem.mp h
    exact ⟨D.pout a,.inr ⟨a,ha,he,rfl⟩⟩
  · obtain ⟨t,ht⟩ := D.local_exists P s h
    exact ⟨t,.inl ht⟩

theorem unique_start (P : D.Ready A) {s r t : D.Slot} (hs : D.Assign A s t)
    (hr : D.Assign A r t) : s = r := by
  rcases hs with s₀|⟨a,ha,ea,fa⟩ <;> rcases hr with r₀|⟨b,hb,eb,fb⟩
  · exact D.local_inj s₀ r₀
  · exact (D.local_avoids P s₀ (D.exit_mem.mpr ⟨b,hb,fb⟩)).elim
  · exact (D.local_avoids P r₀ (D.exit_mem.mpr ⟨a,ha,fa⟩)).elim
  · exact ea.symm.trans ((congrArg D.pin (D.pout_inj (fa.trans fb.symm))).trans eb)

theorem assigned_route {s t : D.Slot} (h : D.Assign A s t) :
    D.Walk (D.Plugs A) (D.S s) (D.T t) := by
  rcases h with u|⟨a,ha,rfl,rfl⟩
  · exact .single (D.local_wire u)
  · have hm : D.Hub a.1 ∈ D.Plugs A := Finset.mem_image.mpr ⟨a.1,ha,rfl⟩
    apply Walk.more _ hm
    · exact .single (show ∃ b, D.pout (a.1,b) = D.pout a from ⟨a.2,rfl⟩)
    · exact ⟨a.2,rfl⟩

variable [Fintype E] [Fintype W]
theorem sufficiency (P : D.Ready A) (le : A.card ≤ D.budget) : D.Solves (D.Plugs A) := by
  choose f hf using D.exists_pair P
  have inj : Function.Injective f := by
    intro s r h
    exact D.unique_start P (hf s) (by rw [h]; exact hf r)
  have e := (Fintype.bijective_iff_injective_and_card f).mpr ⟨inj,rfl⟩
  exact ⟨(D.plug_count A).le.trans le,Equiv.ofBijective f e,fun s => D.assigned_route (hf s)⟩


#print axioms unique_start
#print axioms assigned_route
#print axioms sufficiency
end Recharge.Layout
