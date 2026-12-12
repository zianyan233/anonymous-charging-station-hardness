import RPath
import RGrid

noncomputable section
open scoped Classical
namespace Recharge.Grid
open Layout
variable {X : Type} {k : ℕ} {R : X → X → Prop}

/-- All labels are usable at every point along every row or column
    provided the undirected input has no isolated vertex. -/
def Available (R : X → X → Prop) (k : ℕ) := ∀ (d : Bool) (i j : Fin k) (x : X),
  ∃ h : Tile R k, line h d = i ∧ place h d = j ∧ value h d = x

theorem available (sym : ∀ ⦃x y⦄, R x y → R y x) (non : ∀ x, ∃ y, R x y) (k : ℕ) :
    Available R k := by
  intro d i j x
  obtain ⟨y,hy⟩ := non x
  by_cases e : i = j
  · subst j
    let h : Tile R k := ⟨((i,i),(x,x)),by simp [admissible]⟩
    exact ⟨h,by cases d <;> exact ⟨rfl,rfl,rfl⟩⟩
  · cases d
    · let h : Tile R k := ⟨((j,i),(y,x)),by simpa [admissible,Ne.symm e] using sym hy⟩
      exact ⟨h,rfl,rfl,rfl⟩
    · let h : Tile R k := ⟨((i,j),(x,y)),by simpa [admissible,e] using hy⟩
      exact ⟨h,rfl,rfl,rfl⟩

variable [Fintype X]
abbrev home (R : X → X → Prop) {k : ℕ} (e : Line k) := (net R k).head (start X k e)

theorem retreat (ok : Available R k) (h : Tile R k) (d : Bool) :
    (net R k).Link (home R (d,line h d)) ((net R k).Hub h) := by
  suffices step : ∀ n, ∀ u : Tile R k, (place u d).val = n →
      (net R k).Link (home R (d,line u d)) ((net R k).Hub u) from step _ h rfl
  intro n
  induction n with
  | zero =>
    intro u hu
    have eq : start X k (d,line u d) = portIn u d := by
      apply Subtype.ext
      simp [start,portIn,hu,Fin.ext_iff]
    unfold home
    rw [eq]
    exact (net R k).link_in u d
  | succ n ih =>
    intro u hu
    have ht := (place u d).isLt
    obtain ⟨v,hv,hp,hx⟩ := ok d (line u d) ⟨n, by omega⟩ (value u d)
    have a := ih v (by rw [hp])
    rw [hv] at a
    have eq : portOut v d = portIn u d := by
      apply Subtype.ext
      have hn : n+1 ≠ k := by omega
      simp [portOut,portIn,hu,hv,hp,hx,hn,Fin.ext_iff]
    have b : (net R k).Link ((net R k).head (portOut v d)) ((net R k).Hub v) :=
      (net R k).link_out v d
    rw [eq] at b
    exact a.trans (((net R k).rev_link b).trans ((net R k).link_in u d))

theorem touched (ok : Available R k) (x : X) (w : Label X k) :
    ∃ u : Tile R k, (net R k).Link ((net R k).head w) ((net R k).Hub u) := by
  rcases w with ⟨⟨⟨b,i⟩,p,z⟩,hw⟩
  change z = none ↔ p.val = 0 ∨ p.val = k at hw
  by_cases last : p.val = k
  · have hk := i.isLt
    obtain ⟨a,ha,hp,_⟩ := ok b i ⟨k-1,by omega⟩ x
    have hz := hw.mpr (.inr last)
    have eq : (⟨((b,i),p,z),hw⟩ : Label X k) = portOut a b := by
      apply Subtype.ext
      have pos : k-1+1=k := by omega
      simp [portOut,ha,hp,pos,hz,Fin.ext_iff,last]
    rw [eq]
    exact ⟨a,(net R k).link_out a b⟩
  · have lt := p.isLt
    obtain ⟨a,ha,hp,hx⟩ := ok b i ⟨p.val,by omega⟩ (z.getD x)
    have eq : (⟨((b,i),p,z),hw⟩ : Label X k) = portIn a b := by
      apply Subtype.ext
      rcases z with _|z
      · have hz := (hw.mp rfl).resolve_right last
        simp [portIn,ha,hp,hz,Fin.ext_iff]
      · have hg : p.val ≠ 0 := by intro h; have := hw.mpr (.inl h); contradiction
        simp [portIn,ha,hp,hg,hx]
    rw [eq]
    exact ⟨a,(net R k).link_in a b⟩



theorem bridge (ok : Available R k) (x : X) (i j : Fin k) :
    (net R k).Link (home R (true,i)) (home R (false,j)) := by
  obtain ⟨u,hi,hj,_⟩ := ok true i j x
  have a := retreat ok u true
  have b := retreat ok u false
  change line u false = j at hj
  rw [hi] at a
  rw [hj] at b
  exact a.trans ((net R k).rev_link b)

theorem to_hub (ok : Available R k) (x : X) (u : (net R k).Node) :
    ∃ a : Tile R k, (net R k).Link u ((net R k).Hub a) := by
  rcases u with s|t|h
  · obtain ⟨a,ha⟩ := touched ok x ((net R k).sw s)
    exact ⟨a,((net R k).rev_link ((net R k).reach_S s)).trans ha⟩
  · obtain ⟨a,ha⟩ := touched ok x ((net R k).tw t)
    exact ⟨a,((net R k).rev_link ((net R k).reach_T t)).trans ha⟩
  · exact ⟨h,.refl⟩

theorem connected (ok : Available R k) (x : X) (u v : (net R k).Node) :
    (net R k).Link u v := by
  obtain ⟨a,ha⟩ := to_hub ok x u
  obtain ⟨b,hb⟩ := to_hub ok x v
  have p := (net R k).rev_link (retreat ok a true)
  have q := bridge ok x (line a true) (line b false)
  have r := retreat ok b false
  exact ha.trans (p.trans (q.trans (r.trans ((net R k).rev_link hb))))


#print axioms available
#print axioms retreat
#print axioms touched
#print axioms bridge
#print axioms connected
end Recharge.Grid
