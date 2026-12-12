import REncode

noncomputable section
open scoped Classical
namespace Recharge.Grid
open Layout
variable {X : Type} {k : ℕ} {R : X → X → Prop}

variable {A : Finset (Tile R k)}

theorem first_step (prop : (net R k).Propagates A) (d : Bool) (i : Fin k) :
    ∃ h ∈ A, line h d = i ∧ (place h d).val = 0 := by
  have nf : ¬(net R k).Finish (start X k (d,i)) := by
    rintro ⟨e,h⟩
    have hk : k = 0 := congrArg (fun u => u.val.2.1.val) h
    have := i.isLt
    omega
  obtain ⟨⟨a,b⟩,ha,he⟩ := prop _ nf (.inl ⟨(d,i),rfl⟩)
  obtain ⟨hd,hi,hj⟩ := origin_label (show portIn a b = start X k (d,i) from he)
  subst b
  exact ⟨a,ha,hi,hj⟩

theorem next_step (prop : (net R k).Propagates A) (d : Bool)
    {h : Tile R k} (ha : h ∈ A) (step : (place h d).val + 1 < k) :
    ∃ u ∈ A, line u d = line h d ∧ (place u d).val = (place h d).val + 1 ∧
      value u d = value h d := by
  have nf : ¬(net R k).Finish (portOut h d) := by
    rintro ⟨e,eq⟩
    exact step.ne (congrArg (fun u => u.val.2.1.val) eq.symm)
  obtain ⟨⟨a,b⟩,hm,he⟩ := prop _ nf (.inr ⟨(h,d),ha,rfl⟩)
  obtain ⟨hd,hv⟩ := next_label step (show portIn a b = portOut h d from he)
  subst b
  exact ⟨a,hm,hv⟩

theorem run_line (prop : (net R k).Propagates A) (d : Bool) (i : Fin k) :
    ∃ x : X, ∀ j : Fin k, ∃ h ∈ A, line h d = i ∧ place h d = j ∧ value h d = x := by
  obtain ⟨h,hh,hi,hj⟩ := first_step prop d i
  have go (n : ℕ) (hn : n < k) : ∃ a ∈ A, line a d = i ∧ (place a d).val = n ∧
      value a d = value h d := by
    induction n with
    | zero => exact ⟨h,hh,hi,hj,rfl⟩
    | succ n ih =>
      obtain ⟨a,ha,e,f,g⟩ := ih (by omega)
      obtain ⟨u,hu,r,s,t⟩ := next_step prop d ha (by omega)
      exact ⟨u,hu,r.trans e,by omega,t.trans g⟩
  refine ⟨value h d,fun j => ?_⟩
  obtain ⟨a,ha,e,f,g⟩ := go j.val j.isLt
  exact ⟨a,ha,e,Fin.ext f,g⟩

theorem all_cells (prop : (net R k).Propagates A) : A.image cell = Finset.univ := by
  apply Finset.eq_univ_of_forall
  rintro ⟨i,j⟩
  obtain ⟨_,f⟩ := run_line prop true i
  obtain ⟨h,hh,hi,hj,_⟩ := f j
  exact Finset.mem_image.mpr ⟨h,hh,Prod.ext hi hj⟩

theorem one_choice (prop : (net R k).Propagates A) (size : A.card = k*k) :
    Set.InjOn (cell (R:=R) (k:=k)) (A : Set (Tile R k)) :=
  Finset.injOn_of_card_image_eq (by rw [all_cells prop,size]; simp [Square])

theorem readback (irr : ∀ x, ¬R x x) (prop : (net R k).Propagates A)
    (size : A.card = k*k) : ∃ g : Fin k → X, Function.Injective g ∧
      ∃ edges : ∀ i j, i ≠ j → R (g i) (g j), A = picked g edges := by
  have inj := one_choice prop size
  choose rows hr using run_line prop true
  choose cols hc using run_line prop false
  have valid (i j : Fin k) : admissible R (i,j) (rows i,cols j) := by
    obtain ⟨a,ha,ai,aj,ax⟩ := hr i j
    obtain ⟨b,hb,bj,bi,by'⟩ := hc j i
    have ac : cell a = (i,j) := Prod.ext ai aj
    have bc : cell b = (i,j) := Prod.ext bi bj
    have eq := inj ha hb (ac.trans bc.symm)
    subst b
    have av : a.val.2 = (rows i,cols j) := Prod.ext ax by'
    rw [← ac,← av]
    exact a.property
  have diag (i) : rows i = cols i := by simpa [admissible] using valid i i
  have cross (i j : Fin k) (ne : i ≠ j) : R (rows i) (rows j) := by
    rw [diag j]
    simpa only [admissible,if_neg ne] using valid i j
  refine ⟨rows,?_,cross,?_⟩
  · intro i j h
    by_contra ne
    have := cross i j ne
    rw [h] at this
    exact irr _ this
  · refine Finset.eq_of_subset_of_card_le ?_ (by rw [size,pick_size])
    intro a ha
    let i := (cell a).1
    let j := (cell a).2
    obtain ⟨b,hb,bi,bj,bx⟩ := hr i j
    obtain ⟨c,hc',cj,ci,cy⟩ := hc j i
    have eb : cell b = cell a := Prod.ext bi bj
    have ec : cell c = cell a := Prod.ext ci cj
    have xb : b = a := inj hb ha eb
    have yc : c = a := inj hc' ha ec
    rw [xb] at bx
    rw [yc,← diag j] at cy
    refine Finset.mem_image.mpr ⟨cell a,Finset.mem_univ _,?_⟩
    exact Subtype.ext (Prod.ext rfl (Prod.ext bx.symm cy.symm))

theorem decode (irr : ∀ x, ¬R x x) (prop : (net R k).Propagates A)
    (size : A.card = k*k) : Clique R k := by
  obtain ⟨g,hg,edges,_⟩ := readback irr prop size
  exact ⟨g,hg,edges⟩


#print axioms run_line
#print axioms all_cells
#print axioms one_choice
#print axioms readback
#print axioms decode
end Recharge.Grid
