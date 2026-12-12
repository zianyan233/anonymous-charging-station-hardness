import RGrid

noncomputable section
open scoped Classical
namespace Recharge.Grid
open Layout
variable {X : Type} {k : ℕ} {R : X → X → Prop}

variable (g : Fin k → X) (edges : ∀ i j, i ≠ j → R (g i) (g j))

def chooseTile (z : Square k) : Tile R k :=
  ⟨(z,(g z.1,g z.2)),by
    change admissible R z (g z.1,g z.2)
    unfold admissible
    split
    · rename_i h
      exact congrArg g h
    · exact edges _ _ (by assumption)⟩

def picked := Finset.univ.image (chooseTile g edges)

theorem pick_size : (picked g edges).card = k*k := by
  have inj : Function.Injective (chooseTile g edges) := by
    intro a b h
    exact congrArg cell h
  rw [picked,Finset.card_image_of_injective _ inj]
  simp [Square]

theorem pick_value (b : Bool) (a : Tile R k) (ha : a ∈ picked g edges) :
    value a b = g (line a b) := by
  obtain ⟨z,_,rfl⟩ := Finset.mem_image.mp ha
  cases b <;> rfl

theorem lookup (b : Bool) (i j : Fin k) :
    ∃ a ∈ picked g edges, line a b = i ∧ place a b = j :=
  ⟨chooseTile g edges (pair b i j),Finset.mem_image.mpr ⟨_,Finset.mem_univ _,rfl⟩,get_pair b i j⟩

theorem initial (e : Line k) : (net R k).Sends (picked g edges) (start X k e) := by
  obtain ⟨a,ha,hi,hj⟩ := lookup g edges e.1 e.2 ⟨0,Nat.zero_lt_of_lt e.2.isLt⟩
  refine ⟨(a,e.1),ha,?_⟩
  change portIn a e.1 = start X k e
  apply Subtype.ext
  simp [portIn,hi,hj,start]

theorem advance {a : Tile R k} (ha : a ∈ picked g edges) (b : Bool) :
    (net R k).Sends (picked g edges) (portOut a b) ∨ (net R k).Finish (portOut a b) := by
  have hi := (place a b).isLt
  by_cases last : (place a b).val + 1 = k
  · right
    refine ⟨(b,line a b),?_⟩
    change endpt X k (b,line a b) = portOut a b
    apply Subtype.ext
    simp [portOut,last,endpt,Fin.ext_iff]
  · left
    obtain ⟨t,ht,he,hf⟩ := lookup g edges b (line a b) ⟨(place a b).val+1,by omega⟩
    refine ⟨(t,b),ht,?_⟩
    change portIn t b = portOut a b
    apply Subtype.ext
    simp [portIn,portOut,he,hf,last,pick_value g edges b t ht,pick_value g edges b a ha,
      Fin.ext_iff]

theorem leave_inj (a b : Tile R k × Bool) (ha : Used (picked g edges) a)
    (hb : Used (picked g edges) b) (he : portOut a.1 a.2 = portOut b.1 b.2) : a = b := by
  rcases a with ⟨x,c⟩
  rcases b with ⟨y,d⟩
  have hd : c = d := congrArg (fun u => u.val.1.1) he
  subst d
  have il : line x c = line y c := congrArg (fun u => u.val.1.2) he
  have ip : (place x c).succ = (place y c).succ := congrArg (fun u => u.val.2.1) he
  have eq : cell x = cell y := same_pair c il (Fin.succ_injective k ip)
  change x ∈ picked g edges at ha
  change y ∈ picked g edges at hb
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp ha
  obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hb
  change i = j at eq
  rw [eq]

theorem ready : (net R k).Ready (picked g edges) where
  entry _ h := by
    obtain ⟨e,rfl⟩ := h
    exact initial g edges e
  empty _ h := by
    obtain ⟨e,rfl⟩ := h
    rintro ⟨a,_,he⟩
    have bad : (place a.1 a.2).val + 1 = 0 := congrArg (fun u => u.val.2.1.val) he
    omega
  feed _ h := by
    obtain ⟨a,ha,rfl⟩ := h
    exact advance g edges ha a.2
  unique := leave_inj g edges


#print axioms pick_size
#print axioms initial
#print axioms advance
#print axioms leave_inj
#print axioms ready
end Recharge.Grid
