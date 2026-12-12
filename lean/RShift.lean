import RTrace

noncomputable section
open scoped Classical
namespace Recharge.Layout
variable {W H E : Type} [Fintype H] (D : Layout W H E)

/-- Conditions sufficient for realizing the intended assignment.
    Used input contacts come before all used outputs on a wire. -/
structure Ready (A : Finset H) : Prop where
  entry (w) : D.Origin w → D.Sends A w
  empty (w) : D.Origin w → ¬ D.Receives A w
  feed (w) : D.Receives A w → D.Sends A w ∨ D.Finish w
  unique (a b : H × Bool) : Used A a → Used A b → D.leave a = D.leave b → a = b

def shift (A : Finset H) (w : W) (i : ℕ) : Prop :=
  (D.Finish w ∨ ∃ a, Used A a ∧ D.enter a = w ∧ D.si (D.pin a) < i) ∧
  ∀ a, Used A a → D.leave a = w → i < D.ti (D.pout a)

def dest (A : Finset H) (w : W) (i : ℕ) :=
  if D.shift A w i then i else i+1

def Local (A : Finset H) (s t : D.Slot) :=
  s ∉ D.entrants A ∧ D.tw t = D.sw s ∧ D.ti t = D.dest A (D.sw s) (D.si s)

variable {A : Finset H}

theorem occupant {s : D.Slot} (hs : s ∉ D.entrants A) {a : H × Bool}
    (ha : Used A a) (hw : D.enter a = D.sw s) : D.si (D.pin a) ≠ D.si s :=
  fun h => hs (D.entrant_mem.mpr ⟨a,ha,D.si_inj hw h⟩)

theorem local_exists (P : D.Ready A) (s : D.Slot) (hs : s ∉ D.entrants A) :
    ∃ t, D.Local A s t := by
  let w := D.sw s
  let i := D.si s
  let d := D.dest A w i
  have top : i ≤ D.width := by
    rcases s with ⟨_,j⟩|_
    · exact j.isLt.le
    · exact le_rfl
  have htop : i = D.width → D.shift A w i := by
    intro hi
    have org : D.Origin w := by
      rcases s with ⟨_,j⟩|e
      · exact (j.isLt.ne hi).elim
      · exact ⟨e,rfl⟩
    obtain ⟨a,ha,he⟩ := P.entry w org
    refine ⟨.inr ⟨a,ha,he,?_⟩,fun b hb hf => (P.empty _ org ⟨b,hb,hf⟩).elim⟩
    rw [hi]
    change idx a < D.width
    have := idx_lt a
    unfold width
    omega
  have hd : d ≤ D.width := by
    change (if D.shift A w i then i else i+1) ≤ D.width
    split
    · exact top
    · rename_i h
      exact Nat.succ_le_of_lt (lt_of_le_of_ne top (fun e => h (htop e)))
  by_cases hz : d = 0
  · have he : D.Finish w := by
      change (if D.shift A w i then i else i+1) = 0 at hz
      split at hz
      · rename_i h
        rcases h.1 with he|⟨a,_,_,ha⟩
        · exact he
        · omega
      · omega
    obtain ⟨e,he⟩ := he
    exact ⟨.inr e,hs,he,hz.symm⟩
  · refine ⟨.inl (w,⟨d-1,by omega⟩),hs,rfl,?_⟩
    change d-1+1 = d
    omega

theorem local_wire {s t : D.Slot} (h : D.Local A s t) : D.wire s t := by
  refine ⟨h.2.1.symm,?_⟩
  rw [h.2.2,dest]
  split <;> simp

theorem local_avoids (P : D.Ready A) {s t : D.Slot} (h : D.Local A s t) :
    t ∉ D.exits A := by
  intro ht
  obtain ⟨b,hb,rfl⟩ := D.exit_mem.mp ht
  have hw : D.leave b = D.sw s := h.2.1
  have hi := h.2.2
  unfold dest at hi
  split at hi
  · rename_i hs
    have := hs.2 b hb hw
    omega
  · rename_i hs
    apply hs
    constructor
    · rcases P.feed (D.sw s) ⟨b,hb,hw⟩ with ⟨a,ha,hwa⟩|hf
      · have hne := D.occupant h.1 ha hwa
        have lt := D.early a b
        exact .inr ⟨a,ha,hwa,by omega⟩
      · exact .inl hf
    · intro a ha hw'
      have he := P.unique a b ha hb (hw'.trans hw.symm)
      rw [he]
      omega

theorem increasing {s r : D.Slot} (hs : s ∉ D.entrants A) (hw : D.sw s = D.sw r)
    (lt : D.si s < D.si r) :
    D.dest A (D.sw s) (D.si s) < D.dest A (D.sw r) (D.si r) := by
  rw [← hw,dest,dest]
  split_ifs with a b b
  · omega
  · omega
  · by_contra bad
    apply a
    constructor
    · rcases b.1 with h|⟨q,hq,eq,sm⟩
      · exact .inl h
      · have := D.occupant hs hq eq
        exact .inr ⟨q,hq,eq,by omega⟩
    · exact fun q hq eq => lt.trans (b.2 q hq eq)
  · omega

theorem local_inj {s r t : D.Slot} (hs : D.Local A s t) (hr : D.Local A r t) : s = r := by
  have hw := hs.2.1.symm.trans hr.2.1
  have he := hs.2.2.symm.trans hr.2.2
  rcases lt_trichotomy (D.si s) (D.si r) with h|h|h
  · exact (ne_of_lt (D.increasing hs.1 hw h) he).elim
  · exact D.si_inj hw h
  · exact (ne_of_lt (D.increasing hr.1 hw.symm h) he.symm).elim


#print axioms local_exists
#print axioms local_wire
#print axioms local_avoids
#print axioms increasing
#print axioms local_inj
end Recharge.Layout
