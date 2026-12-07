import Submission.Obl.Piccirillo__leeRankStabilization.Cut

namespace Submission.Obl.Piccirillo__leeRankStabilization

open Submission.Lib.RibbonPresentation Submission.Lib.LeeMovieRank
open Submission.Lib.LeeSaddles (countTrue countTrue_reindex)
open scoped Classical
noncomputable section

abbrev State (d : Diagram) := (s : Resolution d) × (CutCircle s → Bool)
variable {d : Diagram}

def deg (a : State d) : ℤ := (ones a.1 : ℤ) - d.word.countP (· < 0)
def q (a : State d) : ℤ := (Nat.card (CutCircle a.1) : ℤ) - 2 * countTrue a.2 +
  (ones a.1 : ℤ) + d.word.countP (· > 0) - 2 * d.word.countP (· < 0)
def row (o : Bool) (a : State d) : ℚ := if a.1 = oriented d then
  character o (fun k => a.2 (cut a.1 (0,k))) else 0

def Away (j : Crossing d) (s : Resolution d) (p : CutNode d) : Prop :=
  ∀ r, cutIncident j r → cut s p ≠ cut s r

def Outside (j : Crossing d) (a z : State d) : Prop :=
  ∀ p, Away j a.1 p → a.2 (cut a.1 p) = z.2 (cut z.1 p)

def parityTest (ca cz la lz : ℕ) : Prop :=
  (ca = cz + 1 ∧ la % 2 = lz % 2) ∨ (cz = ca + 1 ∧ la % 2 ≠ lz % 2)

def saddle (j : Crossing d) (a z : State d) : Prop :=
  Outside j a z ∧ parityTest (Nat.card (CutCircle a.1)) (Nat.card (CutCircle z.1))
    (countTrue a.2) (countTrue z.2)

def sign {d : Diagram} (j : Crossing d) (s : Resolution d) : ℚ :=
  (-1 : ℚ) ^ Nat.card {k : Crossing d // k < j ∧ s k = true}

def entry (a z : State d) : ℚ := ∑ j : Crossing d,
  if cubeEdge j a.1 z.1 ∧ saddle j a z then sign j a.1 else 0

/-- Toggling a single label represents multiplication by X at the given circle. -/
def toggle {A : Type*} (c : A) (f : A → Bool) : A → Bool := fun i => if i = c then !f i else f i

@[simp] theorem toggle_twice {A : Type*} (c : A) (f : A → Bool) : toggle c (toggle c f) = f := by
  funext i
  by_cases h : i = c <;> simp [toggle,h]

theorem toggle_count {A : Type*} [Finite A] (c : A) (f : A → Bool) :
    countTrue (toggle c f) + (f c).toNat = countTrue f + (!f c).toNat := by
  let _ := Fintype.ofFinite A
  have split (g : A → Bool) : countTrue g = (g c).toNat + ∑ i ∈ Finset.univ.erase c, (g i).toNat := by
    delta countTrue
    rw [Nat.card_eq_fintype_card,Fintype.card_subtype,Finset.card_filter]
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ c)]
    cases g c <;> simp only [Bool.toNat_false,Bool.toNat_true,Bool.false_eq_true,ite_false,ite_true,
      Nat.zero_add,Nat.add_right_inj]
    all_goals apply Finset.sum_congr rfl; intro i _; cases g i <;> rfl
  rw [split,split f]
  have h : ∀ i ∈ Finset.univ.erase c, (toggle c f i).toNat = (f i).toNat := by
    intro i hi; simp [toggle,(Finset.mem_erase.mp hi).1]
  rw [Finset.sum_congr rfl h]
  simp [toggle]
  omega

def flip (p : CutNode d) (a : State d) : State d := ⟨a.1,toggle (cut a.1 p) a.2⟩

@[simp] theorem flip_flip (p : CutNode d) (a : State d) : flip p (flip p a) = a := by
  cases a; simp [flip]

def flipEquiv (p : CutNode d) : State d ≃ State d :=
  ⟨flip p,flip p,flip_flip p,flip_flip p⟩

@[simp] theorem deg_flip (p : CutNode d) (a : State d) : deg (flip p a) = deg a := rfl

theorem q_flip (p : CutNode d) (a : State d) : q a - 2 ≤ q (flip p a) ∧ q (flip p a) ≤ q a + 2 := by
  have h := toggle_count (cut a.1 p) a.2
  rcases a with ⟨s,l⟩
  delta q flip
  dsimp only
  cases hb : l (cut s p) <;> simp [hb] at h <;> omega

private theorem cut_eq_back {s t : Resolution d} {j : Crossing d}
    (hs : ∀ k ≠ j, s k = t k) {p : CutNode d} (hp : Away j s p) (r : CutNode d)
    (he : cut t p = cut t r) : cut s p = cut s r := by
  let f : CutCircle t → Prop := Quot.lift (fun b => cut s p = cut s b) (by
    intro u w e
    apply propext
    cases e with
    | seam k => rw [cut_seam]
    | through i k h =>
      by_cases hi : i = j
      · subst i
        by_cases hk : atCrossing j k
        · exact iff_of_false (hp _ ⟨Or.inl rfl,hk⟩) (hp _ ⟨Or.inr rfl,hk⟩)
        · rw [show cut s (j.castSucc,k) = cut s (j.succ,k) from Quot.sound (.through j k (Or.inr hk))]
      · rw [← hs i hi] at h
        rw [show cut s (i.castSucc,k) = cut s (i.succ,k) from Quot.sound (.through i k h)]
    | across i k l hv hk hl b hb =>
      by_cases hi : i = j
      · subst i
        exact iff_of_false (hp _ ⟨hb,Or.inl hk⟩) (hp _ ⟨hb,Or.inr hl⟩)
      · rw [← hs i hi] at hv
        rw [show cut s (b,k) = cut s (b,l) from Quot.sound (.across i k l hv hk hl b hb)])
  exact Eq.mp (congrArg f he) (rfl : cut s p = cut s p)

theorem cut_eq_off {s t : Resolution d} {j : Crossing d}
    (hs : ∀ k ≠ j, s k = t k) {p : CutNode d} (hp : Away j s p) (r : CutNode d) :
    cut s p = cut s r ↔ cut t p = cut t r := by
  have ht : Away j t p := fun u hu hh => hp u hu (cut_eq_back hs hp u hh)
  exact ⟨cut_eq_back (fun k hk => (hs k hk).symm) ht r,cut_eq_back hs hp r⟩

theorem entry_flip (m : CutNode d) (a z : State d) : entry (flip m a) (flip m z) = entry a z := by
  delta entry
  apply Finset.sum_congr rfl
  intro j _
  apply if_congr _ rfl rfl
  apply and_congr_right
  intro he
  change cubeEdge j a.1 z.1 at he
  have outside : Outside j (flip m a) (flip m z) ↔ Outside j a z := by
    delta Outside
    apply forall_congr'
    intro p
    apply forall_congr'
    intro hp
    change toggle _ _ _ = toggle _ _ _ ↔ _
    have h := cut_eq_off he.2.2 hp m
    dsimp only [flip]
    by_cases h' : cut a.1 p = cut a.1 m
    · simp [toggle,h',h.mp h']
    · simp [toggle,h',h.not.mp h']
  change (Outside _ _ _ ∧ _) ↔ Outside _ _ _ ∧ _
  rw [outside]
  apply and_congr_right
  intro _
  have ha := toggle_count (cut a.1 m) a.2
  have hz := toggle_count (cut z.1 m) z.2
  change parityTest _ _ (countTrue (toggle _ _)) (countTrue (toggle _ _)) ↔ parityTest _ _ _ _
  dsimp only [flip,parityTest]
  cases ha' : a.2 (cut a.1 m) <;> cases hz' : z.2 (cut z.1 m) <;>
    simp [ha',hz'] at ha hz <;> omega

end
end Submission.Obl.Piccirillo__leeRankStabilization
