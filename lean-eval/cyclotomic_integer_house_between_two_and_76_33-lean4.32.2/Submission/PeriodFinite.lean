import Submission.PeriodEnergy

namespace Submission.PeriodFinite

open scoped ZMod
open PeriodEnergy

def residues (p : ℕ) [NeZero p] : List (ZMod p) :=
  List.ofFn fun r : Fin p => (r.val : ZMod p)

def positiveResidues (p h : ℕ) [NeZero p] : List (ZMod p) :=
  (List.range h).map fun r => r + 1

def symmetrize (p : ℕ) [NeZero p] (l : List (ZMod p)) : Finset (ZMod p) :=
  Finset.univ.filter fun r => r ∈ l ∨ -r ∈ l

def candidateSets (p h : ℕ) [NeZero p] : List (Finset (ZMod p)) :=
  (positiveResidues p h).sublists.flatMap fun l =>
    [symmetrize p l, insert 0 (symmetrize p l)]

def eligibleCandidateSets (p h : ℕ) [NeZero p] (cards : List ℕ) :
    List (Finset (ZMod p)) :=
  (candidateSets p h).filter fun S => decide (S.card ∈ cards)

def negationStableBool (p : ℕ) [NeZero p] (S : Finset (ZMod p)) : Bool :=
  (residues p).all fun r => decide (-r ∈ S ↔ r ∈ S)

def belowHouseFourthMomentThresholdBool (p : ℕ) [NeZero p]
    (S : Finset (ZMod p)) : Bool :=
  let k := S.card
  decide ((1089 : ℤ) * ((((p * additiveEnergy S : ℕ) : ℤ)) - (k ^ 4 : ℕ)) <
    5776 * ((k : ℤ) * ((p : ℤ) - k)))

def periodCheck (p : ℕ) [NeZero p] (cards : List ℕ)
    (S : Finset (ZMod p)) : Bool :=
  !negationStableBool p S ||
    !(decide (S.card ∈ cards)) ||
    !belowHouseFourthMomentThresholdBool p S ||
      decide ((nonzeroDilationOrbit S).card ≤ 4)

lemma mem_residues {p : ℕ} [NeZero p] (r : ZMod p) : r ∈ residues p := by
  rw [residues, List.mem_ofFn]
  exact ⟨⟨r.val, r.val_lt⟩, ZMod.natCast_zmod_val r⟩

lemma mem_candidateSets {p h : ℕ} [NeZero p]
    (hzero : (0 : ZMod p) ∉ positiveResidues p h)
    (hcover : ∀ r : ZMod p, r ≠ 0 →
      r ∈ positiveResidues p h ∨ -r ∈ positiveResidues p h)
    (S : Finset (ZMod p)) (hneg : NegationStable S) :
    S ∈ candidateSets p h := by
  let l := (positiveResidues p h).filter (· ∈ S)
  have hl : l ∈ (positiveResidues p h).sublists :=
    List.mem_sublists.mpr List.filter_sublist
  have hsymm (r : ZMod p) (hr : r ≠ 0) :
      r ∈ symmetrize p l ↔ r ∈ S := by
    rw [show r ∈ symmetrize p l ↔
        (r ∈ positiveResidues p h ∧ r ∈ S) ∨
          (-r ∈ positiveResidues p h ∧ -r ∈ S) by
      simp [symmetrize, l]]
    rw [hneg r]
    have hc := hcover r hr
    tauto
  by_cases hz : (0 : ZMod p) ∈ S
  · have heq : insert 0 (symmetrize p l) = S := by
      ext r
      by_cases hr : r = 0
      · subst r
        simp [hz]
      · simp [hr, hsymm r hr]
    rw [candidateSets]
    apply List.mem_flatMap.mpr
    exact ⟨l, hl, by simp [heq]⟩
  · have heq : symmetrize p l = S := by
      ext r
      by_cases hr : r = 0
      · subst r
        simp [symmetrize, l, hzero, hz]
      · exact hsymm r hr
    rw [candidateSets]
    apply List.mem_flatMap.mpr
    exact ⟨l, hl, by simp [heq]⟩

lemma belowHouseFourthMomentThresholdBool_eq_true
    {p : ℕ} [NeZero p] (S : Finset (ZMod p)) :
    belowHouseFourthMomentThresholdBool p S = true ↔
      belowHouseFourthMomentThreshold S := by
  simp only [belowHouseFourthMomentThresholdBool,
    belowHouseFourthMomentThreshold, decide_eq_true_eq]

theorem forces_small_orbit_of_certificate
    {p h : ℕ} [NeZero p] (cards : List ℕ)
    (hzero : (0 : ZMod p) ∉ positiveResidues p h)
    (hcover : ∀ r : ZMod p, r ≠ 0 →
      r ∈ positiveResidues p h ∨ -r ∈ positiveResidues p h)
    (hcertificate : (eligibleCandidateSets p h cards).all
      (periodCheck p cards) = true)
    (S : Finset (ZMod p)) (hneg : NegationStable S)
    (hcard : S.card ∈ cards)
    (hthreshold : belowHouseFourthMomentThreshold S) :
    (nonzeroDilationOrbit S).card ≤ 4 := by
  have hchecked : periodCheck p cards S = true :=
    PeriodEnergy.List.mem_of_all_eq_true hcertificate
      (by
        simp only [eligibleCandidateSets, List.mem_filter]
        exact ⟨mem_candidateSets hzero hcover S hneg, by simpa⟩)
  have hneg_bool : negationStableBool p S = true := by
    apply PeriodEnergy.List.all_eq_true_of_forall
    intro r _
    simp only [decide_eq_true_eq]
    exact hneg r
  have hthreshold_bool : belowHouseFourthMomentThresholdBool p S = true :=
    (belowHouseFourthMomentThresholdBool_eq_true S).2 hthreshold
  simp [periodCheck, hneg_bool, hcard, hthreshold_bool] at hchecked
  exact hchecked

def cardsThree : List ℕ := [1, 2]
def cardsFive : List ℕ := [1, 2, 3, 4]
def cardsSeven : List ℕ := [1, 2, 3, 4, 5, 6]
def cardsElevenFourth : List ℕ := [3]
def cardsThirteen : List ℕ := [3, 4, 5, 6, 7]
def cardsSeventeen : List ℕ := [4, 5]
def cardsNineteen : List ℕ := [4, 5]
def cardsTwentyThree : List ℕ := [4]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
theorem certificateThree :
    (eligibleCandidateSets 3 1 cardsThree).all
      (periodCheck 3 cardsThree) = true := by
  decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
theorem certificateFive :
    (eligibleCandidateSets 5 2 cardsFive).all
      (periodCheck 5 cardsFive) = true := by
  decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
theorem certificateSeven :
    (eligibleCandidateSets 7 3 cardsSeven).all
      (periodCheck 7 cardsSeven) = true := by
  decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
theorem certificateElevenFourth :
    (eligibleCandidateSets 11 5 cardsElevenFourth).all
      (periodCheck 11 cardsElevenFourth) = true := by
  decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
theorem certificateThirteen :
    (eligibleCandidateSets 13 6 cardsThirteen).all
      (periodCheck 13 cardsThirteen) = true := by
  decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
theorem certificateSeventeen :
    (eligibleCandidateSets 17 8 cardsSeventeen).all
      (periodCheck 17 cardsSeventeen) = true := by
  decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
theorem certificateNineteen :
    (eligibleCandidateSets 19 9 cardsNineteen).all
      (periodCheck 19 cardsNineteen) = true := by
  decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
theorem certificateTwentyThree :
    (eligibleCandidateSets 23 11 cardsTwentyThree).all
      (periodCheck 23 cardsTwentyThree) = true := by
  decide

lemma positive_cover_three :
    (0 : ZMod 3) ∉ positiveResidues 3 1 ∧
      ∀ r : ZMod 3, r ≠ 0 →
        r ∈ positiveResidues 3 1 ∨ -r ∈ positiveResidues 3 1 := by
  decide

lemma positive_cover_five :
    (0 : ZMod 5) ∉ positiveResidues 5 2 ∧
      ∀ r : ZMod 5, r ≠ 0 →
        r ∈ positiveResidues 5 2 ∨ -r ∈ positiveResidues 5 2 := by
  decide

lemma positive_cover_seven :
    (0 : ZMod 7) ∉ positiveResidues 7 3 ∧
      ∀ r : ZMod 7, r ≠ 0 →
        r ∈ positiveResidues 7 3 ∨ -r ∈ positiveResidues 7 3 := by
  decide

lemma positive_cover_eleven :
    (0 : ZMod 11) ∉ positiveResidues 11 5 ∧
      ∀ r : ZMod 11, r ≠ 0 →
        r ∈ positiveResidues 11 5 ∨ -r ∈ positiveResidues 11 5 := by
  decide

lemma positive_cover_thirteen :
    (0 : ZMod 13) ∉ positiveResidues 13 6 ∧
      ∀ r : ZMod 13, r ≠ 0 →
        r ∈ positiveResidues 13 6 ∨ -r ∈ positiveResidues 13 6 := by
  decide

lemma positive_cover_seventeen :
    (0 : ZMod 17) ∉ positiveResidues 17 8 ∧
      ∀ r : ZMod 17, r ≠ 0 →
        r ∈ positiveResidues 17 8 ∨ -r ∈ positiveResidues 17 8 := by
  decide

lemma positive_cover_nineteen :
    (0 : ZMod 19) ∉ positiveResidues 19 9 ∧
      ∀ r : ZMod 19, r ≠ 0 →
        r ∈ positiveResidues 19 9 ∨ -r ∈ positiveResidues 19 9 := by
  decide

lemma positive_cover_twentyThree :
    (0 : ZMod 23) ∉ positiveResidues 23 11 ∧
      ∀ r : ZMod 23, r ≠ 0 →
        r ∈ positiveResidues 23 11 ∨ -r ∈ positiveResidues 23 11 := by
  decide

theorem small_orbit_three (S : Finset (ZMod 3))
    (hneg : NegationStable S) (hcard : S.card ∈ cardsThree)
    (hthreshold : belowHouseFourthMomentThreshold S) :
    (nonzeroDilationOrbit S).card ≤ 4 := by
  exact forces_small_orbit_of_certificate cardsThree positive_cover_three.1
    positive_cover_three.2 certificateThree S hneg hcard hthreshold

theorem small_orbit_five (S : Finset (ZMod 5))
    (hneg : NegationStable S) (hcard : S.card ∈ cardsFive)
    (hthreshold : belowHouseFourthMomentThreshold S) :
    (nonzeroDilationOrbit S).card ≤ 4 := by
  exact forces_small_orbit_of_certificate cardsFive positive_cover_five.1
    positive_cover_five.2 certificateFive S hneg hcard hthreshold

theorem small_orbit_seven (S : Finset (ZMod 7))
    (hneg : NegationStable S) (hcard : S.card ∈ cardsSeven)
    (hthreshold : belowHouseFourthMomentThreshold S) :
    (nonzeroDilationOrbit S).card ≤ 4 := by
  exact forces_small_orbit_of_certificate cardsSeven positive_cover_seven.1
    positive_cover_seven.2 certificateSeven S hneg hcard hthreshold

theorem small_orbit_eleven_card_three (S : Finset (ZMod 11))
    (hneg : NegationStable S) (hcard : S.card = 3)
    (hthreshold : belowHouseFourthMomentThreshold S) :
    (nonzeroDilationOrbit S).card ≤ 4 := by
  apply forces_small_orbit_of_certificate cardsElevenFourth
    positive_cover_eleven.1 positive_cover_eleven.2 certificateElevenFourth
    S hneg
  · simp [cardsElevenFourth, hcard]
  · exact hthreshold

theorem small_orbit_thirteen (S : Finset (ZMod 13))
    (hneg : NegationStable S) (hcard : S.card ∈ cardsThirteen)
    (hthreshold : belowHouseFourthMomentThreshold S) :
    (nonzeroDilationOrbit S).card ≤ 4 := by
  exact forces_small_orbit_of_certificate cardsThirteen positive_cover_thirteen.1
    positive_cover_thirteen.2 certificateThirteen S hneg hcard hthreshold

theorem small_orbit_seventeen (S : Finset (ZMod 17))
    (hneg : NegationStable S) (hcard : S.card ∈ cardsSeventeen)
    (hthreshold : belowHouseFourthMomentThreshold S) :
    (nonzeroDilationOrbit S).card ≤ 4 := by
  exact forces_small_orbit_of_certificate cardsSeventeen positive_cover_seventeen.1
    positive_cover_seventeen.2 certificateSeventeen S hneg hcard hthreshold

theorem small_orbit_nineteen (S : Finset (ZMod 19))
    (hneg : NegationStable S) (hcard : S.card ∈ cardsNineteen)
    (hthreshold : belowHouseFourthMomentThreshold S) :
    (nonzeroDilationOrbit S).card ≤ 4 := by
  exact forces_small_orbit_of_certificate cardsNineteen positive_cover_nineteen.1
    positive_cover_nineteen.2 certificateNineteen S hneg hcard hthreshold

theorem small_orbit_twentyThree (S : Finset (ZMod 23))
    (hneg : NegationStable S) (hcard : S.card = 4)
    (hthreshold : belowHouseFourthMomentThreshold S) :
    (nonzeroDilationOrbit S).card ≤ 4 := by
  apply forces_small_orbit_of_certificate cardsTwentyThree
    positive_cover_twentyThree.1 positive_cover_twentyThree.2
    certificateTwentyThree S hneg
  · simp [cardsTwentyThree, hcard]
  · exact hthreshold

end Submission.PeriodFinite
