import Submission.RealSparse

namespace Submission.PeriodEnergy

open scoped ZMod
open AddChar ZMod

def differenceCount {p : ℕ} (S : Finset (ZMod p)) (t : ZMod p) : ℕ :=
  ((S.product S).filter fun x => x.2 - x.1 = t).card

def additiveEnergy {p : ℕ} [NeZero p] (S : Finset (ZMod p)) : ℕ :=
  ∑ t : ZMod p, differenceCount S t ^ 2

def belowHouseFourthMomentThreshold {p : ℕ} [NeZero p]
    (S : Finset (ZMod p)) : Prop :=
  let k := S.card
  (1089 : ℤ) * (((p * additiveEnergy S : ℕ) : ℤ) - (k ^ 4 : ℕ)) <
    5776 * ((k : ℤ) * ((p : ℤ) - k))

def dilate {p : ℕ} (q : ZMod p) (S : Finset (ZMod p)) : Finset (ZMod p) :=
  S.image fun r => q * r

def nonzeroDilationOrbit {p : ℕ} [NeZero p]
    (S : Finset (ZMod p)) : Finset (Finset (ZMod p)) :=
  ((Finset.univ : Finset (ZMod p)).filter (· ≠ 0)).image fun q => dilate q S

def NegationStable {p : ℕ} (S : Finset (ZMod p)) : Prop :=
  ∀ r, -r ∈ S ↔ r ∈ S

noncomputable def periodValue {p : ℕ} [NeZero p] {ω : ℂ}
    (hω : IsPrimitiveRoot ω p) (S : Finset (ZMod p)) (q : ZMod p) : ℂ :=
  ∑ r ∈ S, AddChar.zmodChar p hω.pow_eq_one (-(r * q))

lemma periodValue_zero {p : ℕ} [NeZero p] {ω : ℂ}
    (hω : IsPrimitiveRoot ω p) (S : Finset (ZMod p)) :
    periodValue hω S 0 = S.card := by
  simp [periodValue]

theorem sum_periodValue_normSq {p : ℕ} [NeZero p] {ω : ℂ}
    (hω : IsPrimitiveRoot ω p) (S : Finset (ZMod p)) :
    ∑ q : ZMod p, Complex.normSq (periodValue hω S q) = p * S.card := by
  classical
  let Φ : ZMod p → ℂ := fun r => if r ∈ S then 1 else 0
  have hvalue (q : ZMod p) :
      (∑ r : ZMod p,
          AddChar.zmodChar p hω.pow_eq_one (-(r * q)) * Φ r) =
        periodValue hω S q := by
    simp only [Φ, apply_ite, mul_one, mul_zero, periodValue]
    rw [← Finset.sum_filter]
    simp
  have hparseval := Submission.Cassels.sum_normSq_zmodChar hω Φ
  simp_rw [hvalue] at hparseval
  calc
    ∑ q : ZMod p, Complex.normSq (periodValue hω S q) =
        p * ∑ r : ZMod p, Complex.normSq (Φ r) := hparseval
    _ = p * S.card := by
      congr 1
      simp [Φ]

lemma star_zmodChar {p : ℕ} [NeZero p] {ω : ℂ}
    (hω : IsPrimitiveRoot ω p) (a : ZMod p) :
    (starRingEnd ℂ) (AddChar.zmodChar p hω.pow_eq_one a) =
      AddChar.zmodChar p hω.pow_eq_one (-a) := by
  let χ : AddChar (ZMod p) ℂ := AddChar.zmodChar p hω.pow_eq_one
  have hpow : (χ a) ^ p = 1 := by
    rw [← AddChar.map_nsmul_eq_pow]
    simp
  have hnorm : ‖χ a‖ = 1 :=
    Complex.norm_eq_one_of_pow_eq_one hpow (NeZero.ne p)
  have hnormSq : Complex.normSq (χ a) = 1 := by
    rw [Complex.normSq_eq_norm_sq, hnorm]
    norm_num
  have hinv : (χ a)⁻¹ = (starRingEnd ℂ) (χ a) := by
    rw [Complex.inv_def, hnormSq]
    simp
  rw [← hinv, ← map_neg_eq_inv]

lemma periodValue_normSq_eq_differenceFourier
    {p : ℕ} [NeZero p] {ω : ℂ} (hω : IsPrimitiveRoot ω p)
    (S : Finset (ZMod p)) (q : ZMod p) :
    (Complex.normSq (periodValue hω S q) : ℂ) =
      ∑ t : ZMod p,
        AddChar.zmodChar p hω.pow_eq_one (-(t * q)) * differenceCount S t := by
  classical
  let χ : AddChar (ZMod p) ℂ := AddChar.zmodChar p hω.pow_eq_one
  let g : ZMod p × ZMod p → ZMod p := fun x => x.2 - x.1
  have hconj : (starRingEnd ℂ) (periodValue hω S q) =
      ∑ r ∈ S, χ (r * q) := by
    rw [periodValue, map_sum]
    apply Finset.sum_congr rfl
    intro r _
    rw [star_zmodChar hω]
    congr 1
    ring
  have hproduct :
      Complex.normSq (periodValue hω S q) =
        ∑ x ∈ S.product S, χ (-(g x * q)) := by
    rw [Complex.normSq_eq_conj_mul_self, hconj, periodValue,
      Finset.sum_mul_sum, ← Finset.sum_product']
    apply Finset.sum_congr rfl
    intro x _
    rw [← map_add_eq_mul]
    congr 1
    dsimp [g, χ]
    ring
  rw [hproduct]
  symm
  calc
    ∑ t : ZMod p, χ (-(t * q)) * (differenceCount S t : ℂ) =
        ∑ t : ZMod p, ∑ x ∈ S.product S with g x = t,
          χ (-(g x * q)) := by
      apply Finset.sum_congr rfl
      intro t _
      rw [differenceCount]
      change χ (-(t * q)) *
          (((S.product S).filter fun x => g x = t).card : ℂ) = _
      rw [mul_comm, ← nsmul_eq_mul, ← Finset.sum_const]
      apply Finset.sum_congr rfl
      intro x hx
      rw [(Finset.mem_filter.mp hx).2]
    _ = ∑ x ∈ S.product S, χ (-(g x * q)) :=
      Finset.sum_fiberwise (S.product S) g (fun x => χ (-(g x * q)))

theorem sum_periodValue_normSq_sq {p : ℕ} [NeZero p] {ω : ℂ}
    (hω : IsPrimitiveRoot ω p) (S : Finset (ZMod p)) :
    ∑ q : ZMod p, Complex.normSq (periodValue hω S q) ^ 2 =
      p * additiveEnergy S := by
  classical
  let Φ : ZMod p → ℂ := fun t => differenceCount S t
  have hvalue (q : ZMod p) :
      (∑ t : ZMod p,
          AddChar.zmodChar p hω.pow_eq_one (-(t * q)) * Φ t) =
        (Complex.normSq (periodValue hω S q) : ℂ) := by
    simpa only [Φ] using (periodValue_normSq_eq_differenceFourier hω S q).symm
  have hparseval := Submission.Cassels.sum_normSq_zmodChar hω Φ
  simp_rw [hvalue] at hparseval
  simpa [Φ, additiveEnergy, Complex.normSq_apply, sq] using hparseval

theorem belowHouseFourthMomentThreshold_of_period_norm_lt
    {p : ℕ} [NeZero p] {ω : ℂ} (hω : IsPrimitiveRoot ω p)
    (S : Finset (ZMod p)) (hne : S.Nonempty) (hproper : S.card < p)
    (hupper : ∀ q : ZMod p, q ≠ 0 →
      ‖periodValue hω S q‖ < (76 : ℝ) / 33) :
    belowHouseFourthMomentThreshold S := by
  classical
  let T : Finset (ZMod p) := Finset.univ.erase 0
  let x : ZMod p → ℝ := fun q => Complex.normSq (periodValue hω S q)
  have hzero : x 0 = (S.card : ℝ) ^ 2 := by
    simp [x, periodValue_zero, Complex.normSq_apply]
    ring
  have hsecond : ∑ q ∈ T, x q =
      (S.card : ℝ) * ((p : ℝ) - S.card) := by
    have htotal := sum_periodValue_normSq hω S
    have hsplit := Finset.sum_erase_add (s := (Finset.univ : Finset (ZMod p)))
      (f := x) (Finset.mem_univ (0 : ZMod p))
    change (∑ q ∈ T, x q) + x 0 = ∑ q : ZMod p, x q at hsplit
    rw [hzero] at hsplit
    rw [show (∑ q : ZMod p, x q) = (p : ℝ) * S.card by
      simpa only [x] using htotal] at hsplit
    nlinarith
  have hfourth : ∑ q ∈ T, x q ^ 2 =
      ((p * additiveEnergy S : ℕ) : ℝ) - (S.card ^ 4 : ℕ) := by
    have htotal := sum_periodValue_normSq_sq hω S
    have hsplit := Finset.sum_erase_add (s := (Finset.univ : Finset (ZMod p)))
      (f := fun q => x q ^ 2) (Finset.mem_univ (0 : ZMod p))
    change (∑ q ∈ T, x q ^ 2) + x 0 ^ 2 =
      ∑ q : ZMod p, x q ^ 2 at hsplit
    rw [hzero] at hsplit
    rw [show (∑ q : ZMod p, x q ^ 2) =
        ((p * additiveEnergy S : ℕ) : ℝ) by
      calc
        ∑ q : ZMod p, x q ^ 2 =
            (p : ℝ) * (additiveEnergy S : ℝ) := by simpa only [x] using htotal
        _ = ((p * additiveEnergy S : ℕ) : ℝ) := by norm_num] at hsplit
    push_cast at hsplit ⊢
    nlinarith
  have hsecond_pos : 0 < ∑ q ∈ T, x q := by
    rw [hsecond]
    have hkpos : 0 < S.card := Finset.card_pos.mpr hne
    have hkposR : (0 : ℝ) < S.card := by exact_mod_cast hkpos
    have hkltR : (S.card : ℝ) < p := by exact_mod_cast hproper
    positivity
  have hexists : ∃ q ∈ T, 0 < x q := by
    by_contra h
    push Not at h
    have hall (q : ZMod p) (hq : q ∈ T) : x q = 0 := by
      apply le_antisymm
      · exact h q hq
      · exact Complex.normSq_nonneg _
    have : ∑ q ∈ T, x q = 0 := by
      apply Finset.sum_eq_zero
      intro q hq
      exact hall q hq
    linarith
  have hpoint_le (q : ZMod p) (hq : q ∈ T) :
      x q ^ 2 ≤ ((76 : ℝ) / 33) ^ 2 * x q := by
    have hq0 : q ≠ 0 := Finset.ne_of_mem_erase hq
    have hxnonneg : 0 ≤ x q := Complex.normSq_nonneg _
    have hxupper : x q < ((76 : ℝ) / 33) ^ 2 := by
      have hn := hupper q hq0
      dsimp [x]
      rw [Complex.normSq_eq_norm_sq]
      nlinarith [norm_nonneg (periodValue hω S q)]
    nlinarith
  have hsum_lt : ∑ q ∈ T, x q ^ 2 <
      ∑ q ∈ T, ((76 : ℝ) / 33) ^ 2 * x q := by
    apply Finset.sum_lt_sum hpoint_le
    obtain ⟨q, hq, hxpos⟩ := hexists
    refine ⟨q, hq, ?_⟩
    have hxupper : x q < ((76 : ℝ) / 33) ^ 2 := by
      have hn := hupper q (Finset.ne_of_mem_erase hq)
      dsimp [x]
      rw [Complex.normSq_eq_norm_sq]
      nlinarith [norm_nonneg (periodValue hω S q)]
    nlinarith
  rw [hfourth, ← Finset.mul_sum, hsecond] at hsum_lt
  have hcleared :
      (1089 : ℝ) *
          (((p * additiveEnergy S : ℕ) : ℝ) - (S.card ^ 4 : ℕ)) <
        5776 * ((S.card : ℝ) * ((p : ℝ) - S.card)) := by
    norm_num at hsum_lt ⊢
    nlinarith
  unfold belowHouseFourthMomentThreshold
  exact_mod_cast hcleared

def residuesThirteen : List (ZMod 13) :=
  List.range 13 |>.map fun r => r

def positiveResiduesThirteen : List (ZMod 13) :=
  [1, 2, 3, 4, 5, 6]

def symmetrizeThirteen (l : List (ZMod 13)) : Finset (ZMod 13) :=
  Finset.univ.filter fun r => r ∈ l ∨ -r ∈ l

def candidateSetsThirteen : List (Finset (ZMod 13)) :=
  positiveResiduesThirteen.sublists.flatMap fun l =>
    [symmetrizeThirteen l, insert 0 (symmetrizeThirteen l)]

def negationStableBoolThirteen (S : Finset (ZMod 13)) : Bool :=
  residuesThirteen.all fun r => decide (-r ∈ S ↔ r ∈ S)

def belowHouseFourthMomentThresholdBoolThirteen
    (S : Finset (ZMod 13)) : Bool :=
  let k := S.card
  decide ((1089 : ℤ) * (((13 * additiveEnergy S : ℕ) : ℤ) - (k ^ 4 : ℕ)) <
    5776 * ((k : ℤ) * ((13 : ℤ) - k)))

lemma belowHouseFourthMomentThresholdBoolThirteen_eq_true
    (S : Finset (ZMod 13)) :
    belowHouseFourthMomentThresholdBoolThirteen S = true ↔
      belowHouseFourthMomentThreshold S := by
  simp only [belowHouseFourthMomentThresholdBoolThirteen,
    belowHouseFourthMomentThreshold, decide_eq_true_eq]
  norm_num

def periodCheckThirteen (S : Finset (ZMod 13)) : Bool :=
  !negationStableBoolThirteen S ||
    !(decide (S.card = 5) || decide (S.card = 6) || decide (S.card = 7)) ||
    !belowHouseFourthMomentThresholdBoolThirteen S ||
      decide ((nonzeroDilationOrbit S).card ≤ 4)

lemma List.mem_of_all_eq_true {α : Type*} {l : List α} {f : α → Bool}
    (h : l.all f = true) {x : α} (hx : x ∈ l) : f x = true := by
  induction l with
  | nil => simp at hx
  | cons a l ih =>
      simp only [List.all_cons, Bool.and_eq_true] at h
      simp only [List.mem_cons] at hx
      rcases hx with rfl | hx
      · exact h.1
      · exact ih h.2 hx

lemma List.all_eq_true_of_forall {α : Type*} {l : List α} {f : α → Bool}
    (h : ∀ x ∈ l, f x = true) : l.all f = true := by
  induction l with
  | nil => simp
  | cons a l ih =>
      simp only [List.all_cons, Bool.and_eq_true]
      exact ⟨h a (by simp), ih fun x hx => h x (by simp [hx])⟩

lemma mem_residuesThirteen (r : ZMod 13) : r ∈ residuesThirteen := by
  fin_cases r <;> decide

lemma mem_candidateSetsThirteen (S : Finset (ZMod 13))
    (hneg : NegationStable S) :
    S ∈ candidateSetsThirteen := by
  let l := positiveResiduesThirteen.filter (· ∈ S)
  have hl : l ∈ positiveResiduesThirteen.sublists :=
    List.mem_sublists.mpr List.filter_sublist
  have hcover (r : ZMod 13) (hr : r ≠ 0) :
      r ∈ positiveResiduesThirteen ∨ -r ∈ positiveResiduesThirteen := by
    fin_cases r
    · exact (hr rfl).elim
    all_goals decide
  have hsymm (r : ZMod 13) (hr : r ≠ 0) :
      r ∈ symmetrizeThirteen l ↔ r ∈ S := by
    rw [show r ∈ symmetrizeThirteen l ↔
        (r ∈ positiveResiduesThirteen ∧ r ∈ S) ∨
          (-r ∈ positiveResiduesThirteen ∧ -r ∈ S) by
      simp [symmetrizeThirteen, l]]
    rw [hneg r]
    have hc := hcover r hr
    tauto
  by_cases hzero : (0 : ZMod 13) ∈ S
  · have heq : insert 0 (symmetrizeThirteen l) = S := by
      ext r
      by_cases hr : r = 0
      · subst r
        simp [hzero]
      · simp [hr, hsymm r hr]
    rw [candidateSetsThirteen]
    apply List.mem_flatMap.mpr
    exact ⟨l, hl, by simp [heq]⟩
  · have heq : symmetrizeThirteen l = S := by
      ext r
      by_cases hr : r = 0
      · subst r
        simp [symmetrizeThirteen, l, positiveResiduesThirteen, hzero]
      · exact hsymm r hr
    rw [candidateSetsThirteen]
    apply List.mem_flatMap.mpr
    exact ⟨l, hl, by simp [heq]⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
theorem periodCertificateThirteen :
    candidateSetsThirteen.all periodCheckThirteen = true := by
  decide

theorem below_threshold_forces_small_orbit_thirteen
    (S : Finset (ZMod 13)) (hneg : NegationStable S)
    (hcard : S.card = 5 ∨ S.card = 6 ∨ S.card = 7)
    (hthreshold : belowHouseFourthMomentThreshold S) :
    (nonzeroDilationOrbit S).card ≤ 4 := by
  have hchecked : periodCheckThirteen S = true :=
    List.mem_of_all_eq_true periodCertificateThirteen
      (mem_candidateSetsThirteen S hneg)
  have hneg_bool : negationStableBoolThirteen S = true := by
    apply List.all_eq_true_of_forall
    intro r hr
    simp only [decide_eq_true_eq]
    exact hneg r
  have hthreshold_bool : belowHouseFourthMomentThresholdBoolThirteen S = true := by
    exact (belowHouseFourthMomentThresholdBoolThirteen_eq_true S).2 hthreshold
  rcases hcard with hcard | hcard | hcard <;>
    simp [periodCheckThirteen, hneg_bool, hcard, hthreshold_bool] at hchecked <;>
    exact hchecked

end Submission.PeriodEnergy
