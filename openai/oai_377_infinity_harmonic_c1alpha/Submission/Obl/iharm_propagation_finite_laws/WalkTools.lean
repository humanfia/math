import Mathlib

/-!
Adapted from original code in this LOT tree: o012, session x0027, branch x0027,
commit e1e309b, Submission/Lib/IHarmPropagationTools.lean. Shared in the API post
of 2026-10-20 10:16 UTC. This owned copy retains the finite fair-walk and stopped
walk tools; the logarithmic occupation modules are not needed here.
-/

open Filter MeasureTheory Set
open scoped Topology ENNReal

namespace Submission.Obl.iharm_propagation_finite_laws.WalkTools.FairWalk

variable {S : Type*}

/-- The expectation after `n` independent fair choices of the two transitions. -/
noncomputable def mean (up down : S → S) : ℕ → (S → ℝ) → S → ℝ
  | 0, F, z => F z
  | n + 1, F, z => (mean up down n F (up z) + mean up down n F (down z)) / 2

/-- Expected accumulated pre-step cost, up to a deterministic horizon. -/
noncomputable def reward (up down : S → S) : ℕ → (S → ℝ) → S → ℝ
  | 0, _, _ => 0
  | n + 1, F, z => F z + (reward up down n F (up z) + reward up down n F (down z)) / 2

variable (up down : S → S)

lemma mean_const (n : ℕ) (c : ℝ) (z : S) : mean up down n (fun _ => c) z = c := by
  induction n generalizing z with
  | zero => rfl
  | succ n ih => simp only [mean, ih]; ring

lemma mean_add (n : ℕ) (F G : S → ℝ) (z : S) :
    mean up down n (fun z => F z + G z) z = mean up down n F z + mean up down n G z := by
  induction n generalizing z with
  | zero => rfl
  | succ n ih => simp only [mean, ih]; ring

lemma mean_smul (n : ℕ) (c : ℝ) (F : S → ℝ) (z : S) :
    mean up down n (fun z => c * F z) z = c * mean up down n F z := by
  induction n generalizing z with
  | zero => rfl
  | succ n ih => simp only [mean, ih]; ring

lemma mean_sub (n : ℕ) (F G : S → ℝ) (z : S) :
    mean up down n (fun z => F z - G z) z = mean up down n F z - mean up down n G z := by
  induction n generalizing z with
  | zero => rfl
  | succ n ih => simp only [mean, ih]; ring

lemma mean_mono (n : ℕ) {F G : S → ℝ} (h : ∀ z, F z ≤ G z) (z : S) :
    mean up down n F z ≤ mean up down n G z := by
  induction n generalizing z with
  | zero => exact h z
  | succ n ih => exact div_le_div_of_nonneg_right (add_le_add (ih _) (ih _)) (by norm_num)

lemma mean_nonneg (n : ℕ) {F : S → ℝ} (h : ∀ z, 0 ≤ F z) (z : S) :
    0 ≤ mean up down n F z := by
  simpa only [mean_const] using mean_mono up down n h z

lemma mean_le_const (n : ℕ) {F : S → ℝ} {U : ℝ} (h : ∀ z, F z ≤ U) (z : S) :
    mean up down n F z ≤ U := by
  simpa only [mean_const] using mean_mono up down n h z

lemma reward_smul (n : ℕ) (c : ℝ) (F : S → ℝ) (z : S) :
    reward up down n (fun z => c * F z) z = c * reward up down n F z := by
  induction n generalizing z with
  | zero => simp [reward]
  | succ n ih => simp only [reward, ih]; ring

lemma reward_add (n : ℕ) (F G : S → ℝ) (z : S) :
    reward up down n (fun z => F z + G z) z =
      reward up down n F z + reward up down n G z := by
  induction n generalizing z with
  | zero => simp [reward]
  | succ n ih => simp only [reward, ih]; ring

lemma reward_mono (n : ℕ) {F G : S → ℝ} (h : ∀ z, F z ≤ G z) (z : S) :
    reward up down n F z ≤ reward up down n G z := by
  induction n generalizing z with
  | zero => rfl
  | succ n ih =>
    exact add_le_add (h z)
      (div_le_div_of_nonneg_right (add_le_add (ih _) (ih _)) (by norm_num))

lemma reward_zero (n : ℕ) (z : S) : reward up down n (fun _ => 0) z = 0 := by
  induction n generalizing z with
  | zero => rfl
  | succ n ih => simp only [reward, ih]; ring

lemma reward_nonneg (n : ℕ) {F : S → ℝ} (h : ∀ z, 0 ≤ F z) (z : S) :
    0 ≤ reward up down n F z := by
  simpa only [reward_zero] using reward_mono up down n h z

lemma reward_finset_sum {ι : Type*} (n : ℕ) (s : Finset ι) (F : ι → S → ℝ) (z : S) :
    reward up down n (fun z => ∑ i ∈ s, F i z) z = ∑ i ∈ s, reward up down n (F i) z := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [reward_zero]
  | @insert i s hi ih => simp only [Finset.sum_insert hi, reward_add, ih]

/-- Summing a one-step drift inequality requires no unbounded stopping theorem. -/
lemma potential_drift (n : ℕ) {F cost : S → ℝ}
    (h : ∀ z, F z + cost z ≤ (F (up z) + F (down z)) / 2) (z : S) :
    F z + reward up down n cost z ≤ mean up down n F z := by
  induction n generalizing z with
  | zero => simp [reward, mean]
  | succ n ih =>
    simp only [reward, mean]
    linarith [ih (up z), ih (down z), h z]

lemma potential_identity (n : ℕ) {F cost : S → ℝ}
    (h : ∀ z, (F (up z) + F (down z)) / 2 = F z + cost z) (z : S) :
    mean up down n F z = F z + reward up down n cost z := by
  induction n generalizing z with
  | zero => simp [reward, mean]
  | succ n ih =>
    simp only [reward, mean, ih]
    linarith [h z]

lemma reward_le_of_potential (n : ℕ) {F cost : S → ℝ} {U : ℝ}
    (h : ∀ z, F z + cost z ≤ (F (up z) + F (down z)) / 2)
    (hU : ∀ z, F z ≤ U) (z : S) : reward up down n cost z ≤ U - F z := by
  linarith [potential_drift up down n h z, mean_le_const up down n hU z]

lemma mean_of_harmonic (n : ℕ) {F : S → ℝ}
    (h : ∀ z, (F (up z) + F (down z)) / 2 = F z) (z : S) :
    mean up down n F z = F z := by
  induction n generalizing z with
  | zero => rfl
  | succ n ih => simpa only [mean, ih] using h z

lemma mean_succ_right (n : ℕ) (F : S → ℝ) (z : S) :
    mean up down (n + 1) F z =
      mean up down n (fun z => (F (up z) + F (down z)) / 2) z := by
  induction n generalizing z with
  | zero => rfl
  | succ n ih =>
    change (mean up down (n + 1) F (up z) + mean up down (n + 1) F (down z)) / 2 =
      (mean up down n (fun z => (F (up z) + F (down z)) / 2) (up z) +
        mean up down n (fun z => (F (up z) + F (down z)) / 2) (down z)) / 2
    rw [ih, ih]

lemma mean_antitone {F : S → ℝ}
    (h : ∀ z, (F (up z) + F (down z)) / 2 ≤ F z) (z : S) :
    Antitone (fun n => mean up down n F z) := by
  apply antitone_nat_of_succ_le
  intro n
  rw [mean_succ_right]
  exact mean_mono up down n h z

lemma reward_succ_right (n : ℕ) (F : S → ℝ) (z : S) :
    reward up down (n + 1) F z = reward up down n F z + mean up down n F z := by
  induction n generalizing z with
  | zero => simp [reward, mean]
  | succ n ih =>
    change F z + (reward up down (n + 1) F (up z) +
        reward up down (n + 1) F (down z)) / 2 =
      (F z + (reward up down n F (up z) + reward up down n F (down z)) / 2) +
        (mean up down n F (up z) + mean up down n F (down z)) / 2
    rw [ih, ih]
    ring

/-- For a nonincreasing survival probability, total occupation controls
survival at the deterministic horizon. -/
lemma horizon_mul_mean_le_reward (n : ℕ) {F : S → ℝ}
    (h : ∀ z, (F (up z) + F (down z)) / 2 ≤ F z) (z : S) :
    (n : ℝ) * mean up down n F z ≤ reward up down n F z := by
  induction n with
  | zero => simp [reward]
  | succ n ih =>
    rw [reward_succ_right]
    have hdec := mean_antitone up down h z (Nat.le_succ n)
    have hm := mul_le_mul_of_nonneg_left hdec (show (0 : ℝ) ≤ n by positivity)
    push_cast
    nlinarith

/-- Upper drift estimates sum in the same finite way. -/
lemma potential_upper (n : ℕ) {F cost : S → ℝ}
    (h : ∀ z, (F (up z) + F (down z)) / 2 ≤ F z + cost z) (z : S) :
    mean up down n F z ≤ F z + reward up down n cost z := by
  induction n generalizing z with
  | zero => simp [reward, mean]
  | succ n ih =>
    simp only [reward, mean]
    linarith [ih (up z), ih (down z), h z]

/-- Convexity of absolute value, with the full extra drift at its vertex. -/
lemma abs_midpoint_drift {a d : ℝ} (hd : 0 ≤ d) :
    |a| + (if a = 0 then d else 0) ≤ (|a + d| + |a - d|) / 2 := by
  split_ifs with ha
  · subst a
    simp [abs_of_nonneg hd]
  · have htri := abs_add_le (a + d) (a - d)
    rw [show (a + d) + (a - d) = 2 * a by ring, abs_mul] at htri
    norm_num at htri
    linarith

section Time

variable {t step : S → ℝ} {T : ℝ}

/-- The symmetric time coordinate remains a martingale after stopping. -/
lemma time_mean (n : ℕ)
    (hup : ∀ z, t (up z) = t z + step z)
    (hdn : ∀ z, t (down z) = t z - step z) (z : S) :
    mean up down n t z = t z := by
  apply mean_of_harmonic
  intro z
  rw [hup, hdn]
  ring

/-- The quadratic time potential controls total live time at every horizon. -/
lemma time_square_budget (n : ℕ)
    (hup : ∀ z, t (up z) = t z + step z)
    (hdn : ∀ z, t (down z) = t z - step z)
    (ht : ∀ z, 0 ≤ t z ∧ t z ≤ T) (z : S) :
    reward up down n (fun z => (step z) ^ 2) z ≤ T ^ 2 := by
  have hlocal : ∀ z, (t z) ^ 2 + (step z) ^ 2 ≤
      ((t (up z)) ^ 2 + (t (down z)) ^ 2) / 2 := by
    intro z
    rw [hup, hdn]
    nlinarith
  have hupper : ∀ z, (t z) ^ 2 ≤ T ^ 2 := by
    intro z
    nlinarith [(ht z).1, (ht z).2]
  have hbudget := reward_le_of_potential up down n hlocal hupper z
  nlinarith [sq_nonneg (t z)]

/-- The potential `|t-c|` controls visits to any chosen time level.
No hitting-time formula or independence after a random mark is required. -/
lemma time_occupation_budget (n : ℕ) {c : ℝ}
    (hup : ∀ z, t (up z) = t z + step z)
    (hdn : ∀ z, t (down z) = t z - step z)
    (hstep : ∀ z, 0 ≤ step z)
    (ht : ∀ z, 0 ≤ t z ∧ t z ≤ T) (hc : 0 ≤ c ∧ c ≤ T) (z : S) :
    reward up down n (fun z => if t z = c then step z else 0) z ≤ T := by
  have hlocal : ∀ z, |t z - c| + (if t z = c then step z else 0) ≤
      (|t (up z) - c| + |t (down z) - c|) / 2 := by
    intro z
    rw [hup, hdn,
      show t z + step z - c = (t z - c) + step z by ring,
      show t z - step z - c = (t z - c) - step z by ring]
    simpa only [sub_eq_zero] using abs_midpoint_drift (a := t z - c) (hstep z)
  have hupper : ∀ z, |t z - c| ≤ T := by
    intro z
    exact abs_le.mpr ⟨by linarith [(ht z).1], by linarith [(ht z).2]⟩
  have hbudget := reward_le_of_potential up down n hlocal hupper z
  linarith [abs_nonneg (t z - c)]

/-- A weighted sum of time-level costs is bounded by summing the occupation potentials. -/
lemma weighted_occupation_budget {ι : Type*} (n : ℕ) (levels : Finset ι)
    (a w : ι → ℝ)
    (hup : ∀ z, t (up z) = t z + step z)
    (hdn : ∀ z, t (down z) = t z - step z)
    (hstep : ∀ z, 0 ≤ step z)
    (ht : ∀ z, 0 ≤ t z ∧ t z ≤ T)
    (ha : ∀ i ∈ levels, 0 ≤ a i ∧ a i ≤ T)
    (hw : ∀ i ∈ levels, 0 ≤ w i) (z : S) :
    reward up down n
      (fun z => ∑ i ∈ levels, w i * (if t z = a i then step z else 0)) z ≤
        T * ∑ i ∈ levels, w i := by
  rw [reward_finset_sum, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i hi
  rw [reward_smul]
  simpa only [mul_comm T] using mul_le_mul_of_nonneg_left
    (time_occupation_budget up down n hup hdn hstep ht (ha i hi) z) (hw i hi)

end Time

section Travel

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Orthogonality of the predictable symmetric increments, at a finite horizon. -/
lemma reference_second_moment (n : ℕ) {M D : S → E}
    (hup : ∀ z, M (up z) = M z + D z)
    (hdn : ∀ z, M (down z) = M z - D z) (z : S) :
    mean up down n (fun z => ‖M z‖ ^ 2) z =
      ‖M z‖ ^ 2 + reward up down n (fun z => ‖D z‖ ^ 2) z := by
  apply potential_identity
  intro z
  rw [hup, hdn, norm_add_sq_real, norm_sub_sq_real]
  ring

/-- The norm of the error part is bounded using only expected error lengths. -/
lemma error_norm_budget (n : ℕ) {err dp dm : S → E} {cost : S → ℝ}
    (hup : ∀ z, err (up z) = err z + dp z)
    (hdn : ∀ z, err (down z) = err z + dm z)
    (hcost : ∀ z, (‖dp z‖ + ‖dm z‖) / 2 ≤ cost z) (z : S) :
    mean up down n (fun z => ‖err z‖) z ≤ ‖err z‖ + reward up down n cost z := by
  apply potential_upper
  intro z
  rw [hup, hdn]
  linarith [norm_add_le (err z) (dp z), norm_add_le (err z) (dm z), hcost z]

/-- The elementary Young bound that replaces pathwise Cauchy--Schwarz. -/
lemma error_lengths_young (ε : ℝ) (dp dm : E) :
    (‖ε • dp‖ + ‖ε • dm‖) / 2 ≤
      ε ^ 2 / 2 + (‖dp‖ ^ 2 + ‖dm‖ ^ 2) / 4 := by
  rw [norm_smul, norm_smul, Real.norm_eq_abs]
  nlinarith [sq_nonneg (|ε| - ‖dp‖), sq_nonneg (|ε| - ‖dm‖), sq_abs ε]

/-- A finite travel estimate sufficient for horizontal localization. A rough
polynomial-in-log bound is enough, so no maximal martingale inequality is needed. -/
lemma travel_bound (n : ℕ) {x M err D dp dm : S → E} {cost : S → ℝ}
    (hx : ∀ z, x z = M z + err z)
    (hMup : ∀ z, M (up z) = M z + D z)
    (hMdn : ∀ z, M (down z) = M z - D z)
    (heup : ∀ z, err (up z) = err z + dp z)
    (hedn : ∀ z, err (down z) = err z + dm z)
    (hcost : ∀ z, (‖dp z‖ + ‖dm z‖) / 2 ≤ cost z) (z : S) :
    mean up down n (fun z => ‖x z‖) z ≤
      1 + ‖M z‖ ^ 2 + ‖err z‖ + reward up down n (fun z => ‖D z‖ ^ 2) z +
        reward up down n cost z := by
  have hpoint : ∀ z, ‖x z‖ ≤ 1 + ‖M z‖ ^ 2 + ‖err z‖ := by
    intro z
    rw [hx]
    have hn : ‖M z‖ ≤ 1 + ‖M z‖ ^ 2 := by nlinarith [sq_nonneg (‖M z‖ - 1 / 2)]
    linarith [norm_add_le (M z) (err z)]
  have hmean := mean_mono up down n hpoint z
  rw [mean_add, mean_add, mean_const] at hmean
  have hM := reference_second_moment up down n hMup hMdn z
  have herr := error_norm_budget up down n heup hedn hcost z
  linarith

end Travel

section AtomicLaw

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The finite atomic output law of the same binary tree. -/
noncomputable def measure (out : S → Ω) : ℕ → S → Measure Ω
  | 0, z => Measure.dirac (out z)
  | n + 1, z =>
      (2⁻¹ : ℝ≥0∞) • measure out n (up z) + (2⁻¹ : ℝ≥0∞) • measure out n (down z)

lemma measure_univ (out : S → Ω) (n : ℕ) (z : S) :
    measure up down out n z univ = 1 := by
  induction n generalizing z with
  | zero => simp [measure]
  | succ n ih =>
    simp only [measure, Measure.add_apply, Measure.smul_apply, smul_eq_mul, ih, mul_one]
    simpa only [one_div] using ENNReal.add_halves 1

noncomputable def law (out : S → Ω) (n : ℕ) (z : S) : ProbabilityMeasure Ω :=
  ⟨measure up down out n z, ⟨measure_univ up down out n z⟩⟩

variable [MeasurableSingletonClass Ω]

lemma integrable_measure (out : S → Ω) (n : ℕ) (z : S) (F : Ω → ℝ) :
    Integrable F (measure up down out n z) := by
  induction n generalizing z with
  | zero => exact integrable_dirac (by simp)
  | succ n ih =>
    exact integrable_add_measure.mpr ⟨(ih _).smul_measure (by simp), (ih _).smul_measure (by simp)⟩

lemma integral_measure (out : S → Ω) (n : ℕ) (z : S) (F : Ω → ℝ) :
    ∫ ω, F ω ∂(measure up down out n z) = mean up down n (F ∘ out) z := by
  induction n generalizing z with
  | zero => exact integral_dirac F (out z)
  | succ n ih =>
    rw [measure, integral_add_measure
      ((integrable_measure up down out n (up z) F).smul_measure (by simp))
      ((integrable_measure up down out n (down z) F).smul_measure (by simp))]
    simp only [integral_smul_measure, ih, mean]
    norm_num
    ring

/-- Every pointwise property of the output holds almost surely for the finite law. -/
lemma ae_measure_of_forall (out : S → Ω) (n : ℕ) {P : Ω → Prop}
    (hP : ∀ z, P (out z)) (z : S) : ∀ᵐ ω ∂(measure up down out n z), P ω := by
  induction n generalizing z with
  | zero => simpa only [measure, ae_dirac_eq, Filter.eventually_pure] using hP z
  | succ n ih =>
    exact ae_add_measure_iff.mpr ⟨Measure.ae_smul_measure (ih _) _, Measure.ae_smul_measure (ih _) _⟩

/-- Closed-event probabilities can be computed from their finite binary averages. -/
lemma event_probability (out : S → Ω) (n : ℕ) (z : S) {A : Set Ω}
    (hA : MeasurableSet A) :
    (measure up down out n z).real A =
      mean up down n (fun z => A.indicator (fun _ => (1 : ℝ)) (out z)) z := by
  classical
  rw [← integral_indicator_one hA, integral_measure]
  rfl

end AtomicLaw

end Submission.Obl.iharm_propagation_finite_laws.WalkTools.FairWalk

namespace Submission.Obl.iharm_propagation_finite_laws.WalkTools.StoppedWalk

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Integer grid coordinates viewed as space-time points. -/
def point (ε : ℝ) (s : E × ℤ) : E × ℝ := (s.1, (s.2 : ℝ) * ε)

def live (lo hi : ℤ) (R : ℝ) (s : E × ℤ) : Prop :=
  lo < s.2 ∧ s.2 < hi ∧ ‖s.1‖ < R

noncomputable def next (ε R : ℝ) (lo hi : ℤ) (qp qm : E × ℝ → E)
    (b : Bool) (s : E × ℤ) : E × ℤ := by
  classical
  exact if live lo hi R s then
    if b then (s.1 + ε • qp (point ε s), s.2 + 1)
    else (s.1 - ε • qm (point ε s), s.2 - 1)
  else s

noncomputable def run (ε R : ℝ) (lo hi : ℤ) (qp qm : E × ℝ → E)
    (s₀ : E × ℤ) : List Bool → E × ℤ
  | [] => s₀
  | b :: h => next ε R lo hi qp qm b (run ε R lo hi qp qm s₀ h)

lemma next_of_not_live {ε R : ℝ} {lo hi : ℤ} {qp qm : E × ℝ → E}
    {s : E × ℤ} (h : ¬ live lo hi R s) (b : Bool) : next ε R lo hi qp qm b s = s := by
  simp [next, h]

lemma next_bounds {ε R : ℝ} {lo hi : ℤ} {qp qm : E × ℝ → E}
    (hε : 0 ≤ ε) {s : E × ℤ}
    (hs : lo ≤ s.2 ∧ s.2 ≤ hi ∧ ‖s.1‖ ≤ R + 1)
    (hshort : live lo hi R s → ε * ‖qp (point ε s)‖ ≤ 1 ∧ ε * ‖qm (point ε s)‖ ≤ 1)
    (b : Bool) :
    lo ≤ (next ε R lo hi qp qm b s).2 ∧
      (next ε R lo hi qp qm b s).2 ≤ hi ∧ ‖(next ε R lo hi qp qm b s).1‖ ≤ R + 1 := by
  by_cases h : live lo hi R s
  · obtain ⟨hp, hm⟩ := hshort h
    rcases h with ⟨hlo, hhi, hR⟩
    cases b
    · simp only [next, live, hlo, hhi, hR, and_self, ite_true, Bool.false_eq_true, ite_false,
        Prod.fst, Prod.snd]
      refine ⟨by omega, by omega, ?_⟩
      calc
        ‖s.1 - ε • qm (point ε s)‖ ≤ ‖s.1‖ + ‖ε • qm (point ε s)‖ := norm_sub_le _ _
        _ = ‖s.1‖ + ε * ‖qm (point ε s)‖ := by rw [norm_smul, Real.norm_of_nonneg hε]
        _ ≤ R + 1 := by linarith
    · simp only [next, live, hlo, hhi, hR, and_self, ite_true, Prod.fst, Prod.snd]
      refine ⟨by omega, by omega, ?_⟩
      calc
        ‖s.1 + ε • qp (point ε s)‖ ≤ ‖s.1‖ + ‖ε • qp (point ε s)‖ := norm_add_le _ _
        _ = ‖s.1‖ + ε * ‖qp (point ε s)‖ := by rw [norm_smul, Real.norm_of_nonneg hε]
        _ ≤ R + 1 := by linarith
  · simpa only [next_of_not_live h] using hs

lemma run_bounds {ε R : ℝ} {lo hi : ℤ} {qp qm : E × ℝ → E} {s₀ : E × ℤ}
    (hε : 0 ≤ ε) (hs₀ : lo ≤ s₀.2 ∧ s₀.2 ≤ hi ∧ ‖s₀.1‖ ≤ R + 1)
    (hshort : ∀ s : E × ℤ, live lo hi R s →
      ε * ‖qp (point ε s)‖ ≤ 1 ∧ ε * ‖qm (point ε s)‖ ≤ 1) (h : List Bool) :
    lo ≤ (run ε R lo hi qp qm s₀ h).2 ∧ (run ε R lo hi qp qm s₀ h).2 ≤ hi ∧
      ‖(run ε R lo hi qp qm s₀ h).1‖ ≤ R + 1 := by
  induction h with
  | nil => exact hs₀
  | cons b h ih => exact next_bounds hε ih (hshort _) b

/-- Integer time bounds do not require any spatial shortness estimate. -/
lemma next_time_bounds {ε R : ℝ} {lo hi : ℤ} {qp qm : E × ℝ → E} {s : E × ℤ}
    (hs : lo ≤ s.2 ∧ s.2 ≤ hi) (b : Bool) :
    lo ≤ (next ε R lo hi qp qm b s).2 ∧ (next ε R lo hi qp qm b s).2 ≤ hi := by
  by_cases hl : live lo hi R s
  · have hlo := hl.1
    have hhi := hl.2.1
    cases b <;> simp [next, hl] <;> omega
  · simpa [next, hl] using hs

lemma run_time_bounds {ε R : ℝ} {lo hi : ℤ} {qp qm : E × ℝ → E} {s₀ : E × ℤ}
    (hs₀ : lo ≤ s₀.2 ∧ s₀.2 ≤ hi) (h : List Bool) :
    lo ≤ (run ε R lo hi qp qm s₀ h).2 ∧ (run ε R lo hi qp qm s₀ h).2 ≤ hi := by
  induction h with
  | nil => exact hs₀
  | cons b h ih => exact next_time_bounds ih b

/-- Before reaching the higher stopping level, the two stopping rules coincide. -/
lemma next_eq_higher_lower {ε R : ℝ} {lo m hi : ℤ} {qp qm : E × ℝ → E} {s : E × ℤ}
    (hlo : lo ≤ m) (hm : m ≤ s.2) (hne : s.2 ≠ m) (b : Bool) :
    next ε R lo hi qp qm b s = next ε R m hi qp qm b s := by
  have hm' : m < s.2 := by omega
  have hlo' : lo < s.2 := by omega
  have heq : live lo hi R s ↔ live m hi R s := by simp only [live, hlo', hm', true_and]
  simp only [next]
  rw [heq]

/-- A higher-level mark is just a second stopped walk driven by the same signs.
It either has reached its marking level or agrees with the original walk. -/
lemma higher_lower_compare {ε R : ℝ} {lo m hi : ℤ} {qp qm : E × ℝ → E} {s₀ : E × ℤ}
    (hlo : lo ≤ m) (hs₀ : m ≤ s₀.2 ∧ s₀.2 ≤ hi) (h : List Bool) :
    (run ε R m hi qp qm s₀ h).2 = m ∨
      run ε R m hi qp qm s₀ h = run ε R lo hi qp qm s₀ h := by
  induction h with
  | nil => exact Or.inr rfl
  | cons b h ih =>
    rcases ih with hm | heq
    · left
      have hdead : ¬ live m hi R (run ε R m hi qp qm s₀ h) := by
        intro hl
        have hh := hl.1
        rw [hm] at hh
        exact (lt_irrefl m) hh
      simpa only [run, next_of_not_live hdead] using hm
    · by_cases hm : (run ε R m hi qp qm s₀ h).2 = m
      · left
        have hdead : ¬ live m hi R (run ε R m hi qp qm s₀ h) := by
          intro hl
          have hh := hl.1
          rw [hm] at hh
          exact (lt_irrefl m) hh
        simpa only [run, next_of_not_live hdead] using hm
      · right
        have hb := run_time_bounds (ε := ε) (R := R) (qp := qp) (qm := qm) hs₀ h
        change next ε R m hi qp qm b (run ε R m hi qp qm s₀ h) =
          next ε R lo hi qp qm b (run ε R lo hi qp qm s₀ h)
        rw [← heq]
        exact (next_eq_higher_lower hlo hb.1 hm b).symm

/-- Hitting the bottom level forces every higher mark to have been reached. -/
lemma higher_mark_reached_of_lower_hit {ε R : ℝ} {lo m hi : ℤ} {qp qm : E × ℝ → E}
    {s₀ : E × ℤ} (hlo : lo ≤ m) (hs₀ : m ≤ s₀.2 ∧ s₀.2 ≤ hi) (h : List Bool)
    (hbottom : (run ε R lo hi qp qm s₀ h).2 = lo) :
    (run ε R m hi qp qm s₀ h).2 = m := by
  rcases higher_lower_compare hlo hs₀ h with hm | heq
  · exact hm
  · have hb := (run_time_bounds (ε := ε) (R := R) (qp := qp) (qm := qm) hs₀ h).1
    rw [heq, hbottom] at hb
    have hml : m = lo := le_antisymm hb hlo
    simpa only [heq, hbottom] using hml.symm

section Increments

variable (ε R : ℝ) (lo hi : ℤ) (qp qm q0 : E × ℝ → E) (s₀ : E × ℤ)

noncomputable def step (h : List Bool) : ℝ := by
  classical
  exact if live lo hi R (run ε R lo hi qp qm s₀ h) then ε else 0

lemma time_up (h : List Bool) :
    (point ε (run ε R lo hi qp qm s₀ (true :: h))).2 =
      (point ε (run ε R lo hi qp qm s₀ h)).2 + step ε R lo hi qp qm s₀ h := by
  by_cases hl : live lo hi R (run ε R lo hi qp qm s₀ h)
  · simp [point, run, next, step, hl, Int.cast_add, add_mul]
  · simp [point, run, next, step, hl]

lemma time_down (h : List Bool) :
    (point ε (run ε R lo hi qp qm s₀ (false :: h))).2 =
      (point ε (run ε R lo hi qp qm s₀ h)).2 - step ε R lo hi qp qm s₀ h := by
  by_cases hl : live lo hi R (run ε R lo hi qp qm s₀ h)
  · simp [point, run, next, step, hl, Int.cast_sub, sub_mul]
  · simp [point, run, next, step, hl]

/-- The predictable symmetric reference increments, accumulated along a history. -/
noncomputable def reference : List Bool → E
  | [] => 0
  | b :: h => by
      classical
      exact reference h + if live lo hi R (run ε R lo hi qp qm s₀ h) then
        if b then ε • q0 (point ε (run ε R lo hi qp qm s₀ h))
        else -(ε • q0 (point ε (run ε R lo hi qp qm s₀ h)))
      else 0

lemma reference_up (h : List Bool) :
    reference ε R lo hi qp qm q0 s₀ (true :: h) = reference ε R lo hi qp qm q0 s₀ h +
      step ε R lo hi qp qm s₀ h • q0 (point ε (run ε R lo hi qp qm s₀ h)) := by
  by_cases hl : live lo hi R (run ε R lo hi qp qm s₀ h) <;> simp [reference, step, hl]

lemma reference_down (h : List Bool) :
    reference ε R lo hi qp qm q0 s₀ (false :: h) = reference ε R lo hi qp qm q0 s₀ h -
      step ε R lo hi qp qm s₀ h • q0 (point ε (run ε R lo hi qp qm s₀ h)) := by
  by_cases hl : live lo hi R (run ε R lo hi qp qm s₀ h) <;> simp [reference, step, hl, sub_eq_add_neg]

noncomputable def error (h : List Bool) : E :=
  (run ε R lo hi qp qm s₀ h).1 - reference ε R lo hi qp qm q0 s₀ h

lemma error_up (h : List Bool) :
    error ε R lo hi qp qm q0 s₀ (true :: h) = error ε R lo hi qp qm q0 s₀ h +
      step ε R lo hi qp qm s₀ h •
        (qp (point ε (run ε R lo hi qp qm s₀ h)) - q0 (point ε (run ε R lo hi qp qm s₀ h))) := by
  by_cases hl : live lo hi R (run ε R lo hi qp qm s₀ h)
  · simp [error, run, next, reference, step, hl, smul_sub]
    abel
  · simp [error, run, next, reference, step, hl]

lemma error_down (h : List Bool) :
    error ε R lo hi qp qm q0 s₀ (false :: h) = error ε R lo hi qp qm q0 s₀ h -
      step ε R lo hi qp qm s₀ h •
        (qm (point ε (run ε R lo hi qp qm s₀ h)) - q0 (point ε (run ε R lo hi qp qm s₀ h))) := by
  by_cases hl : live lo hi R (run ε R lo hi qp qm s₀ h)
  · simp [error, run, next, reference, step, hl, smul_sub]
    abel
  · simp [error, run, next, reference, step, hl]

end Increments

end Submission.Obl.iharm_propagation_finite_laws.WalkTools.StoppedWalk


/-!
Drift budgets for the concrete stopped integer-time walk. Applying the same
lemmas with a higher lower stopping level also gives the marked-point budget.
-/

namespace Submission.Obl.iharm_propagation_finite_laws.WalkTools.StoppedWalk

open FairWalk

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

noncomputable def energy (ε R : ℝ) (lo hi : ℤ) (qp qm q0 : E × ℝ → E)
    (s₀ : E × ℤ) (h : List Bool) : ℝ := by
  classical
  let s := run ε R lo hi qp qm s₀ h
  exact if live lo hi R s then
    ‖qp (point ε s) - q0 (point ε s)‖ ^ 2 + ‖qm (point ε s) - q0 (point ε s)‖ ^ 2
  else 0

lemma energy_nonneg (ε R : ℝ) (lo hi : ℤ) (qp qm q0 : E × ℝ → E)
    (s₀ : E × ℤ) (h : List Bool) : 0 ≤ energy ε R lo hi qp qm q0 s₀ h := by
  dsimp [energy]
  split_ifs <;> positivity

lemma drift_of_live (ε R c : ℝ) (lo hi : ℤ) (J : E × ℝ → ℝ)
    (qp qm q0 : E × ℝ → E) (s₀ : E × ℤ)
    (hJ : ∀ s : E × ℤ, live lo hi R s →
      J (point ε s) + c * (‖qp (point ε s) - q0 (point ε s)‖ ^ 2 +
        ‖qm (point ε s) - q0 (point ε s)‖ ^ 2) ≤
      (J ((point ε s).1 + ε • qp (point ε s), (point ε s).2 + ε) +
        J ((point ε s).1 - ε • qm (point ε s), (point ε s).2 - ε)) / 2)
    (h : List Bool) :
    J (point ε (run ε R lo hi qp qm s₀ h)) + c * energy ε R lo hi qp qm q0 s₀ h ≤
      (J (point ε (run ε R lo hi qp qm s₀ (true :: h))) +
        J (point ε (run ε R lo hi qp qm s₀ (false :: h)))) / 2 := by
  by_cases hl : live lo hi R (run ε R lo hi qp qm s₀ h)
  · have hh := hJ (run ε R lo hi qp qm s₀ h) hl
    simpa [energy, point, run, next, hl, Int.cast_add, Int.cast_sub, add_mul, sub_mul] using hh
  · simp [energy, point, run, next, hl]

/-- The uniform J upper bound controls the full accumulated velocity discrepancy. -/
lemma stopped_energy_budget (ε R c U : ℝ) (lo hi : ℤ) (J : E × ℝ → ℝ)
    (qp qm q0 : E × ℝ → E) (s₀ : E × ℤ)
    (hJ : ∀ s : E × ℤ, live lo hi R s →
      J (point ε s) + c * (‖qp (point ε s) - q0 (point ε s)‖ ^ 2 +
        ‖qm (point ε s) - q0 (point ε s)‖ ^ 2) ≤
      (J ((point ε s).1 + ε • qp (point ε s), (point ε s).2 + ε) +
        J ((point ε s).1 - ε • qm (point ε s), (point ε s).2 - ε)) / 2)
    (hU : ∀ h : List Bool, J (point ε (run ε R lo hi qp qm s₀ h)) ≤ U) (n : ℕ) :
    c * reward (List.cons true) (List.cons false) n (energy ε R lo hi qp qm q0 s₀) [] ≤
      U - J (point ε s₀) := by
  have hd := potential_drift (List.cons true) (List.cons false) n
    (drift_of_live ε R c lo hi J qp qm q0 s₀ hJ) []
  rw [reward_smul] at hd
  have hu := mean_le_const (List.cons true) (List.cons false) n hU []
  simpa only [run] using (show c * reward (List.cons true) (List.cons false) n
    (energy ε R lo hi qp qm q0 s₀) [] ≤ U - J (point ε (run ε R lo hi qp qm s₀ [])) by
      linarith)

/-- At any deterministic horizon, the stopped J expectation is bounded below by
its initial value. This also applies to a walk stopped at a marking level. -/
lemma stopped_J_lower (ε R c : ℝ) (hc : 0 ≤ c) (lo hi : ℤ) (J : E × ℝ → ℝ)
    (qp qm q0 : E × ℝ → E) (s₀ : E × ℤ)
    (hJ : ∀ s : E × ℤ, live lo hi R s →
      J (point ε s) + c * (‖qp (point ε s) - q0 (point ε s)‖ ^ 2 +
        ‖qm (point ε s) - q0 (point ε s)‖ ^ 2) ≤
      (J ((point ε s).1 + ε • qp (point ε s), (point ε s).2 + ε) +
        J ((point ε s).1 - ε • qm (point ε s), (point ε s).2 - ε)) / 2)
    (n : ℕ) :
    J (point ε s₀) ≤ mean (List.cons true) (List.cons false) n
      (fun h => J (point ε (run ε R lo hi qp qm s₀ h))) [] := by
  have hd := potential_drift (List.cons true) (List.cons false) n
    (drift_of_live ε R c lo hi J qp qm q0 s₀ hJ) []
  rw [reward_smul] at hd
  have hn := mul_nonneg hc (reward_nonneg (List.cons true) (List.cons false) n
    (energy_nonneg ε R lo hi qp qm q0 s₀) [])
  simpa only [run] using (show J (point ε (run ε R lo hi qp qm s₀ [])) ≤ _ by linarith)

/-- The survival indicator stays zero after the first stop. -/
noncomputable def survival (ε R : ℝ) (lo hi : ℤ) (qp qm : E × ℝ → E)
    (s₀ : E × ℤ) (h : List Bool) : ℝ := by
  classical
  exact if live lo hi R (run ε R lo hi qp qm s₀ h) then 1 else 0

lemma survival_nonneg (ε R : ℝ) (lo hi : ℤ) (qp qm : E × ℝ → E)
    (s₀ : E × ℤ) (h : List Bool) : 0 ≤ survival ε R lo hi qp qm s₀ h := by
  dsimp [survival]
  split_ifs <;> norm_num

lemma survival_superharmonic (ε R : ℝ) (lo hi : ℤ) (qp qm : E × ℝ → E)
    (s₀ : E × ℤ) (h : List Bool) :
    (survival ε R lo hi qp qm s₀ (true :: h) +
      survival ε R lo hi qp qm s₀ (false :: h)) / 2 ≤ survival ε R lo hi qp qm s₀ h := by
  classical
  by_cases hl : live lo hi R (run ε R lo hi qp qm s₀ h)
  · have hu : survival ε R lo hi qp qm s₀ (true :: h) ≤ 1 := by
      dsimp [survival]; split_ifs <;> norm_num
    have hd : survival ε R lo hi qp qm s₀ (false :: h) ≤ 1 := by
      dsimp [survival]; split_ifs <;> norm_num
    simpa only [survival, ite_eq_left hl] using (show
      (survival ε R lo hi qp qm s₀ (true :: h) + survival ε R lo hi qp qm s₀ (false :: h)) / 2 ≤ 1 by
        linarith)
  · simp [survival, run, next, hl]

lemma step_sq_eq_survival (ε R : ℝ) (lo hi : ℤ) (qp qm : E × ℝ → E)
    (s₀ : E × ℤ) (h : List Bool) :
    (step ε R lo hi qp qm s₀ h) ^ 2 = ε ^ 2 * survival ε R lo hi qp qm s₀ h := by
  classical
  by_cases hl : live lo hi R (run ε R lo hi qp qm s₀ h) <;> simp [step, survival, hl]

/-- Uniform bound on the survival probability at any deterministic horizon,
written without division so it also covers horizon zero. -/
lemma survival_horizon_budget {ε R : ℝ} {lo hi : ℤ} {qp qm : E × ℝ → E} {s₀ : E × ℤ}
    (hε : 0 ≤ ε) (hlo : 0 ≤ lo)
    (hs₀ : lo ≤ s₀.2 ∧ s₀.2 ≤ hi ∧ ‖s₀.1‖ ≤ R + 1)
    (hshort : ∀ s : E × ℤ, live lo hi R s →
      ε * ‖qp (point ε s)‖ ≤ 1 ∧ ε * ‖qm (point ε s)‖ ≤ 1) (n : ℕ) :
    ε ^ 2 * (n : ℝ) * mean (List.cons true) (List.cons false) n
      (survival ε R lo hi qp qm s₀) [] ≤ ((hi : ℝ) * ε) ^ 2 := by
  have htime : ∀ h : List Bool, 0 ≤ (point ε (run ε R lo hi qp qm s₀ h)).2 ∧
      (point ε (run ε R lo hi qp qm s₀ h)).2 ≤ (hi : ℝ) * ε := by
    intro h
    have hb := run_bounds hε hs₀ hshort h
    refine ⟨mul_nonneg (by exact_mod_cast hlo.trans hb.1) hε, ?_⟩
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hb.2.1) hε
  have htimebudget := time_square_budget (List.cons true) (List.cons false) n
    (time_up ε R lo hi qp qm s₀) (time_down ε R lo hi qp qm s₀) htime []
  simp_rw [step_sq_eq_survival] at htimebudget
  rw [reward_smul] at htimebudget
  have hsurv := horizon_mul_mean_le_reward (List.cons true) (List.cons false) n
    (survival_superharmonic ε R lo hi qp qm s₀) []
  have hmul := mul_le_mul_of_nonneg_left hsurv (sq_nonneg ε)
  nlinarith

/-- The same stopped time martingale bounds upper exits by initial time / upper time. -/
lemma upper_exit_budget {ε R : ℝ} {lo hi : ℤ} {qp qm : E × ℝ → E} {s₀ : E × ℤ}
    (hε : 0 ≤ ε) (hlo : 0 ≤ lo)
    (hs₀ : lo ≤ s₀.2 ∧ s₀.2 ≤ hi ∧ ‖s₀.1‖ ≤ R + 1)
    (hshort : ∀ s : E × ℤ, live lo hi R s →
      ε * ‖qp (point ε s)‖ ≤ 1 ∧ ε * ‖qm (point ε s)‖ ≤ 1) (n : ℕ) :
    ((hi : ℝ) * ε) * mean (List.cons true) (List.cons false) n
      (fun h => if (run ε R lo hi qp qm s₀ h).2 = hi then 1 else 0) [] ≤ (s₀.2 : ℝ) * ε := by
  have hpoint : ∀ h : List Bool,
      ((hi : ℝ) * ε) * (if (run ε R lo hi qp qm s₀ h).2 = hi then 1 else 0) ≤
      (point ε (run ε R lo hi qp qm s₀ h)).2 := by
    intro h
    have hb := run_bounds hε hs₀ hshort h
    split_ifs with heq
    · simp [point, heq]
    · simpa only [mul_zero, point] using mul_nonneg (by exact_mod_cast hlo.trans hb.1) hε
  have hm := mean_mono (List.cons true) (List.cons false) n hpoint []
  rw [mean_smul] at hm
  have htimeMean := time_mean (List.cons true) (List.cons false) n
    (t := fun h => (point ε (run ε R lo hi qp qm s₀ h)).2)
    (time_up ε R lo hi qp qm s₀) (time_down ε R lo hi qp qm s₀) []
  rw [htimeMean] at hm
  exact hm

lemma horizontal_exit_budget (ε R : ℝ) (lo hi : ℤ) (qp qm : E × ℝ → E)
    (s₀ : E × ℤ) (n : ℕ) :
    R * mean (List.cons true) (List.cons false) n
      (fun h => if R ≤ ‖(run ε R lo hi qp qm s₀ h).1‖ then 1 else 0) [] ≤
    mean (List.cons true) (List.cons false) n
      (fun h => ‖(run ε R lo hi qp qm s₀ h).1‖) [] := by
  have hpoint : ∀ h : List Bool,
      R * (if R ≤ ‖(run ε R lo hi qp qm s₀ h).1‖ then 1 else 0) ≤
        ‖(run ε R lo hi qp qm s₀ h).1‖ := by
    intro h
    split_ifs with hR
    · simpa using hR
    · simpa using norm_nonneg (run ε R lo hi qp qm s₀ h).1
  simpa only [mean_smul] using mean_mono (List.cons true) (List.cons false) n hpoint []

/-- Every endpoint is a lower exit, an upper exit, a horizontal exit, or still
alive at the horizon. These events need not be disjoint. -/
lemma lower_exit_union_bound {ε R : ℝ} {lo hi : ℤ} {qp qm : E × ℝ → E} {s₀ : E × ℤ}
    (hs₀ : lo ≤ s₀.2 ∧ s₀.2 ≤ hi) (n : ℕ) :
    1 - mean (List.cons true) (List.cons false) n
        (fun h => if (run ε R lo hi qp qm s₀ h).2 = hi then 1 else 0) [] -
      mean (List.cons true) (List.cons false) n
        (fun h => if R ≤ ‖(run ε R lo hi qp qm s₀ h).1‖ then 1 else 0) [] -
      mean (List.cons true) (List.cons false) n (survival ε R lo hi qp qm s₀) [] ≤
    mean (List.cons true) (List.cons false) n
      (fun h => if (run ε R lo hi qp qm s₀ h).2 = lo then 1 else 0) [] := by
  classical
  have hpoint : ∀ h : List Bool, (1 : ℝ) ≤
      (if (run ε R lo hi qp qm s₀ h).2 = lo then 1 else 0) +
      (if (run ε R lo hi qp qm s₀ h).2 = hi then 1 else 0) +
      (if R ≤ ‖(run ε R lo hi qp qm s₀ h).1‖ then 1 else 0) +
      survival ε R lo hi qp qm s₀ h := by
    intro h
    have hb := run_time_bounds (ε := ε) (R := R) (qp := qp) (qm := qm) hs₀ h
    by_cases hlive : live lo hi R (run ε R lo hi qp qm s₀ h)
    · simp only [survival, ite_eq_left hlive]
      split_ifs <;> norm_num
    · simp only [survival, ite_eq_right hlive]
      split_ifs with hl hh hR <;> norm_num
      exact hlive ⟨by omega, by omega, lt_of_not_ge (by assumption)⟩
  have hm := mean_mono (List.cons true) (List.cons false) n hpoint []
  rw [mean_const, mean_add, mean_add, mean_add] at hm
  linarith

/-- Expected travel of the concrete stopped walk, controlled by time, reference
variance and the total squared velocity discrepancy. -/
lemma stopped_travel_bound (ε R : ℝ) (lo hi : ℤ) (qp qm q0 : E × ℝ → E)
    (s₀ : E × ℤ) (n : ℕ) :
    mean (List.cons true) (List.cons false) n
      (fun h => ‖(run ε R lo hi qp qm s₀ h).1‖) [] ≤
      1 + ‖s₀.1‖ + reward (List.cons true) (List.cons false) n
        (fun h => (step ε R lo hi qp qm s₀ h) ^ 2 *
          ‖q0 (point ε (run ε R lo hi qp qm s₀ h))‖ ^ 2) [] +
        (1 / 2 : ℝ) * reward (List.cons true) (List.cons false) n
          (fun h => (step ε R lo hi qp qm s₀ h) ^ 2) [] +
        (1 / 4 : ℝ) * reward (List.cons true) (List.cons false) n
          (energy ε R lo hi qp qm q0 s₀) [] := by
  let dp : List Bool → E := fun h => step ε R lo hi qp qm s₀ h •
    (qp (point ε (run ε R lo hi qp qm s₀ h)) - q0 (point ε (run ε R lo hi qp qm s₀ h)))
  let dm : List Bool → E := fun h => -(step ε R lo hi qp qm s₀ h •
    (qm (point ε (run ε R lo hi qp qm s₀ h)) - q0 (point ε (run ε R lo hi qp qm s₀ h))))
  let cost : List Bool → ℝ := fun h =>
    (1 / 2 : ℝ) * (step ε R lo hi qp qm s₀ h) ^ 2 +
      (1 / 4 : ℝ) * energy ε R lo hi qp qm q0 s₀ h
  have hcost : ∀ h, (‖dp h‖ + ‖dm h‖) / 2 ≤ cost h := by
    intro h
    classical
    by_cases hl : live lo hi R (run ε R lo hi qp qm s₀ h)
    · have hy := error_lengths_young ε
        (qp (point ε (run ε R lo hi qp qm s₀ h)) - q0 (point ε (run ε R lo hi qp qm s₀ h)))
        (qm (point ε (run ε R lo hi qp qm s₀ h)) - q0 (point ε (run ε R lo hi qp qm s₀ h)))
      dsimp only [dp, dm, cost]
      simp only [step, energy, hl, ite_true, norm_neg]
      convert hy using 1 <;> ring
    · simp [dp, dm, cost, step, energy, hl]
  have hdecomp : ∀ h,
      (run ε R lo hi qp qm s₀ h).1 = reference ε R lo hi qp qm q0 s₀ h +
        error ε R lo hi qp qm q0 s₀ h := by
    intro h
    dsimp [error]
    abel
  have hed : ∀ h, error ε R lo hi qp qm q0 s₀ (false :: h) =
      error ε R lo hi qp qm q0 s₀ h + dm h := by
    intro h
    simpa only [dm, sub_eq_add_neg] using error_down ε R lo hi qp qm q0 s₀ h
  have hb := FairWalk.travel_bound (List.cons true) (List.cons false) n hdecomp
    (reference_up ε R lo hi qp qm q0 s₀) (reference_down ε R lo hi qp qm q0 s₀)
    (error_up ε R lo hi qp qm q0 s₀) hed hcost []
  have hv : (fun h => ‖step ε R lo hi qp qm s₀ h •
      q0 (point ε (run ε R lo hi qp qm s₀ h))‖ ^ 2) =
      (fun h => (step ε R lo hi qp qm s₀ h) ^ 2 *
        ‖q0 (point ε (run ε R lo hi qp qm s₀ h))‖ ^ 2) := by
    funext h
    rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  rw [hv] at hb
  dsimp only [cost] at hb
  rw [reward_add, reward_smul, reward_smul] at hb
  simpa only [reference, error, run, norm_zero, zero_pow (by norm_num : (2 : ℕ) ≠ 0),
    sub_zero, add_zero, zero_add, add_assoc] using hb

end Submission.Obl.iharm_propagation_finite_laws.WalkTools.StoppedWalk
