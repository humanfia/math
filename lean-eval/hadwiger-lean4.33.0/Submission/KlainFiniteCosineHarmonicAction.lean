import Submission.KlainHarmonicEquatorialAverage
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

open LeanEval.ConvexGeometry
open MeasureTheory Set
open scoped Classical Interval RealInnerProductSpace

namespace Submission

noncomputable section

noncomputable def harmonicCosineMultiplier (n degree : ℕ) : ℝ :=
  (sphereSurfaceMeasure (n + 1)).real Set.univ *
    ∫ angle : ℝ in Ioo 0 Real.pi,
      |Real.cos angle| * Real.sin angle ^ n *
        normalizedZonalAngularFunction n degree angle

theorem normalizedZonalDropCoefficient_ne_zero_of_even
    (n degree : ℕ) {drop : ℕ} (heven : Even drop) (hdrop : drop ≤ degree) :
    normalizedZonalDropCoefficient n degree drop ≠ 0 := by
  induction drop using Nat.twoStepInduction with
  | zero => simp
  | one => simp at heven
  | more drop induction _ =>
      have hevenDrop : Even drop := by
        rcases heven with ⟨half, hhalf⟩
        refine ⟨half - 1, ?_⟩
        omega
      have hdropLe : drop ≤ degree := by omega
      rw [normalizedZonalDropCoefficient_add_two]
      apply mul_ne_zero
      · apply div_ne_zero
        · apply neg_ne_zero.mpr
          exact Nat.cast_ne_zero.mpr
            (Nat.mul_ne_zero (Nat.ne_of_gt (by positivity))
              (Nat.ne_of_gt (by positivity)))
        · exact Nat.cast_ne_zero.mpr
            (Nat.mul_ne_zero (Nat.ne_of_gt (by omega))
              (Nat.ne_of_gt (by omega)))
      · exact induction hevenDrop hdropLe

theorem normalizedZonalAngularFunction_pi_div_two
    (n degree : ℕ) :
    normalizedZonalAngularFunction n degree (Real.pi / 2) =
      normalizedZonalDropCoefficient n degree degree := by
  rw [normalizedZonalAngularFunction, Finset.sum_eq_single 0]
  · simp
  · intro power hpower hne
    have hpositive : 0 < power := by omega
    rw [Real.cos_pi_div_two, zero_pow (Nat.ne_of_gt hpositive)]
    ring
  · simp

def zonalAngularMonomial (power drop : ℕ) (angle : ℝ) : ℝ :=
  Real.cos angle ^ power * Real.sin angle ^ drop

def zonalAngularMonomialFirst (power drop : ℕ) (angle : ℝ) : ℝ :=
  -(power : ℝ) * zonalAngularMonomial (power - 1) (drop + 1) angle +
    drop * zonalAngularMonomial (power + 1) (drop - 1) angle

def zonalAngularMonomialSecond (power drop : ℕ) (angle : ℝ) : ℝ :=
  -(power : ℝ) * zonalAngularMonomialFirst (power - 1) (drop + 1) angle +
    drop * zonalAngularMonomialFirst (power + 1) (drop - 1) angle

theorem hasDerivAt_zonalAngularMonomial (power drop : ℕ) (angle : ℝ) :
    HasDerivAt (zonalAngularMonomial power drop)
      (zonalAngularMonomialFirst power drop angle) angle := by
  unfold zonalAngularMonomial zonalAngularMonomialFirst
  rcases power with _ | power
  · rcases drop with _ | drop
    · simpa using (hasDerivAt_const angle (1 : ℝ))
    · convert (Real.hasDerivAt_sin angle).pow (drop + 1) using 1
      all_goals first
        | rfl
        | (funext otherAngle; simp [pow_succ])
        | (simp [zonalAngularMonomial, pow_succ]; ring)
  · rcases drop with _ | drop
    · convert (Real.hasDerivAt_cos angle).pow (power + 1) using 1
      all_goals first
        | rfl
        | (funext otherAngle; simp [pow_succ])
        | (simp [zonalAngularMonomial, pow_succ]; ring)
    · convert ((Real.hasDerivAt_cos angle).pow (power + 1)).mul
        ((Real.hasDerivAt_sin angle).pow (drop + 1)) using 1
      all_goals first
        | rfl
        | (simp [zonalAngularMonomial, pow_succ]; ring)

theorem hasDerivAt_zonalAngularMonomialFirst
    (power drop : ℕ) (angle : ℝ) :
    HasDerivAt (zonalAngularMonomialFirst power drop)
      (zonalAngularMonomialSecond power drop angle) angle := by
  unfold zonalAngularMonomialFirst zonalAngularMonomialSecond
  convert ((hasDerivAt_zonalAngularMonomial
      (power - 1) (drop + 1) angle).const_mul
      (-(power : ℝ))).add
    ((hasDerivAt_zonalAngularMonomial (power + 1) (drop - 1) angle).const_mul
      (drop : ℝ)) using 1
  all_goals rfl

noncomputable def normalizedZonalAngularFirst
    (n degree : ℕ) (angle : ℝ) : ℝ :=
  ∑ power ∈ Finset.range (degree + 1),
    normalizedZonalDropCoefficient n degree (degree - power) *
      zonalAngularMonomialFirst power (degree - power) angle

noncomputable def normalizedZonalAngularSecond
    (n degree : ℕ) (angle : ℝ) : ℝ :=
  ∑ power ∈ Finset.range (degree + 1),
    normalizedZonalDropCoefficient n degree (degree - power) *
      zonalAngularMonomialSecond power (degree - power) angle

theorem hasDerivAt_normalizedZonalAngularFunction
    (n degree : ℕ) (angle : ℝ) :
    HasDerivAt (normalizedZonalAngularFunction n degree)
      (normalizedZonalAngularFirst n degree angle) angle := by
  unfold normalizedZonalAngularFunction normalizedZonalAngularFirst
  convert HasDerivAt.sum fun power (_ : power ∈ Finset.range (degree + 1)) =>
    (hasDerivAt_zonalAngularMonomial power (degree - power) angle).const_mul
      (normalizedZonalDropCoefficient n degree (degree - power)) using 1
  all_goals first
    | rfl
    | (funext otherAngle; simp [zonalAngularMonomial, mul_assoc])

theorem hasDerivAt_normalizedZonalAngularFirst
    (n degree : ℕ) (angle : ℝ) :
    HasDerivAt (normalizedZonalAngularFirst n degree)
      (normalizedZonalAngularSecond n degree angle) angle := by
  unfold normalizedZonalAngularFirst normalizedZonalAngularSecond
  convert HasDerivAt.sum fun power (_ : power ∈ Finset.range (degree + 1)) =>
    (hasDerivAt_zonalAngularMonomialFirst power (degree - power) angle).const_mul
      (normalizedZonalDropCoefficient n degree (degree - power)) using 1
  all_goals first
    | rfl
    | (funext otherAngle; simp only [Finset.sum_apply])

theorem zonalAngularMonomial_differential_identity
    (n degree power drop : ℕ) (hsum : power + drop = degree)
    (angle : ℝ) :
    Real.sin angle ^ 2 * zonalAngularMonomialSecond power drop angle +
        (n : ℝ) * (Real.sin angle * Real.cos angle) *
          zonalAngularMonomialFirst power drop angle +
        (degree : ℝ) * (degree + n : ℕ) * Real.sin angle ^ 2 *
          zonalAngularMonomial power drop angle =
      (drop : ℝ) * (drop + n - 1 : ℕ) *
          zonalAngularMonomial power drop angle +
        (power : ℝ) * (power - 1 : ℕ) *
          zonalAngularMonomial (power - 2) (drop + 2) angle := by
  subst degree
  let radial :=
    (drop : ℝ) * (drop + n - 1 : ℕ) *
        zonalAngularMonomial power drop angle +
      (power : ℝ) * (power - 1 : ℕ) *
        zonalAngularMonomial (power - 2) (drop + 2) angle
  change _ = radial
  calc
    _ = radial * (Real.sin angle ^ 2 + Real.cos angle ^ 2) := by
      dsimp only [radial]
      rcases power with _ | _ | power <;>
        rcases drop with _ | _ | drop <;>
        simp [zonalAngularMonomialSecond, zonalAngularMonomialFirst,
          zonalAngularMonomial, pow_succ] <;>
        ring
    _ = radial := by rw [Real.sin_sq_add_cos_sq, mul_one]

theorem normalizedZonalAngular_radial_sum_eq_zero
    (n degree : ℕ) (angle : ℝ) :
    (∑ power ∈ Finset.range (degree + 1),
      normalizedZonalDropCoefficient n degree (degree - power) *
        (((degree - power : ℕ) : ℝ) *
            (degree - power + n - 1 : ℕ) *
              zonalAngularMonomial power (degree - power) angle +
          (power : ℝ) * (power - 1 : ℕ) *
            zonalAngularMonomial (power - 2)
              (degree - power + 2) angle)) = 0 := by
  by_cases hsmall : degree < 2
  · interval_cases degree
    · simp [zonalAngularMonomial]
    · norm_num [Finset.sum_range_succ, normalizedZonalDropCoefficient,
        zonalAngularMonomial]
  · have hdegree : 2 ≤ degree := by omega
    let firstTerm : ℕ → ℝ := fun power =>
      normalizedZonalDropCoefficient n degree (degree - power) *
        ((degree - power : ℕ) : ℝ) *
          (degree - power + n - 1 : ℕ) *
            zonalAngularMonomial power (degree - power) angle
    let secondTerm : ℕ → ℝ := fun power =>
      normalizedZonalDropCoefficient n degree (degree - power) *
        (power : ℝ) * (power - 1 : ℕ) *
          zonalAngularMonomial (power - 2) (degree - power + 2) angle
    have hfirstBoundary : firstTerm (degree - 1) = 0 := by
      dsimp only [firstTerm]
      have hsub : degree - (degree - 1) = 1 := by omega
      rw [hsub, normalizedZonalDropCoefficient_one]
      ring
    have hfirstTop : firstTerm degree = 0 := by
      simp [firstTerm]
    have hsecondZero : secondTerm 0 = 0 := by
      simp [secondTerm]
    have hsecondOne : secondTerm 1 = 0 := by
      simp [secondTerm]
    have hcancel (power : ℕ) (hpower : power < degree - 1) :
        firstTerm power + secondTerm (power + 2) = 0 := by
      have hpowerLe : power + 2 ≤ degree := by omega
      let drop := degree - (power + 2)
      have hdropAddTwo : drop + 2 = degree - power := by
        dsimp only [drop]
        omega
      have hrecurrence :=
        normalizedZonalDropCoefficient_differential_recurrence
          n degree drop
      rw [hdropAddTwo] at hrecurrence
      have hrecover : degree - (degree - power) = power := by omega
      rw [hrecover] at hrecurrence
      dsimp only [firstTerm, secondTerm]
      rw [show degree - (power + 2) = drop by rfl,
        hdropAddTwo]
      have hscalar :
          normalizedZonalDropCoefficient n degree (degree - power) *
                ((degree - power : ℕ) : ℝ) *
                ((degree - power + n - 1 : ℕ) : ℝ) +
              normalizedZonalDropCoefficient n degree drop *
                ((power + 2 : ℕ) : ℝ) * ((power + 1 : ℕ) : ℝ) = 0 := by
        calc
          _ = ((degree - power : ℕ) * (degree - power + n - 1 : ℕ) : ℕ) *
                  normalizedZonalDropCoefficient n degree (degree - power) +
                ((power + 2 : ℕ) * (power + 1 : ℕ) : ℕ) *
                  normalizedZonalDropCoefficient n degree drop := by
              push_cast
              ring
          _ = 0 := by rw [hrecurrence]; ring
      calc
        _ = (normalizedZonalDropCoefficient n degree (degree - power) *
                  ((degree - power : ℕ) : ℝ) *
                  ((degree - power + n - 1 : ℕ) : ℝ) +
                normalizedZonalDropCoefficient n degree drop *
                  ((power + 2 : ℕ) : ℝ) * ((power + 1 : ℕ) : ℝ)) *
              zonalAngularMonomial power (degree - power) angle := by
            norm_num
            ring
        _ = 0 := by rw [hscalar, zero_mul]
    rw [show (∑ power ∈ Finset.range (degree + 1),
        normalizedZonalDropCoefficient n degree (degree - power) *
          (((degree - power : ℕ) : ℝ) *
              (degree - power + n - 1 : ℕ) *
                zonalAngularMonomial power (degree - power) angle +
            (power : ℝ) * (power - 1 : ℕ) *
              zonalAngularMonomial (power - 2)
                (degree - power + 2) angle)) =
        ∑ power ∈ Finset.range (degree + 1),
          (firstTerm power + secondTerm power) by
      apply Finset.sum_congr rfl
      intro power _
      dsimp only [firstTerm, secondTerm]
      ring]
    rw [Finset.sum_add_distrib]
    have hfirstSplit := Finset.sum_range_add firstTerm (degree - 1) 2
    have hsecondSplit := Finset.sum_range_add secondTerm 2 (degree - 1)
    rw [show degree - 1 + 2 = degree + 1 by omega] at hfirstSplit
    rw [show 2 + (degree - 1) = degree + 1 by omega] at hsecondSplit
    have hfirstTail :
        (∑ offset ∈ Finset.range 2, firstTerm (degree - 1 + offset)) = 0 := by
      norm_num [Finset.sum_range_succ, show degree - 1 + 1 = degree by omega,
        hfirstBoundary, hfirstTop]
    have hsecondHead : (∑ power ∈ Finset.range 2, secondTerm power) = 0 := by
      norm_num [Finset.sum_range_succ, hsecondZero, hsecondOne]
    rw [hfirstTail, add_zero] at hfirstSplit
    rw [hsecondHead, zero_add] at hsecondSplit
    rw [hfirstSplit, hsecondSplit, ← Finset.sum_add_distrib]
    apply Finset.sum_eq_zero
    intro power hpower
    simpa [Nat.add_comm] using hcancel power (Finset.mem_range.mp hpower)

theorem normalizedZonalAngular_differential_identity
    (n degree : ℕ) (angle : ℝ) :
    Real.sin angle ^ 2 * normalizedZonalAngularSecond n degree angle +
        (n : ℝ) * (Real.sin angle * Real.cos angle) *
          normalizedZonalAngularFirst n degree angle +
        (degree : ℝ) * (degree + n : ℕ) * Real.sin angle ^ 2 *
          normalizedZonalAngularFunction n degree angle = 0 := by
  calc
    _ = ∑ power ∈ Finset.range (degree + 1),
          normalizedZonalDropCoefficient n degree (degree - power) *
            (Real.sin angle ^ 2 *
                zonalAngularMonomialSecond power (degree - power) angle +
              (n : ℝ) * (Real.sin angle * Real.cos angle) *
                zonalAngularMonomialFirst power (degree - power) angle +
              (degree : ℝ) * (degree + n : ℕ) * Real.sin angle ^ 2 *
                zonalAngularMonomial power (degree - power) angle) := by
        simp only [normalizedZonalAngularSecond, normalizedZonalAngularFirst,
          normalizedZonalAngularFunction, zonalAngularMonomial,
          Finset.mul_sum]
        rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro power _
        ring
    _ = ∑ power ∈ Finset.range (degree + 1),
          normalizedZonalDropCoefficient n degree (degree - power) *
            (((degree - power : ℕ) : ℝ) *
                (degree - power + n - 1 : ℕ) *
                  zonalAngularMonomial power (degree - power) angle +
              (power : ℝ) * (power - 1 : ℕ) *
                zonalAngularMonomial (power - 2)
                  (degree - power + 2) angle) := by
        apply Finset.sum_congr rfl
        intro power hpower
        rw [zonalAngularMonomial_differential_identity n degree power
          (degree - power) (by
            rw [Finset.mem_range] at hpower
            omega) angle]
    _ = 0 := normalizedZonalAngular_radial_sum_eq_zero n degree angle

@[simp] theorem normalizedZonalAngularFirst_zero (n degree : ℕ) :
    normalizedZonalAngularFirst n degree 0 = 0 := by
  rw [normalizedZonalAngularFirst]
  apply Finset.sum_eq_zero
  intro power hpower
  let drop := degree - power
  by_cases hone : drop = 1
  · rw [show degree - power = 1 by exact hone,
      normalizedZonalDropCoefficient_one]
    ring
  · have hfirstExponent : drop + 1 ≠ 0 := by omega
    by_cases hzero : drop = 0
    · simp [drop, hzero, zonalAngularMonomialFirst, zonalAngularMonomial]
    · have hsecondExponent : drop - 1 ≠ 0 := by omega
      simp [drop, zonalAngularMonomialFirst, zonalAngularMonomial,
        Real.sin_zero, zero_pow hfirstExponent, zero_pow hsecondExponent]

noncomputable def normalizedZonalAngularWronskian
    (n degree : ℕ) (angle : ℝ) : ℝ :=
  Real.cos angle * Real.sin angle ^ n *
      normalizedZonalAngularFirst n degree angle +
    Real.sin angle ^ (n + 1) *
      normalizedZonalAngularFunction n degree angle

theorem hasDerivAt_normalizedZonalAngularWronskian
    (n degree : ℕ) {angle : ℝ}
    (hangle : angle ∈ Ioo 0 (Real.pi / 2)) :
    HasDerivAt (normalizedZonalAngularWronskian n degree)
      ((((n + 1 : ℕ) : ℝ) -
          (degree : ℝ) * ((degree + n : ℕ) : ℝ)) *
        (Real.cos angle * Real.sin angle ^ n *
          normalizedZonalAngularFunction n degree angle)) angle := by
  have hsinPositive : 0 < Real.sin angle :=
    Real.sin_pos_of_pos_of_lt_pi hangle.1 (by
      nlinarith [hangle.2, Real.pi_pos])
  have hsin : Real.sin angle ≠ 0 := ne_of_gt hsinPositive
  have hode := normalizedZonalAngular_differential_identity n degree angle
  have hsturm :
      Real.sin angle ^ n * normalizedZonalAngularSecond n degree angle +
          (n : ℝ) * Real.sin angle ^ (n - 1) * Real.cos angle *
            normalizedZonalAngularFirst n degree angle +
          (degree : ℝ) * ((degree + n : ℕ) : ℝ) * Real.sin angle ^ n *
            normalizedZonalAngularFunction n degree angle = 0 := by
    rcases n with _ | n
    · simp only [Nat.cast_zero, zero_mul, add_zero, Nat.zero_sub, pow_zero,
        one_mul] at hode ⊢
      have hfactor :
          Real.sin angle ^ 2 *
              (normalizedZonalAngularSecond 0 degree angle +
                (degree : ℝ) * (degree : ℝ) *
                  normalizedZonalAngularFunction 0 degree angle) = 0 := by
        calc
          _ = Real.sin angle ^ 2 * normalizedZonalAngularSecond 0 degree angle +
                (degree : ℝ) * (degree : ℝ) * Real.sin angle ^ 2 *
                  normalizedZonalAngularFunction 0 degree angle := by ring
          _ = 0 := hode
      simpa [mul_one] using
        (mul_eq_zero.mp hfactor).resolve_left (pow_ne_zero 2 hsin)
    · have hbase :
          Real.sin angle * normalizedZonalAngularSecond (n + 1) degree angle +
              ((n + 1 : ℕ) : ℝ) * Real.cos angle *
                normalizedZonalAngularFirst (n + 1) degree angle +
              (degree : ℝ) * ((degree + (n + 1) : ℕ) : ℝ) *
                Real.sin angle *
                  normalizedZonalAngularFunction (n + 1) degree angle = 0 := by
        have hfactor :
            Real.sin angle *
                (Real.sin angle *
                    normalizedZonalAngularSecond (n + 1) degree angle +
                  ((n + 1 : ℕ) : ℝ) * Real.cos angle *
                    normalizedZonalAngularFirst (n + 1) degree angle +
                  (degree : ℝ) * ((degree + (n + 1) : ℕ) : ℝ) *
                    Real.sin angle *
                      normalizedZonalAngularFunction (n + 1) degree angle) = 0 := by
          calc
            _ = Real.sin angle ^ 2 *
                    normalizedZonalAngularSecond (n + 1) degree angle +
                  ((n + 1 : ℕ) : ℝ) *
                    (Real.sin angle * Real.cos angle) *
                      normalizedZonalAngularFirst (n + 1) degree angle +
                  (degree : ℝ) * ((degree + (n + 1) : ℕ) : ℝ) *
                    Real.sin angle ^ 2 *
                      normalizedZonalAngularFunction (n + 1) degree angle := by ring
            _ = 0 := hode
        exact (mul_eq_zero.mp hfactor).resolve_left hsin
      calc
        _ = Real.sin angle ^ n *
              (Real.sin angle *
                  normalizedZonalAngularSecond (n + 1) degree angle +
                ((n + 1 : ℕ) : ℝ) * Real.cos angle *
                  normalizedZonalAngularFirst (n + 1) degree angle +
                (degree : ℝ) * ((degree + (n + 1) : ℕ) : ℝ) *
                  Real.sin angle *
                    normalizedZonalAngularFunction (n + 1) degree angle) := by
            rw [pow_succ]
            push_cast
            ring
        _ = 0 := by rw [hbase, mul_zero]
  have hraw :=
    (((Real.hasDerivAt_cos angle).mul ((Real.hasDerivAt_sin angle).pow n)).mul
      (hasDerivAt_normalizedZonalAngularFirst n degree angle)).add
    (((Real.hasDerivAt_sin angle).pow (n + 1)).mul
      (hasDerivAt_normalizedZonalAngularFunction n degree angle))
  have hraw' : HasDerivAt (normalizedZonalAngularWronskian n degree)
      ((-Real.sin angle * Real.sin angle ^ n +
              Real.cos angle * ((n : ℝ) * Real.sin angle ^ (n - 1) *
                Real.cos angle)) * normalizedZonalAngularFirst n degree angle +
            (Real.cos angle * Real.sin angle ^ n) *
              normalizedZonalAngularSecond n degree angle +
          (((n + 1 : ℕ) : ℝ) * Real.sin angle ^ n * Real.cos angle) *
              normalizedZonalAngularFunction n degree angle +
            Real.sin angle ^ (n + 1) *
              normalizedZonalAngularFirst n degree angle) angle := by
    convert hraw using 1
    all_goals first
      | rfl
      | (simp; ring)
  apply hraw'.congr_deriv
  calc
    _ = Real.cos angle *
          (Real.sin angle ^ n * normalizedZonalAngularSecond n degree angle +
              (n : ℝ) * Real.sin angle ^ (n - 1) * Real.cos angle *
                normalizedZonalAngularFirst n degree angle +
              (degree : ℝ) * ((degree + n : ℕ) : ℝ) *
                Real.sin angle ^ n *
                  normalizedZonalAngularFunction n degree angle +
            ((((n + 1 : ℕ) : ℝ) -
                (degree : ℝ) * ((degree + n : ℕ) : ℝ)) *
              Real.sin angle ^ n *
                normalizedZonalAngularFunction n degree angle)) := by
          rw [pow_succ]
          push_cast
          ring
    _ = _ := by rw [hsturm, zero_add]; ring

theorem normalizedZonalAngular_half_integral_identity (n degree : ℕ) :
    (((n + 1 : ℕ) : ℝ) -
          (degree : ℝ) * ((degree + n : ℕ) : ℝ)) *
        (∫ angle : ℝ in (0 : ℝ)..Real.pi / 2,
          Real.cos angle * Real.sin angle ^ n *
            normalizedZonalAngularFunction n degree angle) =
      normalizedZonalAngularFunction n degree (Real.pi / 2) := by
  let integrand : ℝ → ℝ := fun angle =>
    (((n + 1 : ℕ) : ℝ) -
        (degree : ℝ) * ((degree + n : ℕ) : ℝ)) *
      (Real.cos angle * Real.sin angle ^ n *
        normalizedZonalAngularFunction n degree angle)
  have hZ : Continuous (normalizedZonalAngularFunction n degree) :=
    continuous_iff_continuousAt.mpr fun angle =>
      (hasDerivAt_normalizedZonalAngularFunction n degree angle).continuousAt
  have hFirst : Continuous (normalizedZonalAngularFirst n degree) :=
    continuous_iff_continuousAt.mpr fun angle =>
      (hasDerivAt_normalizedZonalAngularFirst n degree angle).continuousAt
  have hWronskian : Continuous (normalizedZonalAngularWronskian n degree) := by
    unfold normalizedZonalAngularWronskian
    fun_prop
  have hIntegrand : Continuous integrand := by
    dsimp only [integrand]
    fun_prop
  have hfundamental := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
    (show (0 : ℝ) ≤ Real.pi / 2 by positivity)
    hWronskian.continuousOn
    (fun angle hangle =>
      hasDerivAt_normalizedZonalAngularWronskian n degree hangle)
    (hIntegrand.intervalIntegrable 0 (Real.pi / 2))
  have hintegral : (∫ angle : ℝ in (0 : ℝ)..Real.pi / 2, integrand angle) =
      (((n + 1 : ℕ) : ℝ) -
          (degree : ℝ) * ((degree + n : ℕ) : ℝ)) *
        (∫ angle : ℝ in (0 : ℝ)..Real.pi / 2,
          Real.cos angle * Real.sin angle ^ n *
            normalizedZonalAngularFunction n degree angle) := by
    rw [intervalIntegral.integral_const_mul]
  rw [hintegral] at hfundamental
  simpa [integrand, normalizedZonalAngularWronskian] using hfundamental

theorem normalizedZonalAngular_half_integral_ne_zero
    (n degree : ℕ) (heven : Even degree) :
    (∫ angle : ℝ in (0 : ℝ)..Real.pi / 2,
      Real.cos angle * Real.sin angle ^ n *
        normalizedZonalAngularFunction n degree angle) ≠ 0 := by
  intro hzero
  have hidentity := normalizedZonalAngular_half_integral_identity n degree
  rw [hzero, mul_zero, normalizedZonalAngularFunction_pi_div_two] at hidentity
  exact normalizedZonalDropCoefficient_ne_zero_of_even n degree heven le_rfl
    hidentity.symm

theorem normalizedZonalAngularFunction_pi_sub
    (n degree : ℕ) (heven : Even degree) (angle : ℝ) :
    normalizedZonalAngularFunction n degree (Real.pi - angle) =
      normalizedZonalAngularFunction n degree angle := by
  rw [normalizedZonalAngularFunction, normalizedZonalAngularFunction]
  apply Finset.sum_congr rfl
  intro power hpower
  have hpowerLe : power ≤ degree := by
    rw [Finset.mem_range] at hpower
    omega
  by_cases hodd : Odd (degree - power)
  · rw [normalizedZonalDropCoefficient_odd_eq_zero n degree hodd]
    ring
  · have hevenDrop : Even (degree - power) := Nat.not_odd_iff_even.mp hodd
    have hevenPower : Even power :=
      ((Nat.even_sub hpowerLe).mp hevenDrop).mp heven
    rw [Real.cos_pi_sub, Real.sin_pi_sub, hevenPower.neg_pow]

theorem normalizedZonalAngular_absolute_integral_eq_two_mul_half
    (n degree : ℕ) (heven : Even degree) :
    (∫ angle : ℝ in Ioo 0 Real.pi,
      |Real.cos angle| * Real.sin angle ^ n *
        normalizedZonalAngularFunction n degree angle) =
      2 * (∫ angle : ℝ in (0 : ℝ)..Real.pi / 2,
        Real.cos angle * Real.sin angle ^ n *
          normalizedZonalAngularFunction n degree angle) := by
  let absoluteIntegrand : ℝ → ℝ := fun angle =>
    |Real.cos angle| * Real.sin angle ^ n *
      normalizedZonalAngularFunction n degree angle
  let halfIntegrand : ℝ → ℝ := fun angle =>
    Real.cos angle * Real.sin angle ^ n *
      normalizedZonalAngularFunction n degree angle
  have hZ : Continuous (normalizedZonalAngularFunction n degree) :=
    continuous_iff_continuousAt.mpr fun angle =>
      (hasDerivAt_normalizedZonalAngularFunction n degree angle).continuousAt
  have hAbsoluteContinuous : Continuous absoluteIntegrand := by
    dsimp only [absoluteIntegrand]
    fun_prop
  have hHalfContinuous : Continuous halfIntegrand := by
    dsimp only [halfIntegrand]
    fun_prop
  have hreflect (angle : ℝ) :
      absoluteIntegrand (Real.pi - angle) = absoluteIntegrand angle := by
    simp only [absoluteIntegrand, Real.cos_pi_sub, Real.sin_pi_sub, abs_neg,
      normalizedZonalAngularFunction_pi_sub n degree heven angle]
  have hhalf :
      (∫ angle : ℝ in (0 : ℝ)..Real.pi / 2, absoluteIntegrand angle) =
        ∫ angle : ℝ in (0 : ℝ)..Real.pi / 2, halfIntegrand angle := by
    apply intervalIntegral.integral_congr
    intro angle hangle
    rw [uIcc_of_le (show (0 : ℝ) ≤ Real.pi / 2 by positivity)] at hangle
    have hcos : 0 ≤ Real.cos angle :=
      Real.cos_nonneg_of_mem_Icc ⟨by nlinarith [hangle.1, Real.pi_pos], hangle.2⟩
    simp only [absoluteIntegrand, halfIntegrand, abs_of_nonneg hcos]
  have hsecond :
      (∫ angle : ℝ in Real.pi / 2..Real.pi, absoluteIntegrand angle) =
        ∫ angle : ℝ in (0 : ℝ)..Real.pi / 2, absoluteIntegrand angle := by
    calc
      _ = ∫ angle : ℝ in Real.pi / 2..Real.pi,
            absoluteIntegrand (Real.pi - angle) := by
          apply intervalIntegral.integral_congr
          intro angle _
          exact (hreflect angle).symm
      _ = ∫ angle : ℝ in Real.pi - Real.pi..Real.pi - Real.pi / 2,
            absoluteIntegrand angle :=
          intervalIntegral.integral_comp_sub_left absoluteIntegrand Real.pi
      _ = ∫ angle : ℝ in (0 : ℝ)..Real.pi / 2,
            absoluteIntegrand angle := by
          congr 1 <;> ring
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (hAbsoluteContinuous.intervalIntegrable (μ := volume) 0 (Real.pi / 2))
    (hAbsoluteContinuous.intervalIntegrable (μ := volume) (Real.pi / 2) Real.pi)
  have hinterval :
      (∫ angle : ℝ in (0 : ℝ)..Real.pi, absoluteIntegrand angle) =
        2 * ∫ angle : ℝ in (0 : ℝ)..Real.pi / 2, halfIntegrand angle := by
    rw [hsecond, hhalf] at hsplit
    nlinarith [hsplit]
  have hset := intervalIntegral.integral_of_le
    (μ := volume) (f := absoluteIntegrand) (show (0 : ℝ) ≤ Real.pi by positivity)
  rw [MeasureTheory.integral_Ioc_eq_integral_Ioo] at hset
  rw [show (∫ angle : ℝ in Ioo 0 Real.pi,
      |Real.cos angle| * Real.sin angle ^ n *
        normalizedZonalAngularFunction n degree angle) =
      ∫ angle : ℝ in Ioo 0 Real.pi, absoluteIntegrand angle by rfl,
    ← hset, hinterval]

theorem normalizedZonalAngular_absolute_integral_ne_zero
    (n degree : ℕ) (heven : Even degree) :
    (∫ angle : ℝ in Ioo 0 Real.pi,
      |Real.cos angle| * Real.sin angle ^ n *
        normalizedZonalAngularFunction n degree angle) ≠ 0 := by
  rw [normalizedZonalAngular_absolute_integral_eq_two_mul_half n degree heven]
  exact mul_ne_zero (by norm_num)
    (normalizedZonalAngular_half_integral_ne_zero n degree heven)

theorem harmonicCosineMultiplier_denominator_ne_zero_of_even
    (n degree : ℕ) (heven : Even degree) :
    (((n + 1 : ℕ) : ℝ) -
      (degree : ℝ) * ((degree + n : ℕ) : ℝ)) ≠ 0 := by
  by_cases hzero : degree = 0
  · subst degree
    norm_num
    positivity
  · have hdegree : 2 ≤ degree := by
      rcases heven with ⟨half, hhalf⟩
      omega
    have hmul : 2 * (2 + n) ≤ degree * (degree + n) :=
      Nat.mul_le_mul hdegree (Nat.add_le_add_right hdegree n)
    have hlt : n + 1 < degree * (degree + n) := by omega
    apply sub_ne_zero.mpr
    exact ne_of_lt (by exact_mod_cast hlt)

theorem harmonicCosineMultiplier_eq_coefficient_div_eigenvalue_gap
    (n degree : ℕ) (heven : Even degree) :
    harmonicCosineMultiplier n degree =
      (sphereSurfaceMeasure (n + 1)).real Set.univ *
        (2 * normalizedZonalDropCoefficient n degree degree /
          (((n + 1 : ℕ) : ℝ) -
            (degree : ℝ) * ((degree + n : ℕ) : ℝ))) := by
  have hdenominator :=
    harmonicCosineMultiplier_denominator_ne_zero_of_even n degree heven
  have hidentity := normalizedZonalAngular_half_integral_identity n degree
  rw [normalizedZonalAngularFunction_pi_div_two] at hidentity
  have hhalf :
      (∫ angle : ℝ in (0 : ℝ)..Real.pi / 2,
        Real.cos angle * Real.sin angle ^ n *
          normalizedZonalAngularFunction n degree angle) =
        normalizedZonalDropCoefficient n degree degree /
          (((n + 1 : ℕ) : ℝ) -
            (degree : ℝ) * ((degree + n : ℕ) : ℝ)) := by
    apply (eq_div_iff hdenominator).2
    calc
      _ = (((n + 1 : ℕ) : ℝ) -
              (degree : ℝ) * ((degree + n : ℕ) : ℝ)) *
            (∫ angle : ℝ in (0 : ℝ)..Real.pi / 2,
              Real.cos angle * Real.sin angle ^ n *
                normalizedZonalAngularFunction n degree angle) := by ring
      _ = _ := hidentity
  rw [harmonicCosineMultiplier,
    normalizedZonalAngular_absolute_integral_eq_two_mul_half n degree heven,
    hhalf]
  ring

theorem sphereSurfaceMeasure_real_univ_ne_zero (ambient : ℕ)
    (hambient : 0 < ambient) :
    (sphereSurfaceMeasure ambient).real Set.univ ≠ 0 := by
  letI : Nonempty (Fin ambient) := Fin.pos_iff_nonempty.mp hambient
  letI : IsFiniteMeasure (sphereSurfaceMeasure ambient) := by
    unfold sphereSurfaceMeasure
    infer_instance
  letI : NeZero (sphereSurfaceMeasure ambient) := ⟨by
    unfold sphereSurfaceMeasure
    exact MeasureTheory.Measure.toSphere_ne_zero volume⟩
  exact MeasureTheory.measureReal_univ_ne_zero

theorem harmonicCosineMultiplier_ne_zero_of_even
    (n degree : ℕ) (heven : Even degree) :
    harmonicCosineMultiplier n degree ≠ 0 := by
  rw [harmonicCosineMultiplier]
  exact mul_ne_zero (sphereSurfaceMeasure_real_univ_ne_zero (n + 1) (by omega))
    (normalizedZonalAngular_absolute_integral_ne_zero n degree heven)

noncomputable def sphereSurfaceMass (d : ℕ) : ℝ :=
  (sphereSurfaceMeasure d).real Set.univ

noncomputable def evenCosineMultiplier (d halfDegree : ℕ) : ℝ :=
  harmonicCosineMultiplier (d - 1) (2 * halfDegree)

theorem sphereSurfaceMass_pos (d : ℕ) (hpositive : 0 < d) :
    0 < sphereSurfaceMass d := by
  exact lt_of_le_of_ne MeasureTheory.measureReal_nonneg
    (sphereSurfaceMeasure_real_univ_ne_zero d hpositive).symm

theorem evenCosineMultiplier_ne_zero
    (d halfDegree : ℕ) (_hpositive : 0 < d) :
    evenCosineMultiplier d halfDegree ≠ 0 := by
  exact harmonicCosineMultiplier_ne_zero_of_even (d - 1) (2 * halfDegree)
    (even_two_mul halfDegree)

theorem evenCosineMultiplier_zero
    (d : ℕ) (hpositive : 0 < d) :
    evenCosineMultiplier d 0 = 2 * sphereSurfaceMass d / d := by
  rcases d with _ | d
  · omega
  · change harmonicCosineMultiplier d 0 = _
    rw [harmonicCosineMultiplier_eq_coefficient_div_eigenvalue_gap d 0
      (even_two_mul 0)]
    simp only [sphereSurfaceMass, normalizedZonalDropCoefficient_zero,
      Nat.cast_add, Nat.cast_one, Nat.cast_zero, zero_mul, sub_zero]
    ring

theorem normalizedZonalDropCoefficient_two (n : ℕ) :
    normalizedZonalDropCoefficient n 2 2 = -1 / ((n + 1 : ℕ) : ℝ) := by
  rw [show 2 = 0 + 2 by omega, normalizedZonalDropCoefficient_add_two]
  norm_num
  field_simp
  ring

theorem normalizedZonalDropCoefficient_degree_add_two
    (n degree drop : ℕ) (hdrop : drop ≤ degree) :
    normalizedZonalDropCoefficient n (degree + 2) drop =
      ((((degree + 2) * (degree + 1) : ℕ) : ℝ) /
          (((degree - drop + 2) * (degree - drop + 1) : ℕ) : ℝ)) *
        normalizedZonalDropCoefficient n degree drop := by
  induction drop using Nat.twoStepInduction with
  | zero =>
      simp only [normalizedZonalDropCoefficient_zero, Nat.sub_zero]
      have hdenominator :
          ((((degree + 2) * (degree + 1) : ℕ) : ℝ)) ≠ 0 := by
        exact Nat.cast_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
      field_simp [hdenominator]
  | one =>
      simp
  | more drop induction _ =>
      have hdropLe : drop ≤ degree := by omega
      rw [normalizedZonalDropCoefficient_add_two,
        normalizedZonalDropCoefficient_add_two, induction hdropLe]
      have hfirst : degree + 2 - (drop + 2) = degree - drop := by omega
      have hsecond : degree - (drop + 2) + 2 = degree - drop := by omega
      have hthird : degree - (drop + 2) + 1 = degree - drop - 1 := by omega
      rw [hfirst, hsecond, hthird]
      have hdegreeDrop : 2 ≤ degree - drop := by omega
      have hcoefficientDenominator :
          ((((drop + 2) * (drop + 2 + n - 1) : ℕ) : ℝ)) ≠ 0 := by
        exact Nat.cast_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
      have hscaleDenominator :
          ((((degree - drop + 2) * (degree - drop + 1) : ℕ) : ℝ)) ≠ 0 := by
        exact Nat.cast_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
      have hnextScaleDenominator :
          ((((degree - drop) * (degree - drop - 1) : ℕ) : ℝ)) ≠ 0 := by
        exact Nat.cast_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
      field_simp [hcoefficientDenominator, hscaleDenominator,
        hnextScaleDenominator]

theorem normalizedZonalDropCoefficient_diagonal_add_two
    (n degree : ℕ) :
    normalizedZonalDropCoefficient n (degree + 2) (degree + 2) =
      -(((degree + 1 : ℕ) : ℝ) /
          ((degree + n + 1 : ℕ) : ℝ)) *
        normalizedZonalDropCoefficient n degree degree := by
  rw [normalizedZonalDropCoefficient_add_two,
    normalizedZonalDropCoefficient_degree_add_two n degree degree le_rfl]
  have hfirst : degree + 2 - (degree + 2) + 2 = 2 := by omega
  have hsecond : degree + 2 - (degree + 2) + 1 = 1 := by omega
  have hthird : degree - degree + 2 = 2 := by omega
  have hfourth : degree - degree + 1 = 1 := by omega
  have hfifth : degree + 2 + n - 1 = degree + n + 1 := by omega
  rw [hfirst, hsecond, hthird, hfourth, hfifth]
  norm_num
  have hdenominator : ((degree + n + 1 : ℕ) : ℝ) ≠ 0 := by
    exact Nat.cast_ne_zero.mpr (by omega)
  field_simp [hdenominator]

theorem evenCosineMultiplier_one
    (d : ℕ) (hpositive : 0 < d) :
    evenCosineMultiplier d 1 = evenCosineMultiplier d 0 / (d + 2) := by
  rcases d with _ | d
  · omega
  · rw [evenCosineMultiplier_zero (d + 1) (by omega)]
    change harmonicCosineMultiplier d 2 = _
    rw [harmonicCosineMultiplier_eq_coefficient_div_eigenvalue_gap d 2
      (even_two_mul 1), normalizedZonalDropCoefficient_two]
    simp only [sphereSurfaceMass, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]
    have hfirst : (d : ℝ) + 1 ≠ 0 := by positivity
    have hsecond : (d : ℝ) + 3 ≠ 0 := by positivity
    have hthird : -3 - (d : ℝ) ≠ 0 := by nlinarith
    rw [show (d : ℝ) + 1 - 2 * (2 + (d : ℝ)) = -3 - (d : ℝ) by ring,
      show (d : ℝ) + 1 + 2 = (d : ℝ) + 3 by ring]
    field_simp [hfirst, hsecond, hthird]
    ring

theorem harmonicCosineMultiplier_add_two
    (n degree : ℕ) (heven : Even degree) (hdegree : 2 ≤ degree) :
    harmonicCosineMultiplier n (degree + 2) =
      -(((degree - 1 : ℕ) : ℝ) /
          ((degree + n + 3 : ℕ) : ℝ)) *
        harmonicCosineMultiplier n degree := by
  rw [harmonicCosineMultiplier_eq_coefficient_div_eigenvalue_gap n
      (degree + 2) (heven.add (even_two_mul 1)),
    harmonicCosineMultiplier_eq_coefficient_div_eigenvalue_gap n degree heven,
    normalizedZonalDropCoefficient_diagonal_add_two]
  have hgap :
      (((n + 1 : ℕ) : ℝ) -
          (degree : ℝ) * ((degree + n : ℕ) : ℝ)) =
        -(((degree - 1 : ℕ) : ℝ) *
          ((degree + n + 1 : ℕ) : ℝ)) := by
    push_cast [Nat.cast_sub (by omega : 1 ≤ degree)]
    ring
  have hgapAddTwo :
      (((n + 1 : ℕ) : ℝ) -
          ((degree + 2 : ℕ) : ℝ) *
            ((degree + 2 + n : ℕ) : ℝ)) =
        -(((degree + 1 : ℕ) : ℝ) *
          ((degree + n + 3 : ℕ) : ℝ)) := by
    push_cast
    ring
  rw [hgap, hgapAddTwo]
  have hdegreeSubOne : ((degree - 1 : ℕ) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (by omega)
  have hdegreeAddOne : ((degree + 1 : ℕ) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (by omega)
  have hdegreeNAddOne : ((degree + n + 1 : ℕ) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (by omega)
  have hdegreeNAddThree : ((degree + n + 3 : ℕ) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (by omega)
  field_simp [hdegreeSubOne, hdegreeAddOne, hdegreeNAddOne,
    hdegreeNAddThree]

theorem evenCosineMultiplier_succ
    (d halfDegree : ℕ) (hpositive : 0 < d) (hhalfDegree : 1 ≤ halfDegree) :
    evenCosineMultiplier d (halfDegree + 1) =
      -(((2 * halfDegree - 1 : ℕ) : ℝ) /
          ((d + 2 * halfDegree + 2 : ℕ) : ℝ)) *
        evenCosineMultiplier d halfDegree := by
  rcases d with _ | d
  · omega
  · simp only [evenCosineMultiplier, Nat.add_sub_cancel]
    rw [show 2 * (halfDegree + 1) = 2 * halfDegree + 2 by omega,
      harmonicCosineMultiplier_add_two d (2 * halfDegree)
        (even_two_mul halfDegree) (by omega)]
    push_cast
    ring

theorem sphereCosineOperator_harmonic_apply_pole
    {n degree : ℕ} {polynomial : SphereCoordinateMvPolynomial (n + 2)}
    (hpolynomial : polynomial ∈
      harmonicHomogeneousPolynomialSpace (n + 2) degree) :
    sphereCosineOperator (n + 2)
        (sphereCoordinatePolynomialRestrictionUnbounded (n + 2) polynomial)
        (unitSpherePole (n + 1)) =
      harmonicCosineMultiplier n degree *
        MvPolynomial.eval (unitSpherePole (n + 1)).1 polynomial := by
  let sphereFunction := sphereCoordinatePolynomialRestrictionUnbounded
    (n + 2) polynomial
  let weightedSphereFunction : C(UnitSphere (n + 2), ℝ) :=
    ⟨fun direction =>
      |inner ℝ (unitSpherePole (n + 1)).1 direction.1| *
        sphereFunction direction, by fun_prop⟩
  rw [sphereCosineOperator_apply]
  change (∫ direction : UnitSphere (n + 2),
      weightedSphereFunction direction ∂sphereSurfaceMeasure (n + 2)) = _
  rw [integral_sphereSurfaceMeasure_pole n weightedSphereFunction]
  have hpoleInner (angle : ℝ) (direction : UnitSphere (n + 1)) :
      inner ℝ (unitSpherePole (n + 1)).1
        (poleAngularSpherePoint (n + 1) angle direction).1 =
          Real.cos angle := by
    rw [unitSpherePole_coe, EuclideanSpace.inner_single_left]
    simp [poleAngularSpherePoint, poleAngularVector]
  change (∫ angle : ℝ in Ioo 0 Real.pi,
      Real.sin angle ^ n *
        ∫ direction : UnitSphere (n + 1),
          |inner ℝ (unitSpherePole (n + 1)).1
            (poleAngularSpherePoint (n + 1) angle direction).1| *
              MvPolynomial.eval
                (poleAngularSpherePoint (n + 1) angle direction).1 polynomial
          ∂sphereSurfaceMeasure (n + 1)) = _
  calc
    _ = ∫ angle : ℝ in Ioo 0 Real.pi,
        Real.sin angle ^ n * |Real.cos angle| *
          (∫ direction : UnitSphere (n + 1),
            MvPolynomial.eval
              (poleAngularSpherePoint (n + 1) angle direction).1 polynomial
            ∂sphereSurfaceMeasure (n + 1)) := by
      apply integral_congr_ae
      filter_upwards with angle
      simp_rw [hpoleInner]
      rw [integral_const_mul]
      ring
    _ = ∫ angle : ℝ in Ioo 0 Real.pi,
        Real.sin angle ^ n * |Real.cos angle| *
          ((sphereSurfaceMeasure (n + 1)).real Set.univ *
            MvPolynomial.eval (unitSpherePole (n + 1)).1 polynomial *
              normalizedZonalAngularFunction n degree angle) := by
      apply integral_congr_ae
      filter_upwards with angle
      rw [integral_equator_harmonic_eq_normalizedZonalAngularFunction
        hpolynomial]
    _ = harmonicCosineMultiplier n degree *
        MvPolynomial.eval (unitSpherePole (n + 1)).1 polynomial := by
      rw [harmonicCosineMultiplier, ← integral_const_mul, ← integral_mul_const]
      apply integral_congr_ae
      filter_upwards with angle
      ring

theorem sphereCosineOperator_harmonic_apply
    {n degree : ℕ} {polynomial : SphereCoordinateMvPolynomial (n + 2)}
    (hpolynomial : polynomial ∈
      harmonicHomogeneousPolynomialSpace (n + 2) degree)
    (direction : UnitSphere (n + 2)) :
    sphereCosineOperator (n + 2)
        (sphereCoordinatePolynomialRestrictionUnbounded (n + 2) polynomial)
        direction =
      harmonicCosineMultiplier n degree *
        MvPolynomial.eval direction.1 polynomial := by
  let rotation := sphereOrthogonalSection direction
  let rotated := orthogonalPolynomialSubstitution rotation⁻¹ polynomial
  have hrotated : rotated ∈
      harmonicHomogeneousPolynomialSpace (n + 2) degree :=
    orthogonalPolynomialSubstitution_mem_harmonic rotation⁻¹ hpolynomial
  have hpole := sphereCosineOperator_harmonic_apply_pole hrotated
  have hpullback :
      sphereCoordinatePolynomialRestrictionUnbounded (n + 2) rotated =
        sphereOrthogonalPullback rotation⁻¹
          (sphereCoordinatePolynomialRestrictionUnbounded (n + 2) polynomial) := by
    apply ContinuousMap.ext
    intro otherDirection
    exact eval_orthogonalPolynomialSubstitution
      rotation⁻¹ polynomial otherDirection.1
  rw [hpullback] at hpole
  have hequivariant := congrArg
    (fun function : C(UnitSphere (n + 2), ℝ) =>
      function (unitSpherePole (n + 1)))
    (sphereCosineOperator_orthogonalEquivariant rotation⁻¹
      (sphereCoordinatePolynomialRestrictionUnbounded (n + 2) polynomial))
  rw [hequivariant] at hpole
  change sphereCosineOperator (n + 2)
      (sphereCoordinatePolynomialRestrictionUnbounded (n + 2) polynomial)
      (orthogonalSphereAction rotation⁻¹ (unitSpherePole (n + 1))) = _ at hpole
  rw [orthogonalSphereAction_inv_pole_eq_dualSphereOrbit,
    dualSphereOrbit_section] at hpole
  have hrotatedPole :
      MvPolynomial.eval (unitSpherePole (n + 1)).1 rotated =
        MvPolynomial.eval direction.1 polynomial := by
    rw [eval_orthogonalPolynomialSubstitution]
    change MvPolynomial.eval
      (orthogonalSphereAction rotation⁻¹ (unitSpherePole (n + 1))).1 polynomial = _
    rw [orthogonalSphereAction_inv_pole_eq_dualSphereOrbit,
      dualSphereOrbit_section]
  rw [hrotatedPole] at hpole
  exact hpole

theorem sphereCosineOperator_harmonic
    {n degree : ℕ} {polynomial : SphereCoordinateMvPolynomial (n + 2)}
    (hpolynomial : polynomial ∈
      harmonicHomogeneousPolynomialSpace (n + 2) degree) :
    sphereCosineOperator (n + 2)
        (sphereCoordinatePolynomialRestrictionUnbounded (n + 2) polynomial) =
      harmonicCosineMultiplier n degree •
        sphereCoordinatePolynomialRestrictionUnbounded (n + 2) polynomial := by
  apply ContinuousMap.ext
  intro direction
  exact sphereCosineOperator_harmonic_apply hpolynomial direction

theorem sphereCosineOperator_eq_smul_of_mem_harmonic
    {n degree : ℕ} {function : C(UnitSphere (n + 2), ℝ)}
    (hfunction : function ∈ harmonicSphereFunctionSpace (n + 2) degree) :
    sphereCosineOperator (n + 2) function =
      harmonicCosineMultiplier n degree • function := by
  rcases hfunction with ⟨polynomial, rfl⟩
  exact sphereCosineOperator_harmonic polynomial.2

theorem sphereCosineOperator_eq_evenCosineMultiplier_smul_of_mem_harmonic
    {d halfDegree : ℕ} (hpositive : 0 < d)
    {function : C(UnitSphere (d + 1), ℝ)}
    (hfunction : function ∈
      harmonicSphereFunctionSpace (d + 1) (2 * halfDegree)) :
    sphereCosineOperator (d + 1) function =
      evenCosineMultiplier d halfDegree • function := by
  rcases d with _ | d
  · omega
  · simpa [evenCosineMultiplier] using
      (sphereCosineOperator_eq_smul_of_mem_harmonic
        (n := d) (degree := 2 * halfDegree) hfunction)

theorem sphereCosineOperator_mem_evenHarmonic
    (n cutoff : ℕ) {function : C(UnitSphere (n + 2), ℝ)}
    (hfunction : function ∈ evenHarmonicSphereFunctionSpace (n + 2) cutoff) :
    sphereCosineOperator (n + 2) function ∈
      evenHarmonicSphereFunctionSpace (n + 2) cutoff := by
  rw [evenHarmonicSphereFunctionSpace] at hfunction
  refine Submodule.iSup_induction
    (motive := fun function => sphereCosineOperator (n + 2) function ∈
      evenHarmonicSphereFunctionSpace (n + 2) cutoff)
    _
    hfunction ?_ ?_ ?_
  · intro degree harmonic hharmonic
    rw [sphereCosineOperator_eq_smul_of_mem_harmonic hharmonic]
    rw [evenHarmonicSphereFunctionSpace]
    exact Submodule.mem_iSup_of_mem degree
      ((harmonicSphereFunctionSpace (n + 2) degree.1).smul_mem _ hharmonic)
  · rw [map_zero]
    exact zero_mem _
  · intro first second hfirst hsecond
    rw [map_add]
    exact add_mem hfirst hsecond

theorem sphereCosineOperator_exists_preimage_in_evenHarmonic
    (n cutoff : ℕ) {function : C(UnitSphere (n + 2), ℝ)}
    (hfunction : function ∈ evenHarmonicSphereFunctionSpace (n + 2) cutoff) :
    ∃ preimage : C(UnitSphere (n + 2), ℝ),
      preimage ∈ evenHarmonicSphereFunctionSpace (n + 2) cutoff ∧
        sphereCosineOperator (n + 2) preimage = function := by
  rw [evenHarmonicSphereFunctionSpace] at hfunction
  refine Submodule.iSup_induction
    (motive := fun function =>
      ∃ preimage : C(UnitSphere (n + 2), ℝ),
        preimage ∈ evenHarmonicSphereFunctionSpace (n + 2) cutoff ∧
          sphereCosineOperator (n + 2) preimage = function)
    _
    hfunction ?_ ?_ ?_
  · intro degree harmonic hharmonic
    let multiplier := harmonicCosineMultiplier n degree.1
    have hmultiplier : multiplier ≠ 0 :=
      harmonicCosineMultiplier_ne_zero_of_even n degree.1 degree.2.2
    have hpreimage : multiplier⁻¹ • harmonic ∈
        evenHarmonicSphereFunctionSpace (n + 2) cutoff := by
      rw [evenHarmonicSphereFunctionSpace]
      exact Submodule.mem_iSup_of_mem degree
        ((harmonicSphereFunctionSpace (n + 2) degree.1).smul_mem _ hharmonic)
    refine ⟨multiplier⁻¹ • harmonic, hpreimage, ?_⟩
    rw [map_smul, sphereCosineOperator_eq_smul_of_mem_harmonic hharmonic,
      ← mul_smul, inv_mul_cancel₀ hmultiplier, one_smul]
  · refine ⟨0, zero_mem _, ?_⟩
    rw [map_zero]
  · intro first second hfirst hsecond
    rcases hfirst with ⟨firstPreimage, hfirstPreimage, hfirstImage⟩
    rcases hsecond with ⟨secondPreimage, hsecondPreimage, hsecondImage⟩
    refine ⟨firstPreimage + secondPreimage,
      add_mem hfirstPreimage hsecondPreimage, ?_⟩
    rw [map_add, hfirstImage, hsecondImage]

theorem sphereCosineOperator_mem_finiteDegreeEven_sameCutoff
    (n cutoff : ℕ) {function : C(UnitSphere (n + 2), ℝ)}
    (hfunction : function ∈
      finiteDegreeEvenSphereCoordinatePolynomialSpace (n + 2) cutoff) :
    sphereCosineOperator (n + 2) function ∈
      finiteDegreeEvenSphereCoordinatePolynomialSpace (n + 2) cutoff := by
  rw [finiteDegreeEvenSphereCoordinatePolynomialSpace_eq_evenHarmonic
    (n + 2) cutoff (by omega)] at hfunction ⊢
  exact sphereCosineOperator_mem_evenHarmonic n cutoff hfunction

noncomputable def finiteDegreeEvenSphereCosineEndomorphism
    (n cutoff : ℕ) :
    Module.End ℝ
      (finiteDegreeEvenSphereCoordinatePolynomialSpace (n + 2) cutoff) where
  toFun function :=
    ⟨sphereCosineOperator (n + 2) function.1,
      sphereCosineOperator_mem_finiteDegreeEven_sameCutoff n cutoff function.2⟩
  map_add' first second := by
    apply Subtype.ext
    exact map_add (sphereCosineOperator (n + 2)) first.1 second.1
  map_smul' scalar function := by
    apply Subtype.ext
    exact map_smul (sphereCosineOperator (n + 2)) scalar function.1

@[simp] theorem finiteDegreeEvenSphereCosineEndomorphism_apply
    (n cutoff : ℕ)
    (function : finiteDegreeEvenSphereCoordinatePolynomialSpace (n + 2) cutoff) :
    ((finiteDegreeEvenSphereCosineEndomorphism n cutoff function :
      finiteDegreeEvenSphereCoordinatePolynomialSpace (n + 2) cutoff) :
        C(UnitSphere (n + 2), ℝ)) =
      sphereCosineOperator (n + 2) function.1 :=
  rfl

theorem finiteDegreeEvenSphereCosineEndomorphism_surjective
    (n cutoff : ℕ) :
    Function.Surjective (finiteDegreeEvenSphereCosineEndomorphism n cutoff) := by
  intro function
  have hfunction : function.1 ∈
      evenHarmonicSphereFunctionSpace (n + 2) cutoff := by
    rw [← finiteDegreeEvenSphereCoordinatePolynomialSpace_eq_evenHarmonic
      (n + 2) cutoff (by omega)]
    exact function.2
  rcases sphereCosineOperator_exists_preimage_in_evenHarmonic n cutoff hfunction with
    ⟨preimage, hpreimage, himage⟩
  have hpreimageFinite : preimage ∈
      finiteDegreeEvenSphereCoordinatePolynomialSpace (n + 2) cutoff := by
    rw [finiteDegreeEvenSphereCoordinatePolynomialSpace_eq_evenHarmonic
      (n + 2) cutoff (by omega)]
    exact hpreimage
  refine ⟨⟨preimage, hpreimageFinite⟩, ?_⟩
  apply Subtype.ext
  exact himage

noncomputable def finiteDegreeEvenSphereCosineEquiv (n cutoff : ℕ) :
    finiteDegreeEvenSphereCoordinatePolynomialSpace (n + 2) cutoff ≃ₗ[ℝ]
      finiteDegreeEvenSphereCoordinatePolynomialSpace (n + 2) cutoff :=
  LinearEquiv.ofBijective (finiteDegreeEvenSphereCosineEndomorphism n cutoff)
    ⟨LinearMap.injective_iff_surjective.mpr
        (finiteDegreeEvenSphereCosineEndomorphism_surjective n cutoff),
      finiteDegreeEvenSphereCosineEndomorphism_surjective n cutoff⟩

noncomputable def finiteDegreeEvenSphereCosineInverse (n cutoff : ℕ) :
    Module.End ℝ
      (finiteDegreeEvenSphereCoordinatePolynomialSpace (n + 2) cutoff) :=
  (finiteDegreeEvenSphereCosineEquiv n cutoff).symm.toLinearMap

theorem finiteDegreeEvenSphereCosineEndomorphism_inverse_apply
    (n cutoff : ℕ)
    (function : finiteDegreeEvenSphereCoordinatePolynomialSpace (n + 2) cutoff) :
    finiteDegreeEvenSphereCosineEndomorphism n cutoff
        (finiteDegreeEvenSphereCosineInverse n cutoff function) = function :=
  (finiteDegreeEvenSphereCosineEquiv n cutoff).apply_symm_apply function

theorem finiteDegreeEvenSphereCosineInverse_endomorphism_apply
    (n cutoff : ℕ)
    (function : finiteDegreeEvenSphereCoordinatePolynomialSpace (n + 2) cutoff) :
    finiteDegreeEvenSphereCosineInverse n cutoff
        (finiteDegreeEvenSphereCosineEndomorphism n cutoff function) = function :=
  (finiteDegreeEvenSphereCosineEquiv n cutoff).symm_apply_apply function

end

end Submission
