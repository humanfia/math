import Mathlib
import Submission.OrbitUnknottingFourierPerturbation

/-!
# Explicit bad-locus maps for the Fourier unknotting perturbation

For a smooth path `H(s,u)` of period-one curves, a Fourier parameter fails
injectivity at an interior time precisely when it solves one secant equation.
It fails immersion when it solves one tangent equation.  This file writes both
solution sets as ranges of globally smooth maps.

The two apparently singular variables are removed without adding dimensions:
`Real.sigmoid` parametrizes both the open time interval and the nonzero circle
gap.  Consequently the common bad-domain has dimension `dim(E)+3`, whereas
the two-vector parameter space has dimension `2*dim(E)`.  In ambient dimension
at least four this is the strict inequality needed by
`FiniteSmoothRangeAvoidance`.
-/

set_option autoImplicit false

noncomputable section

open Set Function
open scoped Topology ContDiff RealInnerProductSpace

namespace Submission
namespace OrbitUnknottingFourier

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Three real variables (time, phase, nonzero gap) and one free target vector
parametrize both the secant and tangent bad loci. -/
abbrev BadDomain (E : Type*) := ((ℝ × ℝ) × ℝ) × E

def badTime (q : BadDomain E) : ℝ := Real.sigmoid q.1.1.1
def badPhase (q : BadDomain E) : ℝ := q.1.1.2
def badGap (q : BadDomain E) : ℝ := Real.sigmoid q.1.2
def badFree (q : BadDomain E) : E := q.2

theorem badTime_pos (q : BadDomain E) : 0 < badTime q :=
  Real.sigmoid_pos _

theorem badTime_lt_one (q : BadDomain E) : badTime q < 1 :=
  Real.sigmoid_lt_one _

theorem badGap_pos (q : BadDomain E) : 0 < badGap q :=
  Real.sigmoid_pos _

theorem badGap_lt_one (q : BadDomain E) : badGap q < 1 :=
  Real.sigmoid_lt_one _

theorem endpointWeight_badTime_ne_zero (q : BadDomain E) :
    endpointWeight (badTime q) ≠ 0 := by
  apply mul_ne_zero
  · exact (badTime_pos q).ne'
  · exact (sub_pos.mpr (badTime_lt_one q)).ne'

theorem exists_badTime_eq {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) :
    ∃ t : ℝ, Real.sigmoid t = s := by
  rw [← Set.mem_range]
  rw [Real.range_sigmoid]
  exact ⟨hs0, hs1⟩

theorem exists_badGap_eq {d : ℝ} (hd0 : 0 < d) (hd1 : d < 1) :
    ∃ t : ℝ, Real.sigmoid t = d :=
  exists_badTime_eq hd0 hd1

/-- A scalar pair's squared Euclidean length. -/
def pairSq (d : ℝ × ℝ) : ℝ := d.1 ^ 2 + d.2 ^ 2

theorem pairSq_pos {d : ℝ × ℝ} (hd : d ≠ 0) : 0 < pairSq d := by
  have hcoord : d.1 ≠ 0 ∨ d.2 ≠ 0 := by
    by_contra h
    push_neg at h
    exact hd (Prod.ext h.1 h.2)
  rcases hcoord with h₁ | h₂
  · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero h₁) (sq_nonneg d.2)
  · exact add_pos_of_nonneg_of_pos (sq_nonneg d.1) (sq_pos_of_ne_zero h₂)

/-- Solve `d₁ a + d₂ b = y`, retaining the orthogonal free coordinate `w`.
This symmetric formula avoids choosing one of two coordinate charts. -/
def solvePair (d : ℝ × ℝ) (y w : E) : Parameter E :=
  ((pairSq d)⁻¹ • (d.1 • y - d.2 • w),
    (pairSq d)⁻¹ • (d.2 • y + d.1 • w))

theorem pairCombination_solvePair {d : ℝ × ℝ} (hd : d ≠ 0)
    (y w : E) : pairCombination d (solvePair d y w) = y := by
  have hr : pairSq d ≠ 0 := (pairSq_pos hd).ne'
  unfold pairCombination solvePair
  have hscalar : (pairSq d)⁻¹ * pairSq d = 1 := inv_mul_cancel₀ hr
  have hscalar' : d.1 ^ 2 * (pairSq d)⁻¹ +
      d.2 ^ 2 * (pairSq d)⁻¹ = 1 := by
    rw [← add_mul, mul_comm]
    exact hscalar
  rw [smul_smul, smul_smul]
  unfold pairSq at hscalar hscalar' ⊢
  linear_combination (norm := module) hscalar' • y

/-- The orthogonal coordinate which recovers an already supplied solution. -/
def freeCoordinate (d : ℝ × ℝ) (p : Parameter E) : E :=
  -d.2 • p.1 + d.1 • p.2

theorem solvePair_eq_of_pairCombination_eq {d : ℝ × ℝ} (hd : d ≠ 0)
    (p : Parameter E) (y : E) (hp : pairCombination d p = y) :
    solvePair d y (freeCoordinate d p) = p := by
  have hr : pairSq d ≠ 0 := (pairSq_pos hd).ne'
  apply Prod.ext
  · dsimp [solvePair, freeCoordinate]
    rw [← hp]
    unfold pairCombination pairSq
    have hscalar : (d.1 ^ 2 + d.2 ^ 2)⁻¹ *
        (d.1 ^ 2 + d.2 ^ 2) = 1 := inv_mul_cancel₀ hr
    have hscalar' : d.1 ^ 2 * (d.1 ^ 2 + d.2 ^ 2)⁻¹ +
        d.2 ^ 2 * (d.1 ^ 2 + d.2 ^ 2)⁻¹ = 1 := by
      rw [← add_mul, mul_comm]
      exact hscalar
    linear_combination (norm := module) hscalar' • p.1
  · dsimp [solvePair, freeCoordinate]
    rw [← hp]
    unfold pairCombination pairSq
    have hscalar : (d.1 ^ 2 + d.2 ^ 2)⁻¹ *
        (d.1 ^ 2 + d.2 ^ 2) = 1 := inv_mul_cancel₀ hr
    have hscalar' : d.1 ^ 2 * (d.1 ^ 2 + d.2 ^ 2)⁻¹ +
        d.2 ^ 2 * (d.1 ^ 2 + d.2 ^ 2)⁻¹ = 1 := by
      rw [← add_mul, mul_comm]
      exact hscalar
    linear_combination (norm := module) hscalar' • p.2

/-- The circle secant selected by the sigmoid phase-gap chart. -/
def secantCoefficient (q : BadDomain E) : ℝ × ℝ :=
  circleLift (badPhase q) - circleLift (badPhase q + badGap q)

theorem badGap_coe_ne_zero (q : BadDomain E) :
    (badGap q : AddCircle (1 : ℝ)) ≠ 0 := by
  intro hzero
  have hmem : badGap q ∈ Set.Ico (0 : ℝ) 1 :=
    ⟨(badGap_pos q).le, badGap_lt_one q⟩
  have := (AddCircle.coe_eq_zero_iff_of_mem_Ico hmem).mp hzero
  exact (badGap_pos q).ne' this

theorem badPhase_ne_add_badGap (q : BadDomain E) :
    (badPhase q : AddCircle (1 : ℝ)) ≠
      (badPhase q + badGap q : ℝ) := by
  intro h
  rw [AddCircle.coe_add] at h
  have hz : (badGap q : AddCircle (1 : ℝ)) = 0 := by
    have h' : (badPhase q : AddCircle (1 : ℝ)) + 0 =
        (badPhase q : AddCircle (1 : ℝ)) + (badGap q : AddCircle (1 : ℝ)) := by
      simpa using h
    exact (add_left_cancel h').symm
  exact badGap_coe_ne_zero q hz

theorem secantCoefficient_ne_zero (q : BadDomain E) :
    secantCoefficient q ≠ 0 :=
  circleLift_sub_ne_zero (badPhase_ne_add_badGap q)

/-- Right-hand side of the interior secant equation. -/
def secantRhs (H : ℝ → ℝ → E) (q : BadDomain E) : E :=
  -(endpointWeight (badTime q))⁻¹ •
    (H (badTime q) (badPhase q) -
      H (badTime q) (badPhase q + badGap q))

/-- A globally defined parametrization of all interior secant failures. -/
def secantBadMap (H : ℝ → ℝ → E) (q : BadDomain E) : Parameter E :=
  solvePair (secantCoefficient q) (secantRhs H q) (badFree q)

/-- Right-hand side of the interior tangent equation.  `K(s,u)` is the
unscaled phase derivative of the base track. -/
def tangentRhs (K : ℝ → ℝ → E) (q : BadDomain E) : E :=
  -((endpointWeight (badTime q) * (2 * Real.pi))⁻¹) •
    K (badTime q) (badPhase q)

/-- A globally defined parametrization of all interior tangent failures. -/
def tangentBadMap (K : ℝ → ℝ → E) (q : BadDomain E) : Parameter E :=
  solvePair (circleTangent (badPhase q)) (tangentRhs K q) (badFree q)

/-! ## Every actual failure lies in one of the two ranges -/

theorem pairCombination_sub (a b : ℝ × ℝ) (p : Parameter E) :
    pairCombination (a - b) p =
      pairCombination a p - pairCombination b p := by
  rcases a with ⟨a₁, a₂⟩
  rcases b with ⟨b₁, b₂⟩
  change (a₁ - b₁) • p.1 + (a₂ - b₂) • p.2 =
    (a₁ • p.1 + a₂ • p.2) - (b₁ • p.1 + b₂ • p.2)
  module

/-- Any two distinct quotient-circle representatives differ by a unique
strictly positive gap below one, up to replacing the second real lift by a
period-equivalent one. -/
theorem exists_positive_circleGap {u v : ℝ}
    (huv : (u : AddCircle (1 : ℝ)) ≠ (v : AddCircle (1 : ℝ))) :
    ∃ d : ℝ, 0 < d ∧ d < 1 ∧
      ((u + d : ℝ) : AddCircle (1 : ℝ)) = (v : AddCircle (1 : ℝ)) ∧
      circleLift (u + d) = circleLift v := by
  let a : AddCircle (1 : ℝ) :=
    (v : AddCircle (1 : ℝ)) - (u : AddCircle (1 : ℝ))
  obtain ⟨d, hdmem, hdcoe⟩ := AddCircle.eq_coe_Ico a
  have hdne : d ≠ 0 := by
    intro hd0
    apply huv
    have ha0 : a = 0 := by
      rw [← hdcoe, hd0]
      simp
    exact (sub_eq_zero.mp (by simpa [a] using ha0)).symm
  have hdpos : 0 < d :=
    lt_of_le_of_ne hdmem.1 (Ne.symm hdne)
  have hquot : (u + d : ℝ) = (v : AddCircle (1 : ℝ)) := by
    rw [AddCircle.coe_add, hdcoe]
    dsimp [a]
    abel
  refine ⟨d, hdpos, hdmem.2, hquot, ?_⟩
  rw [circleLift_eq_addCircleCartesian,
    circleLift_eq_addCircleCartesian, hquot]

/-- The unparametrized right-hand side of a secant collision equation. -/
def rawSecantRhs (H : ℝ → ℝ → E) (s u v : ℝ) : E :=
  -(endpointWeight s)⁻¹ • (H s u - H s v)

theorem secant_equation_of_collision
    (H : ℝ → ℝ → E) (p : Parameter E)
    {s u v : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    (hcoll : perturbedTrack H p s u = perturbedTrack H p s v) :
    pairCombination (circleLift u - circleLift v) p =
      rawSecantRhs H s u v := by
  let c := endpointWeight s
  have hc : c ≠ 0 := by
    apply mul_ne_zero
    · exact hs0.ne'
    · exact (sub_pos.mpr hs1).ne'
  have hrel : c • (perturbation p u - perturbation p v) =
      -(H s u - H s v) := by
    dsimp [c]
    unfold perturbedTrack at hcoll
    linear_combination (norm := module) hcoll
  rw [pairCombination_sub]
  change perturbation p u - perturbation p v = rawSecantRhs H s u v
  calc
    perturbation p u - perturbation p v =
        c⁻¹ • (c • (perturbation p u - perturbation p v)) := by
      simp [smul_smul, hc]
    _ = c⁻¹ • (-(H s u - H s v)) := congrArg (fun z : E => c⁻¹ • z) hrel
    _ = rawSecantRhs H s u v := by
      unfold rawSecantRhs
      dsimp [c]
      module

/-- A collision of an interior perturbed slice forces the chosen Fourier
parameter into the explicit secant bad range. -/
theorem mem_range_secantBadMap_of_collision
    (H : ℝ → ℝ → E) (hHperiodic : ∀ s, Function.Periodic (H s) 1)
    (p : Parameter E)
    {s u v : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    (huv : (u : AddCircle (1 : ℝ)) ≠ (v : AddCircle (1 : ℝ)))
    (hcoll : perturbedTrack H p s u = perturbedTrack H p s v) :
    p ∈ Set.range (secantBadMap H) := by
  obtain ⟨d, hd0, hd1, hquot, hcircle⟩ := exists_positive_circleGap huv
  obtain ⟨ts, hts⟩ := exists_badTime_eq hs0 hs1
  obtain ⟨td, htd⟩ := exists_badGap_eq hd0 hd1
  let coeff := circleLift u - circleLift v
  have hcoeff : coeff ≠ 0 := circleLift_sub_ne_zero huv
  have heq : pairCombination coeff p = rawSecantRhs H s u v :=
    secant_equation_of_collision H p hs0 hs1 hcoll
  let q : BadDomain E := (((ts, u), td), freeCoordinate coeff p)
  have hsec : secantCoefficient q = coeff := by
    simp only [secantCoefficient, badPhase, badGap, q, htd]
    rw [hcircle]
  have hHcircle : H s (u + d) = H s v := by
    have h := congrArg (hHperiodic s).lift hquot
    simpa only [Function.Periodic.lift_coe] using h
  have hrhs : secantRhs H q = rawSecantRhs H s u v := by
    simp only [secantRhs, rawSecantRhs, badTime, badPhase, badGap, q, hts, htd]
    rw [hHcircle]
  refine ⟨q, ?_⟩
  rw [secantBadMap, hsec, hrhs]
  exact solvePair_eq_of_pairCombination_eq hcoeff p _ heq

/-- Avoiding the secant range gives injectivity modulo the period at every
interior time. -/
theorem addCircle_eq_of_perturbedTrack_eq
    (H : ℝ → ℝ → E) (hHperiodic : ∀ s, Function.Periodic (H s) 1)
    (p : Parameter E)
    (hp : p ∉ Set.range (secantBadMap H))
    {s u v : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    (hcoll : perturbedTrack H p s u = perturbedTrack H p s v) :
    (u : AddCircle (1 : ℝ)) = (v : AddCircle (1 : ℝ)) := by
  by_contra huv
  exact hp (mem_range_secantBadMap_of_collision H hHperiodic p hs0 hs1 huv hcoll)

/-- The unparametrized right-hand side of a tangent failure equation. -/
def rawTangentRhs (K : ℝ → ℝ → E) (s u : ℝ) : E :=
  -((endpointWeight s * (2 * Real.pi))⁻¹) • K s u

theorem tangent_equation_of_failure
    (K : ℝ → ℝ → E) (p : Parameter E)
    {s u : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    (hfail : K s u + endpointWeight s •
      ((2 * Real.pi) • pairCombination (circleTangent u) p) = 0) :
    pairCombination (circleTangent u) p = rawTangentRhs K s u := by
  let c := endpointWeight s * (2 * Real.pi)
  have hc : c ≠ 0 := by
    apply mul_ne_zero
    · apply mul_ne_zero
      · exact hs0.ne'
      · exact (sub_pos.mpr hs1).ne'
    · exact mul_ne_zero (by norm_num) Real.pi_ne_zero
  have hrel : c • pairCombination (circleTangent u) p = -K s u := by
    dsimp [c]
    rw [← smul_smul]
    linear_combination (norm := module) hfail
  calc
    pairCombination (circleTangent u) p =
        c⁻¹ • (c • pairCombination (circleTangent u) p) := by
      simp [smul_smul, hc]
    _ = c⁻¹ • (-K s u) := congrArg (fun z : E => c⁻¹ • z) hrel
    _ = rawTangentRhs K s u := by
      unfold rawTangentRhs
      dsimp [c]
      module

/-- A vanished phase derivative at an interior time forces the parameter into
the explicit tangent bad range. -/
theorem mem_range_tangentBadMap_of_failure
    (K : ℝ → ℝ → E) (p : Parameter E)
    {s u : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    (hfail : K s u + endpointWeight s •
      ((2 * Real.pi) • pairCombination (circleTangent u) p) = 0) :
    p ∈ Set.range (tangentBadMap K) := by
  obtain ⟨ts, hts⟩ := exists_badTime_eq hs0 hs1
  let coeff := circleTangent u
  have hcoeff : coeff ≠ 0 := circleTangent_ne_zero u
  have heq : pairCombination coeff p = rawTangentRhs K s u :=
    tangent_equation_of_failure K p hs0 hs1 hfail
  let q : BadDomain E := (((ts, u), 0), freeCoordinate coeff p)
  have htangent : circleTangent (badPhase q) = coeff := by rfl
  have hrhs : tangentRhs K q = rawTangentRhs K s u := by
    simp only [tangentRhs, rawTangentRhs, badTime, badPhase, q, hts]
  refine ⟨q, ?_⟩
  rw [tangentBadMap, htangent, hrhs]
  exact solvePair_eq_of_pairCombination_eq hcoeff p _ heq

theorem tangent_ne_zero_of_avoids_range
    (K : ℝ → ℝ → E) (p : Parameter E)
    (hp : p ∉ Set.range (tangentBadMap K))
    {s u : ℝ} (hs0 : 0 < s) (hs1 : s < 1) :
    K s u + endpointWeight s •
      ((2 * Real.pi) • pairCombination (circleTangent u) p) ≠ 0 := by
  intro hfail
  exact hp (mem_range_tangentBadMap_of_failure K p hs0 hs1 hfail)

theorem contDiff_badTime : ContDiff ℝ ∞ (badTime : BadDomain E → ℝ) := by
  unfold badTime
  exact (contDiff_sigmoid.of_le (by simp)).comp
    contDiff_fst.fst.fst

theorem contDiff_badPhase : ContDiff ℝ ∞ (badPhase : BadDomain E → ℝ) := by
  unfold badPhase
  fun_prop

theorem contDiff_badGap : ContDiff ℝ ∞ (badGap : BadDomain E → ℝ) := by
  unfold badGap
  exact (contDiff_sigmoid.of_le (by simp)).comp
    contDiff_fst.snd

theorem contDiff_secantCoefficient :
    ContDiff ℝ ∞ (secantCoefficient : BadDomain E → ℝ × ℝ) := by
  unfold secantCoefficient
  exact (contDiff_circleLift.comp contDiff_badPhase).sub
    (contDiff_circleLift.comp (contDiff_badPhase.add contDiff_badGap))

theorem contDiff_circleTangent : ContDiff ℝ ∞ circleTangent := by
  exact (Real.contDiff_sin.comp
    (contDiff_const.mul contDiff_id)).neg.prodMk
      (Real.contDiff_cos.comp (contDiff_const.mul contDiff_id))

theorem contDiff_secantRhs (H : ℝ → ℝ → E)
    (hH : ContDiff ℝ ∞ (fun p : ℝ × ℝ => H p.1 p.2)) :
    ContDiff ℝ ∞ (secantRhs H : BadDomain E → E) := by
  unfold secantRhs
  have hw : ContDiff ℝ ∞
      (fun q : BadDomain E => endpointWeight (badTime q)) :=
    contDiff_endpointWeight.comp contDiff_badTime
  have hwinv : ContDiff ℝ ∞
      (fun q : BadDomain E => (endpointWeight (badTime q))⁻¹) :=
    hw.inv fun q => endpointWeight_badTime_ne_zero q
  have hleft : ContDiff ℝ ∞
      (fun q : BadDomain E => H (badTime q) (badPhase q)) :=
    hH.comp (contDiff_badTime.prodMk contDiff_badPhase)
  have hright : ContDiff ℝ ∞
      (fun q : BadDomain E =>
        H (badTime q) (badPhase q + badGap q)) :=
    hH.comp (contDiff_badTime.prodMk (contDiff_badPhase.add contDiff_badGap))
  exact hwinv.neg.smul (hleft.sub hright)

theorem contDiff_tangentRhs (K : ℝ → ℝ → E)
    (hK : ContDiff ℝ ∞ (fun p : ℝ × ℝ => K p.1 p.2)) :
    ContDiff ℝ ∞ (tangentRhs K : BadDomain E → E) := by
  unfold tangentRhs
  have hden : ContDiff ℝ ∞
      (fun q : BadDomain E => endpointWeight (badTime q) * (2 * Real.pi)) :=
    (contDiff_endpointWeight.comp contDiff_badTime).mul contDiff_const
  have hden0 : ∀ q : BadDomain E,
      endpointWeight (badTime q) * (2 * Real.pi) ≠ 0 := fun q =>
    mul_ne_zero (endpointWeight_badTime_ne_zero q)
      (mul_ne_zero (by norm_num) Real.pi_ne_zero)
  have hinv := hden.inv hden0
  have hfield : ContDiff ℝ ∞
      (fun q : BadDomain E => K (badTime q) (badPhase q)) :=
    hK.comp (contDiff_badTime.prodMk contDiff_badPhase)
  exact hinv.neg.smul hfield

theorem contDiff_solvePair_comp
    (d : BadDomain E → ℝ × ℝ) (y w : BadDomain E → E)
    (hd : ContDiff ℝ ∞ d) (hy : ContDiff ℝ ∞ y)
    (hw : ContDiff ℝ ∞ w) (hd0 : ∀ q, d q ≠ 0) :
    ContDiff ℝ ∞ (fun q => solvePair (d q) (y q) (w q)) := by
  unfold solvePair pairSq
  have hr : ContDiff ℝ ∞
      (fun q => (d q).1 ^ 2 + (d q).2 ^ 2) :=
    (hd.fst.pow 2).add (hd.snd.pow 2)
  have hr0 : ∀ q, (d q).1 ^ 2 + (d q).2 ^ 2 ≠ 0 := fun q =>
    (pairSq_pos (hd0 q)).ne'
  exact ((hr.inv hr0).smul ((hd.fst.smul hy).sub (hd.snd.smul hw))).prodMk
    ((hr.inv hr0).smul ((hd.snd.smul hy).add (hd.fst.smul hw)))

theorem contDiff_secantBadMap (H : ℝ → ℝ → E)
    (hH : ContDiff ℝ ∞ (fun p : ℝ × ℝ => H p.1 p.2)) :
    ContDiff ℝ ∞ (secantBadMap H) := by
  exact contDiff_solvePair_comp secantCoefficient (secantRhs H) badFree
    contDiff_secantCoefficient (contDiff_secantRhs H hH) (by unfold badFree; fun_prop)
    secantCoefficient_ne_zero

theorem contDiff_tangentBadMap (K : ℝ → ℝ → E)
    (hK : ContDiff ℝ ∞ (fun p : ℝ × ℝ => K p.1 p.2)) :
    ContDiff ℝ ∞ (tangentBadMap K) := by
  apply contDiff_solvePair_comp
      (fun q : BadDomain E => circleTangent (badPhase q))
      (tangentRhs K) badFree
  · exact contDiff_circleTangent.comp contDiff_badPhase
  · exact contDiff_tangentRhs K hK
  · unfold badFree
    fun_prop
  · intro q
    exact circleTangent_ne_zero _

section FiniteDimension

variable [FiniteDimensional ℝ E]

/-- The exact high-codimension inequality: three scalar failure variables and
one free target vector still have smaller dimension than two target vectors. -/
theorem finrank_badDomain_lt_parameter
    (hE : 4 ≤ Module.finrank ℝ E) :
    Module.finrank ℝ (BadDomain E) < Module.finrank ℝ (Parameter E) := by
  simp only [BadDomain, Parameter, Module.finrank_prod, Module.finrank_self]
  omega

/-- A single parameter can avoid both the secant and tangent bad ranges inside
any prescribed nonempty open parameter neighborhood. -/
theorem exists_parameter_avoiding_badRanges
    (H K : ℝ → ℝ → E)
    (hH : ContDiff ℝ ∞ (fun p : ℝ × ℝ => H p.1 p.2))
    (hK : ContDiff ℝ ∞ (fun p : ℝ × ℝ => K p.1 p.2))
    (hE : 4 ≤ Module.finrank ℝ E)
    {U : Set (Parameter E)} (hUopen : IsOpen U) (hUne : U.Nonempty) :
    ∃ p ∈ U,
      p ∉ Set.range (secantBadMap H) ∧
      p ∉ Set.range (tangentBadMap K) := by
  let f : Fin 2 → BadDomain E → Parameter E := fun i =>
    if i = 0 then secantBadMap H else tangentBadMap K
  have hf : ∀ i, ContDiff ℝ 1 (f i) := by
    intro i
    fin_cases i
    · simpa [f] using (contDiff_secantBadMap H hH).of_le (by simp)
    · simpa [f] using (contDiff_tangentBadMap K hK).of_le (by simp)
  obtain ⟨p, hpU, hp⟩ := exists_mem_open_avoid_iUnion_range f hf
    (finrank_badDomain_lt_parameter hE) hUopen hUne
  refine ⟨p, hpU, hp 0, ?_⟩
  simpa [f] using hp 1

end FiniteDimension

end OrbitUnknottingFourier
end Submission
