import Submission.Lib.FramedWeitzenbock.SpinorJet
import Submission.Obl.Weinstein__framedPrimitivePairing.Magnetic

/-! # Curvature and the perturbation of the Chern–Simons functional -/

namespace Submission.Obl.Weinstein__chargeBoundInFixedGrading

open LeanEval.Geometry.WeinsteinConjecture3DProblem
open Submission.Lib.ContactMonopole Submission.Lib.MonopoleVortices
open Submission.Lib.FramedMonopole Submission.Lib.FramedWeitzenbock
open Submission.Obl.Weinstein__framedPrimitivePairing
open Submission.Obl.Weinstein__smallCurvaturePrimitive (box_in_double)
open Set Metric MeasureTheory
open scoped Manifold ContDiff

noncomputable section

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M]

theorem chart_derivative_bound {ι : Type*} [Finite ι] (c : BoxCover I M)
    (f : ι → M → ℝ) (hf : ∀ j, ContMDiff I 𝓘(ℝ) ∞ (f j)) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ (i : Fin c.size) j x, x ∈ box →
      ‖fderiv ℝ (f j ∘ c.chart i) x‖ ≤ A := by
  let G (q : Fin c.size × ι) := fderiv ℝ (f q.2 ∘ c.chart q.1)
  have hc (q : Fin c.size × ι) : ContinuousOn (G q) (closedBall 0 2) := by
    intro x hx
    have h := (hf q.2 (c.chart q.1 x)).comp x (c.smooth q.1 x hx).2.1
    exact ((contMDiffAt_iff_contDiffAt.mp h).continuousAt_fderiv (by simp)).continuousWithinAt
  choose K hK using fun q ↦ (isCompact_closedBall _ _).exists_bound_of_continuousOn (hc q)
  obtain ⟨A, hA⟩ := Finite.bddAbove_range K
  exact ⟨max 0 A, le_max_left .., fun i j x hx ↦
    ((hK (i,j) x (box_in_double hx)).trans (hA (mem_range_self _))).trans (le_max_right ..)⟩

variable [MeasurableSpace M] {a : OneForm I (M := M)} {c : BoxCover I M}
  (g : Background a c)

/-- Uniform chart bounds on the first derivatives of the three magnetic
coefficients at the magnetic length scale. -/
theorem magnetic_derivative_bound [CompleteSpace E] (h : OneForm I (M := M)) (D : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ r (u : Configuration I M), 1 ≤ r → Solves g h r u →
      (∀ (i : Fin c.size) (j : Fin 3) x, x ∈ box → ∀ v : BoxSpace,
        |fderiv ℝ (fun y ↦ moment j (u.spinor (c.chart i y))) x v| ≤
          D * Real.sqrt r * ‖v‖) →
      ∀ (i : Fin c.size) (j : Fin 3) x, x ∈ box →
        ‖fderiv ℝ (fun y ↦ g.frame.magnetic u.curvature (c.chart i y) j) x‖ ≤
          C * r * Real.sqrt r := by
  let b (j : Fin 3) (y : M) := g.frame.components a y j
  let k (j : Fin 3) (y : M) := g.frame.curl (g.frame.components h) y j
  have hb (j) : ContMDiff I 𝓘(ℝ) ∞ (b j) :=
    Submission.Lib.ReebFlow.contMDiff_oneForm_apply a (g.frame.vec j)
  have hk (j) : ContMDiff I 𝓘(ℝ) ∞ (k j) := smooth_frame_curl g.frame h j
  obtain ⟨A, hA, hAb⟩ := chart_derivative_bound c b hb
  obtain ⟨B, hB, hBk⟩ := chart_derivative_bound c k hk
  refine ⟨|D|+A+B, by positivity, ?_⟩
  intro r u hr hu hD i j x hx
  let e := c.chart i
  let m (y : M) := moment j (u.spinor y)
  have hm : ContMDiff I 𝓘(ℝ) ∞ m := by
    let S := (-Complex.I) • Submission.Lib.SpinorFrame.cliffL j
    have hsm : ContMDiff I 𝓘(ℝ) ∞ (fun y ↦ spinPair (S (u.spinor y)) (u.spinor y)) :=
      spinPair_smooth ((S.restrictScalars ℝ).contDiff.contMDiff.comp hu.1) hu.1
    simpa only [S, smul_apply, Submission.Lib.SpinorFrame.cliffL_apply, spinPair_value, m, moment]
      using hsm
  have hd {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) ∞ f) : DifferentiableAt ℝ (f ∘ e) x :=
    (contMDiffAt_iff_contDiffAt.mp ((hf (e x)).comp x (c.smooth i x (box_in_double hx)).2.1)
      ).differentiableAt (by simp)
  have heq : (fun y ↦ g.frame.magnetic u.curvature (e y) j) =
      fun y ↦ r * ((m ∘ e) y - (b j ∘ e) y) + (k j ∘ e) y := funext fun y ↦ hu.2.2.2 (e y) j
  have hdiff := ((((hd hm).hasFDerivAt.sub (hd (hb j)).hasFDerivAt).const_mul r).add
    (hd (hk j)).hasFDerivAt).fderiv
  have hr0 := zero_le_one.trans hr
  have hs : 1 ≤ Real.sqrt r := by simpa using Real.sqrt_le_sqrt hr
  have hdm : ‖fderiv ℝ (m ∘ e) x‖ ≤ |D| * Real.sqrt r := by
    apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    intro v
    exact (hD i j x hx v).trans (by gcongr; exact le_abs_self _)
  change fderiv ℝ (fun y ↦ r * ((m ∘ e) y - (b j ∘ e) y) + (k j ∘ e) y) x = _ at hdiff
  rw [heq, hdiff]
  calc
    _ ≤ ‖r • (fderiv ℝ (m ∘ e) x - fderiv ℝ (b j ∘ e) x)‖ + ‖fderiv ℝ (k j ∘ e) x‖ :=
      norm_add_le ..
    _ ≤ r * (|D| * Real.sqrt r + A) + B := by
      rw [norm_smul, Real.norm_of_nonneg hr0]
      exact add_le_add (mul_le_mul_of_nonneg_left
        ((norm_sub_le ..).trans (add_le_add hdm (hAb i j x hx))) hr0) (hBk i j x hx)
    _ ≤ _ := by
      nlinarith only [mul_nonneg (mul_nonneg hA hr0) (sub_nonneg.mpr hs),
        mul_nonneg hB (sub_nonneg.mpr (one_le_mul_of_one_le_of_one_le hr hs))]

variable [FiniteDimensional ℝ E] [BorelSpace M]

/-- The field equation and the pointwise spinor bounds give a uniform
magnetic field bound and an linear-in-`r` perturbation of the charge. -/
theorem magnetic_and_perturbation_bounds [CompactSpace M] (h : OneForm I (M := M))
    {L : ℝ} (hL : 1 ≤ L) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ r (u : Configuration I M), 1 ≤ r → Solves g h r u →
      Pointwise g L r u →
      (∀ x j, |g.frame.magnetic u.curvature x j| ≤ C * r) ∧
      |charge g h u - pairing g u.potential u.curvature| ≤ C * r := by
  let : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  let : IsFiniteMeasure g.vol := framed_volume_finite g
  obtain ⟨K, hK, hfield⟩ := magnetic_density_bounds g h L 0 hL
  have hcont : Continuous (g.frame.components h) :=
    continuous_pi fun j ↦ continuous_frame_component g h j
  obtain ⟨A, hA⟩ := isCompact_univ.exists_bound_of_continuousOn hcont.continuousOn
  let B := max 0 A
  have hB : 0 ≤ B := le_max_left ..
  have hb (x : M) (j : Fin 3) : |g.frame.components h x j| ≤ B :=
    ((norm_le_pi_norm (g.frame.components h x) j).trans (hA x (mem_univ x))).trans (le_max_right ..)
  let V := g.vol.real univ
  refine ⟨max (2*K) (12*V*B*K), hK.trans (by linarith [le_max_left (2*K) (12*V*B*K)]), ?_⟩
  intro r u hr hu hpt
  obtain ⟨W, _, hW, hF, _⟩ := hfield r u hr hu hpt
  have hr0 := zero_le_one.trans hr
  have hmag (x j) : |g.frame.magnetic u.curvature x j| ≤ (2*K)*r := calc
    _ ≤ K * W x := hF x j
    _ ≤ K * (2*r) := mul_le_mul_of_nonneg_left (hW x).2 (zero_le_one.trans hK)
    _ = _ := by ring
  refine ⟨fun x j ↦ (hmag x j).trans (mul_le_mul_of_nonneg_right (le_max_left ..) hr0), ?_⟩
  have hdens (x : M) :
      |∑ j, g.frame.components h x j * g.frame.magnetic u.curvature x j| ≤ 3*(B*((2*K)*r)) := calc
    _ ≤ ∑ j, |g.frame.components h x j * g.frame.magnetic u.curvature x j| :=
      Finset.abs_sum_le_sum_abs ..
    _ ≤ ∑ _ : Fin 3, B*((2*K)*r) := Finset.sum_le_sum fun j _ ↦ by
      rw [abs_mul]
      exact mul_le_mul (hb x j) (hmag x j) (abs_nonneg _) hB
    _ = _ := by simp
  have hpair : |pairing g h u.curvature| ≤ V * (3*(B*((2*K)*r))) := calc
    _ ≤ ∫ x, |∑ j, g.frame.components h x j * g.frame.magnetic u.curvature x j| ∂g.vol :=
      abs_integral_le_integral_abs
    _ ≤ ∫ _ : M, 3*(B*((2*K)*r)) ∂g.vol := integral_mono_of_nonneg
      (.of_forall fun _ ↦ abs_nonneg _) (integrable_const _) (.of_forall hdens)
    _ = _ := by rw [integral_const, smul_eq_mul]
  have heq : charge g h u - pairing g u.potential u.curvature = -(2 * pairing g h u.curvature) := by
    unfold charge
    ring
  rw [heq, abs_neg, abs_mul, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
  calc
    _ ≤ 2 * (V * (3*(B*((2*K)*r)))) := by linarith only [hpair]
    _ = (12*V*B*K)*r := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right ..) hr0

end

end Submission.Obl.Weinstein__chargeBoundInFixedGrading
