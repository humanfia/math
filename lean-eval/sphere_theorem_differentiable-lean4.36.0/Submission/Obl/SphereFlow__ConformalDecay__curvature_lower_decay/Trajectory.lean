import Submission.Obl.SphereFlow__ConformalDecay__curvature_lower_decay.Positivity
import Submission.Obl.SphereFlow__ConformalDecay__curvature_lower_decay.Conservation
import Submission.Obl.SphereFlow__ConformalDecay__curvature_lower_decay.Interpolation

/-!
# The interpolation argument for the actual flow

This module packages trajectories using the original smoothness and evolution
hypotheses and transfers the conservation and interpolation estimates to them.
The only additional hypothesis in `lower_decay_of_spatial_control` is a uniform
small-set area and oscillation estimate, stated explicitly by `SmallSetControl`.
-/

open Set Filter Topology Bundle MeasureTheory
open scoped Manifold ContDiff

namespace Submission.Obl.SphereFlow__ConformalDecay__curvature_lower_decay

open Submission.Obl.SphereFlow__SurfaceParabolic__unique_on_overlap

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [I.Boundaryless]
  [T2Space M] [CompactSpace M]

/-- A flow smooth up to the initial time, with exactly the equation in o114. -/
structure SmoothTrajectory (g₀ : RiemannianMetric (TangentSpace I : M → Type _))
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    (k : ℝ) (T : WithTop ℝ) (w : ℝ → M → ℝ) : Prop where
  smooth : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ (fun p : ℝ × M => w p.1 p.2)
    {p | 0 ≤ p.1 ∧ (p.1 : WithTop ℝ) < T}
  initial : ∀ x, w 0 x = 0
  evolution : ∀ t : ℝ, 0 < t → (t : WithTop ℝ) < T →
    ∀ X Y : Π x : M, TangentSpace I x,
    ContMDiff I I.tangent ∞ (T% X) → ContMDiff I I.tangent ∞ (T% Y) → ∀ x,
    g₀.inner x (X x) (X x) = 1 → g₀.inner x (Y x) (Y x) = 1 → g₀.inner x (X x) (Y x) = 0 →
    HasDerivAt (fun s => w s x) (k + Real.exp (-2 * w t x) * (hessTr cov X Y (w t) x -
      g₀.inner x (LeanEval.Geometry.SphereTheorem.curv cov X Y Y x) (X x))) t

/-- The normalization hypothesis, in frame notation. -/
def PoissonNormalization (g₀ : RiemannianMetric (TangentSpace I : M → Type _))
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _)) (v : M → ℝ) (k : ℝ) : Prop :=
  ∀ X Y : Π x : M, TangentSpace I x, ContMDiff I I.tangent ∞ (T% X) →
    ContMDiff I I.tangent ∞ (T% Y) → ∀ x,
    g₀.inner x (X x) (X x) = 1 → g₀.inner x (Y x) (Y x) = 1 →
    g₀.inner x (X x) (Y x) = 0 → hessTr cov X Y v x =
      g₀.inner x (LeanEval.Geometry.SphereTheorem.curv cov X Y Y x) (X x) - k

/-- Positivity of initial curvature in the frozen frame formulation. -/
def PositiveInitialCurvature (g₀ : RiemannianMetric (TangentSpace I : M → Type _))
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _)) : Prop :=
  ∀ X Y : Π x : M, TangentSpace I x, ContMDiff I I.tangent ∞ (T% X) →
    ContMDiff I I.tangent ∞ (T% Y) → ∀ x,
    g₀.inner x (X x) (X x) = 1 → g₀.inner x (Y x) (Y x) = 1 →
    g₀.inner x (X x) (Y x) = 0 →
      0 < g₀.inner x (LeanEval.Geometry.SphereTheorem.curv cov X Y Y x) (X x)

variable {g₀ : RiemannianMetric (TangentSpace I : M → Type _)}
  {cov : CovariantDerivative I E (TangentSpace I : M → Type _)}
  {k : ℝ} {T : WithTop ℝ} {w : ℝ → M → ℝ}

/-- Every positive time below a possibly infinite horizon lies below a real horizon. -/
lemma exists_real_horizon {t : ℝ} (htT : (t : WithTop ℝ) < T) :
    ∃ S : ℝ, t < S ∧ (S : WithTop ℝ) ≤ T := by
  induction T using WithTop.recTopCoe with
  | top => exact ⟨t + 1, by linarith, le_top⟩
  | coe T => exact ⟨T, WithTop.coe_lt_coe.mp htT, le_rfl⟩

/-- Existence of the time derivative in the interior of a trajectory. -/
theorem SmoothTrajectory.hasDerivAt (hw : SmoothTrajectory g₀ cov k T w)
    (hdim : Module.finrank ℝ E = 2) {t : ℝ} (ht : 0 < t) (htT : (t : WithTop ℝ) < T) (x : M) :
    HasDerivAt (fun s => w s x) (Dw w t x) t := by
  obtain ⟨X, Y, hX, hY, hXX, hYY, hXY⟩ := exists_orthonormal_pair g₀ hdim.ge x
  have hd := hw.evolution t ht htT X Y hX hY x hXX hYY hXY
  rw [Dw_eq_deriv ht, hd.deriv]
  exact hd

/-- Smooth spatial slices of a trajectory and its time derivative. -/
theorem SmoothTrajectory.smooth_slices (hw : SmoothTrajectory g₀ cov k T w)
    {t : ℝ} (ht : 0 < t) (htT : (t : WithTop ℝ) < T) :
    ContMDiff I 𝓘(ℝ, ℝ) ∞ (w t) ∧ ContMDiff I 𝓘(ℝ, ℝ) ∞ (Dw w t) := by
  obtain ⟨S, htS, hST⟩ := exists_real_horizon htT
  have hsmooth : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ (fun p : ℝ × M => w p.1 p.2)
      {p | p.1 ∈ Ioo 0 S} := hw.smooth.mono fun p hp =>
    ⟨hp.1.le, lt_of_lt_of_le (WithTop.coe_lt_coe.mpr hp.2) hST⟩
  exact ⟨contMDiff_slice isOpen_Ioo hsmooth ⟨ht, htS⟩, contMDiff_Dw hsmooth ⟨ht, htS⟩⟩

/-- Conservation and integrability on the original possibly infinite horizon. -/
theorem SmoothTrajectory.conservation [MeasurableSpace M] [BorelSpace M]
    (hw : SmoothTrajectory g₀ cov k T w) (hdim : Module.finrank ℝ E = 2)
    (μ : Measure M) [IsFiniteMeasure μ] (hμ : LaplacianMeasure g₀ cov μ)
    {v : M → ℝ} (hv : ContMDiff I 𝓘(ℝ, ℝ) ∞ v) (hnorm : PoissonNormalization g₀ cov v k)
    {t : ℝ} (ht : 0 < t) (htT : (t : WithTop ℝ) < T) :
    Integrable (fun x => Real.exp (2 * w t x)) μ ∧
    Integrable (fun x => Dw w t x * Real.exp (2 * w t x)) μ ∧
    (∫ x, Real.exp (2 * w t x) ∂μ = μ.real univ) ∧
    (∫ x, Dw w t x * Real.exp (2 * w t x) ∂μ = 0) := by
  obtain ⟨S, htS, hST⟩ := exists_real_horizon htT
  have hS : 0 < S := ht.trans htS
  have hsmooth : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ (fun p : ℝ × M => w p.1 p.2)
      {p | p.1 ∈ Ico 0 S} := hw.smooth.mono fun p hp =>
    ⟨hp.1, lt_of_lt_of_le (WithTop.coe_lt_coe.mpr hp.2) hST⟩
  have hRF := fun s (hs : s ∈ Ioo 0 S) => hw.evolution s hs.1
    (lt_of_lt_of_le (WithTop.coe_lt_coe.mpr hs.2) hST)
  obtain ⟨harea, hmean⟩ := area_and_mean_zero g₀ hdim cov μ hμ v k hv hnorm hS hsmooth hw.initial hRF
  have hρc : ContinuousOn (fun p : ℝ × M => Real.exp (2 * w p.1 p.2)) (Ico 0 S ×ˢ univ) :=
    (continuousOn_const.fun_mul (hsmooth.continuousOn.mono
      (fun p (hp : p ∈ Ico 0 S ×ˢ univ) => hp.1))).rexp
  have hc : ContinuousOn (fun p : ℝ × M => Dw w p.1 p.2 * Real.exp (2 * w p.1 p.2))
      (Ico 0 S ×ˢ univ) := (continuousOn_Dw hsmooth).mul hρc
  exact ⟨integrable_slice μ (F := fun s x => Real.exp (2 * w s x)) hρc ⟨ht.le, htS⟩,
    integrable_slice μ (F := fun s x => Dw w s x * Real.exp (2 * w s x)) hc ⟨ht.le, htS⟩,
    harea t ⟨ht.le, htS⟩, hmean t ⟨ht, htS⟩⟩

/-- The actual flow has exponentially small weighted `L¹` curvature defect. -/
theorem SmoothTrajectory.weighted_L1_decay [MeasurableSpace M] [BorelSpace M]
    (hw : SmoothTrajectory g₀ cov k T w) (hdim : Module.finrank ℝ E = 2)
    (μ : Measure M) [IsFiniteMeasure μ] (hμ : LaplacianMeasure g₀ cov μ)
    {v : M → ℝ} (hv : ContMDiff I 𝓘(ℝ, ℝ) ∞ v) (hnorm : PoissonNormalization g₀ cov v k)
    {A r : ℝ}
    (hneg : ∀ t : ℝ, 0 < t → (t : WithTop ℝ) < T → ∀ x, -(A * Real.exp (-(r * t))) ≤ Dw w t x)
    {t : ℝ} (ht : 0 < t) (htT : (t : WithTop ℝ) < T) :
    ∫ x, |Dw w t x| * Real.exp (2 * w t x) ∂μ ≤ 2 * |A| * μ.real univ * Real.exp (-(r * t)) := by
  obtain ⟨hρ, huρ, hmass, hmean⟩ := hw.conservation hdim μ hμ hv hnorm ht htT
  have hneg' : ∀ x, -(|A| * Real.exp (-(r * t))) ≤ Dw w t x := fun x =>
    (neg_le_neg (mul_le_mul_of_nonneg_right (le_abs_self A) (Real.exp_pos _).le)).trans (hneg t ht htT x)
  have h := integral_abs_mul_le hρ huρ (fun x => (Real.exp_pos _).le)
    (show 0 ≤ |A| * Real.exp (-(r * t)) by positivity) hneg' hmean
  rw [hmass] at h
  convert h using 1; ring

/-- If the asserted upper-curvature error is nonpositive, the trajectory has
zero time derivative everywhere. This case needs no spatial interpolation. -/
theorem SmoothTrajectory.deriv_eq_zero_of_nonpos_A [MeasurableSpace M] [BorelSpace M]
    (hw : SmoothTrajectory g₀ cov k T w) (hdim : Module.finrank ℝ E = 2)
    (μ : Measure M) [IsFiniteMeasure μ] (hμ : LaplacianMeasure g₀ cov μ)
    (hpos : ∀ U : Set M, IsOpen U → U.Nonempty → 0 < μ U)
    {v : M → ℝ} (hv : ContMDiff I 𝓘(ℝ, ℝ) ∞ v) (hnorm : PoissonNormalization g₀ cov v k)
    {A r : ℝ} (hA : A ≤ 0)
    (hneg : ∀ t : ℝ, 0 < t → (t : WithTop ℝ) < T → ∀ x d,
      HasDerivAt (fun s => w s x) d t → -(A * Real.exp (-(r * t))) ≤ d)
    {t : ℝ} (ht : 0 < t) (htT : (t : WithTop ℝ) < T) (x : M) {d : ℝ}
    (hd : HasDerivAt (fun s => w s x) d t) : d = 0 := by
  let : Measure.IsOpenPosMeasure μ := ⟨fun U hU hne => (hpos U hU hne).ne'⟩
  obtain ⟨hρ, huρ, hmass, hmean⟩ := hw.conservation hdim μ hμ hv hnorm ht htT
  obtain ⟨hwt, hdt⟩ := hw.smooth_slices ht htT
  have hu : ∀ y, 0 ≤ Dw w t y := by
    intro y
    have := hneg t ht htT y _ (hw.hasDerivAt hdim ht htT y)
    have := mul_nonpos_of_nonpos_of_nonneg hA (Real.exp_pos (-(r * t))).le
    linarith
  have heq : Dw w t x = 0 := by
    by_contra hne
    have hposint := integral_pos_of_integrable_nonneg_nonzero
      (hdt.continuous.mul (continuous_const.mul hwt.continuous).rexp) huρ
      (fun y => mul_nonneg (hu y) (Real.exp_pos _).le)
      (mul_ne_zero hne (Real.exp_ne_zero (2 * w t x)))
    change 0 < ∫ y, Dw w t y * Real.exp (2 * w t y) ∂μ at hposint
    rw [hmean] at hposint
    exact (lt_irrefl 0) hposint
  exact (hd.unique (hw.hasDerivAt hdim ht htT x)).trans heq

/-- Uniform lower area and upper oscillation on small sets. Intrinsic balls with
uniform lower area and a uniform bound for the curvature gradient suffice. -/
def SmallSetControl [MeasurableSpace M] (μ : Measure M) (L c : ℝ)
    (T : WithTop ℝ) (w : ℝ → M → ℝ) : Prop :=
  ∀ t : ℝ, 0 < t → (t : WithTop ℝ) < T → ∀ x δ, 0 < δ → δ ≤ 1 →
    ∃ S : Set M, MeasurableSet S ∧
      c * δ ^ 2 ≤ ∫ y in S, Real.exp (2 * w t y) ∂μ ∧
      ∀ y ∈ S, Dw w t x - L * δ ≤ Dw w t y

/-- A common finite horizon needs only curvature positivity. The constants
are uniform over all trajectories whose horizon is bounded by `H`. -/
theorem SmoothTrajectory.bounded_horizon_decay (hw : SmoothTrajectory g₀ cov k T w)
    (hdim : Module.finrank ℝ E = 2) (hK : PositiveInitialCurvature g₀ cov)
    (hk : 0 ≤ k) {H q : ℝ} (hTH : T ≤ (H : WithTop ℝ)) (hq : 0 ≤ q)
    {t : ℝ} (ht : 0 < t) (htT : (t : WithTop ℝ) < T) (x : M) {d : ℝ}
    (hd : HasDerivAt (fun s => w s x) d t) :
    d ≤ (k * Real.exp (q * H)) * Real.exp (-(q * t)) := by
  have htH : t ≤ H := WithTop.coe_le_coe.mp (htT.le.trans hTH)
  have he : 1 ≤ Real.exp (q * (H - t)) :=
    Real.one_le_exp_iff.mpr (mul_nonneg hq (sub_nonneg.mpr htH))
  calc
    d ≤ k := (deriv_lt_of_flow g₀ hdim cov k hK T w hw.smooth hw.initial hw.evolution
      t ht htT x d hd).le
    _ ≤ k * Real.exp (q * (H - t)) := le_mul_of_one_le_right hk he
    _ = (k * Real.exp (q * H)) * Real.exp (-(q * t)) := by
      rw [mul_assoc, ← Real.exp_add]
      congr 2
      ring

/-- The final decay estimate follows from uniform spatial control; all other
inputs here are hypotheses of the original obligation or already constructed. -/
theorem lower_decay_of_spatial_control [MeasurableSpace M] [BorelSpace M]
    (g₀ : RiemannianMetric (TangentSpace I : M → Type _)) (hdim : Module.finrank ℝ E = 2)
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    (hK : PositiveInitialCurvature g₀ cov)
    (v : M → ℝ) (k : ℝ) (hv : ContMDiff I 𝓘(ℝ, ℝ) ∞ v) (hk : 0 < k)
    (hnorm : PoissonNormalization g₀ cov v k)
    (μ : Measure M) [IsFiniteMeasure μ] (hμ : LaplacianMeasure g₀ cov μ)
    (A r : ℝ) (hr : 0 < r)
    (hspatial : ∃ L c : ℝ, 0 ≤ L ∧ 0 < c ∧
      ∀ (T : WithTop ℝ) (w : ℝ → M → ℝ), SmoothTrajectory g₀ cov k T w →
        (∀ t : ℝ, 0 < t → (t : WithTop ℝ) < T → ∀ x, -(A * Real.exp (-(r * t))) ≤ Dw w t x) →
        SmallSetControl μ L c T w) :
    ∃ B q : ℝ, 0 < q ∧ ∀ (T : WithTop ℝ) (w : ℝ → M → ℝ),
      SmoothTrajectory g₀ cov k T w →
      (∀ t : ℝ, 0 < t → (t : WithTop ℝ) < T → ∀ x d,
        HasDerivAt (fun s => w s x) d t → -(A * Real.exp (-(r * t))) ≤ d) →
      ∀ t : ℝ, 0 < t → (t : WithTop ℝ) < T → ∀ x d,
        HasDerivAt (fun s => w s x) d t → d ≤ B * Real.exp (-(q * t)) := by
  obtain ⟨L, c, hL, hc, hspatial⟩ := hspatial
  refine ⟨max 1 (8 * (L + k + 1) ^ 2 * (|A| * μ.real univ) / c), r / 3, by positivity, ?_⟩
  intro T w hw hneg t ht htT x d hd
  have hneg' := fun s hs hsT x => hneg s hs hsT x _ (hw.hasDerivAt hdim hs hsT x)
  obtain ⟨hρ, huρ, hmass, hmean⟩ := hw.conservation hdim μ hμ hv hnorm ht htT
  have hub : ∀ x, Dw w t x ≤ k := fun x =>
    (deriv_lt_of_flow g₀ hdim cov k hK T w hw.smooth hw.initial hw.evolution
      t ht htT x _ (hw.hasDerivAt hdim ht htT x)).le
  have h := pointwise_decay_of_weighted_bounds hρ huρ (fun x => (Real.exp_pos _).le)
    hL hk.le hc hub (hspatial T w hw hneg' t ht htT) hmass hmean (hneg' t ht htT) x
  rwa [← hd.unique (hw.hasDerivAt hdim ht htT x)] at h

end Submission.Obl.SphereFlow__ConformalDecay__curvature_lower_decay
