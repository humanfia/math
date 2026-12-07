-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Analysis/Calculus/Arctan.lean, DifferentialGeometry/Analysis/Calculus/PartialDerivative/IteratedDeriv.lean, DifferentialGeometry/Geometry/Connection/ParallelTransport/Reparametrization.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Extinction/Families/FlatPolygonRampCurvature.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Extinction/Families/PreparedFamilyFrontier.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Extinction/Families/FlatPolygonApproximation.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Extinction/Families/FlatPolygonHomotopy.lean, DifferentialGeometry/Geometry/Metric/Comparison/CurveLengthPartition.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Extinction/Families/FlatPolygonLength.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Extinction/Families/FlatPolygonArea.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Extinction/Families/FlatPolygonRegularity.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Extinction/Families/FlatPolygonBounds.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Extinction/Families/PreparedFamily.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Submission.DG.Bundle.PartialMfderiv.Basic
import Submission.DG.Geometry.Connection.ParallelTransport.Derivative.CovariantDerivativeAlong
import Mathlib.MeasureTheory.Integral.IntervalIntegral.DerivIntegrable
import Submission.DG.Geometry.Flow.RicciFlow.Extinction.Families.InitialRampBounds
import Submission.DG.Geometry.Metric.PointwiseInner.Bounds
import Submission.DG.Geometry.Metric.Comparison.CurveLength
import Submission.DG.Geometry.Flow.RicciFlow.Extinction.Families.InitialRampLength

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Analysis/Calculus/Arctan.lean ======
section


noncomputable section

theorem hasDerivAt_arctan_mul_div {a : ℝ → ℝ} {a' d b x : ℝ} (hb : 0 < b)
    (ha : HasDerivAt a a' x) :
    HasDerivAt (fun y : ℝ => Real.arctan (d * a y / b))
      (b * d * a' / (d ^ 2 * (a x) ^ 2 + b ^ 2)) x := by
  have hb0 : b ≠ 0 := ne_of_gt hb
  have hcomp := (Real.hasDerivAt_arctan (d * a x / b)).comp x
    ((ha.const_mul d).div_const b)
  have hval : 1 / (1 + (d * a x / b) ^ 2) * (d * a' / b) =
      b * d * a' / (d ^ 2 * (a x) ^ 2 + b ^ 2) := by
    field_simp
    ring
  simpa only [Function.comp_def, hval] using hcomp

theorem deriv_arctan_mul_div {a : ℝ → ℝ} {a' d b x : ℝ} (hb : 0 < b)
    (ha : HasDerivAt a a' x) :
    deriv (fun y : ℝ => Real.arctan (d * a y / b)) x =
      b * d * a' / (d ^ 2 * (a x) ^ 2 + b ^ 2) :=
  (hasDerivAt_arctan_mul_div hb ha).deriv

private theorem sqrt_sq_unit_tangent_deriv_eq_abs_deriv_arctan
    {a : ℝ → ℝ} {a' d b x : ℝ} (hb : 0 < b)
    (ha : HasDerivAt a a' x) :
    Real.sqrt ((b * d * a') ^ 2 /
      (d ^ 2 * (a x) ^ 2 + b ^ 2) ^ 2) =
      |deriv (fun y : ℝ => Real.arctan (d * a y / b)) x| := by
  rw [deriv_arctan_mul_div hb ha, Real.sqrt_div (by positivity)]
  rw [Real.sqrt_sq_eq_abs, abs_div]
  rw [Real.sqrt_sq_eq_abs]


theorem hasDerivAt_mul_sq_add_sq_sqrt {a : ℝ → ℝ} {a' d b x : ℝ} (hb : 0 < b)
    (ha : HasDerivAt a a' x) :
    HasDerivAt (fun y : ℝ => Real.sqrt (d ^ 2 * (a y) ^ 2 + b ^ 2))
      (d ^ 2 * a x * a' / Real.sqrt (d ^ 2 * (a x) ^ 2 + b ^ 2)) x := by
  have hden : 0 < d ^ 2 * (a x) ^ 2 + b ^ 2 := by positivity
  have harg : HasDerivAt (fun y : ℝ => d ^ 2 * (a y) ^ 2 + b ^ 2)
      (2 * d ^ 2 * a x * a') x := by
    have h := ((ha.mul ha).const_mul (d ^ 2)).add_const (b ^ 2)
    have hval : d ^ 2 * (a' * a x + a x * a') = 2 * d ^ 2 * a x * a' := by ring
    rw [hval] at h
    simpa only [Pi.mul_apply, pow_two] using h
  convert harg.sqrt hden.ne' using 1
  ring

theorem hasDerivAt_div_mul_sq_add_sq_sqrt {a : ℝ → ℝ} {a' d b x : ℝ} (hb : 0 < b)
    (ha : HasDerivAt a a' x) :
    HasDerivAt (fun y : ℝ => a y / Real.sqrt (d ^ 2 * (a y) ^ 2 + b ^ 2))
      (b ^ 2 * a' / Real.sqrt (d ^ 2 * (a x) ^ 2 + b ^ 2) ^ 3) x := by
  have hden : 0 < d ^ 2 * (a x) ^ 2 + b ^ 2 := by positivity
  have hspos : 0 < Real.sqrt (d ^ 2 * (a x) ^ 2 + b ^ 2) := Real.sqrt_pos.mpr hden
  have hs := Real.sq_sqrt hden.le
  have hquot := ha.div (hasDerivAt_mul_sq_add_sq_sqrt hb ha) hspos.ne'
  have hval : (a' * Real.sqrt (d ^ 2 * (a x) ^ 2 + b ^ 2) -
      a x * (d ^ 2 * a x * a' / Real.sqrt (d ^ 2 * (a x) ^ 2 + b ^ 2))) /
      (Real.sqrt (d ^ 2 * (a x) ^ 2 + b ^ 2)) ^ 2 =
      b ^ 2 * a' / Real.sqrt (d ^ 2 * (a x) ^ 2 + b ^ 2) ^ 3 := by
    field_simp
    rw [hs]
    ring
  rwa [hval] at hquot

theorem hasDerivAt_inv_mul_sq_add_sq_sqrt {a : ℝ → ℝ} {a' d b x : ℝ} (hb : 0 < b)
    (ha : HasDerivAt a a' x) :
    HasDerivAt (fun y : ℝ => (Real.sqrt (d ^ 2 * (a y) ^ 2 + b ^ 2))⁻¹)
      (-d ^ 2 * a x * a' / Real.sqrt (d ^ 2 * (a x) ^ 2 + b ^ 2) ^ 3) x := by
  have hden : 0 < d ^ 2 * (a x) ^ 2 + b ^ 2 := by positivity
  have hspos : 0 < Real.sqrt (d ^ 2 * (a x) ^ 2 + b ^ 2) := Real.sqrt_pos.mpr hden
  have hinv := (hasDerivAt_mul_sq_add_sq_sqrt hb ha).inv hspos.ne'
  have hval : -(d ^ 2 * a x * a' / Real.sqrt (d ^ 2 * (a x) ^ 2 + b ^ 2)) /
      Real.sqrt (d ^ 2 * (a x) ^ 2 + b ^ 2) ^ 2 =
      -d ^ 2 * a x * a' / Real.sqrt (d ^ 2 * (a x) ^ 2 + b ^ 2) ^ 3 := by
    ring
  rw [hval] at hinv
  exact hinv

theorem sq_deriv_div_sqrt_add_sq_deriv_inv_sqrt
    {a : ℝ → ℝ} {a' d b x : ℝ} (hb : 0 < b) (ha : HasDerivAt a a' x) :
    d ^ 2 * (deriv (fun y : ℝ => a y / Real.sqrt (d ^ 2 * (a y) ^ 2 + b ^ 2)) x) ^ 2 +
      b ^ 2 * (deriv (fun y : ℝ => (Real.sqrt (d ^ 2 * (a y) ^ 2 + b ^ 2))⁻¹) x) ^ 2 =
      (b * d * a') ^ 2 / (d ^ 2 * (a x) ^ 2 + b ^ 2) ^ 2 := by
  rw [(hasDerivAt_div_mul_sq_add_sq_sqrt hb ha).deriv,
    (hasDerivAt_inv_mul_sq_add_sq_sqrt hb ha).deriv]
  have hden : 0 < d ^ 2 * (a x) ^ 2 + b ^ 2 := by positivity
  have hs := Real.sq_sqrt hden.le
  have hspos : 0 < Real.sqrt (d ^ 2 * (a x) ^ 2 + b ^ 2) := Real.sqrt_pos.mpr hden
  field_simp
  rw [show Real.sqrt (d ^ 2 * (a x) ^ 2 + b ^ 2) ^ 6 =
    (Real.sqrt (d ^ 2 * (a x) ^ 2 + b ^ 2) ^ 2) ^ 3 by ring, hs]
  ring

theorem sqrt_sq_deriv_div_sqrt_add_sq_deriv_inv_sqrt_eq_abs_deriv_arctan
    {a : ℝ → ℝ} {a' d b x : ℝ} (hb : 0 < b) (ha : HasDerivAt a a' x) :
    Real.sqrt
      (d ^ 2 * (deriv (fun y : ℝ => a y / Real.sqrt (d ^ 2 * (a y) ^ 2 + b ^ 2)) x) ^ 2 +
        b ^ 2 * (deriv (fun y : ℝ => (Real.sqrt (d ^ 2 * (a y) ^ 2 + b ^ 2))⁻¹) x) ^ 2) =
      |deriv (fun y : ℝ => Real.arctan (d * a y / b)) x| := by
  rw [sq_deriv_div_sqrt_add_sq_deriv_inv_sqrt hb ha,
    sqrt_sq_unit_tangent_deriv_eq_abs_deriv_arctan hb ha]
end
end
-- ====== end DifferentialGeometry/Analysis/Calculus/Arctan.lean ======

-- ====== begin DifferentialGeometry/Analysis/Calculus/PartialDerivative/IteratedDeriv.lean ======
section


section

open Set
open scoped Manifold ContDiff

namespace DifferentialGeometry.Analysis

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem contMDiffAt_deriv_snd {G : M × ℝ → F} {p : M × ℝ} {m n : ℕ∞ω}
    (hG : ContMDiffAt (I.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, F) n G p) (hmn : m + 1 ≤ n) :
    ContMDiffAt (I.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, F) m
      (fun q : M × ℝ => deriv (fun s => G (q.1, s)) q.2) p := by
  have hs : ContMDiffAt (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, F) n
      (fun q : ℝ × M => G (q.2, q.1)) (p.2, p.1) :=
    hG.comp (p.2, p.1) (contMDiffAt_snd.prodMk contMDiffAt_fst)
  have hd := DifferentialGeometry.timeDeriv_smoothAt hs hmn
  exact hd.comp p (contMDiffAt_snd.prodMk contMDiffAt_fst)

theorem contMDiffAt_iteratedDeriv_snd_of_add_le {G : M × ℝ → F} {p : M × ℝ}
    {m n : ℕ∞ω} (hG : ContMDiffAt (I.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, F) n G p)
    (j : ℕ) (hmn : m + j ≤ n) :
    ContMDiffAt (I.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, F) m
      (fun q : M × ℝ => iteratedDeriv j (fun s => G (q.1, s)) q.2) p := by
  induction j generalizing m with
  | zero =>
    exact hG.of_le (by simpa only [Nat.cast_zero, add_zero] using hmn)
  | succ j ih =>
    have hsum : (m + 1) + j ≤ n := by
      simpa only [Nat.cast_add, Nat.cast_one, add_assoc, add_comm (1 : ℕ∞ω) (j : ℕ∞ω)] using hmn
    simpa only [iteratedDeriv_succ] using contMDiffAt_deriv_snd (ih hsum) le_rfl

theorem contMDiffAt_iteratedDeriv_snd {G : M × ℝ → F} {p : M × ℝ}
    (hG : ContMDiffAt (I.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, F) ∞ G p) (j : ℕ) :
    ContMDiffAt (I.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, F) ∞
      (fun q : M × ℝ => iteratedDeriv j (fun s => G (q.1, s)) q.2) p := by
  exact contMDiffAt_iteratedDeriv_snd_of_add_le hG j
    (WithTop.coe_le_coe.mpr le_top)

theorem contMDiffOn_iteratedDeriv_snd {G : M × ℝ → F} {U : Set (M × ℝ)}
    (hU : IsOpen U) (hG : ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, F) ∞ G U) (j : ℕ) :
    ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, F) ∞
      (fun q : M × ℝ => iteratedDeriv j (fun s => G (q.1, s)) q.2) U := by
  intro p hp
  exact (contMDiffAt_iteratedDeriv_snd (hG.contMDiffAt (hU.mem_nhds hp)) j).contMDiffWithinAt

theorem continuousOn_iteratedDeriv_snd_of_contMDiffOn {G : M × ℝ → F} {U : Set (M × ℝ)}
    (hU : IsOpen U) (hG : ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, F) ∞ G U) (j : ℕ) :
    ContinuousOn (fun q : M × ℝ => iteratedDeriv j (fun s => G (q.1, s)) q.2) U :=
  (contMDiffOn_iteratedDeriv_snd hU hG j).continuousOn

end DifferentialGeometry.Analysis

end

section

open Set
open scoped Manifold ContDiff

namespace DifferentialGeometry.Analysis

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {K : Type*} [TopologicalSpace K]

theorem continuousOn_iteratedDeriv_parameter_comp
    {G : M × ℝ → F} {U : Set M} {J : Set ℝ}
    (hU : IsOpen U) (hJ : IsOpen J)
    (hG : ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, F) ∞ G (U ×ˢ J))
    {v : K → M} (hv : Continuous v) (hvU : ∀ k, v k ∈ U)
    {β : ℝ → ℝ} (hβ : ContDiff ℝ ∞ β) {s : Set ℝ} (hs : MapsTo β s J) (j : ℕ) :
    ContinuousOn (fun q : K × ℝ =>
      iteratedDeriv j (fun t => G (v q.1, β t)) q.2) (univ ×ˢ s) := by
  have hsm : ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, F) ∞
      (fun p : M × ℝ => G (p.1, β p.2)) (U ×ˢ (β ⁻¹' J)) := by
    apply hG.comp
      (contMDiff_fst.prodMk (hβ.contMDiff.comp contMDiff_snd)).contMDiffOn
    intro p hp
    exact ⟨hp.1, hp.2⟩
  have hj := continuousOn_iteratedDeriv_snd_of_contMDiffOn
    (hU.prod (hJ.preimage hβ.continuous)) hsm j
  exact hj.comp (hv.comp continuous_fst |>.prodMk continuous_snd).continuousOn
    (fun p hp => ⟨hvU p.1, hs hp.2⟩)

end DifferentialGeometry.Analysis

end
end
-- ====== end DifferentialGeometry/Analysis/Calculus/PartialDerivative/IteratedDeriv.lean ======

-- ====== begin DifferentialGeometry/Geometry/Connection/ParallelTransport/Reparametrization.lean ======
section


noncomputable section
open Bundle Manifold Set Filter
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Geometry.Riemannian.CovariantDerivativeAlong

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

theorem covDerivAlong_smul_reparam_geodesic_velocity
    (g : SmoothRiemannianMetric I M) {γ : ℝ → M} {φ f : ℝ → ℝ} {t : ℝ}
    (hγ : ContMDiffAt 𝓘(ℝ, ℝ) I 2 γ (φ t))
    (hgeo : Geodesic.HasGeodesicEquationAt g γ (φ t))
    (hφ : DifferentiableAt ℝ φ t) (hf : DifferentiableAt ℝ f t) :
    covDerivAlong g (fun s => γ (φ s))
        (fun s => f s • mfderiv 𝓘(ℝ, ℝ) I γ (φ s) (1 : ℝ)) t =
      deriv f t • mfderiv 𝓘(ℝ, ℝ) I γ (φ t) (1 : ℝ) := by
  have hV := differentiableAt_chartRepAt_curveVelocity hγ
  have hVφ : DifferentiableAt ℝ
      (chartRepAt (I := I) (fun s => γ (φ s))
        (fun s => mfderiv 𝓘(ℝ, ℝ) I γ (φ s) (1 : ℝ)) t) t :=
    hV.comp t hφ
  rw [covDerivAlong_smulFun g _ f _ t hf hVφ,
    covDerivAlong_comp g γ _ φ t (hγ.mdifferentiableAt (by norm_num)) hV hφ,
    covDerivAlong_velocity_eq_zero_of_hasGeodesicEquationAt_C2 g γ (φ t) hγ hgeo,
    smul_zero, smul_zero, add_zero]

end DifferentialGeometry.Geometry.Riemannian.CovariantDerivativeAlong
end
end
-- ====== end DifferentialGeometry/Geometry/Connection/ParallelTransport/Reparametrization.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Extinction/Families/FlatPolygonRampCurvature.lean ======
section


section

noncomputable section

open Bundle Manifold Set MeasureTheory Filter
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.PDE.RicciFlow.Extinction.Families

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [CompleteSpace E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {Q : Type*} [TopologicalSpace Q] [ChartedSpace H Q] [IsManifold I ∞ Q]

private theorem contDiff_arctan_psi_mul_div (P : FlatteningProfile) (c lambda : ℝ) :
    ContDiff ℝ ∞ (fun y : ℝ => Real.arctan (c * P.psi y / lambda)) :=
  Real.contDiff_arctan.comp ((contDiff_const.mul P.smooth).div_const lambda)

private theorem intervalIntegral_abs_deriv_le_sub_of_monotoneOn {f : ℝ → ℝ} {a b : ℝ}
    (hab : a ≤ b) (hf : MonotoneOn f (Icc a b)) :
    (∫ x in a..b, |deriv f x|) ≤ f b - f a := by
  have hf' : MonotoneOn f (uIcc a b) := by rwa [uIcc_of_le hab]
  have hcongr : (∫ x in a..b, |deriv f x|) = ∫ x in a..b, deriv f x := by
    refine intervalIntegral.integral_congr_uIoo ?_
    intro x hx
    rw [uIoo_of_le hab] at hx
    change |deriv f x| = deriv f x
    have hnonneg : 0 ≤ deriv f x := by
      rw [show deriv f x = derivWithin f (Icc a b) x from
        (derivWithin_of_mem_nhds (Icc_mem_nhds hx.1 hx.2)).symm]
      exact MonotoneOn.derivWithin_nonneg hf
    rw [abs_of_nonneg hnonneg]
  rw [hcongr]
  have hmem := hf'.intervalIntegral_deriv_mem_uIcc
  have hle : f a ≤ f b := hf (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab) hab
  rw [uIcc_of_le (sub_nonneg.mpr hle), mem_Icc] at hmem
  exact hmem.2

private theorem intervalIntegral_abs_deriv_le_sub_of_antitoneOn {f : ℝ → ℝ} {a b : ℝ}
    (hab : a ≤ b) (hf : AntitoneOn f (Icc a b)) :
    (∫ x in a..b, |deriv f x|) ≤ f a - f b := by
  have hmono : MonotoneOn (-f) (Icc a b) := fun x hx y hy hxy => by
    have := hf hx hy hxy
    simp only [Pi.neg_apply]
    linarith
  have h := intervalIntegral_abs_deriv_le_sub_of_monotoneOn (f := -f) hab hmono
  have hpt : (fun x : ℝ => |deriv (-f) x|) = fun x : ℝ => |deriv f x| := by
    funext x
    rw [deriv.neg, abs_neg]
  rw [hpt] at h
  have hsub : (-f) b - (-f) a = f a - f b := by
    simp only [Pi.neg_apply]
    ring
  rw [hsub] at h
  exact h

theorem FlatteningProfile.intervalIntegral_abs_deriv_arctan_mul_le_pi (P : FlatteningProfile)
    {c lambda : ℝ} (hc : 0 ≤ c) (hlambda : 0 < lambda) :
    (∫ y in (0 : ℝ)..1, |deriv (fun y : ℝ => Real.arctan (c * P.psi y / lambda)) y|)
      ≤ Real.pi := by
  set g : ℝ → ℝ := fun y => Real.arctan (c * P.psi y / lambda) with hg
  have hcoef : 0 ≤ c / lambda := div_nonneg hc hlambda.le
  have hflat : ∀ y : ℝ, c * P.psi y / lambda = (c / lambda) * P.psi y := fun y => by ring
  have hpsi0 : P.psi 0 = 0 := by simpa [iteratedDeriv_zero] using P.flat_zero 0
  have hpsi1 : P.psi 1 = 0 := by simpa [iteratedDeriv_zero] using P.flat_one 0
  have hg0 : g 0 = 0 := by
    simp only [hg]
    rw [hpsi0, mul_zero, zero_div, Real.arctan_zero]
  have hg1 : g 1 = 0 := by
    simp only [hg]
    rw [hpsi1, mul_zero, zero_div, Real.arctan_zero]
  have hgmono : MonotoneOn g (Icc (0 : ℝ) (1 / 2)) := by
    intro x hx y hy hxy
    simp only [hg]
    rw [hflat x, hflat y, Real.arctan_le_arctan_iff]
    exact mul_le_mul_of_nonneg_left (P.monotone_first_half hx hy hxy) hcoef
  have hganti : AntitoneOn g (Icc (1 / 2 : ℝ) 1) := by
    intro x hx y hy hxy
    have hx1 : (1 - x) ∈ Icc (0 : ℝ) (1 / 2) := ⟨by linarith [hx.2], by linarith [hx.1]⟩
    have hy1 : (1 - y) ∈ Icc (0 : ℝ) (1 / 2) := ⟨by linarith [hy.2], by linarith [hy.1]⟩
    have h1 : P.psi x = P.psi (1 - x) := (P.symmetric x ⟨by linarith [hx.1], hx.2⟩).symm
    have h2 : P.psi y = P.psi (1 - y) := (P.symmetric y ⟨by linarith [hy.1], hy.2⟩).symm
    have h3 : P.psi (1 - y) ≤ P.psi (1 - x) := P.monotone_first_half hy1 hx1 (by linarith)
    simp only [hg]
    rw [hflat x, hflat y, Real.arctan_le_arctan_iff, h1, h2]
    exact mul_le_mul_of_nonneg_left h3 hcoef
  have hleq : g (1 / 2) ≤ Real.pi / 2 := (Real.arctan_lt_pi_div_two _).le
  have hleft : (∫ x in (0 : ℝ)..(1 / 2), |deriv g x|) ≤ Real.pi / 2 := by
    have h := intervalIntegral_abs_deriv_le_sub_of_monotoneOn (by norm_num : (0 : ℝ) ≤ 1 / 2) hgmono
    rw [hg0, sub_zero] at h
    exact h.trans hleq
  have hright : (∫ x in (1 / 2 : ℝ)..1, |deriv g x|) ≤ Real.pi / 2 := by
    have h := intervalIntegral_abs_deriv_le_sub_of_antitoneOn (by norm_num : (1 / 2 : ℝ) ≤ 1) hganti
    rw [hg1, sub_zero] at h
    exact h.trans hleq
  have hgdiff : ContDiff ℝ ∞ g := by
    rw [hg]
    exact contDiff_arctan_psi_mul_div P c lambda
  have hcont : Continuous (fun x : ℝ => |deriv g x|) := (hgdiff.continuous_deriv (by norm_num)).abs
  have hsplit : (∫ x in (0 : ℝ)..1, |deriv g x|) =
      (∫ x in (0 : ℝ)..(1 / 2), |deriv g x|) + (∫ x in (1 / 2 : ℝ)..1, |deriv g x|) :=
    (intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable _ _) (hcont.intervalIntegrable _ _)).symm
  rw [hsplit]
  linarith

theorem FlatteningProfile.intervalIntegral_abs_deriv_arctan_mul_pos (P : FlatteningProfile)
    {c lambda : ℝ} (hc : 0 < c) (hlambda : 0 < lambda) :
    0 < (∫ y in (0 : ℝ)..1, |deriv (fun y : ℝ => Real.arctan (c * P.psi y / lambda)) y|) := by
  set g : ℝ → ℝ := fun y => Real.arctan (c * P.psi y / lambda) with hg
  have hflat : ∀ y : ℝ, c * P.psi y / lambda = (c / lambda) * P.psi y := fun y => by ring
  have hg0 : g 0 = 0 := by
    have hpsi0 : P.psi 0 = 0 := by simpa [iteratedDeriv_zero] using P.flat_zero 0
    simp only [hg]
    rw [hpsi0, mul_zero, zero_div, Real.arctan_zero]
  have hpos : 0 < g (1 / 2) := by
    have harg : 0 < c * P.psi (1 / 2) / lambda :=
      div_pos (mul_pos hc (P.positive (1 / 2) ⟨by norm_num, by norm_num⟩)) hlambda
    simp only [hg]
    exact Real.arctan_pos.mpr harg
  have hdiff : ContDiff ℝ ∞ g := by
    rw [hg]
    exact contDiff_arctan_psi_mul_div P c lambda
  have hcont : Continuous (fun x : ℝ => |deriv g x|) := (hdiff.continuous_deriv (by norm_num)).abs
  have hftc : |g (1 / 2) - g 0| ≤ ∫ x in (0 : ℝ)..(1 / 2), |deriv g x| :=
    norm_sub_le_integral_of_norm_deriv_le_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2)
      hdiff.continuous.continuousOn
      (hdiff.differentiable (by norm_num)).differentiableOn
      (by filter_upwards with x hx; rfl)
      (hcont.intervalIntegrable _ _)
  rw [hg0, sub_zero, abs_of_pos hpos] at hftc
  have hsplit : (∫ x in (0 : ℝ)..1, |deriv g x|) =
      (∫ x in (0 : ℝ)..(1 / 2), |deriv g x|) + (∫ x in (1 / 2 : ℝ)..1, |deriv g x|) :=
    (intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable _ _) (hcont.intervalIntegrable _ _)).symm
  have hnn : 0 ≤ ∫ x in (1 / 2 : ℝ)..1, |deriv g x| :=
    intervalIntegral.integral_nonneg (by norm_num) (fun x _ => abs_nonneg _)
  rw [hsplit]
  linarith

theorem FlatteningProfile.intervalIntegral_abs_deriv_arctan_piece_le_pi (P : FlatteningProfile)
    {N : ℕ} (hN : 0 < N) {d lambda : ℝ} (hd : 0 ≤ d) (hlambda : 0 < lambda) (i : ℤ) :
    (∫ x in ((i : ℝ) / N)..(((i : ℝ) + 1) / N),
        |deriv (fun x : ℝ =>
          Real.arctan ((N : ℝ) * d * P.psi ((N : ℝ) * x - (i : ℝ)) / lambda)) x|)
      ≤ Real.pi := by
  have hNR : (0 : ℝ) < N := by exact_mod_cast hN
  set F : ℝ → ℝ :=
    fun y => |deriv (fun y : ℝ => Real.arctan ((N : ℝ) * d * P.psi y / lambda)) y| with hF
  have hFcd : ContDiff ℝ ∞ (fun y : ℝ => Real.arctan ((N : ℝ) * d * P.psi y / lambda)) :=
    contDiff_arctan_psi_mul_div P ((N : ℝ) * d) lambda
  have hpoint : ∀ x : ℝ,
      |deriv (fun x : ℝ =>
        Real.arctan ((N : ℝ) * d * P.psi ((N : ℝ) * x - (i : ℝ)) / lambda)) x|
        = (N : ℝ) * F ((N : ℝ) * x - (i : ℝ)) := by
    intro x
    have hInner : HasDerivAt (fun x : ℝ => (N : ℝ) * x - ((i : ℝ))) (N : ℝ) x := by
      simpa using ((hasDerivAt_id x).const_mul (N : ℝ)).sub_const (i : ℝ)
    have hOuter : HasDerivAt (fun y : ℝ => Real.arctan ((N : ℝ) * d * P.psi y / lambda))
        (deriv (fun y : ℝ => Real.arctan ((N : ℝ) * d * P.psi y / lambda))
          ((N : ℝ) * x - (i : ℝ))) ((N : ℝ) * x - (i : ℝ)) :=
      ((hFcd.differentiable (by norm_num)).differentiableAt).hasDerivAt
    have hderiv : deriv (fun x : ℝ =>
        Real.arctan ((N : ℝ) * d * P.psi ((N : ℝ) * x - (i : ℝ)) / lambda)) x
        = (N : ℝ) * deriv (fun y : ℝ => Real.arctan ((N : ℝ) * d * P.psi y / lambda))
          ((N : ℝ) * x - (i : ℝ)) := by
      have h := (hOuter.comp x hInner).deriv
      simp only [Function.comp_def] at h
      rw [h, mul_comm]
    rw [hderiv, hF, abs_mul, abs_of_nonneg (Nat.cast_nonneg N)]
  rw [intervalIntegral.integral_congr (fun x _ => hpoint x),
    intervalIntegral.integral_const_mul]
  have hshape : (∫ x in ((i : ℝ) / N)..(((i : ℝ) + 1) / N), F ((N : ℝ) * x - (i : ℝ)))
      = ∫ x in ((i : ℝ) / N)..(((i : ℝ) + 1) / N), F (-(i : ℝ) + (N : ℝ) * x) := by
    refine intervalIntegral.integral_congr (fun x _ => ?_)
    rw [sub_eq_add_neg, add_comm]
  rw [hshape, intervalIntegral.integral_comp_add_mul (f := F) (a := (i : ℝ) / N)
    (b := ((i : ℝ) + 1) / N) (c := (N : ℝ)) (d := -(i : ℝ)) hNR.ne']
  have hb : -(i : ℝ) + (N : ℝ) * (((i : ℝ) + 1) / N) = 1 := by
    field_simp
    ring
  have ha : -(i : ℝ) + (N : ℝ) * ((i : ℝ) / N) = 0 := by
    field_simp
    ring
  rw [ha, hb, smul_eq_mul]
  have hval : (N : ℝ) * ((N : ℝ)⁻¹ * ∫ y in (0 : ℝ)..1, F y) = ∫ y in (0 : ℝ)..1, F y := by
    field_simp
  rw [hval]
  have hmain := FlatteningProfile.intervalIntegral_abs_deriv_arctan_mul_le_pi P
    (c := (N : ℝ) * d) (lambda := lambda) (mul_nonneg (Nat.cast_nonneg N) hd) hlambda
  simpa only [hF, mul_assoc] using hmain

omit [FiniteDimensional ℝ E] [CompleteSpace E] [IsManifold I ∞ Q] in
theorem initialRamp_const_X (q : Q) (x t : ℝ) :
    (initialRamp (fun _ : Surgery.Topology.Circle => q)).X (I := I) x t = (0, 1) := by
  refine Prod.ext ?_ ?_
  · change mfderiv 𝓘(ℝ, ℝ) I (fun y : ℝ =>
      (initialRamp (fun _ : Surgery.Topology.Circle => q)).projection.lift y t) x (1 : ℝ) = 0
    have hlift : (fun y : ℝ =>
      (initialRamp (fun _ : Surgery.Topology.Circle => q)).projection.lift y t) = fun _ => q := rfl
    rw [hlift, mfderiv_const]
    rfl
  · simpa only [CurveShortening.ProductCurve.X] using
      initialRamp_X_snd (I := I) (fun _ : Surgery.Topology.Circle => q) x t

omit [FiniteDimensional ℝ E] [CompleteSpace E] in
theorem initialRamp_const_speed (g : SmoothRiemannianMetric I Q) (q : Q) {lambda : ℝ}
    (hlambda : 0 < lambda) (x t : ℝ) :
    (initialRamp (fun _ : Surgery.Topology.Circle => q)).speed (fun _ : ℝ => g) lambda x t =
      lambda := by
  rw [CurveShortening.ProductCurve.speed, CurveShortening.ProductCurve.inner,
    initialRamp_const_X (I := I) q x t]
  simp only [ContinuousLinearMap.map_zero, zero_add, mul_one]
  rw [Real.sqrt_sq_eq_abs, abs_of_pos hlambda]

omit [FiniteDimensional ℝ E] [CompleteSpace E] in
theorem initialRamp_const_unitTangent (g : SmoothRiemannianMetric I Q) (q : Q) {lambda : ℝ}
    (hlambda : 0 < lambda) (x t : ℝ) :
    (initialRamp (fun _ : Surgery.Topology.Circle => q)).unitTangent (fun _ : ℝ => g) lambda x t =
      (0, lambda⁻¹) := by
  rw [CurveShortening.ProductCurve.unitTangent, initialRamp_const_X (I := I) q x t,
    initialRamp_const_speed (I := I) g q hlambda x t]
  ext <;> simp

omit [FiniteDimensional ℝ E] [CompleteSpace E] in
private theorem initialRamp_const_unitTangent_fst (g : SmoothRiemannianMetric I Q) (q : Q)
    {lambda : ℝ} (hlambda : 0 < lambda) (t : ℝ) :
    (fun z : ℝ =>
      ((initialRamp (fun _ : Surgery.Topology.Circle => q)).unitTangent (fun _ : ℝ => g) lambda z t).1)
      = fun _ => 0 := by
  funext z
  rw [initialRamp_const_unitTangent (I := I) g q hlambda z t]

omit [FiniteDimensional ℝ E] [CompleteSpace E] in
private theorem initialRamp_const_unitTangent_snd (g : SmoothRiemannianMetric I Q) (q : Q)
    {lambda : ℝ} (hlambda : 0 < lambda) (t : ℝ) :
    (fun z : ℝ =>
      ((initialRamp (fun _ : Surgery.Topology.Circle => q)).unitTangent (fun _ : ℝ => g) lambda z t).2)
      = fun _ => lambda⁻¹ := by
  funext z
  rw [initialRamp_const_unitTangent (I := I) g q hlambda z t]

omit [CompleteSpace E] in
theorem initialRamp_const_curvatureVector_eq_zero (g : SmoothRiemannianMetric I Q) (q : Q)
    {lambda : ℝ} (hlambda : 0 < lambda) (x t : ℝ) :
    (initialRamp (fun _ : Surgery.Topology.Circle => q)).curvatureVector (fun _ : ℝ => g) lambda x t =
      0 := by
  rw [CurveShortening.ProductCurve.curvatureVector, CurveShortening.ProductCurve.Ds,
    CurveShortening.ProductCurve.Dx,
    initialRamp_const_unitTangent_fst (I := I) g q hlambda t,
    initialRamp_const_unitTangent_snd (I := I) g q hlambda t,
    DifferentialGeometry.Geometry.Riemannian.CovariantDerivativeAlong.covDerivAlong_zero]
  rw [deriv_const, show ((0 : TangentSpace I
    ((initialRamp (fun _ : Surgery.Topology.Circle => q)).projection.lift x t)), (0 : ℝ)) =
      (0 : TangentSpace I ((initialRamp (fun _ : Surgery.Topology.Circle => q)).projection.lift x t) × ℝ)
    from rfl, smul_zero]

omit [CompleteSpace E] in
theorem initialRamp_const_curvature_eq_zero (g : SmoothRiemannianMetric I Q) (q : Q)
    {lambda : ℝ} (hlambda : 0 < lambda) (x t : ℝ) :
    (initialRamp (fun _ : Surgery.Topology.Circle => q)).curvature (fun _ : ℝ => g) lambda x t =
      0 := by
  rw [CurveShortening.ProductCurve.curvature, CurveShortening.ProductCurve.curvatureSq,
    CurveShortening.ProductCurve.normSq,
    initialRamp_const_curvatureVector_eq_zero (I := I) g q hlambda x t]
  rw [CurveShortening.ProductCurve.inner]
  simp

omit [CompleteSpace E] in
theorem initialRamp_const_totalCurvature_eq_zero (g : SmoothRiemannianMetric I Q) (q : Q)
    {lambda : ℝ} (hlambda : 0 < lambda) (t : ℝ) :
    (initialRamp (fun _ : Surgery.Topology.Circle => q)).totalCurvature (fun _ : ℝ => g) lambda t =
      0 := by
  rw [CurveShortening.ProductCurve.totalCurvature, CurveShortening.ProductCurve.integral]
  have hzero : (fun x : ℝ =>
      (initialRamp (fun _ : Surgery.Topology.Circle => q)).curvature (fun _ : ℝ => g) lambda x t *
        (initialRamp (fun _ : Surgery.Topology.Circle => q)).speed (fun _ : ℝ => g) lambda x t)
      = fun _ => 0 := by
    funext x
    rw [initialRamp_const_curvature_eq_zero (I := I) g q hlambda x t, zero_mul]
  rw [hzero, intervalIntegral.integral_zero]

end DifferentialGeometry.PDE.RicciFlow.Extinction.Families

end

end

section

noncomputable section
open Bundle Manifold Set Filter
open scoped Manifold ContDiff Topology
open DifferentialGeometry.Geometry.Riemannian.CovariantDerivativeAlong
open DifferentialGeometry.Geometry.Riemannian

namespace DifferentialGeometry.PDE.RicciFlow.Extinction.Families

open CurveShortening

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {Q : Type*} [TopologicalSpace Q] [ChartedSpace H Q] [IsManifold I ∞ Q]

omit [FiniteDimensional ℝ E] [IsManifold I ∞ Q] in
private theorem curve_velocity_comp (γ : ℝ → Q) (φ : ℝ → ℝ) (x : ℝ)
    (hγ : MDifferentiableAt 𝓘(ℝ, ℝ) I γ (φ x)) (hφ : DifferentiableAt ℝ φ x) :
    mfderiv 𝓘(ℝ, ℝ) I (fun s => γ (φ s)) x (1 : ℝ) =
      deriv φ x • mfderiv 𝓘(ℝ, ℝ) I γ (φ x) (1 : ℝ) := by
  have ha : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) φ x := hφ.mdifferentiableAt
  have hcomp : mfderiv 𝓘(ℝ, ℝ) I (fun s : ℝ => γ (φ s)) x (1 : ℝ) =
      (mfderiv 𝓘(ℝ, ℝ) I γ (φ x)) ((mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) φ x) (1 : ℝ)) :=
    mfderiv_comp_apply (f := φ) (g := γ) (x := x) hγ ha (1 : ℝ)
  have ha_one : (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) φ x) (1 : ℝ) = deriv φ x := by
    have hclm : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) φ x =
        ContinuousLinearMap.toSpanSingleton ℝ (deriv φ x) := by
      exact hφ.hasDerivAt.hasFDerivAt.hasMFDerivAt.mfderiv
    have h := congrArg (fun L : ℝ →L[ℝ] ℝ => L 1) hclm
    rw [ContinuousLinearMap.toSpanSingleton_apply, one_smul] at h
    exact h
  rw [hcomp, ha_one]
  let A := mfderiv 𝓘(ℝ, ℝ) I γ (φ x)
  have hA : A ((tangentSpaceModelContinuousLinearEquiv (I := 𝓘(ℝ, ℝ)) (φ x)).symm (deriv φ x)) =
      deriv φ x • A ((tangentSpaceModelContinuousLinearEquiv (I := 𝓘(ℝ, ℝ)) (φ x)).symm 1) := by
    rw [← A.map_smul]
    congr 1
    apply (tangentSpaceModelContinuousLinearEquiv (I := 𝓘(ℝ, ℝ)) (φ x)).injective
    simp
  with_unfolding_all exact hA

omit [FiniteDimensional ℝ E] in
private theorem initialRamp_speed_of_velocity
    (g : SmoothRiemannianMetric I Q) (c : Surgery.Topology.Circle → Q)
    (γ : ℝ → Q) (φ a : ℝ → ℝ) (d lambda x t : ℝ)
    (hbase : c (x : Surgery.Topology.Circle) = γ (φ x))
    (hvel : (mfderiv 𝓘(ℝ, ℝ) I (fun s : ℝ => c (s : Surgery.Topology.Circle)) x (1 : ℝ) : E) =
      a x • (mfderiv 𝓘(ℝ, ℝ) I γ (φ x) (1 : ℝ) : E))
    (hnorm : g.inner (γ (φ x)) (mfderiv 𝓘(ℝ, ℝ) I γ (φ x) (1 : ℝ))
      (mfderiv 𝓘(ℝ, ℝ) I γ (φ x) (1 : ℝ)) = d ^ 2) :
    (initialRamp c).speed (fun _ : ℝ => g) lambda x t =
      Real.sqrt (d ^ 2 * a x ^ 2 + lambda ^ 2) := by
  rw [ProductCurve.speed, ProductCurve.inner, initialRamp_X_snd]
  change Real.sqrt (g.inner (c (x : Surgery.Topology.Circle))
    (mfderiv 𝓘(ℝ, ℝ) I (fun s : ℝ => c (s : Surgery.Topology.Circle)) x (1 : ℝ))
    (mfderiv 𝓘(ℝ, ℝ) I (fun s : ℝ => c (s : Surgery.Topology.Circle)) x (1 : ℝ)) + _) = _
  have hinner : g.inner (c (x : Surgery.Topology.Circle))
      (mfderiv 𝓘(ℝ, ℝ) I (fun s : ℝ => c (s : Surgery.Topology.Circle)) x (1 : ℝ))
      (mfderiv 𝓘(ℝ, ℝ) I (fun s : ℝ => c (s : Surgery.Topology.Circle)) x (1 : ℝ)) =
      g.inner (γ (φ x)) (a x • mfderiv 𝓘(ℝ, ℝ) I γ (φ x) (1 : ℝ))
        (a x • mfderiv 𝓘(ℝ, ℝ) I γ (φ x) (1 : ℝ)) := by
    have hkey : ∀ (p q : Q) (v : TangentSpace I p) (w : TangentSpace I q),
        p = q → (v : E) = (w : E) → g.inner p v v = g.inner q w w := by
      intro p q v w hp
      subst hp
      intro hv
      have hv' : v = w := hv
      rw [hv']
    exact hkey _ _ _ _ hbase hvel
  rw [hinner, DifferentialGeometry.SmoothRiemannianMetric.metric_inner_smul_self, hnorm]
  congr 1
  ring

theorem initialRamp_Dx_unitTangent_of_reparam_geodesic
    (g : SmoothRiemannianMetric I Q) (c : Surgery.Topology.Circle → Q)
    (γ : ℝ → Q) (φ a : ℝ → ℝ) (d : ℝ) {lambda x : ℝ} (hlambda : 0 < lambda)
    (hγ : ContMDiffAt 𝓘(ℝ, ℝ) I 2 γ (φ x))
    (hgeo : Geometry.Riemannian.Geodesic.HasGeodesicEquationAt g γ (φ x))
    (hφ : ∀ᶠ s in 𝓝 x, DifferentiableAt ℝ φ s)
    (ha : DifferentiableAt ℝ a x)
    (hc : (fun s : ℝ => c (s : Surgery.Topology.Circle)) =ᶠ[𝓝 x] fun s => γ (φ s))
    (hderiv : deriv φ =ᶠ[𝓝 x] a)
    (hnorm : ∀ᶠ s in 𝓝 x, g.inner (γ (φ s))
      (mfderiv 𝓘(ℝ, ℝ) I γ (φ s) (1 : ℝ))
      (mfderiv 𝓘(ℝ, ℝ) I γ (φ s) (1 : ℝ)) = d ^ 2) (t : ℝ) :
    ((initialRamp c).Dx (fun _ : ℝ => g)
      ((initialRamp c).unitTangent (fun _ : ℝ => g) lambda) x t : E × ℝ) =
      (deriv (fun s => a s / Real.sqrt (d ^ 2 * a s ^ 2 + lambda ^ 2)) x •
        (mfderiv 𝓘(ℝ, ℝ) I γ (φ x) (1 : ℝ) : E),
        deriv (fun s => (Real.sqrt (d ^ 2 * a s ^ 2 + lambda ^ 2))⁻¹) x) := by
  have hφx := hφ.self_of_nhds
  have hγev : ∀ᶠ s in 𝓝 x, ContMDiffAt 𝓘(ℝ, ℝ) I 2 γ (φ s) :=
    hφx.continuousAt ((contMDiffAt_iff_contMDiffAt_nhds (n := 2) (by decide)).mp hγ)
  have hcev : ∀ᶠ s in 𝓝 x,
      (fun z : ℝ => c (z : Surgery.Topology.Circle)) =ᶠ[𝓝 s] fun z => γ (φ z) :=
    eventually_eventually_nhds.mpr hc
  have hvelev : ∀ᶠ s in 𝓝 x,
      (mfderiv 𝓘(ℝ, ℝ) I (fun z : ℝ => c (z : Surgery.Topology.Circle)) s (1 : ℝ) : E) =
        a s • (mfderiv 𝓘(ℝ, ℝ) I γ (φ s) (1 : ℝ) : E) := by
    filter_upwards [hcev, hγev, hφ, hderiv] with s hcs hγs hφs hds
    have hm := congrArg (fun L : ℝ →L[ℝ] E => L 1) (hcs.mfderiv_eq (I := 𝓘(ℝ, ℝ)) (I' := I))
    have hchain := curve_velocity_comp γ φ s (hγs.mdifferentiableAt (by norm_num)) hφs
    have hchainE : (mfderiv 𝓘(ℝ, ℝ) I (fun z => γ (φ z)) s (1 : ℝ) : E) =
        deriv φ s • (mfderiv 𝓘(ℝ, ℝ) I γ (φ s) (1 : ℝ) : E) := hchain
    rw [hds] at hchainE
    exact hm.trans hchainE
  have hspeed : ∀ᶠ s in 𝓝 x, (initialRamp c).speed (fun _ : ℝ => g) lambda s t =
      Real.sqrt (d ^ 2 * a s ^ 2 + lambda ^ 2) := by
    filter_upwards [hc, hvelev, hnorm] with s hcs hvs hns
    exact initialRamp_speed_of_velocity g c γ φ a d lambda s t hcs hvs hns
  have hfst : ∀ᶠ s in 𝓝 x,
      (((initialRamp c).unitTangent (fun _ : ℝ => g) lambda s t).1 : E) =
        (a s / Real.sqrt (d ^ 2 * a s ^ 2 + lambda ^ 2)) •
          (mfderiv 𝓘(ℝ, ℝ) I γ (φ s) (1 : ℝ) : E) := by
    filter_upwards [hspeed, hvelev] with s hss hvs
    change (_⁻¹ • (mfderiv 𝓘(ℝ, ℝ) I (fun z : ℝ => c (z : Surgery.Topology.Circle)) s (1 : ℝ)) : E) = _
    have hv := congrArg (fun v : E =>
      ((initialRamp c).speed (fun _ : ℝ => g) lambda s t)⁻¹ • v) hvs
    change (_ : E) = (_ : E) at hv
    rw [hss] at hv
    have hscale (v : E) (u r : ℝ) : u⁻¹ • r • v = (r / u) • v := by
      rw [smul_smul, div_eq_mul_inv, mul_comm]
    rw [hss]
    exact hv.trans (hscale _ _ _)
  have hsnd : (fun s => ((initialRamp c).unitTangent (fun _ : ℝ => g) lambda s t).2)
      =ᶠ[𝓝 x] fun s => (Real.sqrt (d ^ 2 * a s ^ 2 + lambda ^ 2))⁻¹ := by
    filter_upwards [hspeed] with s hss
    simp only [ProductCurve.unitTangent, Prod.smul_snd, initialRamp_X_snd, smul_eq_mul, mul_one, hss]
  have hpos : 0 < d ^ 2 * a x ^ 2 + lambda ^ 2 := by positivity
  have hdiff : DifferentiableAt ℝ
      (fun s => a s / Real.sqrt (d ^ 2 * a s ^ 2 + lambda ^ 2)) x :=
    ha.div ((((ha.pow 2).const_mul (d ^ 2)).add_const (lambda ^ 2)).sqrt hpos.ne')
      (Real.sqrt_pos.mpr hpos).ne'
  apply Prod.ext
  · change (covDerivAlong g (fun s : ℝ => c (s : Surgery.Topology.Circle))
      (fun s => ((initialRamp c).unitTangent (fun _ : ℝ => g) lambda s t).1) x : E) = _
    rw [covDerivAlong_congr_curve g _
      (fun s => (a s / Real.sqrt (d ^ 2 * a s ^ 2 + lambda ^ 2)) •
        mfderiv 𝓘(ℝ, ℝ) I γ (φ s) (1 : ℝ)) hc hfst]
    exact covDerivAlong_smul_reparam_geodesic_velocity g hγ hgeo hφx hdiff
  · exact hsnd.deriv_eq

private theorem curvature_mul_speed_eq_sqrt_inner_Dx
    (g : SmoothRiemannianMetric I Q) (c : ProductCurve Q) (lambda x t : ℝ)
    (hspeed : 0 < c.speed (fun _ : ℝ => g) lambda x t) :
    c.curvature (fun _ : ℝ => g) lambda x t * c.speed (fun _ : ℝ => g) lambda x t =
      Real.sqrt (c.inner (fun _ : ℝ => g) lambda x t
        (c.Dx (fun _ : ℝ => g) (c.unitTangent (fun _ : ℝ => g) lambda) x t)
        (c.Dx (fun _ : ℝ => g) (c.unitTangent (fun _ : ℝ => g) lambda) x t)) := by
  let v := c.Dx (fun _ : ℝ => g) (c.unitTangent (fun _ : ℝ => g) lambda) x t
  let S := c.speed (fun _ : ℝ => g) lambda x t
  have hscale : c.inner (fun _ : ℝ => g) lambda x t (S⁻¹ • v) (S⁻¹ • v) =
      S⁻¹ ^ 2 * c.inner (fun _ : ℝ => g) lambda x t v v := by
    simp only [ProductCurve.inner, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
      DifferentialGeometry.SmoothRiemannianMetric.metric_inner_smul_self]
    ring
  change Real.sqrt (c.inner (fun _ : ℝ => g) lambda x t (S⁻¹ • v) (S⁻¹ • v)) * S = _
  rw [hscale, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs,
    abs_of_pos (inv_pos.mpr hspeed)]
  change S⁻¹ * Real.sqrt (c.inner (fun _ : ℝ => g) lambda x t v v) * S = _
  rw [mul_right_comm, inv_mul_cancel₀ hspeed.ne', one_mul]

theorem initialRamp_curvature_mul_speed_of_reparam_geodesic
    (g : SmoothRiemannianMetric I Q) (c : Surgery.Topology.Circle → Q)
    (γ : ℝ → Q) (φ a : ℝ → ℝ) (d : ℝ) {lambda x : ℝ} (hlambda : 0 < lambda)
    (hγ : ContMDiffAt 𝓘(ℝ, ℝ) I 2 γ (φ x))
    (hgeo : Geometry.Riemannian.Geodesic.HasGeodesicEquationAt g γ (φ x))
    (hφ : ∀ᶠ s in 𝓝 x, DifferentiableAt ℝ φ s)
    (ha : DifferentiableAt ℝ a x)
    (hc : (fun s : ℝ => c (s : Surgery.Topology.Circle)) =ᶠ[𝓝 x] fun s => γ (φ s))
    (hderiv : deriv φ =ᶠ[𝓝 x] a)
    (hnorm : ∀ᶠ s in 𝓝 x, g.inner (γ (φ s))
      (mfderiv 𝓘(ℝ, ℝ) I γ (φ s) (1 : ℝ))
      (mfderiv 𝓘(ℝ, ℝ) I γ (φ s) (1 : ℝ)) = d ^ 2) (t : ℝ) :
    (initialRamp c).curvature (fun _ : ℝ => g) lambda x t *
        (initialRamp c).speed (fun _ : ℝ => g) lambda x t =
      |deriv (fun s => Real.arctan (d * a s / lambda)) x| := by
  rw [curvature_mul_speed_eq_sqrt_inner_Dx g (initialRamp c) lambda x t
    (initialRamp_speed_pos g hlambda c x t)]
  let f := fun s => a s / Real.sqrt (d ^ 2 * a s ^ 2 + lambda ^ 2)
  let k := fun s => (Real.sqrt (d ^ 2 * a s ^ 2 + lambda ^ 2))⁻¹
  have hDx := initialRamp_Dx_unitTangent_of_reparam_geodesic g c γ φ a d hlambda
    hγ hgeo hφ ha hc hderiv hnorm t
  have hkey : ∀ (p q : Q) (v : TangentSpace I p × ℝ) (w : TangentSpace I q × ℝ),
      p = q → (v : E × ℝ) = (w : E × ℝ) →
      g.inner p v.1 v.1 + lambda ^ 2 * v.2 * v.2 =
        g.inner q w.1 w.1 + lambda ^ 2 * w.2 * w.2 := by
    intro p q v w hp
    subst hp
    intro hv
    have hv' : v = w := hv
    rw [hv']
  have hinner := hkey _ _ _ _ hc.eq_of_nhds hDx
  change Real.sqrt (g.inner (c (x : Surgery.Topology.Circle))
    ((initialRamp c).Dx (fun _ : ℝ => g) ((initialRamp c).unitTangent (fun _ => g) lambda) x t).1
    ((initialRamp c).Dx (fun _ : ℝ => g) ((initialRamp c).unitTangent (fun _ => g) lambda) x t).1 +
    lambda ^ 2 * ((initialRamp c).Dx (fun _ : ℝ => g)
      ((initialRamp c).unitTangent (fun _ => g) lambda) x t).2 *
    ((initialRamp c).Dx (fun _ : ℝ => g) ((initialRamp c).unitTangent (fun _ => g) lambda) x t).2) = _
  rw [hinner]
  rw [DifferentialGeometry.SmoothRiemannianMetric.metric_inner_smul_self, hnorm.self_of_nhds]
  have hscalar := sqrt_sq_deriv_div_sqrt_add_sq_deriv_inv_sqrt_eq_abs_deriv_arctan
    (d := d) hlambda ha.hasDerivAt
  convert hscalar using 1
  congr 1
  ring

end DifferentialGeometry.PDE.RicciFlow.Extinction.Families

end

end

section

noncomputable section
open Bundle Manifold Set Filter
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.PDE.RicciFlow.Extinction.Families

open CurveShortening

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {Q : Type*} [TopologicalSpace Q] [ChartedSpace H Q] [IsManifold I ∞ Q]
    [T2Space Q] [I.Boundaryless]

theorem initialRamp_flatPolygon_curvature_mul_speed
    (g : SmoothRiemannianMetric I Q) (P : FlatteningProfile) {N : ℕ} (hN : 0 < N)
    (γ : Surgery.Topology.Circle → Q) {i : ℤ} (hi : 0 ≤ i) (hiN : i < N)
    (hseg : IsShortSegment g (polygonVertex γ N i) (polygonVertex γ N (i + 1))
      (shortSegment g (polygonVertex γ N i) (polygonVertex γ N (i + 1))))
    {lambda x : ℝ} (hlambda : 0 < lambda)
    (hx : x ∈ Ioo ((i : ℝ) / N) (((i : ℝ) + 1) / N)) (t : ℝ) :
    (initialRamp (flatPolygon g P N γ)).curvature (fun _ : ℝ => g) lambda x t *
        (initialRamp (flatPolygon g P N γ)).speed (fun _ : ℝ => g) lambda x t =
      |deriv (fun y : ℝ => Real.arctan ((N : ℝ) *
        (riemannianEDistOf g (polygonVertex γ N i) (polygonVertex γ N (i + 1))).toReal *
        P.psi ((N : ℝ) * y - i) / lambda)) x| := by
  let c := shortSegment g (polygonVertex γ N i) (polygonVertex γ N (i + 1))
  let φ := fun y : ℝ => P.beta ((N : ℝ) * y - i)
  let a := fun y : ℝ => (N : ℝ) * P.psi ((N : ℝ) * y - i)
  let d := (riemannianEDistOf g (polygonVertex γ N i) (polygonVertex γ N (i + 1))).toReal
  have hNR : (0 : ℝ) < N := by exact_mod_cast hN
  have hβ : ∀ y ∈ Ioo ((i : ℝ) / N) (((i : ℝ) + 1) / N), φ y ∈ Ioo (0 : ℝ) 1 := by
    intro y hy
    have haI : (N : ℝ) * y - (i : ℝ) ∈ Ioo (0 : ℝ) 1 := by
      refine ⟨?_, ?_⟩
      · have h := (div_lt_iff₀ hNR).mp hy.1
        linarith
      · have h := (lt_div_iff₀ hNR).mp hy.2
        linarith
    have haC := Ioo_subset_Icc_self haI
    exact ⟨by simpa only [φ, P.beta_zero] using
        P.beta_strictMonoOn (show (0 : ℝ) ∈ Icc (0 : ℝ) 1 by simp) haC haI.1,
      by simpa only [φ, P.beta_one] using
        P.beta_strictMonoOn haC (show (1 : ℝ) ∈ Icc (0 : ℝ) 1 by simp) haI.2⟩
  have hφder : ∀ y, HasDerivAt φ (a y) y := by
    intro y
    have hin : HasDerivAt (fun y : ℝ => (N : ℝ) * y - (i : ℝ)) N y := by
      simpa using ((hasDerivAt_id y).const_mul (N : ℝ)).sub_const (i : ℝ)
    have h := (P.hasDerivAt_beta _).comp y hin
    simpa only [φ, a, Function.comp_def, mul_comm] using h
  have ha : DifferentiableAt ℝ a x := by
    exact ((P.smooth.differentiable (by norm_num)).comp
      ((differentiable_id.const_mul (N : ℝ)).sub_const (i : ℝ))).differentiableAt.const_mul (N : ℝ)
  have hφI := hβ x hx
  have hφbig : φ x ∈ Ioo (-1 : ℝ) 2 := ⟨by linarith [hφI.1], by linarith [hφI.2]⟩
  have hγ : ContMDiffAt 𝓘(ℝ, ℝ) I 2 c (φ x) :=
    (hseg.1.contMDiffAt (isOpen_Ioo.mem_nhds hφbig)).of_le (show (2 : WithTop ℕ∞) ≤ ∞ from WithTop.coe_le_coe.mpr le_top)
  have hgeo := hseg.2.1 (φ x) hφbig
  have hc : (fun y : ℝ => flatPolygon g P N γ (y : Surgery.Topology.Circle)) =ᶠ[𝓝 x]
      fun y => c (φ y) := by
    filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy
    exact flatPolygon_apply_of_mem_Ico g P N γ hN hi hiN ⟨hy.1.le, hy.2⟩
  have hnorm : ∀ᶠ y in 𝓝 x, g.inner (c (φ y))
      (mfderiv 𝓘(ℝ, ℝ) I c (φ y) (1 : ℝ))
      (mfderiv 𝓘(ℝ, ℝ) I c (φ y) (1 : ℝ)) = d ^ 2 := by
    filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy
    have hspeed := IsShortSegment.speed_eq g hseg (hβ y hy)
    have hnn := metric_inner_self_nonneg g (c (φ y))
      (mfderiv 𝓘(ℝ, ℝ) I c (φ y) (1 : ℝ))
    have hsq := congrArg (fun z : ℝ => z ^ 2) hspeed
    rw [Real.sq_sqrt hnn] at hsq
    exact hsq
  have h := initialRamp_curvature_mul_speed_of_reparam_geodesic g
    (flatPolygon g P N γ) c φ a d hlambda hγ hgeo
    (Filter.Eventually.of_forall fun y => (hφder y).differentiableAt) ha hc
    (Filter.Eventually.of_forall fun y => (hφder y).deriv) hnorm t
  have hfun : (fun y : ℝ => Real.arctan (d * a y / lambda)) =
      (fun y : ℝ => Real.arctan ((N : ℝ) *
        (riemannianEDistOf g (polygonVertex γ N i) (polygonVertex γ N (i + 1))).toReal *
        P.psi ((N : ℝ) * y - i) / lambda)) := by
    funext y
    congr 1
    dsimp [a, d]
    ring
  rw [hfun] at h
  exact h

end DifferentialGeometry.PDE.RicciFlow.Extinction.Families

end

end

section

noncomputable section

open Bundle Manifold Set MeasureTheory
open scoped Manifold ContDiff Topology ENNReal NNReal

namespace DifferentialGeometry.PDE.RicciFlow.Extinction.Families

open Surgery.Topology Width CurveShortening

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {Q : Type*} [TopologicalSpace Q] [ChartedSpace H Q] [IsManifold I ∞ Q]

private theorem initialRamp_flatPolygon_totalCurvature_le_of_integrand
    (g : SmoothRiemannianMetric I Q) (P : FlatteningProfile) {N : ℕ} (hN : 0 < N)
    (γ : Surgery.Topology.Circle → Q) {lambda : ℝ} (hlambda : 0 < lambda)
    (hintegrand : ∀ i : ℕ, i < N → ∀ x ∈ Ioo ((i : ℝ) / N) (((i : ℝ) + 1) / N),
      (initialRamp (flatPolygon g P N γ)).curvature (fun _ => g) lambda x 0 *
          (initialRamp (flatPolygon g P N γ)).speed (fun _ => g) lambda x 0 =
        |deriv (fun x : ℝ => Real.arctan ((N : ℝ) *
          (riemannianEDistOf g (polygonVertex γ N i) (polygonVertex γ N (i + 1))).toReal *
          P.psi ((N : ℝ) * x - i) / lambda)) x|) :
    (initialRamp (flatPolygon g P N γ)).totalCurvature (fun _ => g) lambda 0 ≤
      (N : ℝ) * Real.pi := by
  let F : ℝ → ℝ := fun x =>
    (initialRamp (flatPolygon g P N γ)).curvature (fun _ => g) lambda x 0 *
      (initialRamp (flatPolygon g P N γ)).speed (fun _ => g) lambda x 0
  let G : ℕ → ℝ → ℝ := fun i x =>
    |deriv (fun y : ℝ => Real.arctan ((N : ℝ) *
      (riemannianEDistOf g (polygonVertex γ N i) (polygonVertex γ N (i + 1))).toReal *
      P.psi ((N : ℝ) * y - i) / lambda)) x|
  have hNR : (0 : ℝ) < N := by exact_mod_cast hN
  have hG : ∀ i, Continuous (G i) := by
    intro i
    have hs : ContDiff ℝ ∞ (fun y : ℝ => Real.arctan ((N : ℝ) *
        (riemannianEDistOf g (polygonVertex γ N i) (polygonVertex γ N (i + 1))).toReal *
        P.psi ((N : ℝ) * y - i) / lambda)) :=
      Real.contDiff_arctan.comp ((contDiff_const.mul
        (P.smooth.comp ((contDiff_const.mul contDiff_id).sub contDiff_const))).div_const lambda)
    exact (hs.continuous_deriv (by simp)).abs
  have heq : ∀ i < N, EqOn F (G i) (uIoo ((i : ℝ) / N) (((i : ℝ) + 1) / N)) := by
    intro i hi x hx
    rw [uIoo_of_lt (div_lt_div_of_pos_right (by linarith : (i : ℝ) < i + 1) hNR)] at hx
    exact hintegrand i hi x hx
  have hInt : ∀ i < N, IntervalIntegrable F volume ((i : ℝ) / N) (((i + 1 : ℕ) : ℝ) / N) := by
    intro i hi
    have h := ((hG i).intervalIntegrable (μ := volume) ((i : ℝ) / N) (((i : ℝ) + 1) / N)).congr_uIoo
      (fun x hx => (heq i hi hx).symm)
    simpa only [Nat.cast_add, Nat.cast_one] using h
  have hsum := intervalIntegral.sum_integral_adjacent_intervals (f := F)
    (a := fun i : ℕ => (i : ℝ) / N) (μ := volume) (n := N) hInt
  have hsum' : (∫ x in (0 : ℝ)..1, F x) =
      ∑ i ∈ Finset.range N, ∫ x in ((i : ℝ) / N)..(((i + 1 : ℕ) : ℝ) / N), F x := by
    simpa only [Nat.cast_zero, zero_div, div_self hNR.ne'] using hsum.symm
  change (∫ x in (0 : ℝ)..1, F x) ≤ _
  rw [hsum']
  calc
    _ ≤ ∑ _i ∈ Finset.range N, Real.pi := by
      apply Finset.sum_le_sum
      intro i hi
      have hiN := Finset.mem_range.mp hi
      have hpiece := P.intervalIntegral_abs_deriv_arctan_piece_le_pi hN
        (d := (riemannianEDistOf g (polygonVertex γ N i) (polygonVertex γ N (i + 1))).toReal)
        ENNReal.toReal_nonneg hlambda (i : ℤ)
      rw [show (∫ x in ((i : ℝ) / N)..(((i + 1 : ℕ) : ℝ) / N), F x) =
          ∫ x in ((i : ℝ) / N)..(((i : ℝ) + 1) / N), G i x from by
        simp only [Nat.cast_add, Nat.cast_one]
        exact intervalIntegral.integral_congr_uIoo (heq i hiN)]
      simpa only [Int.cast_natCast] using hpiece
    _ = (N : ℝ) * Real.pi := by simp


theorem initialRamp_flatPolygon_totalCurvature_le [T2Space Q] [I.Boundaryless]
    (g : SmoothRiemannianMetric I Q) (P : FlatteningProfile) {N : ℕ} (hN : 0 < N)
    (γ : Surgery.Topology.Circle → Q)
    (hseg : ∀ i : ℤ, 0 ≤ i → i < N → IsShortSegment g (polygonVertex γ N i)
      (polygonVertex γ N (i + 1))
      (shortSegment g (polygonVertex γ N i) (polygonVertex γ N (i + 1))))
    {lambda : ℝ} (hlambda : 0 < lambda) (t : ℝ) :
    (initialRamp (flatPolygon g P N γ)).totalCurvature (fun _ => g) lambda t ≤
      (N : ℝ) * Real.pi := by
  change (initialRamp (flatPolygon g P N γ)).totalCurvature (fun _ => g) lambda 0 ≤ _
  apply initialRamp_flatPolygon_totalCurvature_le_of_integrand g P hN γ hlambda
  intro i hi x hx
  exact initialRamp_flatPolygon_curvature_mul_speed g P hN γ (Int.natCast_nonneg i)
    (by exact_mod_cast hi) (hseg i (Int.natCast_nonneg i) (by exact_mod_cast hi))
    hlambda hx 0

end DifferentialGeometry.PDE.RicciFlow.Extinction.Families

end

end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Extinction/Families/FlatPolygonRampCurvature.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Extinction/Families/PreparedFamilyFrontier.lean ======
section


noncomputable section

open Bundle Manifold Set MeasureTheory Filter
open scoped Manifold ContDiff Topology ENNReal

namespace DifferentialGeometry.PDE.RicciFlow.Extinction.Families

open Surgery.Topology Width CurveShortening

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [CompleteSpace E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {Q : Type*} [TopologicalSpace Q] [ChartedSpace H Q] [IsManifold I ∞ Q]
    [hT2 : T2Space Q] [hCompact : CompactSpace Q]
    [hConnected : ConnectedSpace Q] [hBoundary : I.Boundaryless]

omit [CompleteSpace E] hT2 hCompact hConnected hBoundary in
theorem continuous_flatPolygon_of_contMDiff (g : SmoothRiemannianMetric I Q)
    (P : FlatteningProfile) (N : ℕ) (γ : Surgery.Topology.Circle → Q)
    (hcd : ContMDiff 𝓘(ℝ, ℝ) I ∞
      (fun t : ℝ => flatPolygon g P N γ (t : Surgery.Topology.Circle))) :
    Continuous (flatPolygon g P N γ) := by
  apply isQuotientMap_quotient_mk'.continuous_iff.mpr
  change Continuous (fun t : ℝ => flatPolygon g P N γ (t : Surgery.Topology.Circle))
  exact hcd.continuous

omit [CompleteSpace E] hT2 in
def flatPolygonLoop (g : SmoothRiemannianMetric I Q) (P : FlatteningProfile) (N : ℕ)
    (γ : Surgery.Topology.Circle → Q)
    (hcd : ContMDiff 𝓘(ℝ, ℝ) I ∞
      (fun t : ℝ => flatPolygon g P N γ (t : Surgery.Topology.Circle))) :
    RegularLoop I Q where
  toContinuousLoop := ⟨flatPolygon g P N γ, continuous_flatPolygon_of_contMDiff g P N γ hcd⟩
  contMDiff_lift := hcd.of_le (by simp)

omit [CompleteSpace E] hT2 in
theorem continuous_flatPolygonLoopFamily (g : SmoothRiemannianMetric I Q)
    (P : FlatteningProfile) (N : ℕ) (Γ : RegularFamily (I := I) (Q := Q) (Sphere 2))
    (hcd : ∀ p : Sphere 2, ContMDiff 𝓘(ℝ, ℝ) I ∞
      (fun t : ℝ => flatPolygon g P N ((Γ p).1) (t : Surgery.Topology.Circle)))
    {d : ℕ} (e : SmoothLoopEmbedding (I := I) (Q := Q) d)
    (hjets : ∀ m : ℕ, Continuous (fun q : Sphere 2 × ℝ => iteratedDeriv m
      (fun t : ℝ => e.map (flatPolygon g P N ((Γ q.1).1) (t : Surgery.Topology.Circle))) q.2)) :
    Continuous (fun p : Sphere 2 => flatPolygonLoop g P N ((Γ p).1) (hcd p)) := by
  refine (continuous_regularLoop_iff (I := I) (Q := Q) e
    (fun p : Sphere 2 => flatPolygonLoop g P N ((Γ p).1) (hcd p))).mpr ⟨?_, ?_⟩
  · have hval := hjets 0
    simp only [iteratedDeriv_zero] at hval
    change Continuous (fun q : Sphere 2 × ℝ =>
      e.map (flatPolygon g P N ((Γ q.1).1) (q.2 : Surgery.Topology.Circle))) at hval
    have hq := (_root_.IsOpenQuotientMap.id (X := Sphere 2)).prodMap
      (QuotientAddGroup.isOpenQuotientMap_mk (N := AddSubgroup.zmultiples (1 : ℝ)))
    refine hq.isQuotientMap.continuous_iff.mpr ?_
    exact hval
  · simpa only [flatPolygonLoop, ContinuousMap.coe_mk, iteratedDeriv_one] using hjets 1

omit [CompleteSpace E] hT2 hCompact hConnected hBoundary in
theorem flatPolygonContractibleLoop (g : SmoothRiemannianMetric I Q) (P : FlatteningProfile)
    (N : ℕ) (Γ : RegularFamily (I := I) (Q := Q) (Sphere 2))
    (hcd : ∀ p : Sphere 2, ContMDiff 𝓘(ℝ, ℝ) I ∞
      (fun t : ℝ => flatPolygon g P N ((Γ p).1) (t : Surgery.Topology.Circle)))
    (hhom : ∀ p : Sphere 2, ContinuousMap.Homotopic
      (flatPolygonLoop g P N ((Γ p).1) (hcd p)).toContinuousLoop
      (Γ p).1.toContinuousLoop) (p : Sphere 2) :
    IsContractibleLoop (flatPolygonLoop g P N ((Γ p).1) (hcd p)).toContinuousLoop := by
  obtain ⟨q, hq⟩ := (Γ p).2
  exact ⟨q, (hhom p).trans hq⟩

def flatPolygonPreparationFamily (g : SmoothRiemannianMetric I Q) (P : FlatteningProfile)
    (N : ℕ) (Γ : RegularFamily (I := I) (Q := Q) (Sphere 2))
    (hcd : ∀ p : Sphere 2, ContMDiff 𝓘(ℝ, ℝ) I ∞
      (fun t : ℝ => flatPolygon g P N ((Γ p).1) (t : Surgery.Topology.Circle)))
    (hhom : ∀ p : Sphere 2, ContinuousMap.Homotopic
      (flatPolygonLoop g P N ((Γ p).1) (hcd p)).toContinuousLoop
      (Γ p).1.toContinuousLoop) :
    Sphere 2 → ContractibleRegularLoop (I := I) (Q := Q) :=
  fun p => ⟨flatPolygonLoop g P N ((Γ p).1) (hcd p),
    flatPolygonContractibleLoop g P N Γ hcd hhom p⟩

omit [CompleteSpace E] hT2 in
theorem continuous_flatPolygonPreparationFamily (g : SmoothRiemannianMetric I Q)
    (P : FlatteningProfile) (N : ℕ) (Γ : RegularFamily (I := I) (Q := Q) (Sphere 2))
    (hcd : ∀ p : Sphere 2, ContMDiff 𝓘(ℝ, ℝ) I ∞
      (fun t : ℝ => flatPolygon g P N ((Γ p).1) (t : Surgery.Topology.Circle)))
    (hhom : ∀ p : Sphere 2, ContinuousMap.Homotopic
      (flatPolygonLoop g P N ((Γ p).1) (hcd p)).toContinuousLoop
      (Γ p).1.toContinuousLoop)
    {d : ℕ} (e : SmoothLoopEmbedding (I := I) (Q := Q) d)
    (hjets : ∀ m : ℕ, Continuous (fun q : Sphere 2 × ℝ => iteratedDeriv m
      (fun t : ℝ => e.map (flatPolygon g P N ((Γ q.1).1) (t : Surgery.Topology.Circle))) q.2)) :
    Continuous (flatPolygonPreparationFamily g P N Γ hcd hhom) :=
  (continuous_flatPolygonLoopFamily g P N Γ hcd e hjets).subtype_mk
    (fun p => flatPolygonContractibleLoop g P N Γ hcd hhom p)

def flatPolygonPreparedFamily (g : SmoothRiemannianMetric I Q) (P : FlatteningProfile) (N : ℕ)
    (Γ : RegularFamily (I := I) (Q := Q) (Sphere 2))
    (hcd : ∀ p : Sphere 2, ContMDiff 𝓘(ℝ, ℝ) I ∞
      (fun t : ℝ => flatPolygon g P N ((Γ p).1) (t : Surgery.Topology.Circle)))
    (hhom : ∀ p : Sphere 2, ContinuousMap.Homotopic
      (flatPolygonLoop g P N ((Γ p).1) (hcd p)).toContinuousLoop
      (Γ p).1.toContinuousLoop)
    {d : ℕ} (e : SmoothLoopEmbedding (I := I) (Q := Q) d)
    (hjets : ∀ m : ℕ, Continuous (fun q : Sphere 2 × ℝ => iteratedDeriv m
      (fun t : ℝ => e.map (flatPolygon g P N ((Γ q.1).1) (t : Surgery.Topology.Circle))) q.2)) :
    RegularFamily (I := I) (Q := Q) (Sphere 2) :=
  ⟨flatPolygonPreparationFamily g P N Γ hcd hhom,
    continuous_flatPolygonPreparationFamily g P N Γ hcd hhom e hjets⟩

structure PreparedFamilyFrontier (g : SmoothRiemannianMetric I Q) {d : ℕ}
    (e : SmoothLoopEmbedding (I := I) (Q := Q) d)
    (Γ : RegularFamily (I := I) (Q := Q) (Sphere 2)) (eta : ℝ) where
  profile : FlatteningProfile
  bound : ℕ
  bound_two : 2 ≤ bound
  segment_short : ∀ (p : Sphere 2) (i : ℤ),
    IsShortSegment g (polygonVertex (Γ p).1.toContinuousLoop bound i)
      (polygonVertex (Γ p).1.toContinuousLoop bound (i + 1))
      (shortSegment g (polygonVertex (Γ p).1.toContinuousLoop bound i)
        (polygonVertex (Γ p).1.toContinuousLoop bound (i + 1)))
  polygon_contMDiff : ∀ p : Sphere 2, ContMDiff 𝓘(ℝ, ℝ) I ∞
    (fun t : ℝ => flatPolygon g profile bound ((Γ p).1) (t : Surgery.Topology.Circle))
  polygon_jets_continuous : ∀ m : ℕ, Continuous (fun q : Sphere 2 × ℝ => iteratedDeriv m
    (fun t : ℝ => e.map (flatPolygon g profile bound ((Γ q.1).1)
      (t : Surgery.Topology.Circle))) q.2)
  polygon_homotopic : ∀ p : Sphere 2, ContinuousMap.Homotopic
    (flatPolygonLoop g profile bound ((Γ p).1) (polygon_contMDiff p)).toContinuousLoop
    (Γ p).1.toContinuousLoop
  polygon_area_error : ∀ p : Sphere 2,
    |regularLeastArea g (flatPolygonPreparationFamily g profile bound Γ polygon_contMDiff
        polygon_homotopic p) - regularLeastArea g (Γ p)| < eta
  polygon_ramp_length : ∀ (p : Sphere 2) (lambda : ℝ), 0 < lambda → lambda ≤ 1 →
    (initialRamp (flatPolygon g profile bound ((Γ p).1))).length (fun _ => g) lambda 0 ≤
      loopLength g (Γ p).1.toContinuousLoop + 1
  polygon_ramp_curvature : ∀ (p : Sphere 2) (lambda : ℝ), 0 < lambda → lambda ≤ 1 →
    (initialRamp (flatPolygon g profile bound ((Γ p).1))).totalCurvature (fun _ => g) lambda 0 ≤
      (bound : ℝ) * Real.pi
  family_homotopic : ContinuousMap.Homotopic
    (flatPolygonPreparedFamily g profile bound Γ polygon_contMDiff polygon_homotopic e
      polygon_jets_continuous) Γ

omit [CompleteSpace E] in
theorem rfs_prepared_family_of_preparedFamilyFrontier
    (g : SmoothRiemannianMetric I Q) {d : ℕ}
    (e : SmoothLoopEmbedding (I := I) (Q := Q) d)
    (Γ : RegularFamily (I := I) (Q := Q) (Sphere 2)) (eta : ℝ) (heta : 0 < eta)
    (frontier : PreparedFamilyFrontier (I := I) (Q := Q) g e Γ eta) :
    ∃ P : FlatteningProfile, ∃ N : ℕ, 2 ≤ N ∧
      ∃ prepared : RegularFamily (I := I) (Q := Q) (Sphere 2),
        (∀ p z, (prepared p).1 z = flatPolygon g P N (Γ p).1 z) ∧
        HasContinuousSmoothLoopJets e prepared ∧
        ContinuousMap.Homotopic prepared Γ ∧
        (∀ p, |regularLeastArea g (prepared p) - regularLeastArea g (Γ p)| < eta) ∧
        let L₀ := 1 + sSup (Set.range (fun p => loopLength g (Γ p).1.toContinuousLoop))
        let Theta₀ := (N : ℝ) * Real.pi
        let Ainit := familyMaximum g Γ + eta
        0 ≤ L₀ ∧ 0 ≤ Theta₀ ∧ 0 ≤ Ainit ∧
          ∀ p (lambda : ℝ), 0 < lambda → lambda ≤ 1 →
            (initialRamp (prepared p).1).SmoothOn (I := I) univ ∧
            (initialRamp (prepared p).1).IsRampOn (fun _ => g) lambda univ ∧
            (initialRamp (prepared p).1).length (fun _ => g) lambda 0 ≤ L₀ ∧
            (initialRamp (prepared p).1).totalCurvature (fun _ => g) lambda 0 ≤ Theta₀ ∧
            regularLeastArea g (prepared p) ≤ Ainit := by
  refine ⟨frontier.profile, frontier.bound, frontier.bound_two, ?_⟩
  refine ⟨flatPolygonPreparedFamily g frontier.profile frontier.bound Γ
    frontier.polygon_contMDiff frontier.polygon_homotopic e frontier.polygon_jets_continuous,
    ?_, ?_, ?_, ?_⟩
  · intro p z
    rfl
  · exact ⟨frontier.polygon_contMDiff, frontier.polygon_jets_continuous⟩
  · exact frontier.family_homotopic
  · refine ⟨frontier.polygon_area_error, ?_, ?_, ?_, ?_⟩
    · obtain ⟨L, _, hL⟩ := regularFamily_uniform_bounds g Γ
      have hbdd : BddAbove (Set.range fun p : Sphere 2 =>
          loopLength g (Γ p).1.toContinuousLoop) :=
        ⟨(L : ℝ), by rintro _ ⟨p, rfl⟩; exact hL p⟩
      obtain ⟨k, _⟩ := familyMaximum_attained g Γ
      have hnonneg : (0 : ℝ) ≤
          sSup (Set.range fun p : Sphere 2 => loopLength g (Γ p).1.toContinuousLoop) :=
        (loopLength_nonneg g (Γ k).1.toContinuousLoop).trans (le_csSup hbdd ⟨k, rfl⟩)
      linarith
    · exact mul_nonneg (Nat.cast_nonneg frontier.bound) Real.pi_pos.le
    · exact add_nonneg (familyMaximum_nonneg g Γ) heta.le
    · intro p lambda hlambda hlambda_one
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · exact initialRamp_smoothOn (I := I) (Q := Q) (frontier.polygon_contMDiff p)
      · exact initialRamp_isRampOn (I := I) g hlambda
          (flatPolygon g frontier.profile frontier.bound (Γ p).1)
      · obtain ⟨L, _, hL⟩ := regularFamily_uniform_bounds g Γ
        have hbdd : BddAbove (Set.range fun p : Sphere 2 =>
            loopLength g (Γ p).1.toContinuousLoop) :=
          ⟨(L : ℝ), by rintro _ ⟨p, rfl⟩; exact hL p⟩
        change (initialRamp (flatPolygon g frontier.profile frontier.bound
            (Γ p).1)).length (fun _ => g) lambda 0 ≤
          1 + sSup (Set.range fun p : Sphere 2 => loopLength g (Γ p).1.toContinuousLoop)
        have hle := frontier.polygon_ramp_length p lambda hlambda hlambda_one
        have hsup := le_csSup hbdd (Set.mem_range_self p)
        linarith
      · exact frontier.polygon_ramp_curvature p lambda hlambda hlambda_one
      · change regularLeastArea g (flatPolygonPreparationFamily g frontier.profile
          frontier.bound Γ frontier.polygon_contMDiff frontier.polygon_homotopic p) ≤
          familyMaximum g Γ + eta
        have hle := regularLeastArea_le_familyMaximum g Γ p
        have hlt := (abs_lt.mp (frontier.polygon_area_error p)).2
        linarith

end DifferentialGeometry.PDE.RicciFlow.Extinction.Families
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Extinction/Families/PreparedFamilyFrontier.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Extinction/Families/FlatPolygonApproximation.lean ======
section


noncomputable section

open Bundle Manifold Set MeasureTheory
open scoped Manifold ContDiff Topology ENNReal NNReal

namespace DifferentialGeometry.PDE.RicciFlow.Extinction.Families

open Surgery.Topology Width

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {Q : Type*} [TopologicalSpace Q] [ChartedSpace H Q] [IsManifold I ∞ Q]

theorem polygonVertex_edist_le_of_lipschitz (g : SmoothRiemannianMetric I Q)
    (γ : Surgery.Topology.Circle → Q) (L : ℝ≥0)
    (hL : ∀ x y, riemannianEDistOf g (γ x) (γ y) ≤ (L : ℝ≥0∞) * edist x y)
    {N : ℕ} (hN : 0 < N) (i : ℤ) :
    riemannianEDistOf g (polygonVertex γ N i) (polygonVertex γ N (i + 1)) ≤
      ENNReal.ofReal ((L : ℝ) / N) := by
  have hNR : (0 : ℝ) < N := by exact_mod_cast hN
  apply (hL _ _).trans
  apply le_trans (mul_le_mul' le_rfl (edist_proj_le ((i : ℝ) / N) (((i + 1 : ℤ) : ℝ) / N)))
  rw [edist_dist, Real.dist_eq]
  have hd : |(i : ℝ) / N - ((i + 1 : ℤ) : ℝ) / N| = 1 / (N : ℝ) := by
    push_cast
    rw [← sub_div]
    ring_nf
    rw [abs_neg, abs_inv, abs_of_pos hNR]
  rw [hd, ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul L.coe_nonneg]
  apply le_of_eq
  congr 1
  ring

theorem exists_uniform_short_polygon_edges {K : Type*} [TopologicalSpace K] [CompactSpace K]
    (g : SmoothRiemannianMetric I Q) (Γ : RegularFamily (I := I) (Q := Q) K)
    {radius : ℝ} (hradius : 0 < radius) :
    ∃ N : ℕ, 2 ≤ N ∧ ∀ n : ℕ, N ≤ n → ∀ k (i : ℤ),
      riemannianEDistOf g (polygonVertex (Γ k).1 n i)
        (polygonVertex (Γ k).1 n (i + 1)) < ENNReal.ofReal radius := by
  obtain ⟨L, hL, _⟩ := regularFamily_uniform_bounds g Γ
  obtain ⟨N, hN⟩ := exists_nat_gt ((L : ℝ) / radius)
  refine ⟨max 2 N, le_max_left _ _, fun n hn k i => ?_⟩
  have hn2 : 2 ≤ n := (le_max_left 2 N).trans hn
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hNn : (N : ℝ) ≤ n := by exact_mod_cast ((le_max_right 2 N).trans hn)
  apply (polygonVertex_edist_le_of_lipschitz g (Γ k).1 L (hL k) (by omega) i).trans_lt
  apply (ENNReal.ofReal_lt_ofReal_iff hradius).mpr
  apply (div_lt_iff₀ hnpos).mpr
  have h := (div_lt_iff₀ hradius).mp (hN.trans_le hNn)
  nlinarith

end DifferentialGeometry.PDE.RicciFlow.Extinction.Families

end

noncomputable section

open Bundle Manifold Set MeasureTheory
open scoped Manifold ContDiff Topology ENNReal NNReal

namespace DifferentialGeometry.PDE.RicciFlow.Extinction.Families

open Surgery.Topology Width

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {Q : Type*} [TopologicalSpace Q] [ChartedSpace H Q] [IsManifold I ∞ Q]

private theorem flatPolygon_edist_le_of_mem_Ico (g : SmoothRiemannianMetric I Q)
    (P : FlatteningProfile) (γ : Surgery.Topology.Circle → Q) (L : ℝ≥0)
    (hL : ∀ x y, riemannianEDistOf g (γ x) (γ y) ≤ (L : ℝ≥0∞) * edist x y)
    {N : ℕ} (hN : 0 < N) {i : ℤ} (hi : 0 ≤ i) (hiN : i < N) {x : ℝ}
    (hx : x ∈ Ico ((i : ℝ) / N) (((i : ℝ) + 1) / N))
    (hseg : IsShortSegment g (polygonVertex γ N i) (polygonVertex γ N (i + 1))
      (shortSegment g (polygonVertex γ N i) (polygonVertex γ N (i + 1)))) :
    riemannianEDistOf g (flatPolygon g P N γ (x : Surgery.Topology.Circle))
      (γ (x : Surgery.Topology.Circle)) ≤ ENNReal.ofReal (2 * (L : ℝ) / N) := by
  have hNR : (0 : ℝ) < N := by exact_mod_cast hN
  let p := polygonVertex γ N i
  let q := polygonVertex γ N (i + 1)
  let c := shortSegment g p q
  have hy : (N : ℝ) * x - (i : ℝ) ∈ Icc (0 : ℝ) 1 := by
    have h0 := (div_le_iff₀ hNR).mp hx.1
    have h1 := (lt_div_iff₀ hNR).mp hx.2
    constructor <;> nlinarith
  have hb := P.beta_mem_Icc hy
  have hcp : riemannianEDistOf g (c (P.beta ((N : ℝ) * x - i))) p ≤
      ENNReal.ofReal ((L : ℝ) / N) := by
    calc
      _ = ENNReal.ofReal |P.beta ((N : ℝ) * x - i) - 0| * riemannianEDistOf g p q := by
        have h := hseg.2.2.2.2 _ hb 0 (by norm_num)
        rw [hseg.2.2.1] at h
        exact h
      _ ≤ riemannianEDistOf g p q := by
        apply mul_le_of_le_one_left'
        apply ENNReal.ofReal_le_one.mpr
        simpa only [sub_zero, abs_of_nonneg hb.1] using hb.2
      _ ≤ _ := polygonVertex_edist_le_of_lipschitz g γ L hL hN i
  have hpx : riemannianEDistOf g p (γ (x : Surgery.Topology.Circle)) ≤
      ENNReal.ofReal ((L : ℝ) / N) := by
    apply (hL _ _).trans
    apply (mul_le_mul' le_rfl (edist_proj_le ((i : ℝ) / N) x)).trans
    rw [edist_dist, Real.dist_eq]
    have hdist : |(i : ℝ) / N - x| ≤ 1 / (N : ℝ) := by
      rw [abs_of_nonpos (sub_nonpos.mpr hx.1)]
      have h1 : x < (i : ℝ) / N + 1 / N := by
        simpa only [add_div] using hx.2
      linarith
    apply (mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal hdist)).trans
    rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul L.coe_nonneg]
    apply le_of_eq
    congr 1
    ring
  rw [flatPolygon_apply_of_mem_Ico g P N γ hN hi hiN hx]
  apply (DifferentialGeometry.riemannianEDistOf_triangle g _ p _).trans
  apply (add_le_add hcp hpx).trans
  rw [← ENNReal.ofReal_add (div_nonneg L.coe_nonneg hNR.le)
    (div_nonneg L.coe_nonneg hNR.le)]
  apply le_of_eq
  congr 1
  ring

theorem flatPolygon_edist_le_of_lipschitz (g : SmoothRiemannianMetric I Q)
    (P : FlatteningProfile) (γ : Surgery.Topology.Circle → Q) (L : ℝ≥0)
    (hL : ∀ x y, riemannianEDistOf g (γ x) (γ y) ≤ (L : ℝ≥0∞) * edist x y)
    {N : ℕ} (hN : 0 < N)
    (hseg : ∀ i : ℤ, 0 ≤ i → i < N → IsShortSegment g (polygonVertex γ N i)
      (polygonVertex γ N (i + 1))
      (shortSegment g (polygonVertex γ N i) (polygonVertex γ N (i + 1))))
    (z : Surgery.Topology.Circle) :
    riemannianEDistOf g (flatPolygon g P N γ z) (γ z) ≤
      ENNReal.ofReal (2 * (L : ℝ) / N) := by
  let x := AddCircle.equivIco (1 : ℝ) 0 z
  have hx : (x : ℝ) ∈ Ico (0 : ℝ) 1 := by simpa only [zero_add] using x.2
  have hz : ((x : ℝ) : Surgery.Topology.Circle) = z := AddCircle.coe_equivIco
  have hNR : (0 : ℝ) < N := by exact_mod_cast hN
  let i : ℤ := ⌊(N : ℝ) * (x : ℝ)⌋
  have hi : 0 ≤ i := Int.floor_nonneg.mpr (mul_nonneg hNR.le hx.1)
  have hiN : i < N := Int.floor_lt.mpr (by exact_mod_cast (mul_lt_of_lt_one_right hNR hx.2))
  have hic : (x : ℝ) ∈ Ico ((i : ℝ) / N) (((i : ℝ) + 1) / N) := by
    refine ⟨(div_le_iff₀ hNR).mpr ?_, (lt_div_iff₀ hNR).mpr ?_⟩
    · simpa only [mul_comm] using Int.floor_le ((N : ℝ) * (x : ℝ))
    · simpa only [mul_comm] using Int.lt_floor_add_one ((N : ℝ) * (x : ℝ))
  rw [← hz]
  exact flatPolygon_edist_le_of_mem_Ico g P γ L hL hN hi hiN hic (hseg i hi hiN)


theorem flatPolygon_loopUniformDistance_le (g : SmoothRiemannianMetric I Q)
    (P : FlatteningProfile) (γ c : RegularLoop I Q) (L : ℝ≥0)
    (hL : ∀ x y, riemannianEDistOf g (γ x) (γ y) ≤ (L : ℝ≥0∞) * edist x y)
    {N : ℕ} (hN : 0 < N) (hc : ∀ z, c z = flatPolygon g P N γ z)
    (hseg : ∀ i : ℤ, 0 ≤ i → i < N → IsShortSegment g (polygonVertex γ N i)
      (polygonVertex γ N (i + 1))
      (shortSegment g (polygonVertex γ N i) (polygonVertex γ N (i + 1)))) :
    loopUniformDistance g c.toContinuousLoop γ.toContinuousLoop ≤ 2 * (L : ℝ) / N := by
  apply csSup_le (Set.range_nonempty _)
  rintro r ⟨z, rfl⟩
  have h := flatPolygon_edist_le_of_lipschitz g P γ L hL hN hseg z
  rw [← hc z] at h
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top h).trans_eq
    (ENNReal.toReal_ofReal (by positivity))

end DifferentialGeometry.PDE.RicciFlow.Extinction.Families
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Extinction/Families/FlatPolygonApproximation.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Extinction/Families/FlatPolygonHomotopy.lean ======
section


noncomputable section

open Bundle Manifold Set MeasureTheory
open scoped Manifold ContDiff Topology ENNReal NNReal

namespace DifferentialGeometry.PDE.RicciFlow.Extinction.Families

open Surgery.Topology Width

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {Q : Type*} [TopologicalSpace Q] [ChartedSpace H Q] [IsManifold I ∞ Q]
    [T2Space Q] [CompactSpace Q] [ConnectedSpace Q] [I.Boundaryless]

theorem exists_uniform_flatPolygon_embedding_error {K : Type*} [TopologicalSpace K]
    [CompactSpace K] (g : SmoothRiemannianMetric I Q) (P : FlatteningProfile)
    {d : ℕ} (e : SmoothLoopEmbedding (I := I) (Q := Q) d)
    (Γ : RegularFamily (I := I) (Q := Q) K) {epsilon : ℝ} (hepsilon : 0 < epsilon) :
    ∃ N : ℕ, 2 ≤ N ∧ ∀ n : ℕ, N ≤ n → ∀ k z,
      dist (e.map (flatPolygon g P n (Γ k).1 z)) (e.map ((Γ k).1 z)) < epsilon := by
  obtain ⟨L, hL, _⟩ := regularFamily_uniform_bounds g Γ
  obtain ⟨C, _, hC⟩ := Geometry.exists_riemannian_lipschitz_of_contMDiff g
    (e.smooth.of_le (by simp))
  obtain ⟨radius, hradius, hshort, _, _⟩ := shortSegment_neighborhood g
  obtain ⟨N₀, hN₀, hedge⟩ := exists_uniform_short_polygon_edges g Γ hradius
  obtain ⟨N₁, hN₁⟩ := exists_nat_gt (2 * (C : ℝ) * L / epsilon)
  refine ⟨max N₀ N₁, hN₀.trans (le_max_left _ _), ?_⟩
  intro n hn k z
  have hn₀ : N₀ ≤ n := (le_max_left N₀ N₁).trans hn
  have hn₁ : N₁ ≤ n := (le_max_right N₀ N₁).trans hn
  have hnpos : 0 < n := by omega
  have hnR : (0 : ℝ) < n := by exact_mod_cast hnpos
  have hseg : ∀ i : ℤ, 0 ≤ i → i < n → IsShortSegment g (polygonVertex (Γ k).1 n i)
      (polygonVertex (Γ k).1 n (i + 1))
      (shortSegment g (polygonVertex (Γ k).1 n i) (polygonVertex (Γ k).1 n (i + 1))) :=
    fun i _ _ => (hshort _ _ (hedge n hn₀ k i)).1
  have hbound := (hC (flatPolygon g P n (Γ k).1 z) ((Γ k).1 z)).trans
    (mul_le_mul' le_rfl (flatPolygon_edist_le_of_lipschitz g P (Γ k).1 L (hL k) hnpos hseg z))
  have hlt : (C : ℝ) * (2 * (L : ℝ) / n) < epsilon := by
    have h := (div_lt_iff₀ hepsilon).mp
      (hN₁.trans_le (by exact_mod_cast hn₁ : (N₁ : ℝ) ≤ n))
    calc
      (C : ℝ) * (2 * (L : ℝ) / n) = (2 * (C : ℝ) * L) / n := by ring
      _ < epsilon := (div_lt_iff₀ hnR).mpr (by nlinarith)
  rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul C.coe_nonneg] at hbound
  exact (edist_lt_ofReal).mp (hbound.trans_lt (ENNReal.ofReal_lt_ofReal_iff hepsilon |>.mpr hlt))

theorem exists_uniform_flatPolygon_family_homotopy {K : Type*} [TopologicalSpace K]
    [CompactSpace K] (g : SmoothRiemannianMetric I Q) (P : FlatteningProfile)
    {d : ℕ} (e : SmoothLoopEmbedding (I := I) (Q := Q) d)
    (Γ : RegularFamily (I := I) (Q := Q) K) :
    ∃ N : ℕ, 2 ≤ N ∧ ∀ n : ℕ, N ≤ n →
      ∀ prepared : RegularFamily (I := I) (Q := Q) K,
        (∀ k z, (prepared k).1 z = flatPolygon g P n (Γ k).1 z) →
        ContinuousMap.Homotopic prepared Γ := by
  obtain ⟨epsilon, hepsilon, hhom⟩ := exists_regular_contractible_nearby_homotopy_radius
    (K := K) e
  obtain ⟨N, hN, hclose⟩ := exists_uniform_flatPolygon_embedding_error g P e Γ hepsilon
  refine ⟨N, hN, fun n hn prepared heq => ?_⟩
  obtain ⟨H, _⟩ := hhom Γ prepared (fun k z => by
    change dist (e.map ((prepared k).1 z)) (e.map ((Γ k).1 z)) < epsilon
    rw [heq]
    exact hclose n hn k z)
  exact (show ContinuousMap.Homotopic Γ prepared from ⟨H⟩).symm


theorem exists_uniform_flatPolygon_loop_homotopy {K : Type*} [TopologicalSpace K]
    [CompactSpace K] (g : SmoothRiemannianMetric I Q) (P : FlatteningProfile)
    {d : ℕ} (e : SmoothLoopEmbedding (I := I) (Q := Q) d)
    (Γ : RegularFamily (I := I) (Q := Q) K) :
    ∃ N : ℕ, 2 ≤ N ∧ ∀ n : ℕ, N ≤ n → ∀ k, ∀ c : RegularLoop I Q,
      (∀ z, c z = flatPolygon g P n (Γ k).1 z) →
      ContinuousMap.Homotopic c.toContinuousLoop (Γ k).1.toContinuousLoop := by
  obtain ⟨epsilon, hepsilon, hhom⟩ := exists_regular_nearby_homotopy_radius e
  obtain ⟨N, hN, hclose⟩ := exists_uniform_flatPolygon_embedding_error g P e Γ hepsilon
  refine ⟨N, hN, fun n hn k c heq => ?_⟩
  obtain ⟨R, hR, hz, ho, _⟩ := hhom Unit (fun _ => (Γ k).1) (fun _ => c)
    continuous_const continuous_const (fun _ z => by
      rw [heq]
      exact hclose n hn k z)
  have hp : Joined (Γ k).1.toContinuousLoop c.toContinuousLoop := by
    refine ⟨⟨⟨fun t => (R (t, ())).toContinuousLoop, ?_⟩, ?_, ?_⟩⟩
    · exact regularLoopInclusion.continuous.comp
        (hR.comp (continuous_id.prodMk continuous_const))
    · exact congrArg RegularLoop.toContinuousLoop (hz ())
    · exact congrArg RegularLoop.toContinuousLoop (ho ())
  exact ((DifferentialGeometry.Topology.homotopic_iff_joined _ _).mpr hp).symm

end DifferentialGeometry.PDE.RicciFlow.Extinction.Families
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Extinction/Families/FlatPolygonHomotopy.lean ======

-- ====== begin DifferentialGeometry/Geometry/Metric/Comparison/CurveLengthPartition.lean ======
section


noncomputable section

open Bundle Manifold MeasureTheory Set
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

theorem sum_toReal_riemannianEDistOf_le_arcLength (g : SmoothRiemannianMetric I M)
    {γ : ℝ → M} (hγ : ContMDiff 𝓘(ℝ, ℝ) I 1 γ)
    (a : ℕ → ℝ) (ha : Monotone a) (n : ℕ) :
    (∑ i ∈ Finset.range n, (riemannianEDistOf g (γ (a i)) (γ (a (i + 1)))).toReal) ≤
      Geometry.Riemannian.Variation.arcLength g γ (a 0) (a n) := by
  let v : ℝ → TangentBundle I M := fun t =>
    ⟨γ t, mfderiv 𝓘(ℝ, ℝ) I γ t (1 : ℝ)⟩
  have hv : Continuous v :=
    (hγ.continuous_tangentMap le_rfl).comp
      ((tangentBundleModelSpaceHomeomorph 𝓘(ℝ, ℝ)).symm.continuous.comp
        (continuous_id.prodMk continuous_const))
  let speed : ℝ → ℝ := fun t =>
    Real.sqrt (g.inner (γ t) (mfderiv 𝓘(ℝ, ℝ) I γ t (1 : ℝ))
      (mfderiv 𝓘(ℝ, ℝ) I γ t (1 : ℝ)))
  have hs : Continuous speed := ((metricQuad_cont g).comp hv).sqrt
  calc
    (∑ i ∈ Finset.range n, (riemannianEDistOf g (γ (a i)) (γ (a (i + 1)))).toReal)
        ≤ ∑ i ∈ Finset.range n, ∫ t in (a i)..(a (i + 1)), speed t := by
      apply Finset.sum_le_sum
      intro i _
      have hab : a i ≤ a (i + 1) := ha (Nat.le_succ i)
      have hdist := riemannianEDistOf_le_arcLength g hab hγ.contMDiffOn
      have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top hdist
      have hnonneg : 0 ≤ Geometry.Riemannian.Variation.arcLength g γ (a i) (a (i + 1)) :=
        intervalIntegral.integral_nonneg hab (fun t _ => Real.sqrt_nonneg _)
      rw [ENNReal.toReal_ofReal hnonneg] at h
      exact h
    _ = Geometry.Riemannian.Variation.arcLength g γ (a 0) (a n) :=
      intervalIntegral.sum_integral_adjacent_intervals (fun _ _ => hs.intervalIntegrable _ _)

end DifferentialGeometry
end
end
-- ====== end DifferentialGeometry/Geometry/Metric/Comparison/CurveLengthPartition.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Extinction/Families/FlatPolygonLength.lean ======
section


noncomputable section

open Bundle Manifold MeasureTheory Set
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.PDE.RicciFlow.Extinction.Families

open Surgery.Topology Width CurveShortening

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {Q : Type*} [TopologicalSpace Q] [ChartedSpace H Q] [IsManifold I ∞ Q]

theorem polygonVertex_distance_sum_le_loopLength (g : SmoothRiemannianMetric I Q)
    (γ : RegularLoop I Q) {N : ℕ} (hN : 0 < N) :
    (∑ i : Fin N, (riemannianEDistOf g (polygonVertex γ N i.val)
      (polygonVertex γ N (i.val + 1))).toReal) ≤ loopLength g γ.toContinuousLoop := by
  have hNR : (0 : ℝ) < N := by exact_mod_cast hN
  have hmono : Monotone (fun i : ℕ => (i : ℝ) / N) := by
    intro i j hij
    exact div_le_div_of_nonneg_right (by exact_mod_cast hij) hNR.le
  have h := DifferentialGeometry.sum_toReal_riemannianEDistOf_le_arcLength g
    γ.contMDiff_lift (fun i : ℕ => (i : ℝ) / N) hmono N
  rw [Nat.cast_zero, zero_div, div_self hNR.ne'] at h
  have hlen : DifferentialGeometry.Geometry.Riemannian.Variation.arcLength g
      (fun t : ℝ => γ.toContinuousLoop (t : Surgery.Topology.Circle)) 0 1 =
      loopLength g γ.toContinuousLoop := by
    rw [loopLength, ← restrict_Ioc_eq_restrict_Icc,
      ← intervalIntegral.integral_of_le zero_le_one]
    rfl
  rw [hlen] at h
  rw [Fin.sum_univ_eq_sum_range
    (fun k : ℕ => (riemannianEDistOf g (polygonVertex γ N (k : ℤ))
      (polygonVertex γ N ((k : ℤ) + 1))).toReal)]
  simpa only [polygonVertex, Int.cast_natCast, Int.cast_add, Int.cast_one,
    Nat.cast_add, Nat.cast_one] using h

variable [FiniteDimensional ℝ E] [T2Space Q] [I.Boundaryless]

theorem flatPolygon_loopLength_le (g : SmoothRiemannianMetric I Q) (P : FlatteningProfile)
    {N : ℕ} (hN : 0 < N) (γ c : RegularLoop I Q)
    (hc : ∀ z, c z = flatPolygon g P N γ z)
    (hseg : ∀ i : ℤ, 0 ≤ i → i < N → IsShortSegment g (polygonVertex γ N i)
      (polygonVertex γ N (i + 1))
      (shortSegment g (polygonVertex γ N i) (polygonVertex γ N (i + 1)))) :
    loopLength g c.toContinuousLoop ≤ loopLength g γ.toContinuousLoop := by
  rw [flatPolygon_loopLength_eq_sum g P hN γ c hc hseg]
  exact polygonVertex_distance_sum_le_loopLength g γ hN

theorem initialRamp_flatPolygon_length_le (g : SmoothRiemannianMetric I Q)
    (P : FlatteningProfile) {N : ℕ} (hN : 0 < N) (γ c : RegularLoop I Q)
    (hc : ∀ z, c z = flatPolygon g P N γ z)
    (hseg : ∀ i : ℤ, 0 ≤ i → i < N → IsShortSegment g (polygonVertex γ N i)
      (polygonVertex γ N (i + 1))
      (shortSegment g (polygonVertex γ N i) (polygonVertex γ N (i + 1))))
    (lambda t : ℝ) :
    (initialRamp c).length (fun _ => g) lambda t ≤
      loopLength g γ.toContinuousLoop + |lambda| :=
  (initialRamp_length_le g c lambda t).trans
    (add_le_add_left (flatPolygon_loopLength_le g P hN γ c hc hseg) _)

end DifferentialGeometry.PDE.RicciFlow.Extinction.Families
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Extinction/Families/FlatPolygonLength.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Extinction/Families/FlatPolygonArea.lean ======
section


noncomputable section

open Bundle Manifold Set MeasureTheory
open scoped Manifold ContDiff Topology ENNReal NNReal

namespace DifferentialGeometry.PDE.RicciFlow.Extinction.Families

open Surgery.Topology Width

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {Q : Type*} [TopologicalSpace Q] [ChartedSpace H Q] [IsManifold I ∞ Q]
    [T2Space Q] [CompactSpace Q] [ConnectedSpace Q] [I.Boundaryless]

theorem exists_uniform_flatPolygon_area_error {K : Type*} [TopologicalSpace K] [CompactSpace K]
    (g : SmoothRiemannianMetric I Q) (P : FlatteningProfile)
    (Γ : RegularFamily (I := I) (Q := Q) K) {eta : ℝ} (heta : 0 < eta) :
    ∃ N : ℕ, 2 ≤ N ∧ ∀ n : ℕ, N ≤ n → ∀ k,
      ∀ c : ContractibleRegularLoop (I := I) (Q := Q),
        (∀ z, c.1 z = flatPolygon g P n (Γ k).1 z) →
        |regularLeastArea g c - regularLeastArea g (Γ k)| < eta := by
  obtain ⟨L, hL, hlen⟩ := regularFamily_uniform_bounds g Γ
  obtain ⟨radius, hradius, hshort, _, _⟩ := shortSegment_neighborhood g
  obtain ⟨N₀, hN₀, hedge⟩ := exists_uniform_short_polygon_edges g Γ hradius
  obtain ⟨ρ, C, hρ, hC, harea⟩ := leastArea_nearby_abs_bound g
  obtain ⟨N₁, hN₁⟩ := exists_nat_gt (2 * (L : ℝ) / ρ)
  obtain ⟨N₂, hN₂⟩ := exists_nat_gt (4 * C * (L : ℝ) ^ 2 / eta)
  refine ⟨max N₀ (max N₁ N₂), hN₀.trans (le_max_left _ _), ?_⟩
  intro n hn k c hc
  have hn₀ : N₀ ≤ n := (le_max_left N₀ _).trans hn
  have hn₁ : N₁ ≤ n := (le_max_left N₁ N₂).trans ((le_max_right N₀ _).trans hn)
  have hn₂ : N₂ ≤ n := (le_max_right N₁ N₂).trans ((le_max_right N₀ _).trans hn)
  have hnpos : 0 < n := by omega
  have hnR : (0 : ℝ) < n := by exact_mod_cast hnpos
  have hseg : ∀ i : ℤ, 0 ≤ i → i < n → IsShortSegment g (polygonVertex (Γ k).1 n i)
      (polygonVertex (Γ k).1 n (i + 1))
      (shortSegment g (polygonVertex (Γ k).1 n i) (polygonVertex (Γ k).1 n (i + 1))) :=
    fun i _ _ => (hshort _ _ (hedge n hn₀ k i)).1
  have hdist := flatPolygon_loopUniformDistance_le g P (Γ k).1 c.1 L (hL k) hnpos hc hseg
  have hnear : loopUniformDistance g c.1.toContinuousLoop (Γ k).1.toContinuousLoop < ρ := by
    apply hdist.trans_lt
    apply (div_lt_iff₀ hnR).mpr
    have h := (div_lt_iff₀ hρ).mp
      (hN₁.trans_le (by exact_mod_cast hn₁ : (N₁ : ℝ) ≤ n))
    nlinarith
  have hca : loopLength g c.1.toContinuousLoop ≤ L :=
    (flatPolygon_loopLength_le g P hnpos (Γ k).1 c.1 hc hseg).trans (hlen k)
  have hdnonneg : 0 ≤ loopUniformDistance g c.1.toContinuousLoop (Γ k).1.toContinuousLoop := by
    apply le_csSup_of_le ⟨2 * (L : ℝ) / n, ?_⟩ (Set.mem_range_self (0 : Surgery.Topology.Circle))
      ENNReal.toReal_nonneg
    rintro r ⟨z, rfl⟩
    have hd := flatPolygon_edist_le_of_lipschitz g P (Γ k).1 L (hL k) hnpos hseg z
    rw [← hc z] at hd
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hd).trans_eq
      (ENNReal.toReal_ofReal (by positivity))
  have hestimate := harea c.1.toContinuousLoop (Γ k).1.toContinuousLoop c.2 (Γ k).2
    (c.1.isLipschitz g) ((Γ k).1.isLipschitz g) hnear
  change |regularLeastArea g c - regularLeastArea g (Γ k)| ≤ _ at hestimate
  have hcoef : 0 ≤ C * loopUniformDistance g c.1.toContinuousLoop (Γ k).1.toContinuousLoop :=
    mul_nonneg hC.le hdnonneg
  apply hestimate.trans_lt
  have hsum : loopLength g c.1.toContinuousLoop + loopLength g (Γ k).1.toContinuousLoop ≤ 2 * L := by
    linarith [hlen k]
  apply (mul_le_mul_of_nonneg_left hsum hcoef).trans_lt
  have hmul := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hdist hC.le)
    (by positivity : (0 : ℝ) ≤ 2 * L)
  apply hmul.trans_lt
  have hfin : 4 * C * (L : ℝ) ^ 2 < (n : ℝ) * eta :=
    (div_lt_iff₀ heta).mp (hN₂.trans_le (by exact_mod_cast hn₂ : (N₂ : ℝ) ≤ n))
  calc
    C * (2 * (L : ℝ) / n) * (2 * L) = 4 * C * (L : ℝ) ^ 2 / n := by ring
    _ < eta := (div_lt_iff₀ hnR).mpr (by nlinarith)

end DifferentialGeometry.PDE.RicciFlow.Extinction.Families
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Extinction/Families/FlatPolygonArea.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Extinction/Families/FlatPolygonRegularity.lean ======
section


section

noncomputable section

open Bundle Manifold Set MeasureTheory Filter
open scoped Manifold ContDiff Topology

namespace Function.Periodic

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

private theorem contDiff_of_contDiffAt_Ico {f : ℝ → F} {T : ℝ} {n : ℕ∞ω}
    (hper : Function.Periodic f T) (hT : 0 < T)
    (hlocal : ∀ x ∈ Ico (0 : ℝ) T, ContDiffAt ℝ n f x) :
    ContDiff ℝ n f := by
  apply contDiff_iff_contDiffAt.mpr
  intro x
  have hmem : x - (⌊x / T⌋ : ℝ) * T ∈ Ico (0 : ℝ) T :=
    ⟨Int.sub_floor_div_mul_nonneg x hT, Int.sub_floor_div_mul_lt x hT⟩
  have hc : ContDiffAt ℝ n (fun y : ℝ => f (y - (⌊x / T⌋ : ℝ) * T)) x :=
    (hlocal _ hmem).comp x ((contDiff_id.sub contDiff_const).contDiffAt)
  apply hc.congr_of_eventuallyEq
  exact Filter.Eventually.of_forall fun y => (hper.sub_int_mul_eq ⌊x / T⌋).symm

private lemma interval_grid_cover {N : ℕ} (hN : 0 < N) {x : ℝ} (hx : x ∈ Ico (0 : ℝ) 1) :
    ∃ i : ℤ, 0 ≤ i ∧ i < (N : ℤ) ∧ (x = (i : ℝ) / N ∨ x ∈ Ioo ((i : ℝ) / N) (((i : ℝ) + 1) / N)) := by
  let y : ℝ := (N : ℝ) * x
  let i : ℤ := ⌊y⌋
  have hy0 : 0 ≤ y := by
    dsimp [y]
    exact mul_nonneg (by positivity) hx.1
  have hiy_le : (i : ℝ) ≤ y := by
    dsimp [i]
    exact_mod_cast (Int.floor_le y)
  have hy_lt : y < (i : ℝ) + 1 := by
    dsimp [i]
    exact Int.lt_floor_add_one y
  have hi0 : 0 ≤ i := by
    dsimp [i]
    exact Int.floor_nonneg.mpr hy0
  have hy_ltN : y < (N : ℝ) := by
    dsimp [y]
    nlinarith [mul_lt_mul_of_pos_left hx.2 (by positivity : (0 : ℝ) < N)]
  have hix_lt : i < (N : ℤ) := by
    rw [Int.floor_lt]
    exact_mod_cast hy_ltN
  refine ⟨i, hi0, hix_lt, ?_⟩
  have hNreal : (0 : ℝ) < N := by positivity
  have hlow : (i : ℝ) / N ≤ x := by
    apply (div_le_iff₀ hNreal).2
    nlinarith [hiy_le]
  have hupp : x < ((i : ℝ) + 1) / N := by
    apply (lt_div_iff₀ hNreal).2
    nlinarith [hy_lt]
  rcases eq_or_lt_of_le hlow with hEq | hLt
  · exact Or.inl hEq.symm
  · exact Or.inr ⟨hLt, hupp⟩

private theorem contDiff_of_contDiffAt_grid {f : ℝ → F} {n : ℕ∞ω} {N : ℕ}
    (hper : Function.Periodic f 1) (hN : 0 < N)
    (hvertex : ∀ i : ℤ, 0 ≤ i → i < N → ContDiffAt ℝ n f ((i : ℝ) / N))
    (hedge : ∀ i : ℤ, 0 ≤ i → i < N → ∀ x ∈ Ioo ((i : ℝ) / N) (((i : ℝ) + 1) / N),
      ContDiffAt ℝ n f x) : ContDiff ℝ n f := by
  refine hper.contDiff_of_contDiffAt_Ico zero_lt_one ?_
  intro x hx
  obtain ⟨i, hi, hiN, hxi | hxi⟩ := interval_grid_cover hN hx
  · rw [hxi]
    exact hvertex i hi hiN
  · exact hedge i hi hiN x hxi

end Function.Periodic

namespace DifferentialGeometry.PDE.RicciFlow.Extinction.Families

open Surgery.Topology Width CurveShortening

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [CompleteSpace E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {Q : Type*} [TopologicalSpace Q] [ChartedSpace H Q] [IsManifold I ∞ Q]
    [hT2 : T2Space Q] [hCompact : CompactSpace Q]
    [hConnected : ConnectedSpace Q] [hBoundary : I.Boundaryless]

omit [CompleteSpace E] hT2 hCompact hConnected hBoundary in
theorem contDiffAt_map_flatPolygon_at_vertex (g : SmoothRiemannianMetric I Q)
    (P : FlatteningProfile) {d : ℕ} (e : SmoothLoopEmbedding (I := I) (Q := Q) d) {N : ℕ}
    (hN : 0 < N) (γ : Surgery.Topology.Circle → Q)
    (hseg : ∀ i : ℤ, 0 ≤ i → i < N → IsShortSegment g (polygonVertex γ N i)
      (polygonVertex γ N (i + 1))
      (shortSegment g (polygonVertex γ N i) (polygonVertex γ N (i + 1))))
    {i : ℤ} (hi : 0 ≤ i) (hiN : i < N) :
    ContDiffAt ℝ ∞ (fun x : ℝ => e.map (flatPolygon g P N γ (x : Surgery.Topology.Circle)))
      ((i : ℝ) / N) :=
  (contDiffAt_map_flatPolygon_and_iteratedDeriv_eq_zero g P e hN γ hseg hi hiN).1

omit [CompleteSpace E] hT2 hCompact hConnected hBoundary in
theorem contMDiffAt_flatPolygon_interior (g : SmoothRiemannianMetric I Q)
    (P : FlatteningProfile) {N : ℕ} (hN : 0 < N) (γ : Surgery.Topology.Circle → Q)
    {i : ℤ} (hi : 0 ≤ i) (hiN : i < N)
    (hseg : IsShortSegment g (polygonVertex γ N i) (polygonVertex γ N (i + 1))
      (shortSegment g (polygonVertex γ N i) (polygonVertex γ N (i + 1))))
    {x : ℝ} (hx : x ∈ Ioo ((i : ℝ) / N) (((i : ℝ) + 1) / N)) :
    ContMDiffAt 𝓘(ℝ, ℝ) I ∞
      (fun t : ℝ => flatPolygon g P N γ (t : Surgery.Topology.Circle)) x := by
  have hNR : (0 : ℝ) < N := by exact_mod_cast hN
  have hpiece : ContMDiffOn 𝓘(ℝ, ℝ) I ∞
      (fun t : ℝ => shortSegment g (polygonVertex γ N i) (polygonVertex γ N (i + 1))
        (P.beta ((N : ℝ) * t - i)))
      (Ioo ((i : ℝ) / N) (((i : ℝ) + 1) / N)) := by
    apply contMDiffOn_shortSegment_beta g P hseg (c := (N : ℝ)) (e := -(i : ℝ))
    intro t ht
    have h1 := (div_lt_iff₀ hNR).mp ht.1
    have h2 := (lt_div_iff₀ hNR).mp ht.2
    constructor <;> linarith
  apply (hpiece.contMDiffAt (isOpen_Ioo.mem_nhds hx)).congr_of_eventuallyEq
  filter_upwards [isOpen_Ioo.mem_nhds hx] with t ht
  exact flatPolygon_apply_of_mem_Ico g P N γ hN hi hiN ⟨ht.1.le, ht.2⟩

omit [CompleteSpace E] hT2 hCompact hConnected in
private theorem contMDiffAt_of_contDiffAt_comp_embedding {d : ℕ}
    (e : SmoothLoopEmbedding (I := I) (Q := Q) d) {f : ℝ → Q} {x : ℝ}
    (hf : ContDiffAt ℝ ∞ (e.map ∘ f) x) : ContMDiffAt 𝓘(ℝ, ℝ) I ∞ f x := by
  obtain ⟨r, U, hU, hxU, hr, hleft⟩ :=
    DifferentialGeometry.Geometry.exists_local_retraction_of_embedding
      e.smooth e.isClosedEmbedding.isEmbedding (f x) (e.injective_mfderiv (f x))
  have hcomp : ContMDiffAt 𝓘(ℝ, ℝ) I ∞ (r ∘ e.map ∘ f) x :=
    (hr.contMDiffAt (hU.mem_nhds hxU)).comp x hf.contMDiffAt
  apply hcomp.congr_of_eventuallyEq
  filter_upwards [hf.continuousAt (hU.mem_nhds hxU)] with y hy
  exact (hleft (f y) hy).symm

omit [CompleteSpace E] hT2 hCompact hConnected in
theorem contMDiff_flatPolygon (g : SmoothRiemannianMetric I Q)
    (P : FlatteningProfile) {d : ℕ} (e : SmoothLoopEmbedding (I := I) (Q := Q) d) {N : ℕ}
    (hN : 0 < N) (γ : Surgery.Topology.Circle → Q)
    (hseg : ∀ i : ℤ, 0 ≤ i → i < N → IsShortSegment g (polygonVertex γ N i)
      (polygonVertex γ N (i + 1))
      (shortSegment g (polygonVertex γ N i) (polygonVertex γ N (i + 1)))) :
    ContMDiff 𝓘(ℝ, ℝ) I ∞
      (fun x : ℝ => flatPolygon g P N γ (x : Surgery.Topology.Circle)) := by
  have hper : Function.Periodic
      (fun x : ℝ => e.map (flatPolygon g P N γ (x : Surgery.Topology.Circle))) 1 := by
    intro x
    exact congrArg e.map (flatPolygon_add_one g P N γ x)
  have hglobal : ContDiff ℝ ∞
      (fun x : ℝ => e.map (flatPolygon g P N γ (x : Surgery.Topology.Circle))) := by
    apply Function.Periodic.contDiff_of_contDiffAt_grid hper hN
    · intro i hi hiN
      exact contDiffAt_map_flatPolygon_at_vertex g P e hN γ hseg hi hiN
    · intro i hi hiN x hx
      exact (e.smooth.contMDiffAt.comp x
        (contMDiffAt_flatPolygon_interior g P hN γ hi hiN (hseg i hi hiN) hx)).contDiffAt
  intro x
  exact contMDiffAt_of_contDiffAt_comp_embedding e hglobal.contDiffAt

end DifferentialGeometry.PDE.RicciFlow.Extinction.Families

end

end

section

noncomputable section

open Bundle Manifold Set MeasureTheory Filter
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.PDE.RicciFlow.Extinction.Families

open DifferentialGeometry.Analysis

open Surgery.Topology Width CurveShortening

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {Q : Type*} [TopologicalSpace Q] [ChartedSpace H Q] [IsManifold I ∞ Q]

omit [TopologicalSpace Q] in
private theorem polygonVertex_period (γ : Surgery.Topology.Circle → Q) {N : ℕ}
    (hN : 0 < N) : polygonVertex γ N (N : ℤ) = polygonVertex γ N 0 := by
  have hNne : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  simp only [polygonVertex, Int.cast_natCast, div_self hNne, Int.cast_zero, zero_div]
  exact congrArg γ (AddCircle.coe_period (p := (1 : ℝ)))

theorem flatPolygon_apply_of_mem_Icc (g : SmoothRiemannianMetric I Q)
    (P : FlatteningProfile) {N : ℕ} (hN : 0 < N) (γ : Surgery.Topology.Circle → Q)
    (hseg : ∀ i : ℤ, 0 ≤ i → i < N → IsShortSegment g (polygonVertex γ N i)
      (polygonVertex γ N (i + 1))
      (shortSegment g (polygonVertex γ N i) (polygonVertex γ N (i + 1))))
    {i : ℤ} (hi : 0 ≤ i) (hiN : i < N) {x : ℝ}
    (hx : x ∈ Icc ((i : ℝ) / N) (((i : ℝ) + 1) / N)) :
    flatPolygon g P N γ (x : Surgery.Topology.Circle) =
      shortSegment g (polygonVertex γ N i) (polygonVertex γ N (i + 1))
        (P.beta ((N : ℝ) * x - i)) := by
  rcases eq_or_lt_of_le hx.2 with hx' | hx'
  · subst x
    have hNR : (0 : ℝ) < N := by exact_mod_cast hN
    rw [mul_div_cancel₀ _ hNR.ne', add_sub_cancel_left, P.beta_one, (hseg i hi hiN).2.2.2.1]
    by_cases hi' : i + 1 < N
    · have hi0 : 0 ≤ i + 1 := by omega
      have hinterval : (((i : ℝ) + 1) / N) ∈
          Ico (((i + 1 : ℤ) : ℝ) / N) ((((i + 1 : ℤ) : ℝ) + 1) / N) := by
        constructor
        · norm_cast
        · push_cast
          exact (div_lt_div_iff_of_pos_right hNR).mpr (by linarith)
      rw [flatPolygon_apply_of_mem_Ico g P N γ hN hi0 hi' hinterval]
      have hcast : (((i + 1 : ℤ) : ℝ)) = (i : ℝ) + 1 := by push_cast; rfl
      rw [mul_div_cancel₀ _ hNR.ne', ← hcast, sub_self, P.beta_zero]
      exact (hseg (i + 1) hi0 hi').2.2.1
    · have hiEq : i + 1 = N := by omega
      have hcast : (i : ℝ) + 1 = (N : ℝ) := by exact_mod_cast hiEq
      rw [hcast, div_self hNR.ne']
      have hper := flatPolygon_add_one g P N γ 0
      simp only [zero_add] at hper
      rw [hper]
      have hx0 : (0 : ℝ) ∈ Ico (0 : ℝ) 1 := by norm_num
      rw [flatPolygon_coe_apply g P N γ hx0]
      simp only [mul_zero, Int.floor_zero, zero_add, Int.cast_zero, sub_zero, P.beta_zero]
      have hzero : shortSegment g (polygonVertex γ N 0) (polygonVertex γ N 1) 0 =
          polygonVertex γ N 0 := by
        simpa only [zero_add] using (hseg 0 (by omega) (by exact_mod_cast hN)).2.2.1
      rw [hzero, hiEq]
      exact (polygonVertex_period γ hN).symm
  · exact flatPolygon_apply_of_mem_Ico g P N γ hN hi hiN ⟨hx.1, hx'⟩

end DifferentialGeometry.PDE.RicciFlow.Extinction.Families

end

end

section

noncomputable section

open Bundle Manifold Set MeasureTheory Filter
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.PDE.RicciFlow.Extinction.Families

open Surgery.Topology Width CurveShortening

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {Q : Type*} [TopologicalSpace Q] [ChartedSpace H Q] [IsManifold I ∞ Q]

theorem continuousOn_shortSegment_flat_piece_jets
    (g : SmoothRiemannianMetric I Q) (P : FlatteningProfile) {d : ℕ}
    (e : SmoothLoopEmbedding (I := I) (Q := Q) d) {N : ℕ} (hN : 0 < N)
    {K : Type*} [TopologicalSpace K] {v w : K → Q}
    (hv : Continuous v) (hw : Continuous w)
    {U : Set (Q × Q)} (hU : IsOpen U)
    (hshort : ContMDiffOn ((I.prod I).prod 𝓘(ℝ, ℝ)) I ∞
      (fun z : (Q × Q) × ℝ => shortSegment g z.1.1 z.1.2 z.2)
      (U ×ˢ Ioo (-1 : ℝ) 2))
    (hvw : ∀ k, (v k, w k) ∈ U) (i : ℤ) (j : ℕ) :
    ContinuousOn (fun q : K × ℝ =>
      iteratedDeriv j (fun t => e.map
        (shortSegment g (v q.1) (w q.1) (P.beta ((N : ℝ) * t - i)))) q.2)
      (univ ×ˢ Icc ((i : ℝ) / N) (((i : ℝ) + 1) / N)) := by
  apply DifferentialGeometry.Analysis.continuousOn_iteratedDeriv_parameter_comp
    (I := I.prod I) hU isOpen_Ioo (e.smooth.comp_contMDiffOn hshort)
    (hv.prodMk hw) hvw
    (P.contDiff_beta.comp ((contDiff_const.mul contDiff_id).sub contDiff_const))
  intro t ht
  have hNR : (0 : ℝ) < N := by exact_mod_cast hN
  have hl := (div_le_iff₀ hNR).mp ht.1
  have hr := (le_div_iff₀ hNR).mp ht.2
  have hbeta := P.beta_mem_Icc (show (N : ℝ) * t - i ∈ Icc (0 : ℝ) 1 by
    constructor <;> linarith)
  change P.beta ((N : ℝ) * t - i) ∈ Ioo (-1 : ℝ) 2
  constructor <;> linarith [hbeta.1, hbeta.2]

end DifferentialGeometry.PDE.RicciFlow.Extinction.Families

namespace DifferentialGeometry.PDE.RicciFlow.Extinction.Families

open Surgery.Topology Width CurveShortening

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {Q : Type*} [TopologicalSpace Q] [ChartedSpace H Q] [IsManifold I ∞ Q]

private theorem contMDiffAt_shortSegment_flat_piece
    (g : SmoothRiemannianMetric I Q) (P : FlatteningProfile) {N : ℕ} (hN : 0 < N)
    {p q : Q} (hseg : IsShortSegment g p q (shortSegment g p q))
    (i : ℤ) {x : ℝ} (hx : x ∈ Icc ((i : ℝ) / N) (((i : ℝ) + 1) / N)) :
    ContMDiffAt 𝓘(ℝ, ℝ) I ∞
      (fun t : ℝ => shortSegment g p q (P.beta ((N : ℝ) * t - i))) x := by
  have hNR : (0 : ℝ) < N := by exact_mod_cast hN
  have hl := (div_le_iff₀ hNR).mp hx.1
  have hr := (le_div_iff₀ hNR).mp hx.2
  have hbeta := P.beta_mem_Icc (show (N : ℝ) * x - i ∈ Icc (0 : ℝ) 1 by
    constructor <;> linarith)
  have hmem : P.beta ((N : ℝ) * x - i) ∈ Ioo (-1 : ℝ) 2 := by
    constructor <;> linarith [hbeta.1, hbeta.2]
  exact (hseg.1.contMDiffAt (isOpen_Ioo.mem_nhds hmem)).comp x
    (P.contDiff_beta.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)).contMDiff.contMDiffAt

private theorem continuousOn_flatPolygon_jets_piece [I.Boundaryless]
    (g : SmoothRiemannianMetric I Q) (P : FlatteningProfile) {d : ℕ}
    (e : SmoothLoopEmbedding (I := I) (Q := Q) d) {N : ℕ} (hN : 0 < N)
    {K : Type*} [TopologicalSpace K] (v : K → Surgery.Topology.Circle → Q)
    (hv : ∀ i : ℤ, Continuous (fun k => polygonVertex (v k) N i))
    (hseg : ∀ k (i : ℤ), 0 ≤ i → i < N →
      IsShortSegment g (polygonVertex (v k) N i) (polygonVertex (v k) N (i + 1))
        (shortSegment g (polygonVertex (v k) N i) (polygonVertex (v k) N (i + 1))))
    {U : Set (Q × Q)} (hU : IsOpen U)
    (hshort : ContMDiffOn ((I.prod I).prod 𝓘(ℝ, ℝ)) I ∞
      (fun z : (Q × Q) × ℝ => shortSegment g z.1.1 z.1.2 z.2)
      (U ×ˢ Ioo (-1 : ℝ) 2))
    (hvU : ∀ k (i : ℤ), 0 ≤ i → i < N →
      (polygonVertex (v k) N i, polygonVertex (v k) N (i + 1)) ∈ U)
    {i : ℤ} (hi : 0 ≤ i) (hiN : i < N) (j : ℕ) :
    ContinuousOn (fun q : K × ℝ => iteratedDeriv j
      (fun t : ℝ => e.map (flatPolygon g P N (v q.1) (t : Surgery.Topology.Circle))) q.2)
      (univ ×ˢ Icc ((i : ℝ) / N) (((i : ℝ) + 1) / N)) := by
  have hc := continuousOn_shortSegment_flat_piece_jets g P e hN (hv i) (hv (i + 1))
    hU hshort (fun k => hvU k i hi hiN) i j
  apply hc.congr
  intro q hq
  have hab : (i : ℝ) / N < ((i : ℝ) + 1) / N := by
    exact (div_lt_div_iff_of_pos_right (by exact_mod_cast hN)).mpr (by linarith)
  have hflat : ContDiffAt ℝ j
      (fun t : ℝ => e.map (flatPolygon g P N (v q.1) (t : Surgery.Topology.Circle))) q.2 :=
    ((e.smooth.comp (contMDiff_flatPolygon g P e hN (v q.1) (hseg q.1))).contDiff.of_le
      (show (j : ℕ∞ω) ≤ ∞ by exact_mod_cast le_top)).contDiffAt
  have hpiece : ContDiffAt ℝ j
      (fun t => e.map (shortSegment g (polygonVertex (v q.1) N i)
        (polygonVertex (v q.1) N (i + 1)) (P.beta ((N : ℝ) * t - i)))) q.2 :=
    ((e.smooth.contMDiffAt.comp q.2
      (contMDiffAt_shortSegment_flat_piece g P hN (hseg q.1 i hi hiN) i hq.2)).contDiffAt.of_le
      (show (j : ℕ∞ω) ≤ ∞ by exact_mod_cast le_top))
  dsimp only
  rw [← iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc hab) hflat hq.2,
    ← iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc hab) hpiece hq.2]
  apply iteratedDerivWithin_congr _ hq.2
  intro t ht
  exact congrArg e.map (flatPolygon_apply_of_mem_Icc g P hN (v q.1) (hseg q.1) hi hiN ht)

private theorem continuousOn_unit_strip_of_subdivision
    {K X : Type*} [TopologicalSpace K] [TopologicalSpace X]
    {g : K × ℝ → X} {N : ℕ} (hN : 0 < N)
    (hpiece : ∀ i : Fin N, ContinuousOn g
      (univ ×ˢ Icc ((i.val : ℝ) / N) (((i.val : ℝ) + 1) / N))) :
    ContinuousOn g (univ ×ˢ Icc (0 : ℝ) 1) := by
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  have hchain : ∀ k : ℕ, k ≤ N → ContinuousOn g
      (univ ×ˢ Icc (0 : ℝ) ((k : ℝ) / N)) := by
    intro k
    induction k with
    | zero =>
      intro _
      apply (hpiece ⟨0, hN⟩).mono
      intro p hp
      simp only [Nat.cast_zero, zero_div, zero_add, mem_prod, mem_univ, true_and,
        mem_Icc] at hp ⊢
      refine ⟨hp.1, hp.2.trans ?_⟩
      positivity
    | succ k ih =>
      intro hk
      have hkN : k < N := Nat.lt_of_lt_of_le (Nat.lt_succ_self k) hk
      have hc := (ih (Nat.le_of_succ_le hk)).union_of_isClosed (hpiece ⟨k, hkN⟩)
        (isClosed_univ.prod isClosed_Icc) (isClosed_univ.prod isClosed_Icc)
      have h0 : (0 : ℝ) ≤ (k : ℝ) / N := by positivity
      have hstep : (k : ℝ) / N ≤ ((k : ℝ) + 1) / N :=
        (div_le_div_iff_of_pos_right hNpos).mpr (le_add_of_nonneg_right zero_le_one)
      rw [← prod_union, Icc_union_Icc_eq_Icc h0 hstep] at hc
      simpa only [Nat.cast_add, Nat.cast_one] using hc
  simpa only [div_self hNpos.ne'] using hchain N le_rfl


private theorem continuousOn_flatPolygon_jets_of_grid
    {K F : Type*} [TopologicalSpace K] [TopologicalSpace F]
    {N : ℕ} (hN : 0 < N)
    {G : K × ℝ → F}
    (hpiece : ∀ i : Fin N, ContinuousOn G
      (univ ×ˢ Icc ((i.val : ℝ) / N) (((i.val : ℝ) + 1) / N)))
    (hper : ∀ k t, G (k, t + 1) = G (k, t)) :
    Continuous G := by
  have hstrip : ContinuousOn G (univ ×ˢ Icc (0 : ℝ) 1) := by
    apply continuousOn_unit_strip_of_subdivision hN hpiece
  exact DifferentialGeometry.Topology.continuous_of_continuousOn_Icc_of_add_one hstrip hper

theorem continuous_flatPolygon_jets_of_shortSegment [I.Boundaryless]
    (g : SmoothRiemannianMetric I Q) (P : FlatteningProfile) {d : ℕ}
    (e : SmoothLoopEmbedding (I := I) (Q := Q) d) {N : ℕ} (hN : 0 < N)
    {K : Type*} [TopologicalSpace K] (v : K → Surgery.Topology.Circle → Q)
    (hv : ∀ i : ℤ, Continuous (fun k => polygonVertex (v k) N i))
    (hseg : ∀ k (i : ℤ), 0 ≤ i → i < N →
      IsShortSegment g (polygonVertex (v k) N i) (polygonVertex (v k) N (i + 1))
        (shortSegment g (polygonVertex (v k) N i) (polygonVertex (v k) N (i + 1))))
    {U : Set (Q × Q)} (hU : IsOpen U)
    (hshort : ContMDiffOn ((I.prod I).prod 𝓘(ℝ, ℝ)) I ∞
      (fun z : (Q × Q) × ℝ => shortSegment g z.1.1 z.1.2 z.2)
      (U ×ˢ Ioo (-1 : ℝ) 2))
    (hvU : ∀ k (i : ℤ), 0 ≤ i → i < N →
      (polygonVertex (v k) N i, polygonVertex (v k) N (i + 1)) ∈ U) (j : ℕ) :
    Continuous (fun q : K × ℝ => iteratedDeriv j
      (fun t : ℝ => e.map (flatPolygon g P N (v q.1) (t : Surgery.Topology.Circle))) q.2) := by
  apply continuousOn_flatPolygon_jets_of_grid hN
  · intro i
    simpa only [Int.cast_natCast] using
      continuousOn_flatPolygon_jets_piece g P e hN v hv hseg hU hshort hvU
        (i := (i.val : ℤ)) (by omega) (by exact_mod_cast i.isLt) j
  · intro k t
    have hp : Function.Periodic
        (fun t : ℝ => e.map (flatPolygon g P N (v k) (t : Surgery.Topology.Circle))) 1 := by
      intro t
      exact congrArg e.map (flatPolygon_add_one g P N (v k) t)
    exact DifferentialGeometry.Topology.periodic_iteratedDeriv hp j t

end DifferentialGeometry.PDE.RicciFlow.Extinction.Families

end

end

section

noncomputable section
open Bundle Manifold Set MeasureTheory Filter
open scoped Manifold ContDiff Topology ENNReal
namespace DifferentialGeometry.PDE.RicciFlow.Extinction.Families
open Surgery.Topology Width CurveShortening
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
 [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
 {Q : Type*} [TopologicalSpace Q] [ChartedSpace H Q] [IsManifold I ∞ Q]

omit [TopologicalSpace Q] in
private theorem polygonVertex_emod (γ : Surgery.Topology.Circle → Q) {N : ℕ} (hN : 0 < N)
    (i : ℤ) : polygonVertex γ N i = polygonVertex γ N (i % N) := by
  have hNne : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  have hdecomp : (i : ℝ) / N = ((i % N : ℤ) : ℝ) / N + ((i / N : ℤ) : ℝ) := by
    have hi := Int.emod_add_mul_ediv i N
    have hiR := congrArg (fun z : ℤ => (z : ℝ)) hi
    push_cast at hiR
    rw [div_eq_iff hNne]
    field_simp
    nlinarith
  simp only [polygonVertex, hdecomp]
  have hcoe : ((((i / N : ℤ) : ℝ)) : Surgery.Topology.Circle) = 0 := by
    have hz : (((i / N : ℤ) : ℝ)) = (i / N) • (1 : ℝ) := by simp
    rw [hz, AddCircle.coe_zsmul, AddCircle.coe_period, zsmul_zero]
  rw [AddCircle.coe_add, hcoe, add_zero]

theorem continuous_polygonVertex_of_fin {N : ℕ} (hN : 0 < N)
    {K : Type*} [TopologicalSpace K] (v : K → Surgery.Topology.Circle → Q)
    (hv : ∀ i : Fin N, Continuous (fun k => polygonVertex (v k) N i.val))
    (i : ℤ) : Continuous (fun k => polygonVertex (v k) N i) := by
  have hr0 : 0 ≤ i % N := Int.emod_nonneg i (by omega)
  have hrN : i % N < N := Int.emod_lt_of_pos i (by exact_mod_cast hN)
  let r : Fin N := ⟨(i % N).toNat, by omega⟩
  have heq (k : K) : polygonVertex (v k) N i = polygonVertex (v k) N r.val := by
    rw [polygonVertex_emod (v k) hN i]
    congr 1
    dsimp [r]
    exact (Int.toNat_of_nonneg hr0).symm
  exact (hv r).congr (fun k => (heq k).symm)

omit [FiniteDimensional ℝ E] in
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
private theorem isOpen_shortSegment_pairs [RegularSpace Q]
    (g : SmoothRiemannianMetric I Q) (radius : ℝ) :
    IsOpen {pq : Q × Q | riemannianEDistOf g pq.1 pq.2 < ENNReal.ofReal radius} := by
  let : RiemannianBundle (TangentSpace I : Q → Type _) := ⟨g.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle E (TangentSpace I : Q → Type _) :=
    ⟨⟨g.inner, g.contMDiff.continuous, by intro x v w; rfl⟩⟩
  let : PseudoEMetricSpace Q := .ofRiemannianMetric I Q
  change IsOpen {pq : Q × Q | edist pq.1 pq.2 < ENNReal.ofReal radius}
  exact isOpen_lt continuous_edist continuous_const

theorem continuous_flatPolygon_jets_of_radius [I.Boundaryless] [RegularSpace Q]
    (g : SmoothRiemannianMetric I Q) (P : FlatteningProfile) {d : ℕ}
    (e : SmoothLoopEmbedding (I := I) (Q := Q) d) {radius : ℝ}
    (hsegment : ∀ p q, riemannianEDistOf g p q < ENNReal.ofReal radius →
      IsShortSegment g p q (shortSegment g p q))
    (hshort : ContMDiffOn ((I.prod I).prod 𝓘(ℝ, ℝ)) I ∞
      (fun z : (Q × Q) × ℝ => shortSegment g z.1.1 z.1.2 z.2)
      ({pq : Q × Q | riemannianEDistOf g pq.1 pq.2 < ENNReal.ofReal radius} ×ˢ
        Ioo (-1 : ℝ) 2))
    {N : ℕ} (hN : 0 < N)
    {K : Type*} [TopologicalSpace K] (v : K → Surgery.Topology.Circle → Q)
    (hv : ∀ i : Fin N, Continuous (fun k => polygonVertex (v k) N i.val))
    (hedges : ∀ k (i : Fin N), riemannianEDistOf g (polygonVertex (v k) N i.val)
      (polygonVertex (v k) N (i.val + 1)) < ENNReal.ofReal radius) (j : ℕ) :
    Continuous (fun q : K × ℝ => iteratedDeriv j
      (fun t : ℝ => e.map (flatPolygon g P N (v q.1) (t : Surgery.Topology.Circle))) q.2) := by
  have hcanonical : ∀ k (i : ℤ), 0 ≤ i → i < N →
      riemannianEDistOf g (polygonVertex (v k) N i)
        (polygonVertex (v k) N (i + 1)) < ENNReal.ofReal radius := by
    intro k i hi hiN
    let ii : Fin N := ⟨i.toNat, by omega⟩
    have hiCast : (ii.val : ℤ) = i := Int.toNat_of_nonneg hi
    simpa only [hiCast] using hedges k ii
  exact continuous_flatPolygon_jets_of_shortSegment g P e hN v
    (continuous_polygonVertex_of_fin hN v hv)
    (fun k i hi hiN => hsegment _ _ (hcanonical k i hi hiN))
    (isOpen_shortSegment_pairs g radius) hshort hcanonical j

end DifferentialGeometry.PDE.RicciFlow.Extinction.Families

end

end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Extinction/Families/FlatPolygonRegularity.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Extinction/Families/FlatPolygonBounds.lean ======
section


noncomputable section

open Bundle Manifold Set MeasureTheory Filter
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.PDE.RicciFlow.Extinction.Families

open Surgery.Topology Width CurveShortening

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {Q : Type*} [TopologicalSpace Q] [ChartedSpace H Q] [IsManifold I ∞ Q]
    [T2Space Q] [CompactSpace Q] [ConnectedSpace Q] [I.Boundaryless]

theorem rfs_flat_polygon_bounds (g : SmoothRiemannianMetric I Q)
    (P : FlatteningProfile) {d : ℕ} (e : SmoothLoopEmbedding (I := I) (Q := Q) d) :
    ∃ radius : ℝ, 0 < radius ∧
      (∀ (N : ℕ), 2 ≤ N → ∀ γ : RegularLoop I Q,
        (∀ i : Fin N, riemannianEDistOf g (polygonVertex γ N i.val)
          (polygonVertex γ N (i.val + 1)) < ENNReal.ofReal radius) →
        ∃ c : RegularLoop I Q,
          (∀ z, c z = flatPolygon g P N γ z) ∧
          ContMDiff 𝓘(ℝ, ℝ) I ∞ (loopLift c.toContinuousLoop) ∧
          (∀ (i : ℤ) (m : ℕ), 0 < m →
            iteratedDeriv m (e.map ∘ loopLift c.toContinuousLoop) ((i : ℝ) / N) = 0) ∧
          loopLength g c.toContinuousLoop =
            ∑ i : Fin N, (riemannianEDistOf g (polygonVertex γ N i.val)
              (polygonVertex γ N (i.val + 1))).toReal ∧
          loopLength g c.toContinuousLoop ≤ loopLength g γ.toContinuousLoop ∧
          ∀ lambda : ℝ, 0 < lambda → lambda ≤ 1 →
            (initialRamp c).SmoothOn (I := I) univ ∧
            (initialRamp c).IsRampOn (fun _ => g) lambda univ ∧
            (initialRamp c).length (fun _ => g) lambda 0 ≤ loopLength g γ.toContinuousLoop + 1 ∧
            (initialRamp c).totalCurvature (fun _ => g) lambda 0 ≤ (N : ℝ) * Real.pi) ∧
      (∀ (K : Type*) [TopologicalSpace K] (N : ℕ), 2 ≤ N →
        ∀ v : K → Surgery.Topology.Circle → Q,
          (∀ i : Fin N, Continuous (fun k => polygonVertex (v k) N i.val)) →
          (∀ k (i : Fin N), riemannianEDistOf g (polygonVertex (v k) N i.val)
            (polygonVertex (v k) N (i.val + 1)) < ENNReal.ofReal radius) →
          ∀ m : ℕ, Continuous (fun p : K × ℝ =>
            iteratedDeriv m (fun x : ℝ =>
              e.map (flatPolygon g P N (v p.1) (x : Surgery.Topology.Circle))) p.2)) := by
  obtain ⟨radius, hradius, hsegment, hsmooth, _hdiag⟩ := shortSegment_neighborhood g
  refine ⟨radius, hradius, ?_, ?_⟩
  · intro N hN γ hedges
    have hNpos : 0 < N := by omega
    have hseg : ∀ i : ℤ, 0 ≤ i → i < N → IsShortSegment g (polygonVertex γ N i)
        (polygonVertex γ N (i + 1))
        (shortSegment g (polygonVertex γ N i) (polygonVertex γ N (i + 1))) := by
      intro i hi hiN
      let ii : Fin N := ⟨i.toNat, by omega⟩
      have hiCast : (ii.val : ℤ) = i := Int.toNat_of_nonneg hi
      exact (hsegment _ _ (by simpa only [hiCast] using hedges ii)).1
    have hcd := contMDiff_flatPolygon g P e hNpos γ hseg
    let c : RegularLoop I Q := flatPolygonLoop g P N γ hcd
    have hc : ∀ z, c z = flatPolygon g P N γ z := fun _ => rfl
    refine ⟨c, hc, hcd, ?_, flatPolygon_loopLength_eq_sum g P hNpos γ c hc hseg,
      flatPolygon_loopLength_le g P hNpos γ c hc hseg, ?_⟩
    · intro i m hm
      set F : ℝ → EuclideanSpace ℝ (Fin d) :=
        fun x : ℝ => e.map (flatPolygon g P N γ (x : Surgery.Topology.Circle)) with hF
      change iteratedDeriv m F ((i : ℝ) / N) = 0
      set q : ℤ := i / N with hq
      set r : ℤ := i % N with hr
      have hdec : i = N * q + r := by
        rw [hq, hr]
        exact (Int.mul_ediv_add_emod i N).symm
      have hiR : (i : ℝ) = (N : ℝ) * (q : ℝ) + (r : ℝ) := by
        have h := congrArg (fun z : ℤ => (z : ℝ)) hdec
        push_cast at h
        linarith
      have hdiv : (i : ℝ) / N = (q : ℝ) + (r : ℝ) / N := by
        rw [hiR]
        field_simp
      have hper : (fun y : ℝ => F (y + (q : ℝ))) = F := by
        funext y
        rw [hF]
        change e.map (flatPolygon g P N γ ((y + (q : ℝ) : ℝ) : Surgery.Topology.Circle)) =
          e.map (flatPolygon g P N γ (y : Surgery.Topology.Circle))
        rw [flatPolygon_add_int g P N γ q y]
      have hshift : iteratedDeriv m F ((r : ℝ) / N) =
          iteratedDeriv m F ((r : ℝ) / N + (q : ℝ)) := by
        have hcomp := congrArg (iteratedDeriv m) hper
        have h := congrArg (fun G : ℝ → EuclideanSpace ℝ (Fin d) => G ((r : ℝ) / N)) hcomp
        rw [iteratedDeriv_comp_add_const] at h
        simpa using h.symm
      have hzero : iteratedDeriv m F ((r : ℝ) / N) = 0 :=
        iteratedDeriv_map_flatPolygon_eq_zero g P e hNpos γ hseg
          (Int.emod_nonneg i (by omega)) (Int.emod_lt_of_pos i (by exact_mod_cast hNpos)) hm
      rw [hdiv, add_comm ((q : ℝ)) ((r : ℝ) / N), ← hshift]
      exact hzero
    · intro lambda hlambda hlambda_one
      refine ⟨initialRamp_smoothOn hcd, initialRamp_isRampOn g hlambda c, ?_, ?_⟩
      · have hlen := initialRamp_flatPolygon_length_le g P hNpos γ c hc hseg lambda 0
        rw [abs_of_pos hlambda] at hlen
        exact hlen.trans (add_le_add_right hlambda_one _)
      · change (initialRamp (flatPolygon g P N γ)).totalCurvature (fun _ => g) lambda 0 ≤ _
        exact initialRamp_flatPolygon_totalCurvature_le g P hNpos γ hseg hlambda 0
  · intro K _ N hN v hv hedges m
    exact continuous_flatPolygon_jets_of_radius g P e
      (fun p q h => (hsegment p q h).1) hsmooth (by omega) v hv hedges m

end DifferentialGeometry.PDE.RicciFlow.Extinction.Families
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Extinction/Families/FlatPolygonBounds.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Extinction/Families/PreparedFamily.lean ======
section


noncomputable section

open Bundle Manifold Set MeasureTheory
open scoped Manifold ContDiff Topology ENNReal NNReal

namespace DifferentialGeometry.PDE.RicciFlow.Extinction.Families

open Surgery.Topology Width CurveShortening

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {Q : Type*} [TopologicalSpace Q] [ChartedSpace H Q] [IsManifold I ∞ Q]
    [T2Space Q] [CompactSpace Q] [ConnectedSpace Q] [I.Boundaryless]

theorem rfs_prepared_family (g : SmoothRiemannianMetric I Q) {d : ℕ}
    (e : SmoothLoopEmbedding (I := I) (Q := Q) d)
    (Γ : RegularFamily (I := I) (Q := Q) (Sphere 2)) (eta : ℝ) (heta : 0 < eta) :
    ∃ P : FlatteningProfile, ∃ N : ℕ, 2 ≤ N ∧
      ∃ prepared : RegularFamily (I := I) (Q := Q) (Sphere 2),
        (∀ p z, (prepared p).1 z = flatPolygon g P N (Γ p).1 z) ∧
        HasContinuousSmoothLoopJets e prepared ∧
        ContinuousMap.Homotopic prepared Γ ∧
        (∀ p, |regularLeastArea g (prepared p) - regularLeastArea g (Γ p)| < eta) ∧
        let L₀ := 1 + sSup (Set.range (fun p => loopLength g (Γ p).1.toContinuousLoop))
        let Theta₀ := (N : ℝ) * Real.pi
        let Ainit := familyMaximum g Γ + eta
        0 ≤ L₀ ∧ 0 ≤ Theta₀ ∧ 0 ≤ Ainit ∧
          ∀ p (lambda : ℝ), 0 < lambda → lambda ≤ 1 →
            (initialRamp (prepared p).1).SmoothOn (I := I) univ ∧
            (initialRamp (prepared p).1).IsRampOn (fun _ => g) lambda univ ∧
            (initialRamp (prepared p).1).length (fun _ => g) lambda 0 ≤ L₀ ∧
            (initialRamp (prepared p).1).totalCurvature (fun _ => g) lambda 0 ≤ Theta₀ ∧
            regularLeastArea g (prepared p) ≤ Ainit := by
  let P : FlatteningProfile := Classical.choice flatteningProfile_exists
  obtain ⟨radius, hradius, hbound, hjets⟩ := rfs_flat_polygon_bounds g P e
  obtain ⟨rho, hrho, hshort, _, _⟩ := shortSegment_neighborhood g
  obtain ⟨N₀, hN₀, hedges⟩ := exists_uniform_short_polygon_edges g Γ
    (lt_min hradius hrho)
  obtain ⟨N₁, _, harea⟩ := exists_uniform_flatPolygon_area_error g P Γ heta
  obtain ⟨N₂, _, hhom⟩ := exists_uniform_flatPolygon_family_homotopy g P e Γ
  obtain ⟨N₃, _, hloop⟩ := exists_uniform_flatPolygon_loop_homotopy g P e Γ
  let N := max N₀ (max N₁ (max N₂ N₃))
  have h0 : N₀ ≤ N := le_max_left _ _
  have h1 : N₁ ≤ N := (le_max_left N₁ _).trans (le_max_right N₀ _)
  have h2 : N₂ ≤ N := (le_max_left N₂ N₃).trans
    ((le_max_right N₁ _).trans (le_max_right N₀ _))
  have h3 : N₃ ≤ N := (le_max_right N₂ N₃).trans
    ((le_max_right N₁ _).trans (le_max_right N₀ _))
  have hN : 2 ≤ N := hN₀.trans h0
  have hedge : ∀ p (i : Fin N), riemannianEDistOf g (polygonVertex (Γ p).1 N i.val)
      (polygonVertex (Γ p).1 N (i.val + 1)) < ENNReal.ofReal radius := by
    intro p i
    exact (hedges N h0 p i.val).trans_le (ENNReal.ofReal_le_ofReal (min_le_left _ _))
  have hseg : ∀ p (i : ℤ), IsShortSegment g (polygonVertex (Γ p).1 N i)
      (polygonVertex (Γ p).1 N (i + 1))
      (shortSegment g (polygonVertex (Γ p).1 N i) (polygonVertex (Γ p).1 N (i + 1))) := by
    intro p i
    exact (hshort _ _ ((hedges N h0 p i).trans_le
      (ENNReal.ofReal_le_ofReal (min_le_right _ _)))).1
  have hcd : ∀ p, ContMDiff 𝓘(ℝ, ℝ) I ∞
      (fun t : ℝ => flatPolygon g P N (Γ p).1 (t : Surgery.Topology.Circle)) := by
    intro p
    obtain ⟨c, hc, hcs, _⟩ := hbound N hN (Γ p).1 (hedge p)
    have hl : loopLift c.toContinuousLoop =
        fun t : ℝ => flatPolygon g P N (Γ p).1 (t : Surgery.Topology.Circle) :=
      funext fun t => hc _
    rwa [hl] at hcs
  have hvertices : ∀ i : Fin N, Continuous (fun p => polygonVertex (Γ p).1 N i.val) := by
    intro i
    exact (continuous_eval_const _).comp
      (regularLoopInclusion.continuous.comp (continuous_subtype_val.comp Γ.continuous))
  have hjet := hjets (Sphere 2) N hN (fun p => (Γ p).1) hvertices hedge
  have hloop' : ∀ p, ContinuousMap.Homotopic
      (flatPolygonLoop g P N (Γ p).1 (hcd p)).toContinuousLoop
      (Γ p).1.toContinuousLoop :=
    fun p => hloop N h3 p (flatPolygonLoop g P N (Γ p).1 (hcd p)) (fun _ => rfl)
  apply rfs_prepared_family_of_preparedFamilyFrontier g e Γ eta heta
  refine {
    profile := P
    bound := N
    bound_two := hN
    segment_short := hseg
    polygon_contMDiff := hcd
    polygon_jets_continuous := hjet
    polygon_homotopic := hloop'
    polygon_area_error := fun p => harea N h1 p
      (flatPolygonPreparationFamily g P N Γ hcd hloop' p) (fun _ => rfl)
    polygon_ramp_length := ?_
    polygon_ramp_curvature := ?_
    family_homotopic := hhom N h2 (flatPolygonPreparedFamily g P N Γ hcd hloop' e hjet)
      (fun _ _ => rfl) }
  · intro p lambda hlambda hlambda1
    obtain ⟨c, hc, _, _, _, _, hramps⟩ := hbound N hN (Γ p).1 (hedge p)
    have heq : (c : Surgery.Topology.Circle → Q) = flatPolygon g P N (Γ p).1 := funext hc
    have h := (hramps lambda hlambda hlambda1).2.2.1
    rwa [heq] at h
  · intro p lambda hlambda hlambda1
    obtain ⟨c, hc, _, _, _, _, hramps⟩ := hbound N hN (Γ p).1 (hedge p)
    have heq : (c : Surgery.Topology.Circle → Q) = flatPolygon g P N (Γ p).1 := funext hc
    have h := (hramps lambda hlambda hlambda1).2.2.2
    rwa [heq] at h

end DifferentialGeometry.PDE.RicciFlow.Extinction.Families
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Extinction/Families/PreparedFamily.lean ======
