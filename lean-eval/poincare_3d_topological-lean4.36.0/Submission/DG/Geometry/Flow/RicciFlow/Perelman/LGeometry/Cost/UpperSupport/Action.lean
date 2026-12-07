-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Geometry/Comparison/Variation/Curve/AffineParameter.lean, DifferentialGeometry/Geometry/Comparison/Variation/Curve/SmoothCurveGerm.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/LGeometry/CutLocus/Minimizer/CurvatureBounded.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/LGeometry/Geodesic/MinimizingFamily.lean, DifferentialGeometry/Topology/Manifold/InverseFunctionTheorem/Parametric.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/LGeometry/Cost/UpperSupport/Action.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Geometry.Exponential.Variation.Radial
import Mathlib.Geometry.Manifold.MFDeriv.Atlas
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Submission.DG.Analysis.Calculus.Cutoff.Clamp.Smooth
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.LGeometry.CutLocus.Minimizer.Domain
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.LGeometry.Cost.LowerBound
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.LGeometry.Index.Algebra
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.LGeometry.Index.NegativeDirection
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.LGeometry.Ray.SmoothExtension
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.LGeometry.Geodesic.Family
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.LGeometry.Index.PiecewiseNonnegativity
import Submission.DG.Topology.Manifold.InverseFunctionTheorem.Basic
import Submission.DG.Bundle.TangentSpace
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.LGeometry.Cost.ChartLipschitz
import Submission.DG.Geometry.Comparison.Variation.Curve.PrescribedTangentInOpenSet
import Submission.DG.Analysis.Calculus.Cutoff.Clamp.RadialBump
import Submission.DG.Analysis.Calculus.Derivative.ParametricIntervalIntegral

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Geometry/Comparison/Variation/Curve/AffineParameter.lean ======
section


set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.Geometry.Riemannian.Variation

open Bundle Filter Set
open scoped ContDiff Manifold Topology

open DifferentialGeometry.Geometry.Riemannian.CovariantDerivativeAlong

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

theorem mfderiv_affine_parameter
    {alpha : E × ℝ → M} (A B : E) (s : ℝ)
    (halpha : ContMDiffAt
      (𝓘(ℝ, E).prod 𝓘(ℝ, ℝ)) I ∞ alpha (A, s)) :
    mfderiv 𝓘(ℝ, ℝ) I (fun u : ℝ ↦ alpha (A + u • B, s)) 0 (1 : ℝ) =
      mfderiv 𝓘(ℝ, E) I (fun W : E ↦ alpha (W, s)) A B := by
  let line : ℝ → E := fun u ↦ A + u • B
  let phi : E → M := fun W ↦ alpha (W, s)
  have hfoot : line 0 = A := by
    simp only [line, zero_smul, add_zero]
  have hincl : ContMDiffAt 𝓘(ℝ, E)
      (𝓘(ℝ, E).prod 𝓘(ℝ, ℝ)) ∞
      (fun W : E ↦ (W, s)) A :=
    (contMDiff_id.prodMk contMDiff_const).contMDiffAt
  have hslice : ContMDiffAt 𝓘(ℝ, E) I ∞ phi A := by
    have hcomp := halpha.comp A hincl
    have hfun : alpha ∘ (fun W : E ↦ (W, s)) = phi := by rfl
    rw [hfun] at hcomp
    exact hcomp
  have hphi : MDifferentiableAt 𝓘(ℝ, E) I phi A :=
    hslice.mdifferentiableAt (by simp)
  have hphi' : MDifferentiableAt 𝓘(ℝ, E) I phi (line 0) := by
    rw [hfoot]
    exact hphi
  have hline : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E) line 0 := by
    have hlineCD : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, E) ∞ line := by
      have hraw := (contMDiff_const.add
        (contMDiff_id.smul contMDiff_const) :
          ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, E) ∞
            ((fun _ : ℝ ↦ A) + fun u : ℝ ↦ u • B))
      have hfun : ((fun _ : ℝ ↦ A) + fun u : ℝ ↦ u • B) = line := by
        funext u
        rfl
      rw [hfun] at hraw
      exact hraw
    exact hlineCD.contMDiffAt.mdifferentiableAt (by simp)
  have hline_apply :
      mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) line 0 (1 : ℝ) = B := by
    rw [mfderiv_eq_fderiv]
    have hfd : HasFDerivAt line
        (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) B) 0 := by
      have hraw : HasFDerivAt (fun x : ℝ ↦ A + id x • B)
          (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) B) 0 :=
        ((hasFDerivAt_id (0 : ℝ)).smul_const B).const_add A
      have hfun : (fun x : ℝ ↦ A + id x • B) = line := by
        funext u
        rfl
      rw [hfun] at hraw
      exact hraw
    rw [hfd.fderiv]
    change (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) B)
      (1 : ℝ) = B
    rw [ContinuousLinearMap.smulRight_apply,
      one_apply_eq_self, one_smul]
  have hcomp := mfderiv_comp_apply (f := line) (g := phi) (x := (0 : ℝ))
    hphi' hline (1 : ℝ)
  change mfderiv 𝓘(ℝ, ℝ) I (phi ∘ line) 0 (1 : ℝ) =
    mfderiv 𝓘(ℝ, E) I phi A B
  rw [hcomp, hline_apply, hfoot]

variable [IsManifold I ∞ M]

theorem contMDiffOn_affine_variationField
    {alpha : E × ℝ → M} {V : Set E} {K : Set ℝ} {A0 B : E}
    (hVopen : IsOpen V) (hA0V : A0 ∈ V) (hKopen : IsOpen K)
    (halpha : ContMDiffOn
      (𝓘(ℝ, E).prod 𝓘(ℝ, ℝ)) I ∞ alpha (V ×ˢ K)) :
    ContMDiffOn 𝓘(ℝ, ℝ) I.tangent ∞
      (fun s : ℝ ↦
        (TotalSpace.mk' E (E := (TangentSpace I : M → Type _))
          (alpha (A0, s))
          (mfderiv 𝓘(ℝ, ℝ) I
            (fun u : ℝ ↦ alpha (A0 + u • B, s)) 0 (1 : ℝ)) :
          TangentBundle I M)) K := by
  let f : ℝ → ℝ → M := fun u s ↦ alpha (A0 + u • B, s)
  have hf : ∀ s ∈ K, ContMDiffAt
      (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) I ∞
      (fun p : ℝ × ℝ ↦ f p.1 p.2) (0, s) := by
    intro s hs
    have hparam : ContMDiffAt
        (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ))
        (𝓘(ℝ, E).prod 𝓘(ℝ, ℝ)) ∞
        (fun p : ℝ × ℝ ↦ (A0 + p.1 • B, p.2)) (0, s) :=
      ((contMDiff_const.add
        (contMDiff_fst.smul contMDiff_const)).prodMk
          contMDiff_snd).contMDiffAt
    have halphaAt : ContMDiffAt
        (𝓘(ℝ, E).prod 𝓘(ℝ, ℝ)) I ∞ alpha (A0, s) :=
      (halpha (A0, s) ⟨hA0V, hs⟩).contMDiffAt
        ((hVopen.prod hKopen).mem_nhds ⟨hA0V, hs⟩)
    have hcomp := halphaAt.comp_of_eq hparam (by
      simp only [zero_smul, add_zero])
    rw [show (alpha ∘ fun p : ℝ × ℝ ↦ (A0 + p.1 • B, p.2)) =
      (fun p : ℝ × ℝ ↦ alpha (A0 + p.1 • B, p.2)) by rfl] at hcomp
    exact hcomp
  have hsmooth := varField_smoothOn (I := I) f hf
  have heq : (fun s : ℝ ↦
        (TotalSpace.mk' E (E := (TangentSpace I : M → Type _))
          (alpha (A0, s))
          (mfderiv 𝓘(ℝ, ℝ) I
            (fun u : ℝ ↦ alpha (A0 + u • B, s)) 0 (1 : ℝ)) :
          TangentBundle I M)) =
      (fun s : ℝ ↦
        (TotalSpace.mk' E (E := (TangentSpace I : M → Type _))
          (f 0 s)
          (mfderiv 𝓘(ℝ, ℝ) I (fun u : ℝ ↦ f u s) 0 (1 : ℝ)) :
          TangentBundle I M)) := by
    funext s
    dsimp only [f]
    rw [zero_smul, add_zero]
    rfl
  rw [heq]
  exact hsmooth

variable [FiniteDimensional ℝ E]

theorem covDerivAlong_affine_variationField_at_fixed_start
    (g : SmoothRiemannianMetric I M)
    {alpha : E × ℝ → M} {V : Set E} {A0 B : E} {s0 : ℝ} (x : M)
    (hVopen : IsOpen V) (hA0V : A0 ∈ V)
    (halpha : ContMDiffAt
      (𝓘(ℝ, E).prod 𝓘(ℝ, ℝ)) I ∞ alpha (A0, s0))
    (hfixed : ∀ A ∈ V, alpha (A, s0) = x)
    (hlaunch : ∀ A ∈ V,
      mfderiv 𝓘(ℝ, ℝ) I (fun r ↦ alpha (A, r)) s0 (1 : ℝ) = A) :
    covDerivAlong (I := I) g (fun r ↦ alpha (A0, r))
        (fun r ↦ mfderiv 𝓘(ℝ, ℝ) I
          (fun u : ℝ ↦ alpha (A0 + u • B, r)) 0 (1 : ℝ)) s0 = B := by
  let line : ℝ → E := fun u ↦ A0 + u • B
  let F : ℝ → ℝ → M := fun u r ↦ alpha (line u, r)
  have hline : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, E) ∞ line := by
    have hraw := (contMDiff_const.add
      (contMDiff_id.smul contMDiff_const) :
        ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, E) ∞
          ((fun _ : ℝ ↦ A0) + fun u : ℝ ↦ u • B))
    have hfun : ((fun _ : ℝ ↦ A0) + fun u : ℝ ↦ u • B) = line := by
      funext u
      rfl
    rw [hfun] at hraw
    exact hraw
  have hline0 : line 0 = A0 := by
    simp only [line, zero_smul, add_zero]
  have hline0V : line 0 ∈ V := by
    rw [hline0]
    exact hA0V
  have hnear : ∀ᶠ u in nhds (0 : ℝ), line u ∈ V := by
    have hpre := hline.continuous.continuousAt.preimage_mem_nhds
      (hVopen.mem_nhds hline0V)
    exact hpre
  have hparam : ContMDiffAt
      (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ))
      (𝓘(ℝ, E).prod 𝓘(ℝ, ℝ)) ∞
      (fun q : ℝ × ℝ ↦ (line q.1, q.2)) (0, s0) := by
    exact ((contMDiff_const.add
      (contMDiff_fst.smul contMDiff_const)).prodMk
        contMDiff_snd).contMDiffAt
  have halphaAt : ContMDiffAt
      (𝓘(ℝ, E).prod 𝓘(ℝ, ℝ)) I ∞ alpha (line 0, s0) := by
    simpa only [hline0] using halpha
  have hFInf : ContMDiffAt
      (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) I ∞
      (fun q : ℝ × ℝ ↦ F q.1 q.2) (0, s0) := by
    have hcomp := halphaAt.comp (0, s0) hparam
    have hfun : alpha ∘ (fun q : ℝ × ℝ ↦ (line q.1, q.2)) =
        (fun q : ℝ × ℝ ↦ F q.1 q.2) := by rfl
    rw [hfun] at hcomp
    exact hcomp
  have hF2 : ContMDiffAt
      (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) I 2
      (fun q : ℝ × ℝ ↦ F q.1 q.2) (0, s0) :=
    hFInf.of_le (by
      change (↑(2 : ENat) : WithTop ENat) ≤ ↑(⊤ : ENat)
      exact WithTop.coe_le_coe.mpr le_top)
  have hfev : ∀ᶠ q in nhds ((0 : ℝ), s0),
      ContMDiffAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) I 2
        (fun p : ℝ × ℝ ↦ F p.1 p.2) q :=
    (contMDiffAt_iff_contMDiffAt_nhds (by norm_num)).mp hF2
  have hlineU : Tendsto (fun u : ℝ ↦ (u, s0)) (nhds 0) (nhds (0, s0)) :=
    (continuous_id.prodMk continuous_const).continuousAt
  have hlineR : Tendsto (fun r : ℝ ↦ ((0 : ℝ), r))
      (nhds s0) (nhds (0, s0)) :=
    (continuous_const.prodMk continuous_id).continuousAt
  have hslice_u : ∀ᶠ u in nhds (0 : ℝ),
      ContMDiffAt 𝓘(ℝ, ℝ) I 2 (fun r : ℝ ↦ F u r) s0 := by
    filter_upwards [hlineU.eventually hfev] with u hu
    have hincl : ContMDiffAt 𝓘(ℝ, ℝ)
        (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) 2
        (fun r : ℝ ↦ (u, r)) s0 :=
      (contMDiff_const.prodMk contMDiff_id).contMDiffAt
    exact hu.comp s0 hincl
  have hslice_v : ∀ᶠ r in nhds s0,
      ContMDiffAt 𝓘(ℝ, ℝ) I 2 (fun u : ℝ ↦ F u r) 0 := by
    filter_upwards [hlineR.eventually hfev] with r hr
    have hincl : ContMDiffAt 𝓘(ℝ, ℝ)
        (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) 2
        (fun u : ℝ ↦ (u, r)) 0 :=
      (contMDiff_id.prodMk contMDiff_const).contMDiffAt
    have hcomp : ContMDiffAt 𝓘(ℝ, ℝ) I 2
        ((fun p : ℝ × ℝ ↦ F p.1 p.2) ∘
          fun u : ℝ ↦ (u, r)) 0 :=
      hr.comp 0 hincl
    have hfun : ((fun p : ℝ × ℝ ↦ F p.1 p.2) ∘
        fun u : ℝ ↦ (u, r)) = (fun u : ℝ ↦ F u r) := by rfl
    rw [hfun] at hcomp
    exact hcomp
  have htrans : ContinuousAt (fun u : ℝ ↦ F u s0) 0 := by
    have hincl : ContMDiffAt 𝓘(ℝ, ℝ)
        (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) 2
        (fun u : ℝ ↦ (u, s0)) 0 :=
      (contMDiff_id.prodMk contMDiff_const).contMDiffAt
    exact (hF2.comp 0 hincl).continuousAt
  have hcentral : ContinuousAt (fun r : ℝ ↦ F 0 r) s0 := by
    have hincl : ContMDiffAt 𝓘(ℝ, ℝ)
        (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) 2
        (fun r : ℝ ↦ ((0 : ℝ), r)) s0 :=
      (contMDiff_const.prodMk contMDiff_id).contMDiffAt
    exact (hF2.comp s0 hincl).continuousAt
  have hsrc : F 0 s0 ∈ (chartAt H (F 0 s0)).source :=
    mem_chart_source H (F 0 s0)
  have hext : ContMDiffAt I 𝓘(ℝ, E) 2
      (extChartAt I (F 0 s0)) (F 0 s0) :=
    contMDiffAt_extChartAt' (I := I) (n := 2) (x := F 0 s0) hsrc
  have hpull : ContMDiffAt
      (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, E) 2
      (fun q : ℝ × ℝ ↦ extChartAt I (F 0 s0) (F q.1 q.2))
      (0, s0) := by
    exact hext.comp (0, s0) hF2
  have hcoord : ContDiffAt ℝ 2
      (fun q : ℝ × ℝ ↦ extChartAt I (F 0 s0) (F q.1 q.2))
      (0, s0) := by
    rw [← contMDiffAt_iff_contDiffAt, modelWithCornersSelf_prod,
      ← chartedSpaceSelf_prod]
    exact hpull
  have hcomm :=
    covDerivAlong_commute_transverse_longitudinal_of_variation
      (I := I) g F s0 hcoord hslice_u hslice_v htrans hcentral
  have hfixedEv : (fun u : ℝ ↦ F u s0) =ᶠ[nhds 0]
      (fun _ ↦ x) := by
    filter_upwards [hnear] with u hu
    exact hfixed (line u) hu
  have hlaunchEv :
      (fun u : ℝ ↦ mfderiv 𝓘(ℝ, ℝ) I (F u) s0 (1 : ℝ)) =ᶠ[nhds 0]
        line := by
    filter_upwards [hnear] with u hu
    exact hlaunch (line u) hu
  have hlineDeriv : HasDerivAt line B 0 := by
    simpa only [line, id_eq, one_smul] using
      ((hasDerivAt_id (0 : ℝ)).smul_const B).const_add A0
  have hLHS := DifferentialGeometry.Geometry.Riemannian.covDerivAlong_congr_curve
    (I := I) g (fun u ↦ mfderiv 𝓘(ℝ, ℝ) I (F u) s0 (1 : ℝ)) line
      hfixedEv hlaunchEv
  have hconst := DifferentialGeometry.Geometry.Riemannian.covDerivAlong_const
    (I := I) g x line 0 hlineDeriv.differentiableAt
  have hleft : covDerivAlong (I := I) g (fun u : ℝ ↦ F u s0)
      (fun u ↦ mfderiv 𝓘(ℝ, ℝ) I (F u) s0 (1 : ℝ)) 0 = B :=
    hLHS.trans (hconst.trans hlineDeriv.deriv)
  have hright := hcomm.symm.trans hleft
  have hcurve : (fun r : ℝ ↦ alpha (A0, r)) = F 0 := by
    funext r
    simp only [F, line, zero_smul, add_zero]
  rw [hcurve]
  exact hright

end DifferentialGeometry.Geometry.Riemannian.Variation
end
end
-- ====== end DifferentialGeometry/Geometry/Comparison/Variation/Curve/AffineParameter.lean ======

-- ====== begin DifferentialGeometry/Geometry/Comparison/Variation/Curve/SmoothCurveGerm.lean ======
section


noncomputable section


open Set Function Filter Manifold Bundle
open scoped Topology Manifold ContDiff

namespace DifferentialGeometry
namespace Geometry
namespace Riemannian
namespace Variation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

theorem exists_contMDiffAt_hasMFDerivAt_of_tangent (x : M) (v : TangentSpace I x) :
    ∃ c : ℝ → M, ContMDiffAt 𝓘(ℝ, ℝ) I ∞ c 0 ∧ c 0 = x ∧
      HasMFDerivAt 𝓘(ℝ, ℝ) I c 0 ((1 : ℝ →L[ℝ] ℝ).smulRight v) := by
  set φ : E := extChartAt I x x with hφ
  let w : E := v
  set L : ℝ → E := fun r => φ + r • w with hL
  have hL0 : L 0 = φ := by simp [hL]
  have hLcm : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E) ∞ L 0 := by
    rw [contMDiffAt_iff_contDiffAt]
    have : ContDiffAt ℝ ∞ (fun r : ℝ => φ + r • w) 0 := by fun_prop
    simpa [hL] using this
  have hLine : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E) L 0 ((1 : ℝ →L[ℝ] ℝ).smulRight w) := by
    have hadd : HasFDerivAt L ((0 : ℝ →L[ℝ] E) + (1 : ℝ →L[ℝ] ℝ).smulRight w) 0 := by
      rw [hL]
      refine HasFDerivAt.fun_add (hasFDerivAt_const φ (0 : ℝ)) ?_
      refine (((1 : ℝ →L[ℝ] ℝ).smulRight w).hasFDerivAt (x := (0 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards with r using by simp [ContinuousLinearMap.smulRight_apply]
    rw [zero_add] at hadd
    exact hadd.hasMFDerivAt
  have hsymmC : ContMDiffAt 𝓘(ℝ, E) I ∞ (extChartAt I x).symm φ := by
    refine (contMDiffOn_extChartAt_symm (n := (∞ : WithTop ℕ∞)) x).contMDiffAt ?_
    simpa [hφ] using extChartAt_target_mem_nhds x
  have hsymmD : HasMFDerivAt 𝓘(ℝ, E) I (extChartAt I x).symm (L 0)
      (ContinuousLinearMap.id ℝ E) := by
    have hmem : φ ∈ (extChartAt I x).target := by rw [hφ]; exact mem_extChartAt_target x
    have hdiff : MDifferentiableWithinAt 𝓘(ℝ, E) I (extChartAt I x).symm univ φ := by
      have := mdifferentiableWithinAt_extChartAt_symm (I := I) (x := x) hmem
      rwa [I.range_eq_univ] at this
    have heq : mfderivWithin 𝓘(ℝ, E) I (extChartAt I x).symm univ φ
        = ContinuousLinearMap.id ℝ E := by
      rw [hφ, ← I.range_eq_univ]
      exact mfderivWithin_range_extChartAt_symm
    have hwd : HasMFDerivWithinAt 𝓘(ℝ, E) I (extChartAt I x).symm univ φ
        (ContinuousLinearMap.id ℝ E) := heq ▸ hdiff.hasMFDerivWithinAt
    rw [hL0]
    exact hasMFDerivWithinAt_univ.mp hwd
  refine ⟨fun r => (extChartAt I x).symm (L r), ?_, ?_, ?_⟩
  · exact (hsymmC.comp_of_eq hLcm hL0 :)
  · simp [hL, hφ]
  · have hcomp := hsymmD.comp 0 hLine
    rw [Function.comp_def] at hcomp
    exact hcomp

omit [I.Boundaryless] in
theorem exists_contMDiff_tangentCurve_reparametrization
    {alpha : ℝ → M} {Y : ∀ s, TangentSpace I (alpha s)}
    {K : Set ℝ} {s0 b : ℝ}
    (hKopen : IsOpen K) (hsb : s0 < b) (hseg : Icc s0 b ⊆ K)
    (hfield : ContMDiffOn 𝓘(ℝ, ℝ) I.tangent ∞
      (fun s : ℝ ↦
        (TotalSpace.mk' E (E := (TangentSpace I : M → Type _))
          (alpha s) (Y s) : TangentBundle I M)) K) :
    ∃ rho : ℝ → ℝ, ∃ a d : ℝ,
      a < s0 ∧ b < d ∧ ContDiff ℝ ∞ rho ∧
      Set.EqOn rho id (Icc a d) ∧
      (∀ s ∈ Icc a d, HasDerivAt rho 1 s) ∧
      (∀ s : ℝ, rho s ∈ K) ∧
      ContMDiff 𝓘(ℝ, ℝ) I.tangent ∞
        (fun s : ℝ ↦
          (TotalSpace.mk' E (E := (TangentSpace I : M → Type _))
            (alpha (rho s)) (Y (rho s)) : TangentBundle I M)) ∧
      Set.EqOn
        (fun s : ℝ ↦
          (TotalSpace.mk' E (E := (TangentSpace I : M → Type _))
            (alpha (rho s)) (Y (rho s)) : TangentBundle I M))
        (fun s : ℝ ↦
          (TotalSpace.mk' E (E := (TangentSpace I : M → Type _))
            (alpha s) (Y s) : TangentBundle I M))
        (Icc a d) := by
  obtain ⟨rho, a, d, has0, hbd, hrho, hrho_id, hrho_deriv, hrange⟩ :=
    DifferentialGeometry.exists_smooth_time_clamp_range_subset
      hKopen hsb hseg
  have hrhoMD : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ rho :=
    contMDiff_iff_contDiff.mpr hrho
  have hsmooth : ContMDiff 𝓘(ℝ, ℝ) I.tangent ∞
      (fun s : ℝ ↦
        (TotalSpace.mk' E (E := (TangentSpace I : M → Type _))
          (alpha (rho s)) (Y (rho s)) : TangentBundle I M)) := by
    rw [← contMDiffOn_univ]
    exact hfield.comp hrhoMD.contMDiffOn (fun s _hs ↦ hrange s)
  refine ⟨rho, a, d, has0, hbd, hrho, ?_, hrho_deriv, hrange,
    hsmooth, ?_⟩
  · intro s hs
    simpa only [id_eq] using hrho_id hs
  · intro s hs
    change TotalSpace.mk' E (E := (TangentSpace I : M → Type _))
        (alpha (rho s)) (Y (rho s)) =
      TotalSpace.mk' E (E := (TangentSpace I : M → Type _))
        (alpha s) (Y s)
    rw [hrho_id hs]
    simp only [id_eq]

end Variation
end Riemannian
end Geometry
end DifferentialGeometry
end
end
-- ====== end DifferentialGeometry/Geometry/Comparison/Variation/Curve/SmoothCurveGerm.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/LGeometry/CutLocus/Minimizer/CurvatureBounded.lean ======
section


set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.PDE.RicciFlow.Perelman

open Set
open scoped ContDiff Manifold Topology

open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Tensor0SBundle

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace Real E]
  [FiniteDimensional Real E] [NeZero (Module.finrank Real E)]
variable {H : Type uH} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H} [I.Boundaryless]
variable {M : Type u} [PseudoMetricSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]
variable {D : RealTimeInterval}

omit [NeZero (Module.finrank Real E)] in
omit [SigmaCompactSpace M] in
theorem lMinimizingVector_min_rm
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn (I := I) S)
    (K T : Real) (x : M) {Z : TangentSpace I x} {tau : Real}
    (hmin : (Z, tau) ∈ lMinDomain S T x)
    (hreg : Icc (T - tau) T ⊆ D.regular)
    (hRm : ∀ q ∈ Icc (T - tau) T, ∀ z : M,
      normSq0S (I := I) (S.base.metric q) z 4 (S.base.rm04 q z) ≤ K)
    (delta : Real → M)
    (hdelta : ContMDiff (modelWithCornersSelf Real Real) I 1 delta)
    (hd0 : delta 0 = lRegularizedCurve S T x Z 0)
    (hdt : delta (Real.sqrt tau) =
      lRegularizedCurve S T x Z (Real.sqrt tau)) :
    lRegularizedAction S T (lRegularizedCurve S T x Z) 0 (Real.sqrt tau) ≤
      lRegularizedAction S T delta 0 (Real.sqrt tau) := by
  have hvec := (mem_lMinDomain S T x Z tau).1 hmin
  have htau : 0 < tau := lMinDomain_pos S T x Z tau hmin
  have hsqrt : 0 ≤ Real.sqrt tau := Real.sqrt_nonneg tau
  have hsq : (Real.sqrt tau) ^ 2 = tau := Real.sq_sqrt htau.le
  have hregSq : Icc (T - (Real.sqrt tau) ^ 2) T ⊆ D.regular := by
    simpa only [hsq] using hreg
  have hRmSq : ∀ q ∈ Icc (T - (Real.sqrt tau) ^ 2) T, ∀ z : M,
      normSq0S (I := I) (S.base.metric q) z 4 (S.base.rm04 q z) ≤ K := by
    simpa only [hsq] using hRm
  have hcost : lRegularizedAction S T (lRegularizedCurve S T x Z) 0
      (Real.sqrt tau) = lRegularizedCostC1 S T 0 (Real.sqrt tau) x
        (lRegularizedCurve S T x Z (Real.sqrt tau)) := by
    calc
      lRegularizedAction S T (lRegularizedCurve S T x Z) 0 (Real.sqrt tau) =
          lLength S T (fun r : Real ↦ lExp S T x Z r) 0 tau := by
        change _ = lLength S T
          (fun r : Real ↦ lRegularizedCurve S T x Z (Real.sqrt r)) 0 tau
        rw [show (fun r : Real ↦ lRegularizedCurve S T x Z (Real.sqrt r)) =
          squareRootReparametrization (lRegularizedCurve S T x Z) by rfl]
        exact (lLength_squareRootReparametrization_eq_lRegularizedAction (I := I) S T (lRegularizedCurve S T x Z) tau
          htau.le).symm
      _ = lCost S T x (lExp S T x Z tau) tau := hvec.2
      _ = lRegularizedCostC1 S T 0 (Real.sqrt tau) x
          (lExp S T x Z tau) :=
        lCost_eq_regularity (I := I) S T x (lExp S T x Z tau) tau htau.le
      _ = lRegularizedCostC1 S T 0 (Real.sqrt tau) x
          (lRegularizedCurve S T x Z (Real.sqrt tau)) := by rfl
  have hbdd := lRegularizedCosts_bdd_rm (I := I) S hS K T 0
    (Real.sqrt tau) (by norm_num) hsqrt hregSq hRmSq x
    (lRegularizedCurve S T x Z (Real.sqrt tau))
  rw [hcost]
  exact lRegularizedCostC1_le_bdd (I := I) S T 0 (Real.sqrt tau) x
    (lRegularizedCurve S T x Z (Real.sqrt tau)) hbdd delta hdelta
    (hd0.trans (by simp only [lRegularizedCurve_zero])) hdt

end DifferentialGeometry.PDE.RicciFlow.Perelman
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/LGeometry/CutLocus/Minimizer/CurvatureBounded.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/LGeometry/Geodesic/MinimizingFamily.lean ======
section


set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.PDE.RicciFlow.Perelman

open Bundle Filter Set
open scoped ContDiff Manifold Topology

open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Riemannian.AlongCurve
open DifferentialGeometry.Geometry.Riemannian.CovariantDerivativeAlong
open DifferentialGeometry.Geometry.Riemannian.Variation
open DifferentialGeometry.Tensor0SBundle

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace Real E]
  [FiniteDimensional Real E] [NeZero (Module.finrank Real E)]
variable {H : Type uH} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H} [I.Boundaryless]
variable {M : Type u} [PseudoMetricSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]
variable {D : RealTimeInterval}

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] in
private theorem endpoint_mfderiv_injective_of_minimizing
    (S : SolutionOn (I := I) (M := M) D)
    (hS : IsSolutionOn (I := I) S) (T : Real)
    {gamma : Real → M} {x : M} {Z : TangentSpace I x}
    {s0 b : Real} (hs00 : 0 < s0) (hs0b : s0 < b)
    (hgeo : IsLRegularizedCurveOn S T gamma (uIcc (0 : Real) b) x Z)
    (hmin : ∀ delta : Real → M,
      ContMDiff 𝓘(Real, Real) I 1 delta →
      delta 0 = gamma 0 → delta b = gamma b →
      lRegularizedAction S T gamma 0 b ≤ lRegularizedAction S T delta 0 b)
    {alpha : E × Real → M} {V : Set E} {K : Set Real} {A0 : E}
    (hVopen : IsOpen V) (hA0V : A0 ∈ V)
    (hKopen : IsOpen K) (hKconn : IsPreconnected K)
    (h0K : 0 ∈ K) (hs0K : s0 ∈ K) (hbK : b ∈ K)
    (halpha : ContMDiffOn
      (𝓘(Real, E).prod 𝓘(Real, Real)) I ∞ alpha (V ×ˢ K))
    (hcurves : ∀ A ∈ V,
      alpha (A, s0) = gamma s0 ∧
        lVelocity (I := I) (fun r ↦ alpha (A, r)) s0 = A ∧
        IsLRegularizedGeodesicOn S T (fun r ↦ alpha (A, r)) K)
    (hcenter : ∀ s ∈ Icc (0 : Real) b,
      (fun r ↦ alpha (A0, r)) =ᶠ[nhds s] gamma) :
    Function.Injective
      (mfderiv 𝓘(Real, E) I (fun A : E ↦ alpha (A, b)) A0) := by
  rw [injective_iff_map_eq_zero]
  intro B hB
  change E at B
  by_contra hBne
  let beta : Real → M := fun s ↦ alpha (A0, s)
  let Y : (s : Real) → TangentSpace I (beta s) := fun s ↦
    lVelocity (I := I) (fun u : Real ↦ alpha (A0 + u • B, s)) 0
  have hsegK : Icc (0 : Real) b ⊆ K :=
    hKconn.ordConnected.out h0K hbK
  have hlineSmooth : ContMDiffOn 𝓘(Real, Real) I.tangent ∞
      (fun s : Real ↦
        (TotalSpace.mk' E (E := (TangentSpace I : M → Type _))
          (beta s) (Y s) : TangentBundle I M)) K := by
    simpa only [beta, Y, lVelocity] using
      contMDiffOn_affine_variationField (I := I) hVopen hA0V hKopen halpha
  have hlineJacobian := isLRegularizedJacobi_affine_parameter (I := I) (B := B) S T (gamma s0)
    hVopen hA0V hKopen halpha
    (fun A hA ↦ (hcurves A hA).1)
    (fun A hA r hr ↦ (hcurves A hA).2.2 r hr |>.2.2.2)
  have hJacobian : IsLRegularizedJacobi S T beta Y K := by
    simpa only [beta, Y] using hlineJacobian.1
  have hYs0 : Y s0 = 0 := by
    have h := congrArg
      (fun v : TangentSpace I (alpha (A0 + 0 • B, s0)) ↦ (v : E)) hlineJacobian.2
    change (lVelocity (I := I) (fun u : Real ↦
      alpha (A0 + u • B, s0)) 0 : E) = 0 at h
    exact h
  have halphaB : ContMDiffAt
      (𝓘(Real, E).prod 𝓘(Real, Real)) I ∞ alpha (A0, b) :=
    (halpha (A0, b) ⟨hA0V, hbK⟩).contMDiffAt
      ((hVopen.prod hKopen).mem_nhds ⟨hA0V, hbK⟩)
  have hYb : Y b = 0 := by
    have hline := mfderiv_affine_parameter (I := I) A0 B b halphaB
    simpa only [Y, lVelocity, hline] using hB
  have halphaS0 : ContMDiffAt
      (𝓘(Real, E).prod 𝓘(Real, Real)) I ∞ alpha (A0, s0) :=
    (halpha (A0, s0) ⟨hA0V, hs0K⟩).contMDiffAt
      ((hVopen.prod hKopen).mem_nhds ⟨hA0V, hs0K⟩)
  have hDY : covDerivAlong (I := I) (S.base.metric (T - s0 ^ 2))
      beta Y s0 = B := by
    simpa only [beta, Y, lVelocity] using
      covDerivAlong_affine_variationField_at_fixed_start (I := I)
      (S.base.metric (T - s0 ^ 2)) (gamma s0)
      hVopen hA0V halphaS0
      (fun A hA ↦ (hcurves A hA).1)
      (fun A hA ↦ (hcurves A hA).2.1)
  have hDYne : covDerivAlong (I := I) (S.base.metric (T - s0 ^ 2))
      beta Y s0 ≠ 0 := by
    rw [hDY]
    exact hBne
  obtain ⟨rho, a, d, ha0, hbd, _hrho, hrhoEq, _hrhoDeriv,
      _hrhoRange, hpairSmooth, _hpairEq⟩ :=
    exists_contMDiff_tangentCurve_reparametrization (I := I) hKopen
      (show 0 < b from hs00.trans hs0b)
      hsegK hlineSmooth
  let gammaG : Real → M := fun s ↦ beta (rho s)
  let Yg : (s : Real) → TangentSpace I (gammaG s) := fun s ↦ Y (rho s)
  have hsegad : Icc (0 : Real) b ⊆ Ioo a d := by
    intro s hs
    exact ⟨ha0.trans_le hs.1, hs.2.trans_lt hbd⟩
  have hrhoGerm : ∀ s ∈ Icc (0 : Real) b, rho =ᶠ[nhds s] id := by
    intro s hs
    have hsad := hsegad hs
    filter_upwards [Ioo_mem_nhds hsad.1 hsad.2] with r hr
    exact hrhoEq ⟨hr.1.le, hr.2.le⟩
  have hGBGerm : ∀ s ∈ Icc (0 : Real) b,
      gammaG =ᶠ[nhds s] beta := by
    intro s hs
    filter_upwards [hrhoGerm s hs] with r hr
    simp only [gammaG, id_eq, hr]
  have hYgGerm : ∀ s ∈ Icc (0 : Real) b,
      ∀ᶠ r in nhds s, (Yg r : E) = (Y r : E) := by
    intro s hs
    filter_upwards [hrhoGerm s hs] with r hr
    change (Y (rho r) : E) = (Y r : E)
    exact congrArg (fun q : Real ↦ (Y q : E)) (by
      simpa only [id_eq] using hr)
  have hGGerm : ∀ s ∈ Icc (0 : Real) b,
      gammaG =ᶠ[nhds s] gamma := by
    intro s hs
    exact (hGBGerm s hs).trans (hcenter s hs)
  have hGYSmooth : ContMDiff 𝓘(Real, Real) I.tangent ∞
      (fun s : Real ↦
        (TotalSpace.mk' E (E := (TangentSpace I : M → Type _))
          (gammaG s) (Yg s) : TangentBundle I M)) := by
    simpa only [gammaG, Yg, beta, Y] using hpairSmooth
  have hGSmooth : ContMDiff 𝓘(Real, Real) I ∞ gammaG := by
    intro s
    exact (Bundle.contMDiffAt_totalSpace.mp hGYSmooth.contMDiffAt).1
  have hb0 : 0 < b := hs00.trans hs0b
  have hgeoG : IsLRegularizedCurveOn S T gammaG (uIcc (0 : Real) b) x Z := by
    have h0Icc : (0 : Real) ∈ Icc (0 : Real) b := ⟨le_rfl, hb0.le⟩
    have h0germ := hGGerm 0 h0Icc
    refine ⟨(h0germ.self_of_nhds).trans hgeo.1, ?_, ?_⟩
    · have hvel0 : lVelocity (I := I) gammaG 0 =
          lVelocity (I := I) gamma 0 := by
        unfold lVelocity
        rw [h0germ.mfderiv_eq (I := 𝓘(Real, Real)) (I' := I)]
        rfl
      exact hvel0.trans hgeo.2.1
    · intro s hs
      have hsIcc : s ∈ Icc (0 : Real) b := by
        simpa only [uIcc_of_le hb0.le] using hs
      exact lRegularizedData_congr S T s (hGGerm s hsIcc) (hgeo.2.2 s hs)
  have hminG : ∀ delta : Real → M,
      ContMDiff 𝓘(Real, Real) I 1 delta →
      delta 0 = gammaG 0 → delta b = gammaG b →
      lRegularizedAction S T gammaG 0 b ≤ lRegularizedAction S T delta 0 b := by
    intro delta hdelta hd0 hdb
    have hG0 := (hGGerm 0 ⟨le_rfl, hb0.le⟩).self_of_nhds
    have hGb := (hGGerm b ⟨hb0.le, le_rfl⟩).self_of_nhds
    have hraw := hmin delta hdelta (hd0.trans hG0) (hdb.trans hGb)
    have haction : lRegularizedAction S T gammaG 0 b =
        lRegularizedAction S T gamma 0 b := by
      apply lRegularizedAction_congr (I := I) S T
      intro s hs
      have hs' : s ∈ Ioo (0 : Real) b := by
        simpa only [uIoo_of_le hb0.le] using hs
      exact (hGGerm s ⟨hs'.1.le, hs'.2.le⟩).self_of_nhds
    rw [haction]
    exact hraw
  let P : TangentSpace I (beta s0) :=
    covDerivAlong (I := I) (S.base.metric (T - s0 ^ 2)) beta Y s0
  obtain ⟨W, hWsmooth, hW0, hWb, hWc⟩ :=
    DifferentialGeometry.Geometry.Riemannian.exists_contMDiff_vectorFieldAlong_zero_endpoints
      (I := I) gammaG hGSmooth 0 s0 b P
  have hreg0s : ∀ s ∈ uIcc (0 : Real) s0,
      T - s ^ 2 ∈ D.regular := by
    intro s hs
    have hs' : s ∈ Icc (0 : Real) s0 := by
      simpa only [uIcc_of_le hs00.le] using hs
    have hsb : s ∈ uIcc (0 : Real) b := by
      rw [uIcc_of_le hb0.le]
      exact ⟨hs'.1, hs'.2.trans hs0b.le⟩
    exact (hgeoG.2.2 s hsb).1
  have hregs0b : ∀ s ∈ uIcc s0 b,
      T - s ^ 2 ∈ D.regular := by
    intro s hs
    have hs' : s ∈ Icc s0 b := by
      simpa only [uIcc_of_le hs0b.le] using hs
    have hsb : s ∈ uIcc (0 : Real) b := by
      rw [uIcc_of_le hb0.le]
      exact ⟨hs00.le.trans hs'.1, hs'.2⟩
    exact (hgeoG.2.2 s hsb).1
  have hYg2 := hGYSmooth.of_le (by decide :
    (2 : WithTop ℕ∞) ≤ (↑(⊤ : ℕ∞) : WithTop ℕ∞))
  have hW2 := hWsmooth.of_le (by decide :
    (2 : WithTop ℕ∞) ≤ (↑(⊤ : ℕ∞) : WithTop ℕ∞))
  have hYYgInt := intervalIntegrable_lRegularizedIndexIntegrand_of_contMDiff (I := I) S hS T s0 b gammaG Yg Yg
    hYg2 hYg2 hregs0b
  have hYWgInt := intervalIntegrable_lRegularizedIndexIntegrand_of_contMDiff (I := I) S hS T s0 b gammaG Yg W
    hYg2 hW2 hregs0b
  have hWW0s := intervalIntegrable_lRegularizedIndexIntegrand_of_contMDiff (I := I) S hS T 0 s0 gammaG W W
    hW2 hW2 hreg0s
  have hWWs0b := intervalIntegrable_lRegularizedIndexIntegrand_of_contMDiff (I := I) S hS T s0 b gammaG W W
    hW2 hW2 hregs0b
  have hBetaGerm : ∀ s ∈ Ioo s0 b, beta =ᶠ[nhds s] gammaG := by
    intro s hs
    exact Filter.EventuallyEq.symm
      (hGBGerm s ⟨hs00.le.trans hs.1.le, hs.2.le⟩)
  have hYGerm : ∀ s ∈ Ioo s0 b,
      ∀ᶠ r in nhds s, (Y r : E) = (Yg r : E) := by
    intro s hs
    exact Filter.EventuallyEq.symm
      (hYgGerm s ⟨hs00.le.trans hs.1.le, hs.2.le⟩)
  have hWGerm : ∀ s ∈ Ioo s0 b,
      ∀ᶠ r in nhds s, (W r : E) = (W r : E) :=
    fun _ _ ↦ Eventually.of_forall fun _ ↦ rfl
  have hYYInt : IntervalIntegrable (lRegularizedIndexIntegrand S T beta Y Y)
      MeasureTheory.volume s0 b :=
    (intervalIntegrable_lRegularizedIndexIntegrand_congr_of_eventuallyEq (I := I) S T Y Y Yg Yg s0 b hs0b.le
      hBetaGerm hYGerm hYGerm).2 hYYgInt
  have hYWInt : IntervalIntegrable (lRegularizedIndexIntegrand S T beta Y W)
      MeasureTheory.volume s0 b :=
    (intervalIntegrable_lRegularizedIndexIntegrand_congr_of_eventuallyEq (I := I) S T Y W Yg W s0 b hs0b.le
      hBetaGerm hYGerm hWGerm).2 hYWgInt
  have hbetaMdiff : ∀ s ∈ uIcc s0 b, ∀ᶠ r in nhds s,
      MDifferentiableAt 𝓘(Real, Real) I beta r := by
    intro s hs
    have hs' : s ∈ Icc s0 b := by
      simpa only [uIcc_of_le hs0b.le] using hs
    filter_upwards [hKopen.mem_nhds (hsegK
      ⟨hs00.le.trans hs'.1, hs'.2⟩)] with r hr
    exact (hcurves A0 hA0V).2.2 r hr |>.2.1
  have hA : ∀ s ∈ uIcc s0 b, DifferentiableAt Real
      (chartRepAt (I := I) beta
        (fun r ↦ lVelocity (I := I) beta r) s) s := by
    intro s hs
    have hs' : s ∈ Icc s0 b := by
      simpa only [uIcc_of_le hs0b.le] using hs
    simpa only [beta] using
      ((hcurves A0 hA0V).2.2 s (hsegK
        ⟨hs00.le.trans hs'.1, hs'.2⟩)).2.2.1
  have hJacobianTail : IsLRegularizedJacobi S T beta Y (uIcc s0 b) :=
    fun s hs ↦ hJacobian s (by
      have hs' : s ∈ Icc s0 b := by
        simpa only [uIcc_of_le hs0b.le] using hs
      exact hsegK ⟨hs00.le.trans hs'.1, hs'.2⟩)
  have hYdiff : ∀ s ∈ uIcc s0 b,
      DifferentiableAt Real (chartRepAt (I := I) beta Y s) s :=
    fun s hs ↦ (hJacobianTail s hs).2.1
  have hWdiff : ∀ s ∈ uIcc s0 b,
      DifferentiableAt Real (chartRepAt (I := I) beta W s) s := by
    intro s hs
    have hs' : s ∈ Icc s0 b := by
      simpa only [uIcc_of_le hs0b.le] using hs
    have hrep :=
      DifferentialGeometry.Geometry.Riemannian.chartRep_congr_curve
        (I := I) W W (hGBGerm s
          ⟨hs00.le.trans hs'.1, hs'.2⟩).symm
          (Eventually.of_forall fun _ ↦ rfl)
    exact hrep.differentiableAt_iff.mpr
      (chartRep_diff (I := I) gammaG W hWsmooth s)
  have hYY : lRegularizedIndex S T beta Y Y s0 b = 0 := by
    have hgreen := lRegularizedIndex_eq_half_boundary_of_isLRegularizedJacobi (I := I) S hS T beta Y Y s0 b
      hregs0b hbetaMdiff hA hJacobianTail hYdiff hYYInt
    rw [hgreen, hYs0, hYb]
    simp
  have hWc' : W s0 = (s0 * (b - s0)) • P := by
    rw [sub_zero] at hWc
    with_unfolding_all exact hWc
  have hYW : lRegularizedIndex S T beta Y W s0 b < 0 :=
    lRegularizedIndex_cross_neg_of_isLRegularizedJacobi (I := I) S hS T beta Y W s0 b hs00 hs0b
      hregs0b hbetaMdiff hA hJacobianTail hWdiff hYWInt hWb
      (by with_unfolding_all exact hWc')
      (by simpa only [P] using hDYne)
  have hBetaUGerm : ∀ s ∈ uIoo s0 b, beta =ᶠ[nhds s] gammaG := by
    intro s hs
    exact hBetaGerm s (by
      simpa only [uIoo_of_le hs0b.le] using hs)
  have hYUGerm : ∀ s ∈ uIoo s0 b,
      ∀ᶠ r in nhds s, (Y r : E) = (Yg r : E) := by
    intro s hs
    exact hYGerm s (by
      simpa only [uIoo_of_le hs0b.le] using hs)
  have hWUGerm : ∀ s ∈ uIoo s0 b,
      ∀ᶠ r in nhds s, (W r : E) = (W r : E) :=
    fun _ _ ↦ Eventually.of_forall fun _ ↦ rfl
  have hYYeq : lRegularizedIndex S T beta Y Y s0 b =
      lRegularizedIndex S T gammaG Yg Yg s0 b := by
    apply lRegularizedIndex_congr_of_eventuallyEq (I := I) S T Y Y Yg Yg
    · exact hBetaUGerm
    · exact hYUGerm
    · exact hYUGerm
  have hYWeq : lRegularizedIndex S T beta Y W s0 b =
      lRegularizedIndex S T gammaG Yg W s0 b := by
    apply lRegularizedIndex_congr_of_eventuallyEq (I := I) S T Y W Yg W
    · exact hBetaUGerm
    · exact hYUGerm
    · exact hWUGerm
  have hYgdiff : ∀ s ∈ uIcc s0 b,
      DifferentiableAt Real (chartRepAt (I := I) gammaG Yg s) s :=
    fun s _ ↦ chartRep_diff (I := I) gammaG Yg hGYSmooth s
  have hWgdiff : ∀ s ∈ uIcc s0 b,
      DifferentiableAt Real (chartRepAt (I := I) gammaG W s) s :=
    fun s _ ↦ chartRep_diff (I := I) gammaG W hWsmooth s
  obtain ⟨k, hk⟩ := exists_lRegularizedIndex_split_lt_zero_of_cross_neg
    (I := I) S T gammaG Yg W
    0 s0 b hYgdiff hWgdiff hYYgInt hYWgInt hWW0s hWWs0b
    (hYYeq ▸ hYY) (hYWeq ▸ hYW)
  let Y0 : Real → E := fun s ↦ k • W s
  let YgE : Real → E := fun s ↦ Yg s
  let Y1 : Real → E := fun s ↦ YgE s + k • W s
  have hkW : ContMDiff 𝓘(Real, Real) I.tangent ∞
      (fun s : Real ↦
        (TotalSpace.mk' E (E := (TangentSpace I : M → Type _))
          (gammaG s) (Y0 s) : TangentBundle I M)) := by
    have h := (contMDiff_const (c := k)).smul_bundle hWsmooth
    change ContMDiff 𝓘(Real, Real) I.tangent ∞
      (fun s : Real ↦
        (TotalSpace.mk' E (E := (TangentSpace I : M → Type _))
          (gammaG s) (Y0 s) : TangentBundle I M)) at h
    exact h
  have hY1smooth : ContMDiff 𝓘(Real, Real) I.tangent ∞
      (fun s : Real ↦
        (TotalSpace.mk' E (E := (TangentSpace I : M → Type _))
          (gammaG s) (Y1 s) : TangentBundle I M)) := by
    have h := hGYSmooth.add_bundle hkW
    change ContMDiff 𝓘(Real, Real) I.tangent ∞
      (fun s : Real ↦
        (TotalSpace.mk' E (E := (TangentSpace I : M → Type _))
          (gammaG s) (Y1 s) : TangentBundle I M)) at h
    exact h
  have hYgS0 : Yg s0 = 0 := by
    have hgerm := hYgGerm s0 ⟨hs00.le, hs0b.le⟩
    rw [show Yg s0 = Y s0 from hgerm.self_of_nhds]
    exact hYs0
  have hYgB : Yg b = 0 := by
    have hgerm := hYgGerm b ⟨hb0.le, le_rfl⟩
    rw [show Yg b = Y b from hgerm.self_of_nhds]
    exact hYb
  have hYgES0 : YgE s0 = 0 := hYgS0
  have hYgEB : YgE b = 0 := hYgB
  have hY00 : Y0 0 = 0 := by
    simp only [Y0, hW0, smul_zero]
  have hY1b : Y1 b = 0 := by
    change YgE b + k • W b = 0
    rw [hYgEB, hWb, smul_zero, add_zero]
  have hnode : Y0 s0 = Y1 s0 := by
    change k • W s0 = YgE s0 + k • W s0
    rw [hYgES0, zero_add]
  have hnonneg := lRegularizedIndex_piecewise_nonneg (E := E) (I := I) S hS T gammaG
    0 s0 b hs00 hs0b x Z hgeoG hminG Y0 Y1
    (hkW.of_le (by decide :
      (8 : WithTop ℕ∞) ≤ (↑(⊤ : ℕ∞) : WithTop ℕ∞)))
    (hY1smooth.of_le (by decide :
      (8 : WithTop ℕ∞) ≤ (↑(⊤ : ℕ∞) : WithTop ℕ∞)))
    hY00 hY1b hnode
  have hk' : lRegularizedIndex S T gammaG Y0 Y0 0 s0 +
      lRegularizedIndex S T gammaG Y1 Y1 s0 b < 0 := by
    change lRegularizedIndex S T gammaG Y0 Y0 0 s0 +
      lRegularizedIndex S T gammaG Y1 Y1 s0 b < 0 at hk
    exact hk
  exact not_lt_of_ge hnonneg hk'

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] in
theorem exists_lRegularizedGeodesicFamily_with_injective_endpoint_mfderiv_of_minimal
    (S : SolutionOn (I := I) (M := M) D)
    (hS : IsSolutionOn (I := I) S) (T : Real) (x : M)
    {Z : TangentSpace I x} {b s0 : Real} (hb : 0 < b)
    (hbdom : b ∈ lRegularizedDomain S T x Z)
    (hmin : ∀ delta : Real → M,
      ContMDiff 𝓘(Real, Real) I 1 delta →
      delta 0 = lRegularizedCurve S T x Z 0 →
      delta b = lRegularizedCurve S T x Z b →
      lRegularizedAction S T (lRegularizedCurve S T x Z) 0 b ≤ lRegularizedAction S T delta 0 b)
    (hs00 : 0 < s0) (hs0b : s0 < b) :
    let gamma : Real → M := lRegularizedCurve S T x Z
    let x0 : M := gamma s0
    let A0 : TangentSpace I x0 := lVelocity (I := I) gamma s0
    ∃ V : Set E, IsOpen V ∧ A0 ∈ V ∧
      ∃ K : Set Real, IsOpen K ∧ IsPreconnected K ∧
        0 ∈ K ∧ s0 ∈ K ∧ b ∈ K ∧
        ∃ alpha : E × Real → M,
          ContMDiffOn (𝓘(Real, E).prod 𝓘(Real, Real)) I ∞ alpha
              (V ×ˢ K) ∧
            (∀ A ∈ V,
              alpha (A, s0) = x0 ∧
                lVelocity (I := I) (fun r ↦ alpha (A, r)) s0 = A ∧
                IsLRegularizedGeodesicOn S T (fun r ↦ alpha (A, r)) K) ∧
            Function.Injective
              (mfderiv 𝓘(Real, E) I (fun A : E ↦ alpha (A, b)) A0) := by
  dsimp only
  let gamma : Real → M := lRegularizedCurve S T x Z
  let x0 : M := gamma s0
  let A0 : TangentSpace I x0 := lVelocity (I := I) gamma s0
  let J : Set Real := lRegularizedDomain S T x Z
  have hJopen : IsOpen J := by
    simpa only [J] using lRegularizedDomain_isOpen S T x Z
  have hJconn : IsPreconnected J := by
    simpa only [J] using lRegularizedDomain_preconn S T x Z
  have h0J : 0 ∈ J := by
    simpa only [J] using lRegularizedDomain_segment S T x Z hbdom le_rfl hb.le
  have hs0J : s0 ∈ J := by
    simpa only [J] using lRegularizedDomain_segment S T x Z hbdom hs00.le hs0b.le
  have hbJ : b ∈ J := by
    simpa only [J] using hbdom
  have hgamma : IsLRegularizedGeodesicOn S T gamma J := by
    intro r hr
    have hrdom : r ∈ lRegularizedDomain S T x Z := by
      simpa only [J] using hr
    obtain ⟨K, hKopen, hKconn, h0K, hrK, hchosen⟩ :=
      lRegularizedChosen_spec S T x Z hrdom
    have heqOn : Set.EqOn gamma (lRegularizedChosen S T x Z hrdom) K := by
      simpa only [gamma] using
        lRegularizedCurve_eqOn S hS T hKopen hKconn h0K hchosen
    have heq : gamma =ᶠ[nhds r] lRegularizedChosen S T x Z hrdom :=
      heqOn.eventuallyEq_of_mem (hKopen.mem_nhds hrK)
    exact lRegularizedData_congr S T r heq (hchosen.2.2 r hrK)
  obtain ⟨V, hVopen, hA0V, Ktime, hKopen, hKconn, h0K, hs0K, hbK,
      alpha, halpha, hcurves⟩ :=
    exists_lRegularizedGeodesicFamily_to_time_containing_zero S hS T hJopen hJconn h0J hs0J hbJ rfl rfl hgamma
  have hcenterEq : Set.EqOn (fun r ↦ alpha (A0, r)) gamma (Ktime ∩ J) :=
    lRegularizedSolution_eqOn S hS T hKopen hKconn hs0K hJopen hJconn hs0J
      (hcurves A0 hA0V).2.2 hgamma
      (by simpa only [x0] using (hcurves A0 hA0V).1)
      (by simpa only [A0] using (hcurves A0 hA0V).2.1)
  have hsegK : Icc (0 : Real) b ⊆ Ktime :=
    hKconn.ordConnected.out h0K hbK
  have hsegJ : Icc (0 : Real) b ⊆ J :=
    hJconn.ordConnected.out h0J hbJ
  have hcenter : ∀ s ∈ Icc (0 : Real) b,
      (fun r ↦ alpha (A0, r)) =ᶠ[nhds s] gamma := by
    intro s hs
    exact hcenterEq.eventuallyEq_of_mem
      ((hKopen.inter hJopen).mem_nhds ⟨hsegK hs, hsegJ hs⟩)
  have hgeo : IsLRegularizedCurveOn S T gamma (uIcc (0 : Real) b) x Z := by
    simpa only [gamma] using lRegularizedCurve_isLRegularizedCurveOn (I := I) S hS T x Z hb hbdom
  have hinj := endpoint_mfderiv_injective_of_minimizing
    (I := I) S hS T hs00 hs0b hgeo hmin
    hVopen hA0V hKopen hKconn h0K hs0K hbK halpha hcurves hcenter
  exact ⟨V, hVopen, hA0V, Ktime, hKopen, hKconn, h0K, hs0K, hbK,
    alpha, halpha, hcurves, hinj⟩


omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] in
theorem exists_lRegularizedGeodesicFamily_with_injective_endpoint_mfderiv
    (S : SolutionOn (I := I) (M := M) D)
    (hS : IsSolutionOn (I := I) S) (K T : Real) (x : M)
    {Z : TangentSpace I x} {tau s0 : Real}
    (hmin : (Z, tau) ∈ lMinDomain (E := E) (I := I) S T x)
    (hreg : Icc (T - tau) T ⊆ D.regular)
    (hRm : ∀ q ∈ Icc (T - tau) T, ∀ z : M,
      normSq0S (I := I) (S.base.metric q) z 4 (S.base.rm04 q z) ≤ K)
    (hs00 : 0 < s0) (hs0b : s0 < Real.sqrt tau) :
    let gamma : Real → M := lRegularizedCurve S T x Z
    let b : Real := Real.sqrt tau
    let x0 : M := gamma s0
    let A0 : TangentSpace I x0 := lVelocity (I := I) gamma s0
    ∃ V : Set E, IsOpen V ∧ A0 ∈ V ∧
      ∃ K : Set Real, IsOpen K ∧ IsPreconnected K ∧
        0 ∈ K ∧ s0 ∈ K ∧ b ∈ K ∧
        ∃ alpha : E × Real → M,
          ContMDiffOn (𝓘(Real, E).prod 𝓘(Real, Real)) I ∞ alpha
              (V ×ˢ K) ∧
            (∀ A ∈ V,
              alpha (A, s0) = x0 ∧
                lVelocity (I := I) (fun r ↦ alpha (A, r)) s0 = A ∧
                IsLRegularizedGeodesicOn S T (fun r ↦ alpha (A, r)) K) ∧
            Function.Injective
              (mfderiv 𝓘(Real, E) I (fun A : E ↦ alpha (A, b)) A0) := by
  have htau := lMinDomain_pos S T x Z tau hmin
  have hb : 0 < Real.sqrt tau := Real.sqrt_pos.mpr htau
  have hbdom : Real.sqrt tau ∈ lRegularizedDomain S T x Z :=
    ((mem_lExpPosDom S T x Z tau).mp ((mem_lMinDomain S T x Z tau).mp hmin).1).2.2
  exact exists_lRegularizedGeodesicFamily_with_injective_endpoint_mfderiv_of_minimal
    S hS T x hb hbdom (lMinimizingVector_min_rm S hS K T x hmin hreg hRm) hs00 hs0b

end DifferentialGeometry.PDE.RicciFlow.Perelman
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/LGeometry/Geodesic/MinimizingFamily.lean ======

-- ====== begin DifferentialGeometry/Topology/Manifold/InverseFunctionTheorem/Parametric.lean ======
section


set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.Coordinates

open Set
open scoped ContDiff Manifold Topology

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace Real E]
  [FiniteDimensional Real E]
variable {H : Type uH} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H} [I.Boundaryless]
variable {M : Type u} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

private def modelMFDerivAt
    {F : Type*} [NormedAddCommGroup F] [NormedSpace Real F]
    {G₀ : Type*} [TopologicalSpace G₀]
    {J₀ : ModelWithCorners Real F G₀}
    {N₀ : Type*} [TopologicalSpace N₀] [ChartedSpace G₀ N₀]
    {G : Type*} [TopologicalSpace G] {J : ModelWithCorners Real F G}
    {N : Type*} [TopologicalSpace N] [ChartedSpace G N]
    (f : N₀ → N) (u : N₀) : F →L[Real] F :=
  (tangentSpaceModelContinuousLinearEquiv (I := J) (f u)).toContinuousLinearMap.comp
    ((mfderiv J₀ J f u).comp
      (tangentSpaceModelContinuousLinearEquiv
        (I := J₀) u).symm.toContinuousLinearMap)

private theorem hasFDerivAt_writtenInExtChartAt
    {F : Type*} [NormedAddCommGroup F] [NormedSpace Real F]
    {G₀ : Type*} [TopologicalSpace G₀]
    {J₀ : ModelWithCorners Real F G₀} [J₀.Boundaryless]
    {N₀ : Type*} [TopologicalSpace N₀] [ChartedSpace G₀ N₀]
    {G : Type*} [TopologicalSpace G] {J : ModelWithCorners Real F G}
    {N : Type*} [TopologicalSpace N] [ChartedSpace G N]
    {f : N₀ → N} {u : N₀}
    (hf : MDifferentiableAt J₀ J f u) :
    HasFDerivAt (writtenInExtChartAt J₀ J u f)
      (modelMFDerivAt (J₀ := J₀) (J := J) f u)
      (extChartAt J₀ u u) := by
  have h := hf.hasMFDerivAt.2
  rw [ModelWithCorners.Boundaryless.range_eq_univ] at h
  with_unfolding_all
    exact h.hasFDerivAt_of_univ.congr_fderiv (by ext v; rfl)

private theorem writtenInExtChartAt_fderiv_isInvertible
    {F : Type*} [NormedAddCommGroup F] [NormedSpace Real F]
    {G₀ : Type*} [TopologicalSpace G₀]
    {J₀ : ModelWithCorners Real F G₀} [J₀.Boundaryless]
    {N₀ : Type*} [TopologicalSpace N₀] [ChartedSpace G₀ N₀]
    {G : Type*} [TopologicalSpace G] {J : ModelWithCorners Real F G}
    {N : Type*} [TopologicalSpace N] [ChartedSpace G N]
    {f : N₀ → N} {u : N₀}
    (hf : MDifferentiableAt J₀ J f u)
    (hinv : (modelMFDerivAt (J₀ := J₀) (J := J) f u).IsInvertible) :
    (fderiv Real (writtenInExtChartAt J₀ J u f)
      (extChartAt J₀ u u)).IsInvertible := by
  rw [(hasFDerivAt_writtenInExtChartAt (J₀ := J₀) (J := J) hf).fderiv]
  exact hinv

theorem isLocalDiffeomorphAt_slice_of_mfderiv_injective
    {alpha : E × Real → M} {V : Set E} {K : Set Real}
    {A0 : E} {b : Real}
    (hVopen : IsOpen V) (hA0V : A0 ∈ V) (hbK : b ∈ K)
    (halpha : ContMDiffOn
      (𝓘(Real, E).prod 𝓘(Real, Real)) I ∞ alpha (V ×ˢ K))
    (hinj : Function.Injective fun B : E ↦
      mfderiv 𝓘(Real, E) I (fun A : E ↦ alpha (A, b)) A0 B) :
    IsLocalDiffeomorphAt 𝓘(Real, E) I ∞
      (fun A : E ↦ alpha (A, b)) A0 := by
  let f : E → M := fun A ↦ alpha (A, b)
  have hpair : ContMDiff 𝓘(Real, E)
      (𝓘(Real, E).prod 𝓘(Real, Real)) ∞
      (fun A : E ↦ (A, b)) :=
    contMDiff_id.prodMk contMDiff_const
  have hfV : ContMDiffOn 𝓘(Real, E) I ∞ f V := by
    apply halpha.comp hpair.contMDiffOn
    intro A hAV
    exact ⟨hAV, hbK⟩
  let A : E →L[Real] E :=
    modelMFDerivAt (J₀ := 𝓘(Real, E)) (J := I) f A0
  have hAinj : Function.Injective A := by
    intro v w hvw
    apply hinj
    with_unfolding_all
      exact (tangentSpaceModelContinuousLinearEquiv
        (I := I) (f A0)).injective hvw
  have hAsurj : Function.Surjective A :=
    LinearMap.surjective_of_injective hAinj
  let Df : E ≃L[Real] E :=
    ContinuousLinearEquiv.ofBijective A
      (LinearMap.ker_eq_bot.mpr hAinj)
      (LinearMap.range_eq_top.mpr hAsurj)
  have hAinv : A.IsInvertible := ⟨Df, rfl⟩
  have hfA0 : MDifferentiableAt 𝓘(Real, E) I f A0 :=
    (hfV.contMDiffAt (hVopen.mem_nhds hA0V)).mdifferentiableAt (by simp)
  have hfdinv := writtenInExtChartAt_fderiv_isInvertible (J := I) hfA0 hAinv
  obtain ⟨Psi, hA0Psi, hPsiV, hEqPsi⟩ :=
    DifferentialGeometry.Coordinates.exists_partialDiffeomorph_of_contMDiffOn
      (I := 𝓘(Real, E)) (J := I) (n := 1) le_rfl
      (by exact_mod_cast (WithTop.one_ne_top : (1 : ℕ∞) ≠ ⊤))
      hVopen hA0V (hfV.of_le (by exact_mod_cast le_top)) hfdinv
  have hfPsi : ContMDiffOn 𝓘(Real, E) I ∞ f Psi.source :=
    hfV.mono hPsiV
  have hinvPsi : ∀ A ∈ Psi.source,
      (fderiv Real
        (writtenInExtChartAt 𝓘(Real, E) I A f)
        (extChartAt 𝓘(Real, E) A A)).IsInvertible := by
    intro A hA
    have hloc : IsLocalDiffeomorphAt 𝓘(Real, E) I 1 f A :=
      ⟨Psi, hA, hEqPsi⟩
    have hmfdinv : (mfderiv 𝓘(Real, E) I f A).IsInvertible :=
      ⟨hloc.mfderivToContinuousLinearEquiv one_ne_zero,
        hloc.mfderivToContinuousLinearEquiv_coe one_ne_zero⟩
    have hfA : MDifferentiableAt 𝓘(Real, E) I f A :=
      (hfPsi.contMDiffAt (Psi.open_source.mem_nhds hA)).mdifferentiableAt
        (by simp)
    have hmodel : (modelMFDerivAt
        (J₀ := 𝓘(Real, E)) (J := I) f A).IsInvertible := by
      simpa only [modelMFDerivAt,
        ContinuousLinearMap.isInvertible_comp_equiv,
        ContinuousLinearMap.isInvertible_equiv_comp] using hmfdinv
    exact writtenInExtChartAt_fderiv_isInvertible (J := I) hfA hmodel
  obtain ⟨Phi, hA0Phi, _hPhiPsi, hEqPhi⟩ :=
    DifferentialGeometry.Coordinates.exists_partialDiffeomorph_of_contMDiffOn_infty
      (I := 𝓘(Real, E)) (J := I) Psi.open_source hA0Psi hfPsi hinvPsi
  exact ⟨Phi, hA0Phi, hEqPhi⟩

theorem isLocalDiffeomorphAt_parameter_graph_of_slice_mfderiv_injective
    {alpha : E × Real → M} {V : Set E} {K : Set Real}
    {A0 : E} {b : Real}
    (hVopen : IsOpen V) (hA0V : A0 ∈ V)
    (hKopen : IsOpen K) (hbK : b ∈ K)
    (halpha : ContMDiffOn
      (𝓘(Real, E).prod 𝓘(Real, Real)) I ∞ alpha (V ×ˢ K))
    (hinj : Function.Injective fun B : E ↦
      mfderiv 𝓘(Real, E) I (fun A : E ↦ alpha (A, b)) A0 B) :
    IsLocalDiffeomorphAt
      (𝓘(Real, E).prod 𝓘(Real, Real))
      (I.prod 𝓘(Real, Real)) ∞
      (fun p : E × Real ↦ (alpha p, p.2)) (A0, b) := by
  let J := 𝓘(Real, E).prod 𝓘(Real, Real)
  let L := I.prod 𝓘(Real, Real)
  let f : E × Real → M := alpha
  let F : E × Real → M × Real := fun p ↦ (f p, p.2)
  let U : Set (E × Real) := V ×ˢ K
  let z : E := A0
  have hUopen : IsOpen U := hVopen.prod hKopen
  have hzu : (z, b) ∈ U := ⟨hA0V, hbK⟩
  have hfU : ContMDiffOn J I ∞ f U := by
    simpa only [J, f, U] using halpha
  have hFU : ContMDiffOn J L ∞ F U := by
    exact hfU.prodMk contMDiffOn_snd
  have hFdiff : MDifferentiableAt J L F (z, b) :=
    (hFU.contMDiffAt (hUopen.mem_nhds hzu)).mdifferentiableAt (by simp)
  have hfdiff : MDifferentiableAt J I f (z, b) :=
    (hfU.contMDiffAt (hUopen.mem_nhds hzu)).mdifferentiableAt (by simp)
  have hsnddiff : MDifferentiableAt J 𝓘(Real, Real)
      (@Prod.snd E Real) (z, b) :=
    (show ContMDiffAt J 𝓘(Real, Real) ∞
        (@Prod.snd E Real) (z, b) from
      contMDiffAt_snd).mdifferentiableAt (by simp)
  have hFderiv := mfderiv_prodMk hfdiff hsnddiff
  have hDFinj : Function.Injective (mfderiv J L F (z, b)) := by
    apply LinearMap.ker_eq_bot.mp
    ext v
    simp only [LinearMap.mem_ker, Submodule.mem_bot]
    constructor
    · intro hv
      have hpair :
          (mfderiv J I f (z, b) v,
            mfderiv J 𝓘(Real, Real) (@Prod.snd E Real)
              (z, b) v) = 0 := by
        have hv' : mfderiv J L (fun p : E × Real ↦ (f p, p.2))
            (z, b) v = 0 := by
          with_unfolding_all exact hv
        rw [hFderiv] at hv'
        exact hv'
      have hv2 : v.2 = 0 := by
        have h := congrArg Prod.snd hpair
        have hsndEq :
            mfderiv J 𝓘(Real, Real) (@Prod.snd E Real) (z, b) v =
              v.2 := by
          change (mfderiv
            (𝓘(Real, E).prod 𝓘(Real, Real)) 𝓘(Real, Real)
            (@Prod.snd E Real) (z, b)) v = v.2
          rw [mfderiv_snd]
          rfl
        rw [hsndEq] at h
        with_unfolding_all exact h
      have hfirst : mfderiv J I f (z, b) (v.1, 0) = 0 := by
        have h := congrArg Prod.fst hpair
        have hvEq : v = (v.1, 0) := Prod.ext rfl hv2
        rw [hvEq] at h
        simpa only [Prod.fst_zero] using h
      let g : E → E × Real := fun W ↦ (W, b)
      have hidC : ContMDiffAt 𝓘(Real, E) 𝓘(Real, E) ∞
          (fun W : E ↦ W) z := contMDiffAt_id
      have hconstC : ContMDiffAt 𝓘(Real, E) 𝓘(Real, Real) ∞
          (fun _ : E ↦ b) z := contMDiffAt_const
      have hidDiff : MDifferentiableAt 𝓘(Real, E) 𝓘(Real, E)
          (fun W : E ↦ W) z := hidC.mdifferentiableAt (by simp)
      have hconstDiff : MDifferentiableAt 𝓘(Real, E) 𝓘(Real, Real)
          (fun _ : E ↦ b) z := hconstC.mdifferentiableAt (by simp)
      have hgdiff : MDifferentiableAt 𝓘(Real, E) J g z :=
        (hidC.prodMk hconstC).mdifferentiableAt (by simp)
      have hcomp := mfderiv_comp z hfdiff hgdiff
      have hgderiv : mfderiv 𝓘(Real, E) J g z v.1 = (v.1, 0) := by
        have hprod := mfderiv_prodMk hidDiff hconstDiff
        rw [show (fun W : E ↦ W) = id from rfl, mfderiv_id,
          mfderiv_const] at hprod
        change mfderiv 𝓘(Real, E) J (fun W : E ↦ (W, b)) z v.1 = _
        rw [hprod]
        rfl
      have hfix :
          mfderiv 𝓘(Real, E) I (fun W : E ↦ alpha (W, b)) z v.1 =
            mfderiv J I f (z, b) (v.1, 0) := by
        have hcompVal := congrArg (fun Q ↦ Q v.1) hcomp
        have hfun : f ∘ g = fun W : E ↦ alpha (W, b) := by
          funext W
          rfl
        have hgz : g z = (z, b) := rfl
        rw [hfun, hgz] at hcompVal
        change
          mfderiv 𝓘(Real, E) I (fun W : E ↦ alpha (W, b)) z v.1 =
            ((mfderiv J I f (z, b)).comp
              (mfderiv 𝓘(Real, E) J g z)) v.1 at hcompVal
        with_unfolding_all
          exact hcompVal.trans
            (congrArg (mfderiv J I f (z, b)) hgderiv)
      have hzero :
          mfderiv 𝓘(Real, E) I (fun W : E ↦ alpha (W, b)) z v.1 =
            0 := hfix.trans hfirst
      have hv1 : v.1 = 0 := by
        apply hinj
        exact hzero.trans (map_zero _).symm
      exact Prod.ext hv1 hv2
    · rintro rfl
      exact map_zero _
  let A := modelMFDerivAt (J₀ := J) (J := L) F (z, b)
  have hAinj : Function.Injective A := by
    intro v w hvw
    apply (tangentSpaceModelContinuousLinearEquiv (I := J) (z, b)).symm.injective
    apply hDFinj
    apply (tangentSpaceModelContinuousLinearEquiv (I := L) (F (z, b))).injective
    with_unfolding_all
      exact hvw
  have hAsurj : Function.Surjective A :=
    LinearMap.surjective_of_injective hAinj
  let DA := ContinuousLinearEquiv.ofBijective A
      (LinearMap.ker_eq_bot.mpr hAinj)
      (LinearMap.range_eq_top.mpr hAsurj)
  have hAinv : A.IsInvertible := ⟨DA, rfl⟩
  have hfdinv :=
    writtenInExtChartAt_fderiv_isInvertible (J := L) hFdiff hAinv
  obtain ⟨Psi, hzuPsi, hPsiU, hEqPsi⟩ :=
    DifferentialGeometry.Coordinates.exists_partialDiffeomorph_of_contMDiffOn
      (I := J) (J := L) (n := 1) le_rfl
      (by exact_mod_cast (WithTop.one_ne_top : (1 : ℕ∞) ≠ ⊤))
      hUopen hzu (hFU.of_le (by exact_mod_cast le_top)) hfdinv
  have hFPsi : ContMDiffOn J L ∞ F Psi.source :=
    hFU.mono hPsiU
  have hinvPsi : ∀ p ∈ Psi.source,
      (fderiv Real (writtenInExtChartAt J L p F)
        (extChartAt J p p)).IsInvertible := by
    intro p hp
    have hloc : IsLocalDiffeomorphAt J L 1 F p :=
      ⟨Psi, hp, hEqPsi⟩
    have hmfdinv : (mfderiv J L F p).IsInvertible :=
      ⟨hloc.mfderivToContinuousLinearEquiv one_ne_zero,
        hloc.mfderivToContinuousLinearEquiv_coe one_ne_zero⟩
    have hFp : MDifferentiableAt J L F p :=
      (hFPsi.contMDiffAt (Psi.open_source.mem_nhds hp)).mdifferentiableAt
        (by simp)
    exact writtenInExtChartAt_fderiv_isInvertible (J := L) hFp hmfdinv
  obtain ⟨Phi, hzuPhi, _hPhiPsi, hEqPhi⟩ :=
    DifferentialGeometry.Coordinates.exists_partialDiffeomorph_of_contMDiffOn_infty
      (I := J) (J := L) Psi.open_source hzuPsi hFPsi hinvPsi
  exact ⟨Phi, by simpa only [z] using hzuPhi,
    by simpa only [F, f, z] using hEqPhi⟩

theorem eventuallyEq_fst_localInverse_parameter_graph_slice
    {alpha : E × Real → M} {V : Set E} {K : Set Real}
    {A0 : E} {b : Real}
    (hVopen : IsOpen V) (hA0V : A0 ∈ V)
    (hKopen : IsOpen K) (hbK : b ∈ K)
    (halpha : ContMDiffOn
      (𝓘(Real, E).prod 𝓘(Real, Real)) I ∞ alpha (V ×ˢ K))
    (hinj : Function.Injective fun B : E ↦
      mfderiv 𝓘(Real, E) I (fun A : E ↦ alpha (A, b)) A0 B) :
    let htime :=
      isLocalDiffeomorphAt_parameter_graph_of_slice_mfderiv_injective
        hVopen hA0V hKopen hbK halpha hinj
    let hfixed :=
      isLocalDiffeomorphAt_slice_of_mfderiv_injective
        hVopen hA0V hbK halpha hinj
    (fun y : M ↦ (htime.localInverse (y, b)).1) =ᶠ[nhds (alpha (A0, b))]
      hfixed.localInverse := by
  let F : E × Real → M × Real := fun p ↦ (alpha p, p.2)
  let endMap : E → M := fun A ↦ alpha (A, b)
  let q0 : M × Real := (alpha (A0, b), b)
  let htime :=
    isLocalDiffeomorphAt_parameter_graph_of_slice_mfderiv_injective
      hVopen hA0V hKopen hbK halpha hinj
  let hfixed :=
    isLocalDiffeomorphAt_slice_of_mfderiv_injective
      hVopen hA0V hbK halpha hinj
  have htime0 : htime.localInverse q0 = (A0, b) := by
    simpa only [htime, q0, F] using
      htime.localInverse_left_inv htime.localInverse_mem_target
  have hslice : ContinuousAt (fun y : M ↦ (y, b)) (alpha (A0, b)) :=
    continuousAt_id.prodMk continuousAt_const
  have hinv : ContinuousAt
      (fun y : M ↦ htime.localInverse (y, b)) (alpha (A0, b)) := by
    have htimeCont : ContinuousAt htime.localInverse
        (alpha (A0, b), b) := by
      simpa only [q0] using htime.contMDiffAt_localInverse.continuousAt
    exact ContinuousAt.comp'
      (f := fun y : M ↦ (y, b)) htimeCont hslice
  have hfirst : ContinuousAt
      (fun y : M ↦ (htime.localInverse (y, b)).1) (alpha (A0, b)) :=
    continuousAt_fst.comp hinv
  have htimeSource :
      {y : M | (y, b) ∈ htime.localInverse.source} ∈
        nhds (alpha (A0, b)) := by
    apply hslice.preimage_mem_nhds
    exact htime.localInverse_open_source.mem_nhds
      htime.localInverse_mem_source
  have hfixedTarget :
      {y : M | (htime.localInverse (y, b)).1 ∈
        hfixed.localInverse.target} ∈ nhds (alpha (A0, b)) := by
    apply hfirst.preimage_mem_nhds
    rw [htime0]
    exact hfixed.localInverse.open_target.mem_nhds
      hfixed.localInverse_mem_target
  filter_upwards [htimeSource, hfixedTarget] with y hyTime hyTarget
  let A : E := (htime.localInverse (y, b)).1
  have hright : F (htime.localInverse (y, b)) = (y, b) := by
    simpa only [F] using htime.localInverse_right_inv hyTime
  have htimeEq : (htime.localInverse (y, b)).2 = b :=
    congrArg Prod.snd hright
  have hend : endMap A = y := by
    have hfirstEq := congrArg Prod.fst hright
    have hpairEq : htime.localInverse (y, b) = (A, b) :=
      Prod.ext rfl htimeEq
    rw [hpairEq] at hfirstEq
    simpa only [F, endMap] using hfirstEq
  change A = hfixed.localInverse y
  rw [← hend]
  exact (hfixed.localInverse_left_inv hyTarget).symm

end DifferentialGeometry.Coordinates
end
end
-- ====== end DifferentialGeometry/Topology/Manifold/InverseFunctionTheorem/Parametric.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/LGeometry/Cost/UpperSupport/Action.lean ======
section


set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.PDE.RicciFlow.Perelman

open Bundle Set
open scoped ContDiff Manifold Topology

open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Riemannian.Variation
open DifferentialGeometry.Geometry.Riemannian.CovariantDerivativeAlong

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace Real E]
  [FiniteDimensional Real E]
variable {H : Type uH} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H} [I.Boundaryless]
variable {M : Type u} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M]
variable {D : RealTimeInterval}

omit [FiniteDimensional Real E] [I.Boundaryless] [T2Space M] in
private theorem contMDiffOn_lVelocity_family
    {alpha : E × Real → M} {V : Set E} {K : Set Real}
    (hVopen : IsOpen V) (hKopen : IsOpen K)
    (halpha : ContMDiffOn
      (𝓘(Real, E).prod 𝓘(Real, Real)) I ∞ alpha (V ×ˢ K)) :
    ContMDiffOn (𝓘(Real, E).prod 𝓘(Real, Real)) I.tangent ∞
      (fun q : E × Real ↦
        (TotalSpace.mk' E (E := TangentSpace I)
          (alpha q)
          (lVelocity (I := I) (fun s ↦ alpha (q.1, s)) q.2) :
            TangentBundle I M)) (V ×ˢ K) := by
  let J := 𝓘(Real, E).prod 𝓘(Real, Real)
  let U := V ×ˢ K
  have hUopen : IsOpen U := hVopen.prod hKopen
  have htm :=
    halpha.contMDiffOn_tangentMapWithin (m := ∞) le_rfl hUopen.uniqueMDiffOn
  have hunit : ContMDiff J J.tangent ∞
      (fun q : E × Real ↦
        (TotalSpace.mk' (E × Real) q ((0 : E), (1 : Real)) :
          TangentBundle J (E × Real))) := by
    have hE : ContMDiff 𝓘(Real, E) 𝓘(Real, E).tangent ∞
        (fun z : E ↦ (TotalSpace.mk' E z (0 : E) : TangentBundle 𝓘(Real, E) E)) :=
      (contMDiff_vectorSpace_iff_contDiff
        (V := fun _ : E ↦ (0 : E))).mpr contDiff_const
    have hR : ContMDiff 𝓘(Real, Real) 𝓘(Real, Real).tangent ∞
        (fun r : Real ↦
          (TotalSpace.mk' Real r (1 : Real) : TangentBundle 𝓘(Real, Real) Real)) :=
      (contMDiff_vectorSpace_iff_contDiff
        (V := fun _ : Real ↦ (1 : Real))).mpr contDiff_const
    have hpair := (hE.comp contMDiff_fst).prodMk (hR.comp contMDiff_snd)
    have hsymm : ContMDiff
        (𝓘(Real, E).tangent.prod 𝓘(Real, Real).tangent) J.tangent ∞
        ((equivTangentBundleProd 𝓘(Real, E) E
          𝓘(Real, Real) Real).symm) :=
      contMDiff_equivTangentBundleProd_symm
    change ContMDiff J J.tangent ∞
      ((equivTangentBundleProd 𝓘(Real, E) E
        𝓘(Real, Real) Real).symm ∘ fun q : E × Real ↦
          ((TotalSpace.mk' E q.1 (0 : E) : TangentBundle 𝓘(Real, E) E),
            (TotalSpace.mk' Real q.2 (1 : Real) :
              TangentBundle 𝓘(Real, Real) Real)))
    exact hsymm.comp hpair
  have hcomp : ContMDiffOn J I.tangent ∞
      (fun q : E × Real ↦ tangentMapWithin J I alpha U
        (TotalSpace.mk' (E × Real) q ((0 : E), (1 : Real)))) U :=
    htm.comp (hunit.contMDiffOn (s := U)) (fun _ hq ↦ hq)
  refine hcomp.congr ?_
  intro q hq
  have hwithin : mfderivWithin J I alpha U q = mfderiv J I alpha q :=
    mfderivWithin_of_isOpen hUopen hq
  have hdiff : MDifferentiableAt J I alpha q :=
    ((halpha q hq).contMDiffAt (hUopen.mem_nhds hq)).mdifferentiableAt (by simp)
  have hsplit := mfderiv_prod_eq_add_apply
    (I := 𝓘(Real, E)) (I' := 𝓘(Real, Real)) (I'' := I)
    (f := alpha) (p := q) (v := ((0 : E), (1 : Real))) hdiff
  have hzero :
      mfderiv 𝓘(Real, E) I (fun z : E ↦ alpha (z, q.2)) q.1 (0 : E) = 0 :=
    (mfderiv 𝓘(Real, E) I (fun z : E ↦ alpha (z, q.2)) q.1).map_zero
  change TotalSpace.mk' E (E := TangentSpace I) (alpha q)
      (lVelocity (I := I) (fun s ↦ alpha (q.1, s)) q.2) =
    tangentMapWithin J I alpha U
      (TotalSpace.mk' (E × Real) q ((0 : E), (1 : Real)))
  simp only [tangentMapWithin, hwithin]
  refine TotalSpace.ext rfl ?_
  exact heq_of_eq (by
    simpa only [lVelocity, hzero, zero_add] using hsplit.symm)

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
omit [I.Boundaryless] in
private theorem contDiffOn_lRegularizedLagrangian_family
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn (I := I) S)
    (T : Real) {alpha : E × Real → M} {V : Set E} {K : Set Real}
    (hVopen : IsOpen V) (hKopen : IsOpen K)
    (halpha : ContMDiffOn
      (𝓘(Real, E).prod 𝓘(Real, Real)) I ∞ alpha (V ×ˢ K))
    (hreg : ∀ q ∈ V ×ˢ K, T - q.2 ^ 2 ∈ D.regular) :
    ContDiffOn Real ∞
      (fun q : E × Real ↦ lRegularizedLagrangian S T (fun s ↦ alpha (q.1, s)) q.2)
      (V ×ˢ K) := by
  let J := 𝓘(Real, E).prod 𝓘(Real, Real)
  intro q hq
  have hopen : IsOpen (V ×ˢ K) := hVopen.prod hKopen
  have hF : ContMDiffAt J I ∞ alpha q :=
    (halpha q hq).contMDiffAt (hopen.mem_nhds hq)
  have harg : ContMDiffAt J (𝓘(Real, Real).prod I) ∞
      (fun p : E × Real ↦ (T - p.2 ^ 2, alpha p)) q :=
    (contMDiffAt_const.sub (contMDiffAt_snd.pow 2)).prodMk hF
  have hmetric₀ := hS.smoothMetric.metricCLMSmoothAt
    (t := T - q.2 ^ 2) (x := alpha q)
    (D.regular_isOpen.mem_nhds (hreg q hq))
  have hmetric : ContMDiffAt J
      (I.prod 𝓘(Real, E →L[Real] E →L[Real] Real)) ∞
      (fun p ↦ TotalSpace.mk' (E →L[Real] E →L[Real] Real)
        (E := fun y ↦ TangentSpace I y →L[Real] TangentSpace I y →L[Real] Real)
        (alpha p) ((S.base.metric (T - p.2 ^ 2)).inner (alpha p))) q := by
    have hc := hmetric₀.comp q harg
    change ContMDiffAt J
      (I.prod 𝓘(Real, E →L[Real] E →L[Real] Real)) ∞
      (fun p ↦ TotalSpace.mk' (E →L[Real] E →L[Real] Real)
        (E := fun y ↦ TangentSpace I y →L[Real]
          TangentSpace I y →L[Real] Real)
        (alpha p) ((S.base.metric (T - p.2 ^ 2)).inner (alpha p))) q at hc
    exact hc
  have hvel := (contMDiffOn_lVelocity_family hVopen hKopen halpha q hq).contMDiffAt
    (hopen.mem_nhds hq)
  have htotal := ContMDiffAt.clm_bundle_apply₂
    (E₁ := TangentSpace I) (E₂ := TangentSpace I)
    (E₃ := fun _ : M ↦ Real) hmetric hvel hvel
  rw [Bundle.contMDiffAt_totalSpace] at htotal
  have hscalar₀ : ContMDiffAt (𝓘(Real, Real).prod I) 𝓘(Real, Real) ∞
      (fun p : Real × M ↦ S.scalar p.1 p.2) (T - q.2 ^ 2, alpha q) :=
    (scalar_joint (I := I) S hS).contMDiffAt
      (prod_mem_nhds (D.regular_isOpen.mem_nhds (hreg q hq)) Filter.univ_mem)
  have hscalar : ContMDiffAt J 𝓘(Real, Real) ∞
      (fun p ↦ S.scalar (T - p.2 ^ 2) (alpha p)) q := hscalar₀.comp q harg
  have hlag : ContMDiffAt J 𝓘(Real, Real) ∞
      (fun p : E × Real ↦
        (1 / 2 : Real) *
            (S.base.metric (T - p.2 ^ 2)).inner (alpha p)
              (lVelocity (I := I) (fun s ↦ alpha (p.1, s)) p.2)
              (lVelocity (I := I) (fun s ↦ alpha (p.1, s)) p.2) +
          2 * p.2 ^ 2 * S.scalar (T - p.2 ^ 2) (alpha p)) q :=
    (contMDiffAt_const.mul htotal.2).add
      ((contMDiffAt_const.mul (contMDiffAt_snd.pow 2)).mul hscalar)
  have hlag' : ContDiffAt Real ∞
      (fun p : E × Real ↦ lRegularizedLagrangian S T (fun s ↦ alpha (p.1, s)) p.2) q := by
    rw [← contMDiffAt_iff_contDiffAt, modelWithCornersSelf_prod,
      ← chartedSpaceSelf_prod]
    simpa only [J, lRegularizedLagrangian] using hlag
  exact hlag'.contDiffWithinAt

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
private theorem hasDerivAt_lRegularizedAction_family_eq_boundary
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn (I := I) S)
    (T : Real) (f : Real → Real → M) (hf : IsSmoothVariation (I := I) f)
    (a b : Real)
    (hreg : ∀ s ∈ uIcc a b, T - s ^ 2 ∈ D.regular)
    (hEuler : ∀ s ∈ uIcc a b,
      covDerivAlong (I := I) (S.base.metric (T - s ^ 2)) (f 0)
          (fun r : Real ↦ lVelocity (I := I) (f 0) r) s =
        lRegularizedAccel S T s (f 0 s) (lVelocity (I := I) (f 0) s))
    (hfix : ∀ u : Real, f u a = f 0 a) :
    HasDerivAt (fun u : Real ↦ lRegularizedAction S T (f u) a b)
      ((S.base.metric (T - b ^ 2)).inner (f 0 b)
        (lVelocity (I := I) (fun u : Real ↦ f u b) 0)
        (lVelocity (I := I) (f 0) b)) 0 := by
  have hzero : lVelocity (I := I) (fun u : Real ↦ f u a) 0 = 0 := by
    have heq : (fun u : Real ↦ f u a) = fun _ : Real ↦ f 0 a := by
      funext u
      exact hfix u
    rw [heq]
    rw [lVelocity, mfderiv_const]
    rfl
  have heuler : ∀ s ∈ uIcc a b,
      lRegularizedEulerPair S T (f 0) s
        (lVelocity (I := I) (fun u : Real ↦ f u s) 0) = 0 := by
    intro s hs
    simp only [lRegularizedEulerPair]
    rw [hEuler s hs, sub_self, map_zero]
  have hint : (∫ s in a..b,
      lRegularizedEulerPair S T (f 0) s
        (lVelocity (I := I) (fun u : Real ↦ f u s) 0)) = 0 := by
    calc
      (∫ s in a..b,
          lRegularizedEulerPair S T (f 0) s
            (lVelocity (I := I) (fun u : Real ↦ f u s) 0)) =
          ∫ _s in a..b, (0 : Real) := by
            apply intervalIntegral.integral_congr
            intro s hs
            exact heuler s hs
      _ = 0 := by simp only [intervalIntegral.integral_zero]
  have hfirst := lRegularizedAction_first_variation (I := I) S hS T f hf a b hreg
  simpa only [hzero, map_zero, zero_apply, hint,
    sub_zero] using hfirst

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
omit [I.Boundaryless] in
theorem exists_contDiffOn_lRegularizedAction_family
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn (I := I) S)
    (T a b : Real) (hab : a < b)
    {alpha : E × Real → M} {V : Set E} {K : Set Real} {A0 : E}
    (hVopen : IsOpen V) (hA0V : A0 ∈ V)
    (hKopen : IsOpen K) (hKconn : IsPreconnected K)
    (haK : a ∈ K) (hbK : b ∈ K)
    (halpha : ContMDiffOn
      (𝓘(Real, E).prod 𝓘(Real, Real)) I ∞ alpha (V ×ˢ K))
    (hreg : ∀ q ∈ V ×ˢ K, T - q.2 ^ 2 ∈ D.regular) :
    ∃ U : Set E, IsOpen U ∧ A0 ∈ U ∧ U ⊆ V ∧
      ContDiffOn Real ∞
        (fun A : E ↦ lRegularizedAction S T (fun s ↦ alpha (A, s)) a b) U := by
  obtain ⟨rho, lo, hi, hloa, hbhi, hrho, hrhoId, _hrhoDeriv, hrhoK⟩ :=
    DifferentialGeometry.exists_smooth_time_clamp_range_subset
      hKopen hab (hKconn.ordConnected.out haK hbK)
  obtain ⟨eps, heps, hball⟩ := (Metric.isOpen_iff.mp hVopen) A0 hA0V
  let bump : ContDiffBump (0 : E) :=
    { rIn := eps / 2, rOut := eps, rIn_pos := half_pos heps,
      rIn_lt_rOut := half_lt_self heps }
  let phi : E → E := fun A ↦ A0 + bump.radial (A - A0)
  have hphi : ContDiff Real ∞ phi := contDiff_const.add
    (bump.radial_contDiff.comp (contDiff_id.sub contDiff_const))
  have hphiV : ∀ A, phi A ∈ V := by
    intro A
    apply hball
    have h := bump.radial_mapsTo (Set.mem_univ (A - A0))
    rw [Metric.mem_ball] at h ⊢
    simpa only [phi, dist_eq_norm, add_sub_cancel_left, sub_zero] using h
  let G : E → Real → Real := fun A u ↦
    (b - a) * lRegularizedLagrangian S T (fun s ↦ alpha (phi A, s))
      (rho (a + (b - a) * u))
  have hlag := contDiffOn_lRegularizedLagrangian_family S hS T hVopen hKopen halpha hreg
  have hG : ContDiffOn Real ∞ (fun q : E × Real ↦ G q.1 q.2) univ := by
    intro q _
    have hp := hphi.contDiffAt.comp q contDiffAt_fst
    have haff : ContDiffAt Real ∞
        (fun p : E × Real ↦ a + (b - a) * p.2) q :=
      contDiffAt_const.add (contDiffAt_const.mul contDiffAt_snd)
    have ht : ContDiffAt Real ∞
        (fun p : E × Real ↦ rho (a + (b - a) * p.2)) q :=
      hrho.contDiffAt.comp q haff
    have hpair := hp.prodMk ht
    have hm : (phi q.1, rho (a + (b - a) * q.2)) ∈ V ×ˢ K :=
      ⟨hphiV q.1, hrhoK _⟩
    have hc := (hlag.contDiffAt ((hVopen.prod hKopen).mem_nhds hm)).comp q hpair
    change ContDiffWithinAt Real ∞
      (fun x : E × Real ↦ (b - a) *
        ((fun r : E × Real ↦
          lRegularizedLagrangian S T (fun s ↦ alpha (r.1, s)) r.2) ∘
            fun x ↦ (phi x.1, rho (a + (b - a) * x.2))) x)
      Set.univ q
    exact (contDiffAt_const.mul hc).contDiffWithinAt
  let Aact : E → Real := fun A ↦ ∫ u in (0 : Real)..1, G A u
  have hAact : ContDiffOn Real ∞ Aact univ :=
    DifferentialGeometry.Analysis.Calculus.contDiffOn_paramIntervalIntegral G hG
  let U := Metric.ball A0 (eps / 2)
  refine ⟨U, Metric.isOpen_ball, by simpa [U] using half_pos heps,
    fun A hA ↦ hball (Metric.ball_subset_ball (half_le_self heps.le) hA), ?_⟩
  have heq : Set.EqOn Aact
      (fun A : E ↦ lRegularizedAction S T (fun s ↦ alpha (A, s)) a b) U := by
    intro A hAU
    have hrad : bump.radial (A - A0) = A - A0 := by
      apply bump.radial_eq_self
      rw [Metric.mem_closedBall, dist_zero_right]
      simpa only [U, Metric.mem_ball, dist_eq_norm] using
        (Metric.mem_ball.mp hAU).le
    have hphiA : phi A = A := by rw [show phi A = A0 + bump.radial (A-A0) by rfl, hrad]; abel
    have hclamp : Set.EqOn (fun u : Real ↦ rho (a + (b-a)*u))
        (fun u ↦ a + (b-a)*u) (Icc 0 1) := by
      intro u hu
      apply hrhoId
      constructor <;> nlinarith [hu.1, hu.2, hab, hloa, hbhi]
    change Aact A = _
    rw [show Aact A = ∫ u in (0 : Real)..1, G A u by rfl]
    have hcongr : (∫ u in (0 : Real)..1, G A u) =
        ∫ u in (0 : Real)..1, (b-a) *
          lRegularizedLagrangian S T (fun s ↦ alpha (A,s)) (a+(b-a)*u) := by
      apply intervalIntegral.integral_congr
      intro u hu
      have hu' : u ∈ Icc (0 : Real) 1 := by
        simpa only [uIcc_of_le zero_le_one] using hu
      simp only [G, hphiA, hclamp hu']
    rw [hcongr]
    simp only [lRegularizedAction]
    have hright : a + (b - a) = b := by ring
    simpa only [intervalIntegral.integral_const_mul, smul_eq_mul,
      mul_zero, add_zero, mul_one, hright] using
      (intervalIntegral.smul_integral_comp_add_mul
      (f := fun s : Real ↦ lRegularizedLagrangian S T (fun r ↦ alpha (A,r)) s)
      (a := (0 : Real)) (b := 1) (b - a) a)
  exact (hAact.mono (fun _ _ ↦ mem_univ _)).congr fun A hA ↦ (heq hA).symm

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
theorem hasFDerivAt_lRegularizedAction_family_endpoint
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn (I := I) S)
    (T a b : Real) (hab : a < b)
    {alpha : E × Real → M} {V : Set E} {K : Set Real} {A0 : E}
    (hVopen : IsOpen V) (hA0V : A0 ∈ V)
    (hKopen : IsOpen K) (hKconn : IsPreconnected K)
    (haK : a ∈ K) (hbK : b ∈ K)
    (hstart : ∀ A ∈ V, alpha (A, a) = alpha (A0, a))
    (halpha : ContMDiffOn
      (𝓘(Real, E).prod 𝓘(Real, Real)) I ∞ alpha (V ×ˢ K))
    (hreg : ∀ q ∈ V ×ˢ K, T - q.2 ^ 2 ∈ D.regular)
    (hEuler : ∀ s ∈ Icc a b,
      covDerivAlong (I := I) (S.base.metric (T - s ^ 2))
          (fun r : Real ↦ alpha (A0, r))
          (fun r : Real ↦
            lVelocity (I := I) (fun z : Real ↦ alpha (A0, z)) r) s =
        lRegularizedAccel S T s (alpha (A0, s))
          (lVelocity (I := I) (fun r : Real ↦ alpha (A0, r)) s)) :
    HasFDerivAt
      (fun p : E × Real ↦
        lRegularizedAction S T (fun s ↦ alpha (p.1, s)) a p.2)
      (((((S.base.metric (T - b ^ 2)).inner (alpha (A0, b))
              (lVelocity (I := I) (fun s : Real ↦ alpha (A0, s)) b)).comp
            (mfderiv 𝓘(Real, E) I (fun A : E ↦ alpha (A, b)) A0 :
              E →L[Real] TangentSpace I (alpha (A0, b)))).comp
          (ContinuousLinearMap.fst Real E Real)) +
        (lRegularizedLagrangian S T (fun s : Real ↦ alpha (A0, s)) b) •
          ContinuousLinearMap.snd Real E Real) (A0, b) := by
  obtain ⟨W, hWopen, hA0W, hWV, hactW⟩ :=
    exists_contDiffOn_lRegularizedAction_family S hS T a b hab hVopen hA0V hKopen hKconn
      haK hbK halpha hreg
  obtain ⟨rho, lo, hi, hloa, hbhi, hrho, hrhoId, _hrhoDeriv, hrhoK⟩ :=
    DifferentialGeometry.exists_smooth_time_clamp_range_subset
      hKopen hab (hKconn.ordConnected.out haK hbK)
  let Act : E × Real → Real := fun p ↦
    lRegularizedAction S T (fun s ↦ alpha (p.1, s)) a p.2
  let U : Set (E × Real) := V ×ˢ Ioo a hi
  have hUopen : IsOpen U := hVopen.prod isOpen_Ioo
  have hpU : (A0, b) ∈ U := ⟨hA0V, hab, hbhi⟩
  let G : (E × Real) → Real → Real := fun p u ↦
    (p.2 - a) * lRegularizedLagrangian S T (fun s ↦ alpha (p.1, s))
      (rho (a + (p.2 - a) * u))
  have hlag := contDiffOn_lRegularizedLagrangian_family S hS T hVopen hKopen halpha hreg
  have h1inf : (↑(1 : ENat) : WithTop ENat) ≤ ↑(⊤ : ENat) :=
    WithTop.coe_le_coe.mpr le_top
  have hG : ContDiffOn Real 1
      (fun q : (E × Real) × Real ↦ G q.1 q.2) (U ×ˢ univ) := by
    intro q hq
    have hupper : ContDiffAt Real 1
        (fun r : (E × Real) × Real ↦ r.1.2) q :=
      contDiffAt_snd.comp q contDiffAt_fst
    have hlen : ContDiffAt Real 1
        (fun r : (E × Real) × Real ↦ r.1.2 - a) q :=
      hupper.sub contDiffAt_const
    have haff : ContDiffAt Real 1
        (fun r : (E × Real) × Real ↦ a + (r.1.2 - a) * r.2) q :=
      contDiffAt_const.add (hlen.mul contDiffAt_snd)
    have hrhoAt : ContDiffAt Real 1
        (fun r : (E × Real) × Real ↦
          rho (a + (r.1.2 - a) * r.2)) q :=
      (hrho.of_le h1inf).contDiffAt.comp q haff
    have hfirst : ContDiffAt Real 1
        (fun r : (E × Real) × Real ↦ r.1.1) q :=
      contDiffAt_fst.comp q contDiffAt_fst
    have hpair := hfirst.prodMk hrhoAt
    have hpairMem :
        (q.1.1, rho (a + (q.1.2 - a) * q.2)) ∈ V ×ˢ K :=
      ⟨hq.1.1, hrhoK _⟩
    have hlagAt : ContDiffAt Real 1
        (fun r : E × Real ↦
          lRegularizedLagrangian S T (fun s ↦ alpha (r.1, s)) r.2)
        (q.1.1, rho (a + (q.1.2 - a) * q.2)) :=
      (hlag.contDiffAt ((hVopen.prod hKopen).mem_nhds hpairMem)).of_le h1inf
    have hcomp := hlagAt.comp q hpair
    change ContDiffWithinAt Real 1
      (fun x : (E × Real) × Real ↦ (x.1.2 - a) *
        ((fun r : E × Real ↦
          lRegularizedLagrangian S T (fun s ↦ alpha (r.1, s)) r.2) ∘
            fun x ↦ (x.1.1, rho (a + (x.1.2 - a) * x.2))) x)
      (U ×ˢ Set.univ) q
    exact (hlen.mul hcomp).contDiffWithinAt
  have hInt :=
    DifferentialGeometry.Analysis.Calculus.hasFDerivAt_paramInt
      G U hUopen 0 1 univ isOpen_univ
      (by simp only [uIcc_of_le zero_le_one, subset_univ])
      (A0, b) hpU hG
  have hEq : Act =ᶠ[nhds (A0, b)]
      fun p : E × Real ↦ ∫ u in (0 : Real)..1, G p u := by
    filter_upwards [hUopen.mem_nhds hpU] with p hp
    have hpa : 0 < p.2 - a := sub_pos.mpr hp.2.1
    have hclamp : Set.EqOn
        (fun u : Real ↦ rho (a + (p.2 - a) * u))
        (fun u : Real ↦ a + (p.2 - a) * u) (Icc 0 1) := by
      intro u hu
      apply hrhoId
      constructor
      · nlinarith [hu.1, hpa, hloa]
      · nlinarith [hu.2, hpa, hp.2.2]
    have hcongr : (∫ u in (0 : Real)..1, G p u) =
        ∫ u in (0 : Real)..1, (p.2 - a) *
          lRegularizedLagrangian S T (fun s ↦ alpha (p.1, s))
            (a + (p.2 - a) * u) := by
      apply intervalIntegral.integral_congr
      intro u hu
      have hu' : u ∈ Icc (0 : Real) 1 := by
        simpa only [uIcc_of_le zero_le_one] using hu
      simp only [G, hclamp hu']
    change lRegularizedAction S T (fun s ↦ alpha (p.1, s)) a p.2 = _
    rw [hcongr]
    simp only [lRegularizedAction]
    have hright : a + (p.2 - a) = p.2 := by ring
    simpa only [intervalIntegral.integral_const_mul, smul_eq_mul,
      mul_zero, add_zero, mul_one, hright] using
      (intervalIntegral.smul_integral_comp_add_mul
        (f := fun s : Real ↦ lRegularizedLagrangian S T (fun r ↦ alpha (p.1, r)) s)
        (a := (0 : Real)) (b := 1) (p.2 - a) a).symm
  have hActDiff : DifferentiableAt Real Act (A0, b) :=
    (hInt.congr_of_eventuallyEq hEq).differentiableAt
  let endMap : E → M := fun A ↦ alpha (A, b)
  let Asp : E → Real := fun A ↦
    lRegularizedAction S T (fun s ↦ alpha (A, s)) a b
  let Lsp : E →L[Real] Real :=
    ((S.base.metric (T - b ^ 2)).inner (alpha (A0, b))
      (lVelocity (I := I) (fun s : Real ↦ alpha (A0, s)) b)).comp
        (mfderiv 𝓘(Real, E) I endMap A0)
  have hAspAt : ContDiffAt Real ∞ Asp A0 :=
    (hactW A0 hA0W).contDiffAt (hWopen.mem_nhds hA0W)
  have hAspDiff : DifferentiableAt Real Asp A0 :=
    hAspAt.differentiableAt (by simp)
  have hAspBase : HasFDerivAt Asp (fderiv Real Asp A0) A0 :=
    hAspDiff.hasFDerivAt
  have hseg : Icc a b ⊆ K :=
    hKconn.ordConnected.out haK hbK
  let gamma : Real → M := fun s ↦ alpha (A0, s)
  have hgammaData : ∀ s ∈ Icc a b,
      T - s ^ 2 ∈ D.regular ∧
        MDifferentiableAt 𝓘(Real, Real) I gamma s ∧
        DifferentiableAt Real
          (chartRepAt (I := I) gamma
            (fun r : Real ↦ lVelocity (I := I) gamma r) s) s ∧
        covDerivAlong (I := I) (S.base.metric (T - s ^ 2)) gamma
            (fun r : Real ↦ lVelocity (I := I) gamma r) s =
          lRegularizedAccel S T s (gamma s) (lVelocity (I := I) gamma s) := by
    intro s hs
    have hsK : s ∈ K := hseg hs
    have halphaAt : ContMDiffAt
        (𝓘(Real, E).prod 𝓘(Real, Real)) I ∞ alpha (A0, s) :=
      (halpha (A0, s) ⟨hA0V, hsK⟩).contMDiffAt
        ((hVopen.prod hKopen).mem_nhds ⟨hA0V, hsK⟩)
    have hincl : ContMDiffAt 𝓘(Real, Real)
        (𝓘(Real, E).prod 𝓘(Real, Real)) ∞
        (fun r : Real ↦ (A0, r)) s :=
      contMDiffAt_const.prodMk contMDiffAt_id
    have hgammaInf : ContMDiffAt 𝓘(Real, Real) I ∞ gamma s := by
      change ContMDiffAt 𝓘(Real, Real) I ∞
        (alpha ∘ fun r : Real ↦ (A0, r)) s
      exact halphaAt.comp s hincl
    have hgamma2 : ContMDiffAt 𝓘(Real, Real) I 2 gamma s :=
      hgammaInf.of_le (by
        change (↑(2 : ENat) : WithTop ENat) ≤ ↑(⊤ : ENat)
        exact WithTop.coe_le_coe.mpr le_top)
    refine ⟨hreg (A0, s) ⟨hA0V, hsK⟩,
      hgammaInf.mdifferentiableAt (by simp), ?_, ?_⟩
    · change DifferentiableAt Real
        (fun u ↦ (trivializationAt E (TangentSpace I) (gamma s)).continuousLinearMapAt
          Real (gamma u) (mfderiv 𝓘(Real, Real) I gamma u (1 : Real))) s
      exact
        DifferentialGeometry.Geometry.Riemannian.MFDerivAlongCurve.velocity_coord_diff
          (I := I) gamma s hgamma2
    · simpa only [gamma] using hEuler s hs
  have hAspEq : fderiv Real Asp A0 = Lsp := by
    apply ContinuousLinearMap.ext
    intro Y
    obtain ⟨zeta, hzeta, hzetaW, hzeta0, hzetaVelocity⟩ :=
      exists_smooth_curve (I := 𝓘(Real, E)) (M := E)
        A0 Y W hWopen hA0W
    have h8inf : (↑(8 : ENat) : WithTop ENat) ≤ ↑(⊤ : ENat) :=
      WithTop.coe_le_coe.mpr le_top
    have hrhoM : ContMDiff 𝓘(Real, Real) 𝓘(Real, Real) ∞ rho :=
      contMDiff_iff_contDiff.mpr hrho
    let f : Real → Real → M := fun u s ↦ alpha (zeta u, rho s)
    have hpair : ContMDiff
        (𝓘(Real, Real).prod 𝓘(Real, Real))
        (𝓘(Real, E).prod 𝓘(Real, Real)) (8 : Nat)
        (fun p : Real × Real ↦ (zeta p.1, rho p.2)) :=
      ((hzeta.of_le h8inf).comp contMDiff_fst).prodMk
        ((hrhoM.of_le h8inf).comp contMDiff_snd)
    have hpairVK : ∀ p : Real × Real,
        (zeta p.1, rho p.2) ∈ V ×ˢ K :=
      fun p ↦ ⟨hWV (hzetaW p.1), hrhoK p.2⟩
    have hf : IsSmoothVariation (I := I) f := by
      unfold IsSmoothVariation
      rw [← contMDiffOn_univ]
      change ContMDiffOn
        (𝓘(Real, Real).prod 𝓘(Real, Real)) I (8 : Nat)
        (alpha ∘ fun p : Real × Real ↦ (zeta p.1, rho p.2)) Set.univ
      exact (halpha.of_le h8inf).comp hpair.contMDiffOn
        (fun p _hp ↦ hpairVK p)
    have haWide : a ∈ Icc lo hi :=
      ⟨hloa.le, (hab.trans hbhi).le⟩
    have hbWide : b ∈ Icc lo hi :=
      ⟨(hloa.trans hab).le, hbhi.le⟩
    have hrhoa : rho a = a := by
      simpa only [id_eq] using hrhoId haWide
    have hrhob : rho b = b := by
      simpa only [id_eq] using hrhoId hbWide
    have hfix : ∀ u : Real, f u a = f 0 a := by
      intro u
      change alpha (zeta u, rho a) = alpha (zeta 0, rho a)
      rw [hrhoa, hzeta0]
      exact hstart (zeta u) (hWV (hzetaW u))
    have hfData : ∀ s ∈ uIcc a b,
        T - s ^ 2 ∈ D.regular ∧
          MDifferentiableAt 𝓘(Real, Real) I (f 0) s ∧
          DifferentiableAt Real
            (chartRepAt (I := I) (f 0)
              (fun r : Real ↦ lVelocity (I := I) (f 0) r) s) s ∧
          covDerivAlong (I := I) (S.base.metric (T - s ^ 2)) (f 0)
              (fun r : Real ↦ lVelocity (I := I) (f 0) r) s =
            lRegularizedAccel S T s (f 0 s) (lVelocity (I := I) (f 0) s) := by
      intro s hs
      have hsI : s ∈ Icc a b := by
        simpa only [uIcc_of_le hab.le] using hs
      have hsWide : s ∈ Ioo lo hi :=
        ⟨hloa.trans_le hsI.1, hsI.2.trans_lt hbhi⟩
      have heq : (f 0) =ᶠ[nhds s] gamma := by
        filter_upwards [isOpen_Ioo.mem_nhds hsWide] with r hr
        change alpha (zeta 0, rho r) = alpha (A0, r)
        rw [hzeta0]
        simpa only [id_eq] using congrArg (fun q ↦ alpha (A0, q))
          (hrhoId ⟨hr.1.le, hr.2.le⟩)
      exact lRegularizedData_congr S T s heq (hgammaData s hsI)
    have hfRegularity : ∀ s ∈ uIcc a b, T - s ^ 2 ∈ D.regular :=
      fun s hs ↦ (hfData s hs).1
    have hfEuler : ∀ s ∈ uIcc a b,
        covDerivAlong (I := I) (S.base.metric (T - s ^ 2)) (f 0)
            (fun r : Real ↦ lVelocity (I := I) (f 0) r) s =
          lRegularizedAccel S T s (f 0 s) (lVelocity (I := I) (f 0) s) :=
      fun s hs ↦ (hfData s hs).2.2.2
    have hfu : ∀ u : Real, Set.EqOn (f u)
        (fun s : Real ↦ alpha (zeta u, s)) (Icc a b) := by
      intro u s hs
      change alpha (zeta u, rho s) = alpha (zeta u, s)
      exact congrArg (fun q ↦ alpha (zeta u, q))
        (by simpa only [id_eq] using
          (hrhoId ⟨hloa.le.trans hs.1, hs.2.trans hbhi.le⟩))
    have hact : (fun u : Real ↦ lRegularizedAction S T (f u) a b) =
        fun u : Real ↦ Asp (zeta u) := by
      funext u
      have heq := lRegularizedAction_congr (I := I) S T (f u)
        (fun s : Real ↦ alpha (zeta u, s)) a b (by
          intro s hs
          apply hfu u
          simpa only [uIcc_of_le hab.le] using
            Set.uIoo_subset_uIcc_self hs)
      simpa only [Asp] using heq
    have hend : (fun u : Real ↦ f u b) =
        fun u : Real ↦ endMap (zeta u) := by
      funext u
      change alpha (zeta u, rho b) = alpha (zeta u, b)
      rw [hrhob]
    have hcentVelocity : lVelocity (I := I) (f 0) b =
        lVelocity (I := I) gamma b := by
      have heq : (f 0) =ᶠ[nhds b] gamma := by
        filter_upwards
            [isOpen_Ioo.mem_nhds ⟨hloa.trans hab, hbhi⟩] with s hs
        change alpha (zeta 0, rho s) = alpha (A0, s)
        rw [hzeta0]
        simpa only [id_eq] using congrArg (fun q ↦ alpha (A0, q))
          (hrhoId ⟨hs.1.le, hs.2.le⟩)
      unfold lVelocity
      rw [heq.mfderiv_eq (I := 𝓘(Real, Real)) (I' := I)]
      rfl
    have hendAt : ContMDiffAt 𝓘(Real, E) I ∞ endMap A0 := by
      have halphaAt : ContMDiffAt
          (𝓘(Real, E).prod 𝓘(Real, Real)) I ∞ alpha (A0, b) :=
        (halpha (A0, b) ⟨hA0V, hbK⟩).contMDiffAt
          ((hVopen.prod hKopen).mem_nhds ⟨hA0V, hbK⟩)
      have hincl : ContMDiffAt 𝓘(Real, E)
          (𝓘(Real, E).prod 𝓘(Real, Real)) ∞
          (fun A : E ↦ (A, b)) A0 :=
        contMDiffAt_id.prodMk contMDiffAt_const
      change ContMDiffAt 𝓘(Real, E) I ∞
        (alpha ∘ fun A : E ↦ (A, b)) A0
      exact halphaAt.comp A0 hincl
    have hzetaMD : MDifferentiableAt 𝓘(Real, Real) 𝓘(Real, E) zeta 0 :=
      hzeta.contMDiffAt.mdifferentiableAt (by norm_num)
    have hendMD : MDifferentiableAt 𝓘(Real, E) I endMap A0 :=
      hendAt.mdifferentiableAt (by simp)
    have hendMD0 : MDifferentiableAt 𝓘(Real, E) I endMap (zeta 0) := by
      simpa only [hzeta0] using hendMD
    have hcompMF := hendMD0.hasMFDerivAt.comp 0 hzetaMD.hasMFDerivAt
    have hendVelocity : lVelocity (I := I) (fun u : Real ↦ f u b) 0 =
        mfderiv 𝓘(Real, E) I endMap A0 Y := by
      unfold lVelocity
      rw [hend]
      change (mfderiv 𝓘(Real, Real) I (endMap ∘ zeta) 0) (1 : Real) =
        mfderiv 𝓘(Real, E) I endMap A0 Y
      rw [hcompMF.mfderiv]
      change mfderiv 𝓘(Real, E) I endMap (zeta 0)
          (mfderiv 𝓘(Real, Real) 𝓘(Real, E) zeta 0 (1 : Real)) =
        mfderiv 𝓘(Real, E) I endMap A0 Y
      rw [hzetaVelocity, hzeta0]
    have hbdry := hasDerivAt_lRegularizedAction_family_eq_boundary
      S hS T f hf a b hfRegularity hfEuler hfix
    have hfb : f 0 b = alpha (A0, b) := by
      change alpha (zeta 0, rho b) = alpha (A0, b)
      rw [hrhob, hzeta0]
    rw [hfb] at hbdry
    have hbdry' : HasDerivAt (fun u : Real ↦ Asp (zeta u))
        ((S.base.metric (T - b ^ 2)).inner (alpha (A0, b))
          (mfderiv 𝓘(Real, E) I endMap A0 Y)
          (lVelocity (I := I) gamma b)) 0 := by
      rw [← hact]
      simpa only [hendVelocity, hcentVelocity, gamma, endMap] using hbdry
    have hzetaF := hzetaMD.hasMFDerivAt.hasFDerivAt
    have hAsp0 : HasFDerivAt Asp (fderiv Real Asp A0) (zeta 0) := by
      simpa only [hzeta0] using hAspBase
    have hlineF := hAsp0.comp 0 hzetaF
    have hline : HasDerivAt (fun u : Real ↦ Asp (zeta u))
        (fderiv Real Asp A0 Y) 0 := by
      have hraw := hlineF.hasDerivAt
      change HasDerivAt (Asp ∘ zeta) (fderiv Real Asp A0 Y) 0
      apply hraw.congr_deriv
      change fderiv Real Asp A0
        (mfderiv 𝓘(Real, Real) 𝓘(Real, E) zeta 0 (1 : Real)) =
          fderiv Real Asp A0 Y
      rw [hzetaVelocity]
    have hval := hline.unique hbdry'
    calc
      fderiv Real Asp A0 Y =
          (S.base.metric (T - b ^ 2)).inner (alpha (A0, b))
            (mfderiv 𝓘(Real, E) I endMap A0 Y)
            (lVelocity (I := I) gamma b) := hval
      _ = (S.base.metric (T - b ^ 2)).inner (alpha (A0, b))
          (lVelocity (I := I) gamma b)
          (mfderiv 𝓘(Real, E) I endMap A0 Y) :=
        (S.base.metric (T - b ^ 2)).symm (alpha (A0, b)) _ _
      _ = Lsp Y := by rfl
  have hAspGiven : HasFDerivAt Asp Lsp A0 := by
    rw [← hAspEq]
    exact hAspBase
  have hbase : HasFDerivAt Act (fderiv Real Act (A0, b)) (A0, b) :=
    hActDiff.hasFDerivAt
  have hins : HasFDerivAt (fun A : E ↦ (A, b))
      ((1 : E →L[Real] E).prod (0 : E →L[Real] Real)) A0 :=
    hasFDerivAt_prodMk_left A0 b
  have hspaceSlice := hbase.comp A0 hins
  have hspace : HasFDerivAt (fun A : E ↦ Act (A, b)) Lsp A0 := by
    simpa only [Act, Asp] using hAspGiven
  have hspaceEq := hspaceSlice.unique hspace
  let lag : Real → Real := fun s ↦
    lRegularizedLagrangian S T (fun r ↦ alpha (A0, r)) s
  have hlagK : ContinuousOn lag K := by
    have hcomp := hlag.continuousOn.comp
      (continuousOn_const.prodMk continuousOn_id)
      (fun s hs ↦ ⟨hA0V, hs⟩)
    change ContinuousOn
      ((fun q : E × Real ↦
        lRegularizedLagrangian S T (fun s ↦ alpha (q.1, s)) q.2) ∘
          fun s : Real ↦ (A0, id s)) K
    exact hcomp
  have hlagI : ContinuousOn lag (uIcc a b) := by
    simpa only [uIcc_of_le hab.le] using hlagK.mono hseg
  have hupper : HasDerivAt
      (fun r : Real ↦ ∫ s in a..r, lag s) (lag b) b :=
    intervalIntegral.integral_hasDerivAt_right
      hlagI.intervalIntegrable
      (hlagK.stronglyMeasurableAtFilter hKopen b hbK)
      (hlagK.continuousAt (hKopen.mem_nhds hbK))
  have htime : HasDerivAt (fun r : Real ↦ Act (A0, r)) (lag b) b := by
    simpa only [Act, lRegularizedAction, lag] using hupper
  have htins : HasFDerivAt (fun r : Real ↦ (A0, r))
      (ContinuousLinearMap.inr Real E Real) b :=
    hasFDerivAt_prodMk_right A0 b
  have htimeSlice := (hbase.comp b htins).hasDerivAt
  have htimeEq := htimeSlice.unique htime
  have hfd : fderiv Real Act (A0, b) =
      Lsp.comp (ContinuousLinearMap.fst Real E Real) +
        (lag b) • ContinuousLinearMap.snd Real E Real := by
    apply ContinuousLinearMap.ext
    intro p
    have hspaceVal := congrArg (fun L : E →L[Real] Real ↦ L p.1) hspaceEq
    have hspace0 : fderiv Real Act (A0, b) (p.1, 0) = Lsp p.1 := by
      simpa [ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.prod_apply] using hspaceVal
    have htimeVal : fderiv Real Act (A0, b) (0, (1 : Real)) = lag b := by
      simpa only [ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.inr_apply] using htimeEq
    calc
      fderiv Real Act (A0, b) p =
          fderiv Real Act (A0, b) (p.1, 0) +
            fderiv Real Act (A0, b) (0, p.2) := by
        rw [← map_add]
        congr 1
        ext <;> simp
      _ = Lsp p.1 + p.2 * lag b := by
        rw [show (0, p.2) = p.2 • ((0 : E), (1 : Real)) by
          ext <;> simp, map_smul, htimeVal, hspace0]
        simp only [smul_eq_mul]
      _ = (Lsp.comp (ContinuousLinearMap.fst Real E Real) +
          (lag b) • ContinuousLinearMap.snd Real E Real) p := by
        change Lsp p.1 + p.2 * lag b = Lsp p.1 + lag b * p.2
        ring
  have hfinal : HasFDerivAt Act
      (Lsp.comp (ContinuousLinearMap.fst Real E Real) +
        (lag b) • ContinuousLinearMap.snd Real E Real) (A0, b) := by
    rw [← hfd]
    exact hbase
  change HasFDerivAt Act
    (Lsp.comp (ContinuousLinearMap.fst Real E Real) +
      (lag b) • ContinuousLinearMap.snd Real E Real) (A0, b)
  exact hfinal

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
theorem hasMFDerivAt_lRegularizedAction_endpointBranch
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn (I := I) S)
    (T a b : Real) (hab : a < b)
    {alpha : E × Real → M} {V : Set E} {K : Set Real} {A0 : E}
    (hVopen : IsOpen V) (hA0V : A0 ∈ V)
    (hKopen : IsOpen K) (hKconn : IsPreconnected K)
    (haK : a ∈ K) (hbK : b ∈ K)
    (hstart : ∀ A ∈ V, alpha (A, a) = alpha (A0, a))
    (halpha : ContMDiffOn
      (𝓘(Real, E).prod 𝓘(Real, Real)) I ∞ alpha (V ×ˢ K))
    (hreg : ∀ q ∈ V ×ˢ K, T - q.2 ^ 2 ∈ D.regular)
    (hEuler : ∀ s ∈ Icc a b,
      covDerivAlong (I := I) (S.base.metric (T - s ^ 2))
          (fun r : Real ↦ alpha (A0, r))
          (fun r : Real ↦
            lVelocity (I := I) (fun z : Real ↦ alpha (A0, z)) r) s =
        lRegularizedAccel S T s (alpha (A0, s))
          (lVelocity (I := I) (fun r : Real ↦ alpha (A0, r)) s))
    (hinj : Function.Injective fun B : E ↦
      mfderiv 𝓘(Real, E) I (fun A : E ↦ alpha (A, b)) A0 B) :
    let hloc := Coordinates.isLocalDiffeomorphAt_parameter_graph_of_slice_mfderiv_injective hVopen hA0V hKopen hbK halpha hinj
    HasMFDerivAt (I.prod 𝓘(Real, Real)) 𝓘(Real, Real)
      (fun q : M × Real ↦
        lRegularizedAction S T
          (fun s : Real ↦ alpha ((hloc.localInverse q).1, s))
          a (hloc.localInverse q).2)
      (alpha (A0, b), b)
      (((S.base.metric (T - b ^ 2)).inner (alpha (A0, b))
            (lVelocity (I := I) (fun s : Real ↦ alpha (A0, s)) b)).comp
          (ContinuousLinearMap.fst Real E Real) +
        (lRegularizedLagrangian S T (fun s : Real ↦ alpha (A0, s)) b -
          (S.base.metric (T - b ^ 2)).inner (alpha (A0, b))
            (lVelocity (I := I) (fun s : Real ↦ alpha (A0, s)) b)
            (lVelocity (I := I) (fun s : Real ↦ alpha (A0, s)) b)) •
          ContinuousLinearMap.snd Real E Real) := by
  let J := 𝓘(Real, E).prod 𝓘(Real, Real)
  let L := I.prod 𝓘(Real, Real)
  let F : E × Real → M × Real := fun p ↦ (alpha p, p.2)
  let q0 : M × Real := (alpha (A0, b), b)
  let hloc := Coordinates.isLocalDiffeomorphAt_parameter_graph_of_slice_mfderiv_injective hVopen hA0V hKopen hbK halpha hinj
  let Act : E × Real → Real := fun p ↦
    lRegularizedAction S T (fun s : Real ↦ alpha (p.1, s)) a p.2
  let g := S.base.metric (T - b ^ 2)
  let Ab : TangentSpace I (alpha (A0, b)) :=
    lVelocity (I := I) (fun s : Real ↦ alpha (A0, s)) b
  let Lb : Real := lRegularizedLagrangian S T (fun s : Real ↦ alpha (A0, s)) b
  let endMap : E → M := fun A ↦ alpha (A, b)
  let dAct : E × Real →L[Real] Real :=
    (((g.inner (alpha (A0, b)) Ab).comp
        (mfderiv 𝓘(Real, E) I endMap A0)).comp
      (ContinuousLinearMap.fst Real E Real)) +
      Lb • ContinuousLinearMap.snd Real E Real
  let dBranch : E × Real →L[Real] Real :=
    (g.inner (alpha (A0, b)) Ab).comp
        (ContinuousLinearMap.fst Real E Real) +
      (Lb - g.inner (alpha (A0, b)) Ab Ab) •
        ContinuousLinearMap.snd Real E Real
  have hAct : HasMFDerivAt J 𝓘(Real, Real) Act (A0, b) dAct := by
    change HasMFDerivAt (𝓘(Real, E).prod 𝓘(Real, Real))
      𝓘(Real, Real)
      (fun p : E × Real ↦
        lRegularizedAction S T (fun s ↦ alpha (p.1, s)) a p.2) (A0, b) _
    exact (hasFDerivAt_lRegularizedAction_family_endpoint
      S hS T a b hab hVopen hA0V hKopen hKconn
      haK hbK hstart halpha hreg hEuler).hasMFDerivAt
  have hq0 : hloc.localInverse q0 = (A0, b) := by
    simpa only [hloc, q0, F] using
      hloc.localInverse_left_inv hloc.localInverse_mem_target
  have hInv : MDifferentiableAt L J hloc.localInverse q0 := by
    simpa only [hloc, q0, F] using
      hloc.mdifferentiableAt_localInverse (by simp)
  have hComp : HasMFDerivAt L 𝓘(Real, Real)
      (fun q : M × Real ↦ Act (hloc.localInverse q)) q0
      (dAct.comp (mfderiv L J hloc.localInverse q0)) := by
    have hAct' : HasMFDerivAt J 𝓘(Real, Real)
        Act (hloc.localInverse q0) dAct := by
      rw [hq0]
      exact hAct
    change HasMFDerivAt L 𝓘(Real, Real)
      (Act ∘ hloc.localInverse) q0
      (dAct.comp (mfderiv L J hloc.localInverse q0))
    exact hAct'.comp q0 hInv.hasMFDerivAt
  have hdBranch :
      dAct.comp (mfderiv L J hloc.localInverse q0) = dBranch := by
    apply ContinuousLinearMap.ext
    intro w
    let v : E × Real := mfderiv L J hloc.localInverse q0 w
    have hright : mfderiv J L F (A0, b) v = w := by
      have hright' :=
        (hloc.mfderivToContinuousLinearEquiv (by simp)).right_inv w
      change mfderiv J L F (A0, b)
        (mfderiv L J hloc.localInverse q0 w) = w at hright'
      exact hright'
    have halphaDiff : MDifferentiableAt J I alpha (A0, b) :=
      ((halpha (A0, b) ⟨hA0V, hbK⟩).contMDiffAt
        ((hVopen.prod hKopen).mem_nhds ⟨hA0V, hbK⟩)).mdifferentiableAt
          (by simp)
    have hsndDiff : MDifferentiableAt J 𝓘(Real, Real)
        (@Prod.snd E Real) (A0, b) := by
      simpa only [J] using
        (mdifferentiableAt_snd : MDifferentiableAt J 𝓘(Real, Real)
          (@Prod.snd E Real) (A0, b))
    have hFderiv : mfderiv J L F (A0, b) =
        (mfderiv J I alpha (A0, b)).prod
          (mfderiv J 𝓘(Real, Real) (@Prod.snd E Real) (A0, b)) := by
      simpa only [F] using mfderiv_prodMk halphaDiff hsndDiff
    have hsndDeriv :=
      (mfderiv_snd : mfderiv
        (𝓘(Real, E).prod 𝓘(Real, Real)) 𝓘(Real, Real)
        (@Prod.snd E Real) (A0, b) =
          ContinuousLinearMap.snd Real
            (TangentSpace 𝓘(Real, E) A0)
            (TangentSpace 𝓘(Real, Real) b))
    rw [hFderiv, hsndDeriv] at hright
    change (mfderiv J I alpha (A0, b) v, v.2) = w at hright
    have halphaVal : mfderiv J I alpha (A0, b) v = w.1 :=
      congrArg Prod.fst hright
    have hv2raw := congrArg Prod.snd hright
    have hv2 : v.2 = w.2 := hv2raw
    have hsplit := mfderiv_prod_eq_add_apply halphaDiff (v := v)
    have htime :
        mfderiv 𝓘(Real, Real) I (fun r : Real ↦ alpha (A0, r)) b v.2 =
          v.2 • Ab := by
      let e := NormedSpace.fromTangentSpace (𝕜 := Real) b
      let v₂ : TangentSpace 𝓘(Real, Real) b := e.symm v.2
      let one₂ : TangentSpace 𝓘(Real, Real) b := e.symm 1
      have hv₂ : v₂ = v.2 • one₂ := by
        apply e.injective
        simp only [v₂, one₂, map_smul, ContinuousLinearEquiv.apply_symm_apply,
          smul_eq_mul, mul_one]
      have hraw := map_smul
        (mfderiv 𝓘(Real, Real) I
          (fun r : Real ↦ alpha (A0, r)) b) v.2 one₂
      rw [← hv₂] at hraw
      change mfderiv 𝓘(Real, Real) I
          (fun r : Real ↦ alpha (A0, r)) b
            (show TangentSpace 𝓘(Real, Real) b from v.2) =
        v.2 • mfderiv 𝓘(Real, Real) I
          (fun r : Real ↦ alpha (A0, r)) b
            (show TangentSpace 𝓘(Real, Real) b from (1 : Real)) at hraw
      change mfderiv 𝓘(Real, Real) I
          (fun r : Real ↦ alpha (A0, r)) b
            (show TangentSpace 𝓘(Real, Real) b from v.2) =
        v.2 • mfderiv 𝓘(Real, Real) I
          (fun r : Real ↦ alpha (A0, r)) b
            (show TangentSpace 𝓘(Real, Real) b from (1 : Real))
      exact hraw
    have hsum :
        mfderiv 𝓘(Real, E) I endMap A0 v.1 + v.2 • Ab = w.1 := by
      rw [← htime]
      change mfderiv 𝓘(Real, E) I
          (fun A : E ↦ alpha (A, b)) A0 v.1 +
        mfderiv 𝓘(Real, Real) I
          (fun r : Real ↦ alpha (A0, r)) b v.2 = w.1
      exact hsplit.symm.trans halphaVal
    have hinner := congrArg (g.inner (alpha (A0, b)) Ab) hsum
    have hspaceInner :
        g.inner (alpha (A0, b)) Ab
            (mfderiv 𝓘(Real, E) I endMap A0 v.1) =
          g.inner (alpha (A0, b)) Ab w.1 -
            v.2 * g.inner (alpha (A0, b)) Ab Ab := by
      apply (eq_sub_iff_add_eq).2
      simpa only [map_add, map_smul, smul_eq_mul] using hinner
    change g.inner (alpha (A0, b)) Ab
          (mfderiv 𝓘(Real, E) I endMap A0 v.1) + Lb * v.2 =
        g.inner (alpha (A0, b)) Ab w.1 +
          (Lb - g.inner (alpha (A0, b)) Ab Ab) * w.2
    rw [hspaceInner, hv2]
    ring
  rw [hdBranch] at hComp
  simpa only [J, L, Act, q0, hloc, dBranch, g, Ab, Lb] using hComp

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
theorem exists_contMDiffOn_lRegularizedAction_endpointBranch
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn (I := I) S)
    (T a b : Real) (hab : a < b)
    {alpha : E × Real → M} {V : Set E} {K : Set Real} {A0 : E}
    (hVopen : IsOpen V) (hA0V : A0 ∈ V)
    (hKopen : IsOpen K) (hKconn : IsPreconnected K)
    (haK : a ∈ K) (hbK : b ∈ K)
    (halpha : ContMDiffOn
      (𝓘(Real, E).prod 𝓘(Real, Real)) I ∞ alpha (V ×ˢ K))
    (hreg : ∀ q ∈ V ×ˢ K, T - q.2 ^ 2 ∈ D.regular)
    (hinj : Function.Injective fun B : E ↦
      mfderiv 𝓘(Real, E) I (fun A : E ↦ alpha (A, b)) A0 B) :
    ∃ U : Set M, IsOpen U ∧ alpha (A0, b) ∈ U ∧
      ∃ F : M → Real,
        ContMDiffOn I 𝓘(Real, Real) ∞ F U ∧
        ∀ y ∈ U, F y = lRegularizedAction S T
          (fun s ↦ alpha
            ((Coordinates.isLocalDiffeomorphAt_slice_of_mfderiv_injective hVopen hA0V hbK halpha hinj).localInverse y, s))
          a b := by
  obtain ⟨W, hWopen, hA0W, hWV, hact⟩ :=
    exists_contDiffOn_lRegularizedAction_family
      S hS T a b hab hVopen hA0V hKopen hKconn
      haK hbK halpha hreg
  let hloc := Coordinates.isLocalDiffeomorphAt_slice_of_mfderiv_injective hVopen hA0V hbK halpha hinj
  let U : Set M := hloc.localInverse.source ∩ hloc.localInverse ⁻¹' W
  have hUopen : IsOpen U :=
    hloc.contMDiffOn_localInverse.continuousOn.isOpen_inter_preimage
      hloc.localInverse_open_source hWopen
  have hinv : hloc.localInverse (alpha (A0, b)) = A0 :=
    hloc.localInverse_left_inv hloc.localInverse_mem_target
  have hyU : alpha (A0, b) ∈ U := by
    refine ⟨hloc.localInverse_mem_source, ?_⟩
    change hloc.localInverse (alpha (A0, b)) ∈ W
    rw [hinv]
    exact hA0W
  let F : M → Real := fun y ↦ lRegularizedAction S T
    (fun s ↦ alpha (hloc.localInverse y, s)) a b
  have hactM : ContMDiffOn 𝓘(Real, E) 𝓘(Real, Real) ∞
      (fun A : E ↦ lRegularizedAction S T (fun s ↦ alpha (A, s)) a b) W :=
    contMDiffOn_iff_contDiffOn.mpr hact
  have hinvMD := hloc.contMDiffOn_localInverse.mono
    (inter_subset_left : U ⊆ hloc.localInverse.source)
  have hF : ContMDiffOn I 𝓘(Real, Real) ∞ F U := by
    exact hactM.comp hinvMD (fun _ hy ↦ hy.2)
  refine ⟨U, hUopen, hyU, F, hF, ?_⟩
  intro y _hy
  rfl

end DifferentialGeometry.PDE.RicciFlow.Perelman

namespace DifferentialGeometry.PDE.RicciFlow.Perelman

open Bundle Set
open scoped ContDiff Manifold Topology

open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Riemannian.AlongCurve
open DifferentialGeometry.Geometry.Riemannian.CovariantDerivativeAlong
open DifferentialGeometry.Tensor0SBundle

universe uM uEM uHM

variable {EM : Type uEM} [NormedAddCommGroup EM]
  [InnerProductSpace Real EM] [FiniteDimensional Real EM]
  [NeZero (Module.finrank Real EM)]
variable {HM : Type uHM} [TopologicalSpace HM]
variable {IM : ModelWithCorners Real EM HM} [IM.Boundaryless]
variable {MM : Type uM} [PseudoMetricSpace MM] [ChartedSpace HM MM]
  [IsManifold IM ∞ MM] [T2Space MM] [SigmaCompactSpace MM]
variable {DM : RealTimeInterval}

omit [NeZero (Module.finrank ℝ EM)] [SigmaCompactSpace MM] in
theorem exists_contMDiffOn_lCost_upper_support
    (S : SolutionOn (I := IM) (M := MM) DM)
    (hS : IsSolutionOn (I := IM) S) (K T : Real) (x : MM)
    {Z : TangentSpace IM x} {tau s0 : Real}
    (hmin : (Z, tau) ∈ lMinDomain (E := EM) (I := IM) S T x)
    (hreg : Icc (T - tau) T ⊆ DM.regular)
    (hRm : ∀ q ∈ Icc (T - tau) T, ∀ z : MM,
      normSq0S (I := IM) (S.base.metric q) z 4 (S.base.rm04 q z) ≤ K)
    (hs00 : 0 < s0) (hs0b : s0 < Real.sqrt tau) :
    ∃ U : Set MM, IsOpen U ∧ lExp S T x Z tau ∈ U ∧
      ∃ F : MM → Real,
        ContMDiffOn IM 𝓘(Real, Real) ∞ F U ∧
          F (lExp S T x Z tau) =
            lCost S T x (lExp S T x Z tau) tau ∧
          ∀ y ∈ U, lCost S T x y tau ≤ F y := by
  let gamma : Real → MM := lRegularizedCurve S T x Z
  let b : Real := Real.sqrt tau
  let x0 : MM := gamma s0
  let A0 : TangentSpace IM x0 := lVelocity (I := IM) gamma s0
  have htau : 0 < tau := lMinDomain_pos S T x Z tau hmin
  have hb0 : 0 < b := by
    simpa only [b] using Real.sqrt_pos.2 htau
  have hb2 : b ^ 2 = tau := by
    simpa only [b] using Real.sq_sqrt htau.le
  have hs0b' : s0 < b := by simpa only [b] using hs0b
  obtain ⟨V, hVopen, hA0V, Ktime, hKopen, hKconn, h0K, hs0K,
      hbK, alpha, halpha, hcurves, hinj⟩ :=
    exists_lRegularizedGeodesicFamily_with_injective_endpoint_mfderiv
      (E := EM) (I := IM) S hS K T x hmin hreg hRm
      hs00 hs0b
  have hbdom : b ∈ lRegularizedDomain S T x Z := by
    have hpos : (Z, tau) ∈ lExpPosDom S T x :=
      ((mem_lMinDomain S T x Z tau).1 hmin).1
    simpa only [b] using
      ((mem_lExpPosDom S T x Z tau).1 hpos).2.2
  let J : Set Real := lRegularizedDomain S T x Z
  have hJopen : IsOpen J := by
    simpa only [J] using lRegularizedDomain_isOpen S T x Z
  have hJconn : IsPreconnected J := by
    simpa only [J] using lRegularizedDomain_preconn S T x Z
  have h0J : 0 ∈ J := by
    simpa only [J] using lRegularizedDomain_segment S T x Z hbdom le_rfl hb0.le
  have hs0J : s0 ∈ J := by
    simpa only [J] using
      lRegularizedDomain_segment S T x Z hbdom hs00.le hs0b'.le
  have hbJ : b ∈ J := by simpa only [J] using hbdom
  have hgamma : IsLRegularizedGeodesicOn S T gamma J := by
    intro r hr
    have hrdom : r ∈ lRegularizedDomain S T x Z := by simpa only [J] using hr
    obtain ⟨L, hLopen, hLconn, h0L, hrL, hchosen⟩ :=
      lRegularizedChosen_spec S T x Z hrdom
    have heqOn : Set.EqOn gamma (lRegularizedChosen S T x Z hrdom) L := by
      simpa only [gamma] using
        lRegularizedCurve_eqOn S hS T hLopen hLconn h0L hchosen
    have heq : gamma =ᶠ[nhds r] lRegularizedChosen S T x Z hrdom :=
      heqOn.eventuallyEq_of_mem (hLopen.mem_nhds hrL)
    exact lRegularizedData_congr S T r heq (hchosen.2.2 r hrL)
  have hcenterEq : Set.EqOn (fun r ↦ alpha (A0, r)) gamma
      (Ktime ∩ J) :=
    lRegularizedSolution_eqOn S hS T hKopen hKconn hs0K hJopen hJconn hs0J
      (hcurves A0 hA0V).2.2 hgamma
      (by simpa only [x0] using (hcurves A0 hA0V).1)
      (by simpa only [A0] using (hcurves A0 hA0V).2.1)
  have hsegK : Icc (0 : Real) b ⊆ Ktime :=
    hKconn.ordConnected.out h0K hbK
  have hsegJ : Icc (0 : Real) b ⊆ J :=
    hJconn.ordConnected.out h0J hbJ
  have hcenterEnd : alpha (A0, b) = lExp S T x Z tau := by
    calc
      alpha (A0, b) = gamma b := hcenterEq ⟨hbK, hbJ⟩
      _ = lExp S T x Z tau := by simp only [gamma, b, lExp]
  let hloc := Coordinates.isLocalDiffeomorphAt_slice_of_mfderiv_injective hVopen hA0V hbK halpha hinj
  have hregFamily : ∀ q ∈ V ×ˢ Ktime, T - q.2 ^ 2 ∈ DM.regular := by
    intro q hq
    exact ((hcurves q.1 hq.1).2.2 q.2 hq.2).1
  obtain ⟨U0, hU0open, hzU0, F0, hF0smooth, hF0eq⟩ :=
    exists_contMDiffOn_lRegularizedAction_endpointBranch
      S hS T s0 b hs0b' hVopen hA0V hKopen
      hKconn hs0K hbK halpha hregFamily hinj
  rw [hcenterEnd] at hzU0
  let U : Set MM := U0 ∩
    (hloc.localInverse.source ∩ hloc.localInverse ⁻¹' V)
  have hbranchOpen : IsOpen
      (hloc.localInverse.source ∩ hloc.localInverse ⁻¹' V) :=
    hloc.contMDiffOn_localInverse.continuousOn.isOpen_inter_preimage
      hloc.localInverse_open_source hVopen
  have hUopen : IsOpen U := hU0open.inter hbranchOpen
  have hzSource : lExp S T x Z tau ∈ hloc.localInverse.source := by
    rw [← hcenterEnd]
    exact hloc.localInverse_mem_source
  have hinv0 : hloc.localInverse (lExp S T x Z tau) = A0 := by
    rw [← hcenterEnd]
    exact hloc.localInverse_left_inv hloc.localInverse_mem_target
  have hzU : lExp S T x Z tau ∈ U := by
    refine ⟨hzU0, hzSource, ?_⟩
    change hloc.localInverse (lExp S T x Z tau) ∈ V
    rw [hinv0]
    exact hA0V
  let F : MM → Real := fun y ↦ lRegularizedAction S T gamma 0 s0 + F0 y
  have hFsmooth : ContMDiffOn IM 𝓘(Real, Real) ∞ F U := by
    exact contMDiffOn_const.add
      (hF0smooth.mono fun _ hy ↦ hy.1)
  have hregSq : ∀ s ∈ Icc (0 : Real) b,
      T - s ^ 2 ∈ DM.regular := by
    intro s hs
    apply hreg
    rw [← hb2]
    have hs2 : s ^ 2 ≤ b ^ 2 := (sq_le_sq₀ hs.1 hb0.le).2 hs.2
    constructor <;> linarith [sq_nonneg s]
  have hRmSq : ∀ q ∈ Icc (T - b ^ 2) T, ∀ z : MM,
      normSq0S (I := IM) (S.base.metric q) z 4 (S.base.rm04 q z) ≤ K := by
    simpa only [hb2] using hRm
  have hgammaC1 : ContMDiffOn 𝓘(Real, Real) IM 1 gamma
      (Icc (0 : Real) b) := by
    simpa only [gamma] using lRegularizedCurve_c1On S hS T x Z hbdom
  have hheadC1 : ContMDiffOn 𝓘(Real, Real) IM 1 gamma
      (Icc (0 : Real) s0) :=
    hgammaC1.mono fun s hs ↦ ⟨hs.1, hs.2.trans hs0b'.le⟩
  have htailC1 : ContMDiffOn 𝓘(Real, Real) IM 1 gamma
      (Icc s0 b) :=
    hgammaC1.mono fun s hs ↦ ⟨hs00.le.trans hs.1, hs.2⟩
  have hheadInt := intervalIntegrable_lRegularizedLagrangian_of_contMDiffOn_one (I := IM) S hS.smoothMetric
    ⟨hS.scalarCont⟩ T 0 s0 hs00.le gamma hheadC1
    (fun s hs ↦ hregSq s ⟨hs.1, hs.2.trans hs0b'.le⟩)
  have htailInt := intervalIntegrable_lRegularizedLagrangian_of_contMDiffOn_one (I := IM) S hS.smoothMetric
    ⟨hS.scalarCont⟩ T s0 b hs0b'.le gamma htailC1
    (fun s hs ↦ hregSq s ⟨hs00.le.trans hs.1, hs.2⟩)
  have hactionAdd := lRegularizedAction_add (I := IM) S T gamma 0 s0 b
    hheadInt htailInt
  have htailEq : lRegularizedAction S T (fun r ↦ alpha (A0, r)) s0 b =
      lRegularizedAction S T gamma s0 b := by
    apply lRegularizedAction_congr (I := IM) S T
    intro s hs
    have hs' : s ∈ Ioo s0 b := by
      simpa only [uIoo_of_le hs0b'.le] using hs
    have hsI : s ∈ Icc (0 : Real) b :=
      ⟨hs00.le.trans hs'.1.le, hs'.2.le⟩
    exact hcenterEq ⟨hsegK hsI, hsegJ hsI⟩
  have hfullCost : lRegularizedAction S T gamma 0 b =
      lCost S T x (lExp S T x Z tau) tau := by
    have hvec := (mem_lMinDomain S T x Z tau).1 hmin
    calc
      lRegularizedAction S T gamma 0 b =
          lLength S T (squareRootReparametrization gamma) 0 tau := by
        simpa only [gamma, b] using
          (lLength_squareRootReparametrization_eq_lRegularizedAction (I := IM) S T gamma tau htau.le).symm
      _ = lCost S T x (lExp S T x Z tau) tau := by
        change lLength S T (squareRootReparametrization (lRegularizedCurve S T x Z)) 0 tau =
          lCost S T x (lRegularizedCurve S T x Z (Real.sqrt tau)) tau
        exact hvec.2
  have hF0center := hF0eq (lExp S T x Z tau) hzU0
  have hFcenter : F (lExp S T x Z tau) =
      lCost S T x (lExp S T x Z tau) tau := by
    rw [show F (lExp S T x Z tau) =
      lRegularizedAction S T gamma 0 s0 + F0 (lExp S T x Z tau) by rfl,
      hF0center]
    simp only [hinv0]
    rw [htailEq, hactionAdd, hfullCost]
  refine ⟨U, hUopen, hzU, F, hFsmooth, hFcenter, ?_⟩
  intro y hy
  have hy0 : y ∈ U0 := hy.1
  have hySource : y ∈ hloc.localInverse.source := hy.2.1
  have hyV : hloc.localInverse y ∈ V := hy.2.2
  let A : EM := hloc.localInverse y
  let beta : Real → MM := fun s ↦ alpha (A, s)
  have hbetaInf : ContMDiffOn 𝓘(Real, Real) IM ∞ beta
      (Icc s0 b) := by
    have hpair : ContMDiff 𝓘(Real, Real)
        (𝓘(Real, EM).prod 𝓘(Real, Real)) ∞
        (fun s : Real ↦ (A, s)) := contMDiff_const.prodMk contMDiff_id
    apply halpha.comp hpair.contMDiffOn
    intro s hs
    exact ⟨by simpa only [A] using hyV,
      hsegK ⟨hs00.le.trans hs.1, hs.2⟩⟩
  have hbeta : ContMDiffOn 𝓘(Real, Real) IM 1 beta
      (Icc s0 b) := hbetaInf.of_le (by norm_num)
  have hnode : gamma s0 = beta s0 := by
    simpa only [beta, A, x0] using
      ((hcurves (hloc.localInverse y) hyV).1).symm
  have hend : beta b = y := by
    simpa only [beta, A, hloc] using
      hloc.localInverse_right_inv hySource
  have hbdd := lRegularizedCosts_bdd_rm (I := IM) S hS K T 0 b
    (by norm_num) hb0.le (by simpa only [hb2] using hreg) hRmSq x y
  have hle := lCost_le_join_bdd (I := IM) S hS T b hb0 x y
    hs00 hs0b' hbdd hregSq gamma beta hheadC1 hbeta hnode
    (by simpa only [gamma] using lRegularizedCurve_zero S T x Z) hend
  have hF0y := hF0eq y hy0
  change lCost S T x y tau ≤
    lRegularizedAction S T gamma 0 s0 + F0 y
  rw [hF0y]
  simpa only [hloc, A, beta, hb2] using hle

end DifferentialGeometry.PDE.RicciFlow.Perelman
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/LGeometry/Cost/UpperSupport/Action.lean ======
