-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Geometry/Submanifold/SecondFundamentalForm/Product.lean, DifferentialGeometry/Geometry/Submanifold/SecondFundamentalForm/Composition.lean, DifferentialGeometry/Geometry/Metric/Retraction.lean, DifferentialGeometry/Geometry/Submanifold/SecondFundamentalForm/Retraction.lean, DifferentialGeometry/Geometry/Metric/Family/Retraction.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Geometry.Connection.ProductAlongCurve
import Submission.DG.Geometry.Submanifold.SecondFundamentalForm.Pointwise
import Submission.DG.Geometry.Connection.ParallelTransport.Derivative.CovariantDerivativeAlong
import Mathlib.Analysis.InnerProductSpace.Dual
import Submission.DG.Geometry.Metric.Pullback.Immersion
import Submission.DG.Geometry.Metric.Product
import Submission.DG.Geometry.Metric.Euclidean
import Submission.DG.Topology.Manifold.OpenSubtype
import Submission.DG.Geometry.Metric.Family.Pullback
import Submission.DG.Geometry.Metric.Family.Stationary
import Submission.DG.Geometry.Metric.Family.Product
import Submission.DG.Geometry.Metric.NeighborhoodRetraction

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Geometry/Submanifold/SecondFundamentalForm/Product.lean ======
section


noncomputable section

open Bundle Manifold
open scoped Manifold ContDiff

namespace DifferentialGeometry.Geometry

open Riemannian.CovariantDerivativeAlong

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {K : Type*} [TopologicalSpace K] {J : ModelWithCorners ℝ F K}
    {N : Type*} [TopologicalSpace N] [ChartedSpace K N] [IsManifold J ∞ N]
    [T2Space M] [T2Space N] [BoundarylessManifold I M] [BoundarylessManifold J N]

theorem hasVanishingSecondFundamentalFormAlongCurves_prod_left
    (g : SmoothRiemannianMetric I M) (h : SmoothRiemannianMetric J N) (q : N) :
    hasVanishingSecondFundamentalFormAlongCurves g (g.prod h) (fun p : M => (p, q)) := by
  intro γ t hγ
  have hV : MDifferentiableAt 𝓘(ℝ, ℝ) I.tangent
      (fun s => (⟨γ s, mfderiv 𝓘(ℝ, ℝ) I γ s (1 : ℝ)⟩ : TangentBundle I M)) t :=
    ((hγ t).velocityLift (m := ∞) (by simp)).mdifferentiableAt (by simp)
  have hVq : MDifferentiableAt 𝓘(ℝ, ℝ) J.tangent
      (fun _ : ℝ => (⟨q, (0 : TangentSpace J q)⟩ : TangentBundle J N)) t :=
    mdifferentiableAt_const
  have hsplit := Connection.covDerivAlong_prod g h γ (fun _ => q)
    (fun s => mfderiv 𝓘(ℝ, ℝ) I γ s (1 : ℝ)) (fun _ => (0 : TangentSpace J q)) t hV hVq
  have hv (s : ℝ) :
      mfderiv 𝓘(ℝ, ℝ) (I.prod J) (fun u => (γ u, q)) s (1 : ℝ) =
        (mfderiv 𝓘(ℝ, ℝ) I γ s (1 : ℝ), (0 : TangentSpace J q)) := by
    rw [mfderiv_prodMk (hγ.mdifferentiableAt (by simp)) mdifferentiableAt_const,
      mfderiv_const]
    rfl
  apply sub_eq_zero.mpr
  change covDerivAlong (g.prod h) (fun s => (γ s, q))
      (fun s => mfderiv 𝓘(ℝ, ℝ) (I.prod J) (fun u => (γ u, q)) s (1 : ℝ)) t = _
  have hfields : (fun s => mfderiv 𝓘(ℝ, ℝ) (I.prod J) (fun u => (γ u, q)) s (1 : ℝ)) =
      (fun s => (mfderiv 𝓘(ℝ, ℝ) I γ s (1 : ℝ), (0 : TangentSpace J q))) := funext hv
  calc
    _ = covDerivAlong (g.prod h) (fun s => (γ s, q))
        (fun s => (mfderiv 𝓘(ℝ, ℝ) I γ s (1 : ℝ), (0 : TangentSpace J q))) t :=
      congrArg (fun V => covDerivAlong (g.prod h) (fun s => (γ s, q)) V t) hfields
    _ = (show TangentSpace (I.prod J) (γ t, q) from
        (covDerivAlong g γ (fun s => mfderiv 𝓘(ℝ, ℝ) I γ s (1 : ℝ)) t,
        covDerivAlong h (fun _ => q) (fun _ => (0 : TangentSpace J q)) t)) := hsplit
    _ = (show TangentSpace (I.prod J) (γ t, q) from
        (covariantAcceleration g γ t, (0 : TangentSpace J q))) := by
      rw [covDerivAlong_zero]
      rfl
    _ = _ := by
      rw [mfderiv_prod_left]
      rfl

end DifferentialGeometry.Geometry
end
end
-- ====== end DifferentialGeometry/Geometry/Submanifold/SecondFundamentalForm/Product.lean ======

-- ====== begin DifferentialGeometry/Geometry/Submanifold/SecondFundamentalForm/Composition.lean ======
section


noncomputable section

open Function Manifold
open scoped ContDiff Manifold
namespace DifferentialGeometry.Geometry

variable {E₁ E₂ E₃ H₁ H₂ H₃ M₁ M₂ M₃ : Type*}
  [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [FiniteDimensional ℝ E₁]
  [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ E₁ H₁}
  [TopologicalSpace M₁] [ChartedSpace H₁ M₁] [IsManifold I₁ ∞ M₁]
  [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [FiniteDimensional ℝ E₂]
  [TopologicalSpace H₂] {I₂ : ModelWithCorners ℝ E₂ H₂}
  [TopologicalSpace M₂] [ChartedSpace H₂ M₂] [IsManifold I₂ ∞ M₂]
  [NormedAddCommGroup E₃] [NormedSpace ℝ E₃] [FiniteDimensional ℝ E₃]
  [TopologicalSpace H₃] {I₃ : ModelWithCorners ℝ E₃ H₃}
  [TopologicalSpace M₃] [ChartedSpace H₃ M₃] [IsManifold I₃ ∞ M₃]

theorem secondFundamentalFormDiagonalAlongCurve_comp
    (g₁ : SmoothRiemannianMetric I₁ M₁) (g₂ : SmoothRiemannianMetric I₂ M₂)
    (g₃ : SmoothRiemannianMetric I₃ M₃) {f : M₁ → M₂} {j : M₂ → M₃}
    (hf : ContMDiff I₁ I₂ ∞ f) (hj : ContMDiff I₂ I₃ ∞ j)
    (γ : ℝ → M₁) (t : ℝ) :
    secondFundamentalFormDiagonalAlongCurve g₁ g₃ (j ∘ f) γ t =
      secondFundamentalFormDiagonalAlongCurve g₂ g₃ j (fun s => f (γ s)) t +
        mfderiv I₂ I₃ j (f (γ t))
          (secondFundamentalFormDiagonalAlongCurve g₁ g₂ f γ t) := by
  rw [secondFundamentalFormDiagonalAlongCurve_def,
    secondFundamentalFormDiagonalAlongCurve_def,
    secondFundamentalFormDiagonalAlongCurve_def,
    mfderiv_comp (γ t) (hj.mdifferentiable (by simp) _) (hf.mdifferentiable (by simp) _)]
  change _ - _ = (_ - _) + _
  rw [map_sub]
  abel

theorem hasVanishingSecondFundamentalFormAlongCurves_of_comp_of_inner_map
    [I₂.Boundaryless] [I₃.Boundaryless]
    {g₁ : SmoothRiemannianMetric I₁ M₁} {g₂ : SmoothRiemannianMetric I₂ M₂}
    {g₃ : SmoothRiemannianMetric I₃ M₃} {f : M₁ → M₂} {j : M₂ → M₃}
    (hj : ContMDiff I₂ I₃ ∞ j)
    (hmetric : ∀ (x : M₂) (u v : TangentSpace I₂ x),
      g₃.inner (j x) (mfderiv I₂ I₃ j x u) (mfderiv I₂ I₃ j x v) = g₂.inner x u v)
    (hf : ContMDiff I₁ I₂ ∞ f)
    (hc : hasVanishingSecondFundamentalFormAlongCurves g₁ g₃ (j ∘ f)) :
    hasVanishingSecondFundamentalFormAlongCurves g₁ g₂ f := by
  intro γ t hγ
  let B := secondFundamentalFormDiagonalAlongCurve g₁ g₂ f γ t
  let C := secondFundamentalFormDiagonalAlongCurve g₂ g₃ j (fun s => f (γ s)) t
  let J := mfderiv I₂ I₃ j (f (γ t))
  have hsum : C + J B = 0 := by
    rw [← secondFundamentalFormDiagonalAlongCurve_comp g₁ g₂ g₃ hf hj]
    exact hc γ t hγ
  have hC : g₃.inner (j (f (γ t))) C (J B) = 0 := by
    have hd := secondFundamentalFormAmbientAt_inner_mfderiv_eq_zero_of_inner_map hj hmetric
      (f (γ t)) (mfderiv 𝓘(ℝ, ℝ) I₂ (fun s => f (γ s)) t 1)
      (mfderiv 𝓘(ℝ, ℝ) I₂ (fun s => f (γ s)) t 1) B
    rw [secondFundamentalFormAmbientAt_diagonal_along_curve g₂ g₃ hj
      (fun s => f (γ s)) (hf.comp hγ) t] at hd
    exact hd
  have hinner : g₃.inner (j (f (γ t))) (J B) (J B) = 0 := by
    have hz := congrArg (fun v => g₃.inner (j (f (γ t))) v (J B)) hsum
    rw [map_add, add_apply, hC, zero_add, map_zero, zero_apply] at hz
    exact hz
  have hB : B = 0 := by
    by_contra hne
    exact (ne_of_gt (g₂.pos (f (γ t)) B hne)) ((hmetric (f (γ t)) B B).symm.trans hinner)
  exact hB

namespace IsRiemannianIsometricImmersion

theorem hasVanishingSecondFundamentalFormAlongCurves_of_comp
    [I₂.Boundaryless] [I₃.Boundaryless]
    {g₁ : SmoothRiemannianMetric I₁ M₁} {g₂ : SmoothRiemannianMetric I₂ M₂}
    {g₃ : SmoothRiemannianMetric I₃ M₃} {f : M₁ → M₂} {j : M₂ → M₃}
    (hj : IsRiemannianIsometricImmersion g₂ g₃ j)
    (hf : ContMDiff I₁ I₂ ∞ f)
    (hc : hasVanishingSecondFundamentalFormAlongCurves g₁ g₃ (j ∘ f)) :
    hasVanishingSecondFundamentalFormAlongCurves g₁ g₂ f :=
  hasVanishingSecondFundamentalFormAlongCurves_of_comp_of_inner_map hj.contMDiff hj.inner_map hf hc

end IsRiemannianIsometricImmersion
end DifferentialGeometry.Geometry
end
end
-- ====== end DifferentialGeometry/Geometry/Submanifold/SecondFundamentalForm/Composition.lean ======

-- ====== begin DifferentialGeometry/Geometry/Metric/Retraction.lean ======
section


noncomputable section

open scoped InnerProductSpace

namespace DifferentialGeometry.Geometry.Riemannian

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]

def retractionBilinearForm (G : E →L[ℝ] E →L[ℝ] ℝ)
    (R : F →L[ℝ] E) (J : E →L[ℝ] F) : F →L[ℝ] F →L[ℝ] ℝ :=
  G.bilinearComp R R + (show F →L[ℝ] F →L[ℝ] ℝ from innerSL ℝ).bilinearComp
    (ContinuousLinearMap.id ℝ F - J.comp R) (ContinuousLinearMap.id ℝ F - J.comp R)

theorem retractionBilinearForm_apply (G : E →L[ℝ] E →L[ℝ] ℝ)
    (R : F →L[ℝ] E) (J : E →L[ℝ] F) (v w : F) :
    retractionBilinearForm G R J v w = G (R v) (R w) + ⟪v - J (R v), w - J (R w)⟫_ℝ := rfl

theorem retractionBilinearForm_symm {G : E →L[ℝ] E →L[ℝ] ℝ}
    (hG : ∀ u v, G u v = G v u) (R : F →L[ℝ] E) (J : E →L[ℝ] F) (v w : F) :
    retractionBilinearForm G R J v w = retractionBilinearForm G R J w v := by
  rw [retractionBilinearForm_apply, retractionBilinearForm_apply, hG, real_inner_comm]

theorem retractionBilinearForm_pos {G : E →L[ℝ] E →L[ℝ] ℝ}
    (hG : ∀ u ≠ 0, 0 < G u u) (R : F →L[ℝ] E) (J : E →L[ℝ] F)
    {v : F} (hv : v ≠ 0) : 0 < retractionBilinearForm G R J v v := by
  rw [retractionBilinearForm_apply]
  by_cases hRv : R v = 0
  · simpa only [hRv, map_zero, sub_zero, zero_add] using real_inner_self_pos.mpr hv
  · exact add_pos_of_pos_of_nonneg (hG _ hRv) real_inner_self_nonneg

theorem retractionBilinearForm_map (G : E →L[ℝ] E →L[ℝ] ℝ)
    {R : F →L[ℝ] E} {J : E →L[ℝ] F} (hRJ : Function.LeftInverse R J) (u v : E) :
    retractionBilinearForm G R J (J u) (J v) = G u v := by
  simp only [retractionBilinearForm_apply, hRJ u, hRJ v, sub_self, inner_zero_left, add_zero]

theorem retractionBilinearForm_bilinearComp (G : E →L[ℝ] E →L[ℝ] ℝ)
    {R : F →L[ℝ] E} {J : E →L[ℝ] F} (hRJ : Function.LeftInverse R J) :
    (retractionBilinearForm G R J).bilinearComp J J = G := by
  ext u v
  exact retractionBilinearForm_map G hRJ u v

theorem retractionBilinearForm_eq_inner_of_mem_ker (G : E →L[ℝ] E →L[ℝ] ℝ)
    {R : F →L[ℝ] E} (J : E →L[ℝ] F) {v w : F} (hv : R v = 0) (hw : R w = 0) :
    retractionBilinearForm G R J v w = ⟪v, w⟫_ℝ := by
  simp only [retractionBilinearForm_apply, hv, hw, map_zero, sub_zero, zero_add]

theorem retractionBilinearForm_map_eq_zero_of_mem_ker
    (G : E →L[ℝ] E →L[ℝ] ℝ) {R : F →L[ℝ] E} {J : E →L[ℝ] F}
    (hRJ : Function.LeftInverse R J) (u : E) {w : F} (hw : R w = 0) :
    retractionBilinearForm G R J (J u) w = 0 := by
  simp only [retractionBilinearForm_apply, hRJ u, hw, map_zero, sub_self,
    inner_zero_left, add_zero]

end DifferentialGeometry.Geometry.Riemannian

noncomputable section

open Manifold
open scoped Manifold ContDiff

namespace DifferentialGeometry.Geometry.Riemannian

variable {E F H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M]

def retractionGraph (e : M → F) (r : F → M) (x : F) : M × F :=
  (r x, x - e (r x))

theorem contMDiff_retractionGraph
    {e : M → F} (he : ContMDiff I 𝓘(ℝ, F) ∞ e)
    {r : F → M} {U : TopologicalSpace.Opens F}
    (hr : ContMDiffOn 𝓘(ℝ, F) I ∞ r U) :
    ContMDiff 𝓘(ℝ, F) (I.prod 𝓘(ℝ, F)) ∞
      (fun x : U => retractionGraph e r x) := by
  have hR : ContMDiff 𝓘(ℝ, F) I ∞ (fun x : U => r x) :=
    hr.comp_contMDiff contMDiff_subtype_val (fun x => x.2)
  exact hR.prodMk (contMDiff_subtype_val.sub (he.comp hR))

theorem injective_mfderiv_retractionGraph
    {e : M → F} (he : ContMDiff I 𝓘(ℝ, F) ∞ e)
    {r : F → M} {U : TopologicalSpace.Opens F}
    (hr : ContMDiffOn 𝓘(ℝ, F) I ∞ r U) (x : U) :
    Function.Injective (mfderiv 𝓘(ℝ, F) (I.prod 𝓘(ℝ, F))
      (fun x : U => retractionGraph e r x) x) := by
  let p : M × F → F := fun y => e y.1 + y.2
  have hp : ContMDiff (I.prod 𝓘(ℝ, F)) 𝓘(ℝ, F) ∞ p :=
    (he.comp contMDiff_fst).add contMDiff_snd
  have hG := contMDiff_retractionGraph he hr
  have hcomp : p ∘ (fun x : U => retractionGraph e r x) = Subtype.val := by
    funext x
    change e (r x) + ((x : F) - e (r x)) = x
    abel
  have hd := mfderiv_comp x (hp.mdifferentiable (by simp) _) (hG.mdifferentiable (by simp) x)
  rw [hcomp, mfderiv_subtype_val] at hd
  intro v w hvw
  have hv := DFunLike.congr_fun hd v
  have hw := DFunLike.congr_fun hd w
  exact hv.trans ((congrArg (mfderiv (I.prod 𝓘(ℝ, F)) 𝓘(ℝ, F) p
    (retractionGraph e r x)) hvw).trans hw.symm)

end DifferentialGeometry.Geometry.Riemannian

namespace DifferentialGeometry.Geometry.Riemannian

variable {E F H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ F] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

def retractionMetric (g : SmoothRiemannianMetric I M)
    {e : M → F} (he : ContMDiff I 𝓘(ℝ, F) ∞ e)
    {r : F → M} {U : TopologicalSpace.Opens F}
    (hr : ContMDiffOn 𝓘(ℝ, F) I ∞ r U) : SmoothRiemannianMetric 𝓘(ℝ, F) U :=
  (g.prod (euclideanMetric (E := F))).pullback
    (fun x : U => retractionGraph e r x) (contMDiff_retractionGraph he hr)
    (injective_mfderiv_retractionGraph he hr)

end DifferentialGeometry.Geometry.Riemannian

noncomputable section
open Manifold Set
open scoped Manifold ContDiff
namespace DifferentialGeometry.Geometry.Riemannian
variable {E F H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ F] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

theorem retractionMetric_inner_map
    (g : SmoothRiemannianMetric I M)
    {e : M → F} (he : ContMDiff I 𝓘(ℝ, F) ∞ e)
    {r : F → M} {U : TopologicalSpace.Opens F}
    (hr : ContMDiffOn 𝓘(ℝ, F) I ∞ r U)
    (hEU : range e ⊆ U) (hleft : ∀ p, r (e p) = p)
    (p : M) (v w : TangentSpace I p) :
    (retractionMetric g he hr).inner ⟨e p, hEU (mem_range_self p)⟩
      (mfderiv I 𝓘(ℝ, F) e p v) (mfderiv I 𝓘(ℝ, F) e p w) = g.inner p v w := by
  let j : M → U := fun q => ⟨e q, hEU (mem_range_self q)⟩
  let G : U → M × F := fun x => retractionGraph e r x
  have hG : ContMDiff 𝓘(ℝ, F) (I.prod 𝓘(ℝ, F)) ∞ G :=
    contMDiff_retractionGraph he hr
  have hcomp : G ∘ j = (fun q : M => (q, (0 : F))) := by
    funext q
    apply Prod.ext
    · change r (e q) = q
      exact hleft q
    · change e q - e (r (e q)) = 0
      rw [hleft q]
      exact sub_self _
  have hder := mfderiv_comp p
      (hG.mdifferentiableAt (by simp))
      ((MDifferentiableAt.subtypeVal_comp_iff (I := I) (J := 𝓘(ℝ, F)) j p).mp
        (he.mdifferentiableAt (by simp)))
  have hder' : mfderiv I (I.prod 𝓘(ℝ, F)) (G ∘ j) p =
      (mfderiv 𝓘(ℝ, F) (I.prod 𝓘(ℝ, F)) G (j p)).comp
        (mfderiv I 𝓘(ℝ, F) (fun q => e q) p) := by
    rw [← mfderiv_subtypeVal_comp j p] at hder
    exact hder
  have hpoint (z : TangentSpace I p) :
      mfderiv 𝓘(ℝ, F) (I.prod 𝓘(ℝ, F)) G (j p)
        (mfderiv I 𝓘(ℝ, F) (fun q => e q) p z) = (z, 0) := by
    have hz := DFunLike.congr_fun hder' z
    rw [hcomp] at hz
    rw [mfderiv_prod_left] at hz
    exact hz.symm
  change (g.prod (euclideanMetric (E := F))).inner (G (j p))
    (mfderiv 𝓘(ℝ, F) (I.prod 𝓘(ℝ, F)) G (j p)
      (mfderiv I 𝓘(ℝ, F) e p v))
    (mfderiv 𝓘(ℝ, F) (I.prod 𝓘(ℝ, F)) G (j p)
      (mfderiv I 𝓘(ℝ, F) e p w)) = _
  rw [hpoint v, hpoint w]
  have hpG : G (j p) = (p, 0) := congrFun hcomp p
  change (g.prod (euclideanMetric (E := F))).inner (G (j p))
    (show E × F from (v, 0)) (show E × F from (w, 0)) = _
  rw [hpG]
  have hprod := SmoothRiemannianMetric.prod_inner g (euclideanMetric (E := F)) (p, 0)
    (show TangentSpace (I.prod 𝓘(ℝ, F)) (p, (0 : F)) from (v, 0))
    (show TangentSpace (I.prod 𝓘(ℝ, F)) (p, (0 : F)) from (w, 0))
  apply hprod.trans
  change g.inner p v w + (euclideanMetric (E := F)).inner 0 0 0 = g.inner p v w
  rw [map_zero, add_zero]


theorem retractionMetric_inner_comp
    {E' H' N : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
    [TopologicalSpace N] [ChartedSpace H' N]
    (g : SmoothRiemannianMetric I M)
    {e : M → F} (he : ContMDiff I 𝓘(ℝ, F) ∞ e)
    {r : F → M} {U : TopologicalSpace.Opens F}
    (hr : ContMDiffOn 𝓘(ℝ, F) I ∞ r U)
    (hEU : range e ⊆ U) (hleft : ∀ p, r (e p) = p)
    {c : N → M} (hc : ContMDiff J I ∞ c) (x : N) (v w : TangentSpace J x) :
    (retractionMetric g he hr).inner ⟨e (c x), hEU (mem_range_self (c x))⟩
      (mfderiv J 𝓘(ℝ, F) (e ∘ c) x v) (mfderiv J 𝓘(ℝ, F) (e ∘ c) x w) =
        g.inner (c x) (mfderiv J I c x v) (mfderiv J I c x w) := by
  rw [mfderiv_comp_apply x (he.mdifferentiableAt (by simp))
      (hc.mdifferentiableAt (by simp)) v,
    mfderiv_comp_apply x (he.mdifferentiableAt (by simp))
      (hc.mdifferentiableAt (by simp)) w]
  exact retractionMetric_inner_map g he hr hEU hleft (c x) _ _

end DifferentialGeometry.Geometry.Riemannian
end
end
end
end
-- ====== end DifferentialGeometry/Geometry/Metric/Retraction.lean ======

-- ====== begin DifferentialGeometry/Geometry/Submanifold/SecondFundamentalForm/Retraction.lean ======
section


noncomputable section

open Manifold Set
open scoped Manifold ContDiff

namespace DifferentialGeometry.Geometry.Riemannian

variable {E F H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ F] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

theorem hasVanishingSecondFundamentalFormAlongCurves_retractionMetric
    (g : SmoothRiemannianMetric I M)
    {e : M → F} (he : ContMDiff I 𝓘(ℝ, F) ∞ e)
    {r : F → M} {U : TopologicalSpace.Opens F}
    (hr : ContMDiffOn 𝓘(ℝ, F) I ∞ r U)
    (hEU : range e ⊆ U) (hleft : ∀ p, r (e p) = p) :
    hasVanishingSecondFundamentalFormAlongCurves g (retractionMetric g he hr)
      (fun p : M => (⟨e p, hEU (mem_range_self p)⟩ : U)) := by
  let f : M → U := fun p => ⟨e p, hEU (mem_range_self p)⟩
  let G : U → M × F := fun x => retractionGraph e r x
  have hf : ContMDiff I 𝓘(ℝ, F) ∞ f :=
    (ContMDiff.subtypeVal_comp_iff U f).mp he
  have hG := contMDiff_retractionGraph he hr
  have hcomp : G ∘ f = (fun p : M => (p, (0 : F))) := by
    funext p
    change (r (e p), e p - e (r (e p))) = (p, 0)
    rw [hleft p, sub_self]
  apply hasVanishingSecondFundamentalFormAlongCurves_of_comp_of_inner_map
    (g₃ := g.prod (euclideanMetric (E := F))) hG (fun _ _ _ => rfl) hf
  rw [hcomp]
  exact hasVanishingSecondFundamentalFormAlongCurves_prod_left g euclideanMetric 0

end DifferentialGeometry.Geometry.Riemannian
end
end
-- ====== end DifferentialGeometry/Geometry/Submanifold/SecondFundamentalForm/Retraction.lean ======

-- ====== begin DifferentialGeometry/Geometry/Metric/Family/Retraction.lean ======
section


noncomputable section

open scoped Manifold ContDiff

namespace DifferentialGeometry.Geometry.Curvature

open DifferentialGeometry.Geometry.Riemannian

variable {E F H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ F]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

theorem metricFamilySmoothOn_retractionMetric
    {D : RealTimeInterval}
    (g : ℝ → SmoothRiemannianMetric I M)
    (hg : MetricFamilySmoothOn (I := I) (M := M) D g)
    {e : M → F} (he : ContMDiff I 𝓘(ℝ, F) ∞ e)
    {r : F → M} {U : TopologicalSpace.Opens F}
    (hr : ContMDiffOn 𝓘(ℝ, F) I ∞ r U) :
    MetricFamilySmoothOn (I := 𝓘(ℝ, F)) (M := U) D
      (fun t => retractionMetric (g t) he hr) := by
  let hE : ℝ → SmoothRiemannianMetric 𝓘(ℝ, F) F :=
    fun _ => euclideanMetric (E := F)
  have hh : MetricFamilySmoothOn (I := 𝓘(ℝ, F)) (M := F) D hE := by
    simpa [hE, stationaryMetricFamily] using
      (metricFamilySmoothOn_stationary (I := 𝓘(ℝ, F)) (M := F)
        (euclideanMetric (E := F)) D)
  have hp : MetricFamilySmoothOn (I := I.prod 𝓘(ℝ, F)) (M := M × F) D
      (fun t => (g t).prod (euclideanMetric (E := F))) :=
    MetricFamilySmoothOn.prod hg hh
  have hpull := hp.of_pullback
      (fun t => retractionMetric (g t) he hr)
      (fun x : U => retractionGraph e r x)
      (contMDiff_retractionGraph he hr)
      (by
        intro t x v w
        rfl)
  exact hpull

theorem exists_metricFamilySmoothOn_totally_geodesic_extension [I.Boundaryless] [CompactSpace M] [Nonempty M]
    {D : RealTimeInterval} (g : ℝ → SmoothRiemannianMetric I M)
    (hg : MetricFamilySmoothOn (I := I) (M := M) D g)
    {e : M → F} (he : ContMDiff I 𝓘(ℝ, F) ∞ e)
    (hemb : _root_.Topology.IsEmbedding e)
    (hi : ∀ p, Function.Injective (mfderiv I 𝓘(ℝ, F) e p)) :
    ∃ (U : TopologicalSpace.Opens F) (hEU : Set.range e ⊆ U)
      (G : ℝ → SmoothRiemannianMetric 𝓘(ℝ, F) U),
      MetricFamilySmoothOn (I := 𝓘(ℝ, F)) (M := U) D G ∧
      (∀ (t : ℝ) (p : M) (v w : TangentSpace I p),
        (G t).inner ⟨e p, hEU (Set.mem_range_self p)⟩
          (mfderiv I 𝓘(ℝ, F) e p v) (mfderiv I 𝓘(ℝ, F) e p w) = (g t).inner p v w) ∧
      ∀ t, hasVanishingSecondFundamentalFormAlongCurves (g t) (G t)
        (fun p : M => (⟨e p, hEU (Set.mem_range_self p)⟩ : U)) := by
  obtain ⟨r, V, hV, heV, hr, hleft⟩ :=
    DifferentialGeometry.Geometry.exists_smooth_neighborhood_retraction he hemb hi
  let U : TopologicalSpace.Opens F := ⟨V, hV⟩
  have hrU : ContMDiffOn 𝓘(ℝ, F) I ∞ r U := hr
  refine ⟨U, heV, fun t => retractionMetric (g t) he hrU,
    metricFamilySmoothOn_retractionMetric g hg he hrU, ?_, ?_⟩
  · intro t p v w
    exact retractionMetric_inner_map (g t) he hrU heV hleft p v w
  · intro t
    exact hasVanishingSecondFundamentalFormAlongCurves_retractionMetric
      (g t) he hrU heV hleft

theorem exists_metricFamilySmoothOn_extension [I.Boundaryless] [CompactSpace M] [Nonempty M]
    {D : RealTimeInterval} (g : ℝ → SmoothRiemannianMetric I M)
    (hg : MetricFamilySmoothOn (I := I) (M := M) D g)
    {e : M → F} (he : ContMDiff I 𝓘(ℝ, F) ∞ e)
    (hemb : _root_.Topology.IsEmbedding e)
    (hi : ∀ p, Function.Injective (mfderiv I 𝓘(ℝ, F) e p)) :
    ∃ (U : TopologicalSpace.Opens F) (hEU : Set.range e ⊆ U)
      (G : ℝ → SmoothRiemannianMetric 𝓘(ℝ, F) U),
      MetricFamilySmoothOn (I := 𝓘(ℝ, F)) (M := U) D G ∧
      ∀ (t : ℝ) (p : M) (v w : TangentSpace I p),
        (G t).inner ⟨e p, hEU (Set.mem_range_self p)⟩
          (mfderiv I 𝓘(ℝ, F) e p v) (mfderiv I 𝓘(ℝ, F) e p w) = (g t).inner p v w := by
  obtain ⟨U, hEU, G, hG, hinner, _⟩ :=
    exists_metricFamilySmoothOn_totally_geodesic_extension g hg he hemb hi
  exact ⟨U, hEU, G, hG, hinner⟩

end DifferentialGeometry.Geometry.Curvature
end
end
-- ====== end DifferentialGeometry/Geometry/Metric/Family/Retraction.lean ======
