-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Analysis/Integration/WeightedLaplacian.lean, DifferentialGeometry/Geometry/Metric/Sphere/TwoDimensionalQuotient.lean, DifferentialGeometry/Geometry/Metric/RicciSoliton/Anisotropy.lean, DifferentialGeometry/Geometry/Metric/RicciSoliton/CompactAnisotropy.lean, DifferentialGeometry/Geometry/Metric/RicciSoliton/PositiveRoundness.lean, DifferentialGeometry/Geometry/Metric/RicciSoliton/PositiveModelCover.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Analysis.Integration.DivergenceTheorem.Green.Identities
import Submission.DG.Geometry.Operator.WeightedLaplacian
import Submission.DG.Geometry.Metric.Sphere.FreeOrthogonalAction
import Submission.DG.Geometry.Metric.Sphere.Quotient.PositiveSpaceForm
import Submission.DG.Geometry.Metric.Sphere.Quotient.Descent
import Submission.DG.Topology.ProjectiveSpace.Real
import Submission.DG.Geometry.Curvature.Bochner.Scalar.Basic
import Submission.DG.Geometry.Curvature.DimensionThree.RicciReaction
import Submission.DG.Geometry.Metric.RicciSoliton.WeightedRicci
import Submission.DG.Geometry.Metric.TensorInner.Tensor0S.Calculus.CovariantDerivative
import Submission.DG.Geometry.Metric.RicciSoliton.Normalized
import Submission.DG.Geometry.Metric.RicciSoliton.ModelCoverRoundTwoSphere
import Submission.DG.Geometry.Metric.RicciSoliton.Models
import Submission.DG.Geometry.Metric.RicciSoliton.SurfaceIdentities

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Analysis/Integration/WeightedLaplacian.lean ======
section


set_option autoImplicit false

noncomputable section

open Bundle Manifold Set MeasureTheory
open scoped Manifold ContDiff

namespace DifferentialGeometry.Integral.DivergenceTheorem

open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Integral.Measure

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
  [FiniteDimensional Real E]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [SigmaCompactSpace M] [T2Space M] [I.Boundaryless]

omit [FiniteDimensional Real E] [SigmaCompactSpace M] [T2Space M]
    [I.Boundaryless] in
private theorem tangentSectionAction_exp_neg
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (f : C^∞⟮I, M; Real⟯) (x : M) :
    tangentSectionAction (I := I) X (fun y : M => Real.exp (-f y)) x =
      -Real.exp (-f x) * tangentSectionAction (I := I) X f x := by
  have hmf := mfderiv_exp_neg_toLinearMap (I := I) (f := (f : M → Real))
    (f.contMDiff.mdifferentiableAt (by simp) :
      MDifferentiableAt I (modelWithCornersSelf Real Real) (f : M → Real) x)
  unfold tangentSectionAction
  have happly := congrArg
    (fun L : TangentSpace I x →ₗ[Real] Real => L (X x)) hmf
  change
    (show Real from mfderiv I (modelWithCornersSelf Real Real)
      (fun y : M => Real.exp (-f y)) x (X x)) =
      -Real.exp (-f x) *
        (show Real from mfderiv I (modelWithCornersSelf Real Real) f x (X x)) at happly
  exact happly

theorem integral_mul_weightedLaplacian_eq_neg_integral_inner_grad
    (g : SmoothRiemannianMetric I M) (f u v : C^∞⟮I, M; Real⟯)
    (hv : HasCompactSupport v) :
    ∫ x, u x * weightedLaplacian (I := I) g f v x * Real.exp (-f x)
        ∂(riemannianVolumeMeasure (I := I) (M := M) g) =
      -∫ x, g.inner x (gradFun (I := I) g u x) (gradFun (I := I) g v x) *
          Real.exp (-f x) ∂(riemannianVolumeMeasure (I := I) (M := M) g) := by
  classical
  let e : M → Real := fun x => Real.exp (-f x)
  have he : ContMDiff I (modelWithCornersSelf Real Real) ∞ e := by
    exact Real.contDiff_exp.contMDiff.comp f.contMDiff.neg
  let V : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯ := gradG (I := I) g v
  have hV : HasCompactSupport V := hasCompactSupport_grad_g (I := I) g v hv
  let q : M → Real := fun x => e x * u x
  have hq : ContMDiff I (modelWithCornersSelf Real Real) ∞ q := he.mul u.contMDiff
  let X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯ :=
    smoothSmul (I := I) q hq V
  have hX : HasCompactSupport X := by
    have hsupp : Function.support (X : ∀ x, TangentSpace I x) ⊆
        Function.support (V : ∀ x, TangentSpace I x) := by
      intro x hx
      by_contra hVx
      have hVzero : V x = 0 := Function.notMem_support.mp hVx
      have hXzero : (X : ∀ x, TangentSpace I x) x = (0 : TangentSpace I x) := by
        change q x • V x = (0 : TangentSpace I x)
        rw [hVzero]
        exact smul_zero _
      exact hx hXzero
    refine HasCompactSupport.of_support_subset_isCompact (hV : IsCompact (tsupport V)) ?_
    exact hsupp.trans (subset_tsupport _)
  have hdiv (x : M) :
      divergenceG (I := I) g X x =
        Real.exp (-f x) *
          (u x * weightedLaplacian (I := I) g f v x +
            g.inner x (gradFun (I := I) g u x) (gradFun (I := I) g v x)) := by
    rw [show X = smoothSmul (I := I) q hq V by rfl,
      divergence_g_smoothSmul (I := I) g q hq V x]
    dsimp only [q]
    change e x * u x * divergenceG (I := I) g V x +
        tangentSectionAction (I := I) V (e * (u : M → Real)) x = _
    rw [
      tangentSectionAction_mul (I := I) V he u.contMDiff x,
      tangentSectionAction_exp_neg (I := I) V f x,
      tangentSectionAction_eq_inner_grad_g (I := I) g f V x,
      tangentSectionAction_eq_inner_grad_g (I := I) g u V x]
    simp only [V, grad_g_apply, weightedLaplacian_apply]
    dsimp only [q, e]
    rw [← Δ_g_def (I := I) g v x]
    rw [g.symm x (gradFun (I := I) g v x) (gradFun (I := I) g f x),
      g.symm x (gradFun (I := I) g v x) (gradFun (I := I) g u x)]
    ring
  have hzero := integral_divergence_eq_zero_of_hasCompactSupport (I := I) g X hX
  have hzero' :
      ∫ x, Real.exp (-f x) *
          (u x * weightedLaplacian (I := I) g f v x +
            g.inner x (gradFun (I := I) g u x) (gradFun (I := I) g v x))
        ∂(riemannianVolumeMeasure (I := I) (M := M) g) = 0 := by
    rw [← hzero]
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun x => (hdiv x).symm
  have hdivV : HasCompactSupport (divergenceG (I := I) g V) :=
    hasCompactSupport_divergence_g (I := I) g hV
  have hactF : HasCompactSupport (tangentSectionAction (I := I) V f) :=
    hasCompactSupport_tangentSectionAction (I := I) hV f
  have hactU : HasCompactSupport (tangentSectionAction (I := I) V u) :=
    hasCompactSupport_tangentSectionAction (I := I) hV u
  have hw : HasCompactSupport (fun x : M =>
      u x * (divergenceG (I := I) g V x - tangentSectionAction (I := I) V f x) * e x) :=
    ((hdivV.sub hactF).mul_left).mul_right
  have hi : HasCompactSupport (fun x : M =>
      tangentSectionAction (I := I) V u x * e x) := hactU.mul_right
  have hwcont : Continuous (fun x : M =>
      u x * (divergenceG (I := I) g V x - tangentSectionAction (I := I) V f x) * e x) :=
    (u.contMDiff.continuous.mul
      ((divergence_g_contMDiff (I := I) g V).continuous.sub
        (tangentSectionAction_contMDiff (I := I) V f.contMDiff).continuous)).mul he.continuous
  have hicont : Continuous (fun x : M =>
      tangentSectionAction (I := I) V u x * e x) :=
    (tangentSectionAction_contMDiff (I := I) V u.contMDiff).continuous.mul he.continuous
  have hwint : Integrable (fun x : M =>
      u x * (divergenceG (I := I) g V x - tangentSectionAction (I := I) V f x) * e x)
      (riemannianVolumeMeasure (I := I) (M := M) g) :=
    Continuous.integrable_of_hasCompactSupport_riemannianVolumeMeasure
      (I := I) g hwcont hw
  have hiint : Integrable (fun x : M => tangentSectionAction (I := I) V u x * e x)
      (riemannianVolumeMeasure (I := I) (M := M) g) :=
    Continuous.integrable_of_hasCompactSupport_riemannianVolumeMeasure
      (I := I) g hicont hi
  have hsplit :
      ∫ x, Real.exp (-f x) *
          (u x * weightedLaplacian (I := I) g f v x +
            g.inner x (gradFun (I := I) g u x) (gradFun (I := I) g v x))
        ∂(riemannianVolumeMeasure (I := I) (M := M) g) =
      (∫ x, u x * weightedLaplacian (I := I) g f v x * Real.exp (-f x)
        ∂(riemannianVolumeMeasure (I := I) (M := M) g)) +
      ∫ x, g.inner x (gradFun (I := I) g u x) (gradFun (I := I) g v x) *
        Real.exp (-f x) ∂(riemannianVolumeMeasure (I := I) (M := M) g) := by
    have hwEq (x : M) :
        u x * weightedLaplacian (I := I) g f v x * Real.exp (-f x) =
          u x * (divergenceG (I := I) g V x -
            tangentSectionAction (I := I) V f x) * e x := by
      rw [weightedLaplacian_apply,
        tangentSectionAction_eq_inner_grad_g (I := I) g f V x]
      simp only [V, grad_g_apply, e]
      rw [← Δ_g_def (I := I) g v x]
      rw [g.symm x (gradFun (I := I) g v x) (gradFun (I := I) g f x)]
    have hiEq (x : M) :
        g.inner x (gradFun (I := I) g u x) (gradFun (I := I) g v x) *
            Real.exp (-f x) =
          tangentSectionAction (I := I) V u x * e x := by
      rw [tangentSectionAction_eq_inner_grad_g (I := I) g u V x]
      simp only [V, grad_g_apply, e]
      rw [g.symm x (gradFun (I := I) g v x) (gradFun (I := I) g u x)]
    calc
      _ = ∫ x,
          (u x * (divergenceG (I := I) g V x - tangentSectionAction (I := I) V f x) * e x +
            tangentSectionAction (I := I) V u x * e x)
          ∂(riemannianVolumeMeasure (I := I) (M := M) g) := by
            apply integral_congr_ae
            refine Filter.Eventually.of_forall ?_
            intro x
            change Real.exp (-f x) *
                (u x * weightedLaplacian (I := I) g f v x +
                  g.inner x (gradFun (I := I) g u x) (gradFun (I := I) g v x)) = _
            calc
              _ = u x * weightedLaplacian (I := I) g f v x * Real.exp (-f x) +
                  g.inner x (gradFun (I := I) g u x) (gradFun (I := I) g v x) *
                    Real.exp (-f x) := by ring
              _ = _ := by rw [hwEq x, hiEq x]
      _ = (∫ x, u x * (divergenceG (I := I) g V x -
              tangentSectionAction (I := I) V f x) * e x
            ∂(riemannianVolumeMeasure (I := I) (M := M) g)) +
          ∫ x, tangentSectionAction (I := I) V u x * e x
            ∂(riemannianVolumeMeasure (I := I) (M := M) g) :=
        integral_add hwint hiint
      _ = _ := by
        congr 1
        · apply integral_congr_ae
          exact Filter.Eventually.of_forall fun x => (hwEq x).symm
        · apply integral_congr_ae
          exact Filter.Eventually.of_forall fun x => (hiEq x).symm
  rw [hsplit] at hzero'
  linarith

theorem integral_mul_weightedLaplacian_comm
    (g : SmoothRiemannianMetric I M) (f u v : C^∞⟮I, M; Real⟯)
    (hu : HasCompactSupport u) (hv : HasCompactSupport v) :
    ∫ x, u x * weightedLaplacian (I := I) g f v x * Real.exp (-f x)
        ∂(riemannianVolumeMeasure (I := I) (M := M) g) =
      ∫ x, v x * weightedLaplacian (I := I) g f u x * Real.exp (-f x)
        ∂(riemannianVolumeMeasure (I := I) (M := M) g) := by
  rw [integral_mul_weightedLaplacian_eq_neg_integral_inner_grad (I := I) g f u v hv,
    integral_mul_weightedLaplacian_eq_neg_integral_inner_grad (I := I) g f v u hu]
  apply congrArg Neg.neg
  apply integral_congr_ae
  refine Filter.Eventually.of_forall ?_
  intro x
  change g.inner x (gradFun (I := I) g u x) (gradFun (I := I) g v x) *
      Real.exp (-f x) =
    g.inner x (gradFun (I := I) g v x) (gradFun (I := I) g u x) *
      Real.exp (-f x)
  rw [g.symm x]

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

theorem integral_mul_weightedLaplacian_add_inner_grad_eq_zero_of_compact
    [CompactSpace M]
    (g : SmoothRiemannianMetric I M) (f u v : C^∞⟮I, M; Real⟯) :
    ∫ x, (u x * weightedLaplacian (I := I) g f v x +
          g.inner x (gradFun (I := I) g u x) (gradFun (I := I) g v x)) *
        Real.exp (-f x) ∂(riemannianVolumeMeasure (I := I) (M := M) g) = 0 := by
  let V : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯ := gradG (I := I) g v
  have hweighted : ContMDiff I 𝓘(Real, Real) ∞
      (weightedLaplacian (I := I) g f v) :=
    weightedLaplacian_contMDiff (I := I) g f v
  have hinner : ContMDiff I 𝓘(Real, Real) ∞
      (fun x : M =>
        g.inner x (gradFun (I := I) g u x) (gradFun (I := I) g v x)) := by
    have hact := tangentSectionAction_contMDiff (I := I) V u.contMDiff
    have heq : (fun x : M =>
        g.inner x (gradFun (I := I) g u x) (gradFun (I := I) g v x)) =
        tangentSectionAction (I := I) V u := by
      funext x
      rw [tangentSectionAction_eq_inner_grad_g (I := I) g u V x]
      simp only [V, grad_g_apply]
      exact g.symm x _ _
    rw [heq]
    exact hact
  let p : M → Real := fun x =>
    u x * weightedLaplacian (I := I) g f v x * Real.exp (-f x)
  let q : M → Real := fun x =>
    g.inner x (gradFun (I := I) g u x) (gradFun (I := I) g v x) *
      Real.exp (-f x)
  have hpcont : Continuous p :=
    (u.contMDiff.continuous.mul hweighted.continuous).mul
      (Real.continuous_exp.comp f.contMDiff.continuous.neg)
  have hqcont : Continuous q :=
    hinner.continuous.mul
      (Real.continuous_exp.comp f.contMDiff.continuous.neg)
  have hpint : Integrable p (riemannianVolumeMeasure (I := I) (M := M) g) :=
    DifferentialGeometry.Integral.DivergenceTheorem.Continuous.integrable_of_hasCompactSupport_riemannianVolumeMeasure
      (I := I) g hpcont (HasCompactSupport.of_compactSpace _)
  have hqint : Integrable q (riemannianVolumeMeasure (I := I) (M := M) g) :=
    DifferentialGeometry.Integral.DivergenceTheorem.Continuous.integrable_of_hasCompactSupport_riemannianVolumeMeasure
      (I := I) g hqcont (HasCompactSupport.of_compactSpace _)
  have hibp := integral_mul_weightedLaplacian_eq_neg_integral_inner_grad
    (I := I) (M := M) g f u v (HasCompactSupport.of_compactSpace _)
  rw [show (fun x : M =>
      (u x * weightedLaplacian (I := I) g f v x +
          g.inner x (gradFun (I := I) g u x) (gradFun (I := I) g v x)) *
        Real.exp (-f x)) = fun x : M => p x + q x by
    funext x
    dsimp [p, q]
    ring]
  rw [integral_add hpint hqint]
  change (∫ x, u x * weightedLaplacian (I := I) g f v x * Real.exp (-f x)
        ∂(riemannianVolumeMeasure (I := I) (M := M) g)) +
      ∫ x, g.inner x (gradFun (I := I) g u x) (gradFun (I := I) g v x) *
        Real.exp (-f x) ∂(riemannianVolumeMeasure (I := I) (M := M) g) = 0
  rw [hibp]
  ring

end DifferentialGeometry.Integral.DivergenceTheorem
end
end
-- ====== end DifferentialGeometry/Analysis/Integration/WeightedLaplacian.lean ======

-- ====== begin DifferentialGeometry/Geometry/Metric/Sphere/TwoDimensionalQuotient.lean ======
section


set_option autoImplicit false

noncomputable section

open Bundle Metric
open scoped ContDiff Manifold

namespace DifferentialGeometry.Geometry

open Curvature

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
variable [Fact (Module.finrank ℝ E = 2 + 1)]

private instance euclideanThreeFinrankFact :
    Fact (Module.finrank ℝ
      (EuclideanSpace ℝ (Fin 3)) = 2 + 1) :=
  ⟨by norm_num [finrank_euclideanSpace_fin]⟩

private theorem RoundSphereQuotient.proj_injective_or_antipodal_fibers
    (D : RoundSphereQuotient E 2) :
    Function.Injective D.proj ∨
      ∀ x y : sphere (0 : E) 1,
        D.proj x = D.proj y ↔ x = y ∨ x = -y := by
  classical
  by_cases hneg : ∃ gamma : D.Γ,
      D.ρ gamma = LinearIsometryEquiv.neg ℝ
  · right
    intro x y
    constructor
    · intro hxy
      obtain ⟨gamma, hgamma⟩ := D.proj_eq_imp x y hxy
      rcases orth_rep_apply_eq_one_or_neg_of_free_sphere_action
          D.ρ D.action_free gamma with hone | hminus
      · left
        apply Subtype.ext
        have h := congrArg Subtype.val hgamma
        simpa [hone] using h
      · right
        apply Subtype.ext
        have h := congrArg Subtype.val hgamma
        have h' := congrArg Neg.neg h
        simpa [hminus] using h'
    · rintro (hxy | hxy)
      · exact congrArg D.proj hxy
      · obtain ⟨gamma, hgamma⟩ := hneg
        have hsmul := D.proj_smul gamma y
        rw [hgamma] at hsmul
        have hnegY :
            sphereDiffeo (n := 2) (LinearIsometryEquiv.neg ℝ) y = -y := by
          apply Subtype.ext
          rfl
        rw [hnegY] at hsmul
        rw [hxy]
        exact hsmul
  · left
    intro x y hxy
    obtain ⟨gamma, hgamma⟩ := D.proj_eq_imp x y hxy
    rcases orth_rep_apply_eq_one_or_neg_of_free_sphere_action
        D.ρ D.action_free gamma with hone | hminus
    · apply Subtype.ext
      have h := congrArg Subtype.val hgamma
      simpa [hone] using h
    · exact (hneg ⟨gamma, hminus⟩).elim

theorem RoundSphereQuotient.proj_fiber_dichotomy
    (D : RoundSphereQuotient E 2) :
    (Function.Injective D.proj ∧
      ¬ ∀ x y : sphere (0 : E) 1,
        D.proj x = D.proj y ↔ x = y ∨ x = -y) ∨
    (¬ Function.Injective D.proj ∧
      ∀ x y : sphere (0 : E) 1,
        D.proj x = D.proj y ↔ x = y ∨ x = -y) := by
  classical
  have hinjNot : Function.Injective D.proj →
      ¬ ∀ x y : sphere (0 : E) 1,
        D.proj x = D.proj y ↔ x = y ∨ x = -y := by
    intro hinj hanti
    have hfinrank : 0 < Module.finrank ℝ E := by
      rw [show Module.finrank ℝ E = 2 + 1 from Fact.out]
      norm_num
    let : Nontrivial E := Module.nontrivial_of_finrank_pos hfinrank
    let x : sphere (0 : E) 1 :=
      Classical.choice
        (NormedSpace.sphere_nonempty_rclike ℝ
          (E := E) (r := (1 : ℝ)) zero_le_one)
    have hproj : D.proj x = D.proj (-x) :=
      (hanti x (-x)).mpr (Or.inr (by simp))
    exact ne_neg_of_mem_unit_sphere ℝ x (hinj hproj)
  rcases D.proj_injective_or_antipodal_fibers with hinj | hanti
  · exact Or.inl ⟨hinj, hinjNot hinj⟩
  · exact Or.inr ⟨fun hinj => hinjNot hinj hanti, hanti⟩

noncomputable def RoundSphereQuotient.sphereHomeomorph
    (D : RoundSphereQuotient E 2)
    (hinj : Function.Injective D.proj) :
    sphere (0 : E) 1 ≃ₜ D.Q :=
  Continuous.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective D.proj ⟨hinj, D.proj_surjective⟩)
    D.proj_smooth.continuous

theorem RoundSphereQuotient.sphereHomeomorph_apply
    (D : RoundSphereQuotient E 2)
    (hinj : Function.Injective D.proj) (x : sphere (0 : E) 1) :
    D.sphereHomeomorph hinj x = D.proj x :=
  rfl

private theorem RoundSphereQuotient.proj_respects_antipodal
    (D : RoundSphereQuotient E 2)
    (hanti : ∀ x y : sphere (0 : E) 1,
      D.proj x = D.proj y ↔ x = y ∨ x = -y)
    (x y : sphere (0 : E) 1)
    (hxy : MulAction.orbitRel
      (realProjectiveSpaceAntipodalGroup E) _ x y) :
    D.proj x = D.proj y := by
  rcases hxy with ⟨psi, rfl⟩
  rcases realProjectiveSpaceAntipodalGroup_smul_eq_self_or_neg psi y with
    hself | hneg
  · exact (hanti (psi • y) y).mpr (Or.inl hself)
  · exact (hanti (psi • y) y).mpr (Or.inr hneg)

private def RoundSphereQuotient.realProjectiveSpaceToQuotient
    (D : RoundSphereQuotient E 2)
    (hanti : ∀ x y : sphere (0 : E) 1,
      D.proj x = D.proj y ↔ x = y ∨ x = -y) :
    RealProjectiveSpace E → D.Q :=
  Quotient.lift D.proj (D.proj_respects_antipodal hanti)

private theorem RoundSphereQuotient.realProjectiveSpaceToQuotient_apply
    (D : RoundSphereQuotient E 2)
    (hanti : ∀ x y : sphere (0 : E) 1,
      D.proj x = D.proj y ↔ x = y ∨ x = -y)
    (x : sphere (0 : E) 1) :
    D.realProjectiveSpaceToQuotient hanti
        (realProjectiveSpaceQuotientMap x) = D.proj x :=
  rfl

private theorem RoundSphereQuotient.realProjectiveSpaceToQuotient_continuous
    (D : RoundSphereQuotient E 2)
    (hanti : ∀ x y : sphere (0 : E) 1,
      D.proj x = D.proj y ↔ x = y ∨ x = -y) :
    Continuous (D.realProjectiveSpaceToQuotient hanti) :=
  D.proj_smooth.continuous.quotient_lift
    (D.proj_respects_antipodal hanti)

noncomputable def RoundSphereQuotient.realProjectiveSpaceHomeomorph
    (D : RoundSphereQuotient E 2)
    (hanti : ∀ x y : sphere (0 : E) 1,
      D.proj x = D.proj y ↔ x = y ∨ x = -y) :
    RealProjectiveSpace E ≃ₜ D.Q := by
  let F := D.realProjectiveSpaceToQuotient hanti
  have hsurj : Function.Surjective F := by
    intro q
    obtain ⟨x, hx⟩ := D.proj_surjective q
    exact ⟨realProjectiveSpaceQuotientMap x, hx⟩
  have hinj : Function.Injective F := by
    intro q r hqr
    induction q using Quotient.inductionOn with
    | _ x =>
      induction r using Quotient.inductionOn with
      | _ y =>
        change D.proj x = D.proj y at hqr
        change realProjectiveSpaceQuotientMap x =
          realProjectiveSpaceQuotientMap y
        apply realProjectiveSpaceQuotientMap_eq_iff.mpr
        rcases (hanti x y).mp hqr with hxy | hxy
        · exact Or.inl hxy
        · exact Or.inr (congrArg Subtype.val hxy)
  exact Continuous.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective F ⟨hinj, hsurj⟩)
    (D.realProjectiveSpaceToQuotient_continuous hanti)

theorem RoundSphereQuotient.realProjectiveSpaceHomeomorph_apply
    (D : RoundSphereQuotient E 2)
    (hanti : ∀ x y : sphere (0 : E) 1,
      D.proj x = D.proj y ↔ x = y ∨ x = -y)
    (x : sphere (0 : E) 1) :
    D.realProjectiveSpaceHomeomorph hanti
        (realProjectiveSpaceQuotientMap x) = D.proj x :=
  rfl

theorem RoundSphereQuotient.homeomorphic_sphere_or_real_projective_space
    (D : RoundSphereQuotient E 2) :
    (∃ e : sphere (0 : E) 1 ≃ₜ D.Q,
      ∀ x, e x = D.proj x) ∨
    (∃ e : RealProjectiveSpace E ≃ₜ D.Q,
      ∀ x, e (realProjectiveSpaceQuotientMap x) = D.proj x) := by
  rcases D.proj_fiber_dichotomy with htriv | hanti
  · exact Or.inl ⟨D.sphereHomeomorph htriv.1,
      D.sphereHomeomorph_apply htriv.1⟩
  · exact Or.inr ⟨D.realProjectiveSpaceHomeomorph hanti.2,
      D.realProjectiveSpaceHomeomorph_apply hanti.2⟩

theorem RoundSphereQuotient.homeomorphic_two_sphere_or_real_projective_plane
    (D : RoundSphereQuotient
      (EuclideanSpace ℝ (Fin 3)) 2) :
    (∃ e : sphere
        (0 : EuclideanSpace ℝ (Fin 3)) 1 ≃ₜ D.Q,
      ∀ x, e x = D.proj x) ∨
    (∃ e : RealProjectivePlane ≃ₜ D.Q,
      ∀ x, e (realProjectivePlaneQuotientMap x) = D.proj x) := by
  rcases D.homeomorphic_sphere_or_real_projective_space with hsphere | hprojective
  · exact Or.inl hsphere
  · right
    obtain ⟨e, he⟩ := hprojective
    exact ⟨e, fun x => by
      simpa only [realProjectivePlaneQuotientMap] using he x⟩

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace Real F]
  [FiniteDimensional Real F]
variable {G : Type*} [TopologicalSpace G]
variable {J : ModelWithCorners Real F G}
variable {N : Type*} [TopologicalSpace N] [ChartedSpace G N] [IsManifold J ∞ N]
variable [SigmaCompactSpace N] [T2Space N]

theorem homeomorphic_two_sphere_or_real_projective_plane_of_constant_positive_sectional_curvature
    (hcompact : CompactSpace N) (hconn : ConnectedSpace N)
    (hbdry : J.Boundaryless) (hdim : Module.finrank Real F = 2)
    (g : SmoothRiemannianMetric J N) (c : Real) (hc : 0 < c)
    (hsec : ∀ x : N, ∀ v w : TangentSpace J x,
      metricRm04StandardAt (I := J) (M := N) g x v w w v =
        c * (g.inner x v v * g.inner x w w -
          g.inner x v w * g.inner x v w)) :
    Nonempty (sphere
        (0 : EuclideanSpace Real (Fin 3)) 1 ≃ₜ N) ∨
      Nonempty (RealProjectivePlane ≃ₜ N) := by
  let q := roundSphereQuotientOfConstantPositiveSectionalCurvature
    (I := J) (M := N) (n := 2) (by omega)
    hcompact hconn hbdry hdim g c hc hsec
  rcases q.1.homeomorphic_two_sphere_or_real_projective_plane with hsphere | hprojective
  · left
    obtain ⟨e, _he⟩ := hsphere
    exact ⟨e.trans q.2.symm.toHomeomorph⟩
  · right
    obtain ⟨e, _he⟩ := hprojective
    exact ⟨e.trans q.2.symm.toHomeomorph⟩

end DifferentialGeometry.Geometry
end
end
-- ====== end DifferentialGeometry/Geometry/Metric/Sphere/TwoDimensionalQuotient.lean ======

-- ====== begin DifferentialGeometry/Geometry/Metric/RicciSoliton/Anisotropy.lean ======
section


set_option autoImplicit false

noncomputable section

open Bundle Manifold Set
open scoped Manifold ContDiff BigOperators

namespace DifferentialGeometry.Geometry

open Connection Curvature Operator
open DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Tensor.RSTensor

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
  [FiniteDimensional Real E] [NeZero (Module.finrank Real E)]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [SigmaCompactSpace M] [T2Space M] [I.Boundaryless]

omit [FiniteDimensional Real E] [NeZero (Module.finrank Real E)]
    [SigmaCompactSpace M] [T2Space M] [I.Boundaryless] [IsManifold I ∞ M] in
private theorem contMDiff_rpow_of_pos
    {u : C^∞⟮I, M; Real⟯} {p : Real} (hpos : ∀ y : M, 0 < u y) :
    ContMDiff I 𝓘(Real, Real) ∞ (fun y : M => u y ^ p) := by
  intro y
  exact (Real.contDiffAt_rpow_const_of_ne (p := p) (hpos y).ne').comp_contMDiffAt
    u.contMDiff.contMDiffAt

noncomputable def ricciNormSqScalarRatio
    (g : SmoothRiemannianMetric I M)
    (hscalar : ∀ y : M, 0 < metricScalarAt (I := I) g y) :
    C^∞⟮I, M; Real⟯ :=
  let Ric := metricRicci (I := I) (M := M) g
  let R : C^∞⟮I, M; Real⟯ :=
    ⟨fun y : M => metricScalarAt (I := I) g y,
      metricScalar_smooth (I := I) (M := M) g⟩
  ⟨fun y : M => normSq0S (I := I) g y 2 (Ric y) * R y ^ (-2 : Real),
    (normSq0S_smooth (I := I) g Ric).mul
      (contMDiff_rpow_of_pos (I := I) hscalar)⟩

noncomputable def ricciAnisotropy
    (g : SmoothRiemannianMetric I M)
    (hscalar : ∀ y : M, 0 < metricScalarAt (I := I) g y) :
    C^∞⟮I, M; Real⟯ :=
  ricciNormSqScalarRatio (I := I) g hscalar -
    ContMDiffMap.const (Module.finrank Real E : Real)⁻¹

noncomputable def ricciGradientCouplingAt
    (g : SmoothRiemannianMetric I M) (x : M) :
    Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) 3 x :=
  let cov := LeviCivita (I := I) g
  let hcov : CovariantDerivative.ContMDiffCovariantDerivativeLocally cov ∞ := by
    simpa [cov, LeviCivita] using
      (leviCivitaConnectionOfMetric_contMDiffCovariantDerivativeLocally
        (I := I) (M := M) g)
  let Ric := metricRicci (I := I) (M := M) g
  let nablaRic := totalNabla0S (I := I) 2 cov Ric
    (totalNabla0S_regularity (I := I) 2 cov hcov Ric)
  metricScalarAt (I := I) g x • nablaRic x -
    Tensor0SSpace.product
      (differential1FormFun (I := I)
        (fun y : M => metricScalarAt (I := I) g y) x)
      (Ric x)

omit [NeZero (Module.finrank Real E)] [SigmaCompactSpace M] [I.Boundaryless] in
private theorem two_mul_inner_nablaRic_product_dscalar_eq_gradient_inner
    (g : SmoothRiemannianMetric I M) (x : M) :
    let cov := LeviCivita (I := I) g
    let hcov : CovariantDerivative.ContMDiffCovariantDerivativeLocally cov ∞ := by
      simpa [cov, LeviCivita] using
        (leviCivitaConnectionOfMetric_contMDiffCovariantDerivativeLocally
          (I := I) (M := M) g)
    let Ric := metricRicci (I := I) (M := M) g
    let nablaRic := totalNabla0S (I := I) 2 cov Ric
      (totalNabla0S_regularity (I := I) 2 cov hcov Ric)
    let R : C^∞⟮I, M; Real⟯ :=
      ⟨fun y : M => metricScalarAt (I := I) g y,
        metricScalar_smooth (I := I) (M := M) g⟩
    let S : C^∞⟮I, M; Real⟯ :=
      ⟨fun y : M => normSq0S (I := I) g y 2 (Ric y),
        normSq0S_smooth (I := I) g Ric⟩
    2 * inner0S (I := I) g x 3 (nablaRic x)
        (Tensor0SSpace.product
          (differential1FormFun (I := I) R x) (Ric x)) =
      g.inner x (gradFun (I := I) g S x) (gradFun (I := I) g R x) := by
  let cov := LeviCivita (I := I) g
  let hcov : CovariantDerivative.ContMDiffCovariantDerivativeLocally cov ∞ := by
    simpa [cov, LeviCivita] using
      (leviCivitaConnectionOfMetric_contMDiffCovariantDerivativeLocally
        (I := I) (M := M) g)
  let Ric := metricRicci (I := I) (M := M) g
  let nablaRic := totalNabla0S (I := I) 2 cov Ric
    (totalNabla0S_regularity (I := I) 2 cov hcov Ric)
  let R : C^∞⟮I, M; Real⟯ :=
    ⟨fun y : M => metricScalarAt (I := I) g y,
      metricScalar_smooth (I := I) (M := M) g⟩
  let S : C^∞⟮I, M; Real⟯ :=
    ⟨fun y : M => normSq0S (I := I) g y 2 (Ric y),
      normSq0S_smooth (I := I) g Ric⟩
  let duS := duSec (I := I) S S.contMDiff
  let W := gradFun (I := I) g R x
  obtain ⟨mu, basis, hinv, _, _, _⟩ :=
    exists_diagInv_of_equiv (I := I) g g x (C := 1) (by norm_num)
      (by intro v; simp)
  have hcontract :
      inner0S (I := I) g x 3 (nablaRic x)
          (Tensor0SSpace.product
            (differential1FormFun (I := I) R x) (Ric x)) =
        inner0S (I := I) g x 2
          ((tensor0SCurry (I := I) (𝕜 := Real) (M := M) 2 x
            (nablaRic x)) W) (Ric x) := by
    rw [inner0S_three_product_right (I := I) g x basis identityInvMetric hinv]
    rw [cotangentSharp_differential1FormFun_eq_gradientFun,
      Connection.gradient_eq_gradFun]
  have hmc : IsMetricCompatible (I := I) cov g := by
    simpa [cov, LeviCivita] using
      (leviCivitaConnectionOfMetric_isMetricCompatible (I := I) g)
  have hRic : TotalNabla0SRealizes (I := I) 2 cov Ric nablaRic :=
    totalNabla0S_realizes (I := I) 2 cov Ric _
  have hdu : DuFieldRealizes (I := I) S duS :=
    duSec_realizes (I := I) S S.contMDiff
  have hnorm := du_norm0S (I := I) cov g hmc Ric nablaRic hRic duS hdu W
  calc
    2 * inner0S (I := I) g x 3 (nablaRic x)
          (Tensor0SSpace.product
            (differential1FormFun (I := I) R x) (Ric x)) =
        2 * inner0S (I := I) g x 2
          ((tensor0SCurry (I := I) (𝕜 := Real) (M := M) 2 x
            (nablaRic x)) W) (Ric x) := by rw [hcontract]
    _ = duS x (fun _ : Fin 1 => W) := hnorm.symm
    _ = g.inner x (gradFun (I := I) g S x) W := by
      rw [duSec_apply]
      exact differential1FormFun_apply_eq_inner_gradientFun (I := I) g S x W
    _ = g.inner x (gradFun (I := I) g S x)
        (gradFun (I := I) g R x) := rfl

omit [NeZero (Module.finrank Real E)] [SigmaCompactSpace M] in
theorem gradientRicciSoliton_ricci_norm_sq_scalar_ratio_identity
    {g : SmoothRiemannianMetric I M} {f : C^∞⟮I, M; Real⟯} {σ : Real}
    (h : gradientRicciSoliton (I := I) g f σ)
    (hscalar : ∀ y : M, 0 < metricScalarAt (I := I) g y) (x : M) :
    let R : C^∞⟮I, M; Real⟯ :=
      ⟨fun y : M => metricScalarAt (I := I) g y,
        metricScalar_smooth (I := I) (M := M) g⟩
    weightedLaplacian (I := I) g f
          (ricciNormSqScalarRatio (I := I) g hscalar) x +
        2 * R x ^ (-1 : Real) *
          g.inner x (gradFun (I := I) g R x)
            (gradFun (I := I) g
              (ricciNormSqScalarRatio (I := I) g hscalar) x) =
      2 * R x ^ (-4 : Real) *
          normSq0S (I := I) g x 3 (ricciGradientCouplingAt (I := I) g x) +
        4 * R x ^ (-3 : Real) * ricciReactionDefectAt (I := I) g x := by
  let cov := LeviCivita (I := I) g
  let hcov : CovariantDerivative.ContMDiffCovariantDerivativeLocally cov ∞ := by
    simpa [cov, LeviCivita] using
      (leviCivitaConnectionOfMetric_contMDiffCovariantDerivativeLocally
        (I := I) (M := M) g)
  let Ric := metricRicci (I := I) (M := M) g
  let nablaRic := totalNabla0S (I := I) 2 cov Ric
    (totalNabla0S_regularity (I := I) 2 cov hcov Ric)
  let R : C^∞⟮I, M; Real⟯ :=
    ⟨fun y : M => metricScalarAt (I := I) g y,
      metricScalar_smooth (I := I) (M := M) g⟩
  let S : C^∞⟮I, M; Real⟯ :=
    ⟨fun y : M => normSq0S (I := I) g y 2 (Ric y),
      normSq0S_smooth (I := I) g Ric⟩
  let RInvSq : C^∞⟮I, M; Real⟯ :=
    ⟨fun y : M => R y ^ (-2 : Real),
      contMDiff_rpow_of_pos (I := I) hscalar⟩
  let Q : C^∞⟮I, M; Real⟯ := S * RInvSq
  have hRpos : 0 < R x := by
    simpa [R] using hscalar x
  have hSval : S x = normSq0S (I := I) g x 2 (Ric x) := rfl
  have hRInvSqVal : RInvSq x = R x ^ (-2 : Real) := rfl
  have hQ : Q = ricciNormSqScalarRatio (I := I) g hscalar := by
    ext y
    rfl
  rw [← hQ]
  change weightedLaplacian (I := I) g f Q x +
        2 * R x ^ (-1 : Real) *
          g.inner x (gradFun (I := I) g R x) (gradFun (I := I) g Q x) =
      2 * R x ^ (-4 : Real) *
          normSq0S (I := I) g x 3
            (R x • nablaRic x -
              Tensor0SSpace.product
                (differential1FormFun (I := I) R x) (Ric x)) +
        4 * R x ^ (-3 : Real) *
          (S x ^ 2 - R x *
            inner0S (I := I) g x 2
              (curvatureRicciContractionAt (I := I) (M := M) g x) (Ric x))
  have hquot := weightedLaplacian_mul_inv_sq
    (I := I) g f S R hscalar x
  change weightedLaplacian (I := I) g f Q x = _ at hquot
  have hS := gradientRicciSoliton_weightedLaplacian_ricci_norm_sq
    (I := I) (M := M) h x
  have hS' :
      weightedLaplacian (I := I) g f S x =
        2 * σ * S x -
          4 * inner0S (I := I) g x 2
            (curvatureRicciContractionAt (I := I) (M := M) g x) (Ric x) +
          2 * normSq0S (I := I) g x 3 (nablaRic x) := by
    simpa [cov, hcov, Ric, nablaRic, S] using hS
  have hR := gradientRicciSoliton_weightedLaplacian_scalar
    (I := I) h x
  have hR' :
      weightedLaplacian (I := I) g f R x =
        σ * R x - 2 * S x := by
    simpa [R, S, Ric] using hR
  rw [hS', hR'] at hquot
  have hRdiff : MDifferentiableAt I 𝓘(Real, Real) (R : M → Real) x :=
    (R.contMDiff x).mdifferentiableAt (by simp)
  have hSdiff : MDifferentiableAt I 𝓘(Real, Real) (S : M → Real) x :=
    (S.contMDiff x).mdifferentiableAt (by simp)
  have hRInvDiff :
      MDifferentiableAt I 𝓘(Real, Real) (RInvSq : M → Real) x :=
    (RInvSq.contMDiff x).mdifferentiableAt (by simp)
  have hgradInv :
      gradFun (I := I) g RInvSq x =
        (-2 * R x ^ (-3 : Real)) • gradFun (I := I) g R x := by
    change gradientFun (I := I) g (fun y : M => R y ^ (-2 : Real)) x = _
    have hp := gradientFun_rpow (I := I) g (-2 : Real) hRdiff (hscalar x)
    rw [show (-2 : Real) - 1 = -3 by ring] at hp
    simpa only [Connection.gradient_eq_gradFun] using hp
  have hgradQ :
      gradFun (I := I) g Q x =
        S x • gradFun (I := I) g RInvSq x +
          R x ^ (-2 : Real) • gradFun (I := I) g S x := by
    change gradientFun (I := I) g
      (fun y : M => S y * RInvSq y) x = _
    have hmul := gradientFun_mul (I := I) g hSdiff hRInvDiff
    simpa only [Connection.gradient_eq_gradFun, hRInvSqVal] using hmul
  have hinnerSymm :
      g.inner x (gradFun (I := I) g R x) (gradFun (I := I) g S x) =
        g.inner x (gradFun (I := I) g S x) (gradFun (I := I) g R x) :=
    g.symm x _ _
  have hm1m2 :
      R x ^ (-1 : Real) * R x ^ (-2 : Real) = R x ^ (-3 : Real) := by
    rw [← Real.rpow_add hRpos]
    norm_num
  have hm1m3 :
      R x ^ (-1 : Real) * R x ^ (-3 : Real) = R x ^ (-4 : Real) := by
    rw [← Real.rpow_add hRpos]
    norm_num
  have hdrift :
      2 * R x ^ (-1 : Real) *
          g.inner x (gradFun (I := I) g R x) (gradFun (I := I) g Q x) =
        -4 * S x * R x ^ (-4 : Real) *
            g.inner x (gradFun (I := I) g R x) (gradFun (I := I) g R x) +
          2 * R x ^ (-3 : Real) *
            g.inner x (gradFun (I := I) g S x) (gradFun (I := I) g R x) := by
    rw [hgradQ, hgradInv]
    simp only [map_add, map_smul, smul_eq_mul]
    rw [hinnerSymm]
    calc
      2 * R x ^ (-1 : Real) *
          (S x * (-2 * R x ^ (-3 : Real) *
              g.inner x (gradFun (I := I) g R x) (gradFun (I := I) g R x)) +
            R x ^ (-2 : Real) *
              g.inner x (gradFun (I := I) g S x) (gradFun (I := I) g R x)) =
        -4 * S x * (R x ^ (-1 : Real) * R x ^ (-3 : Real)) *
              g.inner x (gradFun (I := I) g R x) (gradFun (I := I) g R x) +
          2 * (R x ^ (-1 : Real) * R x ^ (-2 : Real)) *
              g.inner x (gradFun (I := I) g S x) (gradFun (I := I) g R x) := by
        ring
      _ = _ := by rw [hm1m3, hm1m2]
  obtain ⟨mu, basis, hinv, _, _, _⟩ :=
    exists_diagInv_of_equiv (I := I) g g x (C := 1) (by norm_num)
      (by intro v; simp)
  have hsquareExpansion := normSq0S_smul_sub_product_one_two
    (I := I) g x basis identityInvMetric hinv (R x) (nablaRic x)
      (differential1FormFun (I := I) R x) (Ric x)
  have hmixed := two_mul_inner_nablaRic_product_dscalar_eq_gradient_inner
    (I := I) (M := M) g x
  have hgradNorm :
      inner0S (I := I) g x 1
          (differential1FormFun (I := I) R x)
          (differential1FormFun (I := I) R x) =
        g.inner x (gradFun (I := I) g R x) (gradFun (I := I) g R x) := by
    rw [inner0S_differential1FormFun_pair_eq_grad_inner,
      Connection.gradient_eq_gradFun]
  have hsquare :
      normSq0S (I := I) g x 3
          (R x • nablaRic x -
            Tensor0SSpace.product
              (differential1FormFun (I := I) R x) (Ric x)) =
        R x ^ 2 * normSq0S (I := I) g x 3 (nablaRic x) -
          R x * g.inner x (gradFun (I := I) g S x) (gradFun (I := I) g R x) +
          g.inner x (gradFun (I := I) g R x) (gradFun (I := I) g R x) *
            S x := by
    rw [hsquareExpansion, hgradNorm, hSval]
    rw [show 2 * R x *
        inner0S (I := I) g x 3 (nablaRic x)
          (Tensor0SSpace.product
            (differential1FormFun (I := I) R x) (Ric x)) =
        R x * g.inner x (gradFun (I := I) g S x)
          (gradFun (I := I) g R x) by rw [← hmixed]; ring]
  have hm2 : R x ^ (-2 : Real) = (R x ^ 2)⁻¹ := by
    calc
      R x ^ (-2 : Real) = (R x ^ (2 : Real))⁻¹ :=
        Real.rpow_neg hRpos.le (2 : Real)
      _ = (R x ^ 2)⁻¹ :=
        congrArg Inv.inv (Real.rpow_natCast (R x) 2)
  have hm3 : R x ^ (-3 : Real) = (R x ^ 3)⁻¹ := by
    calc
      R x ^ (-3 : Real) = (R x ^ (3 : Real))⁻¹ :=
        Real.rpow_neg hRpos.le (3 : Real)
      _ = (R x ^ 3)⁻¹ :=
        congrArg Inv.inv (Real.rpow_natCast (R x) 3)
  have hm4 : R x ^ (-4 : Real) = (R x ^ 4)⁻¹ := by
    calc
      R x ^ (-4 : Real) = (R x ^ (4 : Real))⁻¹ :=
        Real.rpow_neg hRpos.le (4 : Real)
      _ = (R x ^ 4)⁻¹ :=
        congrArg Inv.inv (Real.rpow_natCast (R x) 4)
  rw [hquot, hdrift, hsquare, hm2, hm3, hm4]
  field_simp [ne_of_gt hRpos]
  ring

omit [NeZero (Module.finrank Real E)] [SigmaCompactSpace M] in
theorem gradientRicciSoliton_ricci_anisotropy_identity
    {g : SmoothRiemannianMetric I M} {f : C^∞⟮I, M; Real⟯} {σ : Real}
    (h : gradientRicciSoliton (I := I) g f σ)
    (hscalar : ∀ y : M, 0 < metricScalarAt (I := I) g y) (x : M) :
    let R : C^∞⟮I, M; Real⟯ :=
      ⟨fun y : M => metricScalarAt (I := I) g y,
        metricScalar_smooth (I := I) (M := M) g⟩
    weightedLaplacian (I := I) g f (ricciAnisotropy (I := I) g hscalar) x +
        2 * R x ^ (-1 : Real) *
          g.inner x (gradFun (I := I) g R x)
            (gradFun (I := I) g (ricciAnisotropy (I := I) g hscalar) x) =
      2 * R x ^ (-4 : Real) *
          normSq0S (I := I) g x 3 (ricciGradientCouplingAt (I := I) g x) +
        4 * R x ^ (-3 : Real) * ricciReactionDefectAt (I := I) g x := by
  let R : C^∞⟮I, M; Real⟯ :=
    ⟨fun y : M => metricScalarAt (I := I) g y,
      metricScalar_smooth (I := I) (M := M) g⟩
  let Q := ricciNormSqScalarRatio (I := I) g hscalar
  let A := ricciAnisotropy (I := I) g hscalar
  have hratio := gradientRicciSoliton_ricci_norm_sq_scalar_ratio_identity
    (I := I) (M := M) h hscalar x
  change weightedLaplacian (I := I) g f A x +
        2 * R x ^ (-1 : Real) *
          g.inner x (gradFun (I := I) g R x) (gradFun (I := I) g A x) = _
  have hA : A = Q - ContMDiffMap.const (Module.finrank Real E : Real)⁻¹ := rfl
  have hgrad :
      gradFun (I := I) g A x = gradFun (I := I) g Q x := by
    rw [hA]
    change gradientFun (I := I) g
      (fun y : M => Q y - (Module.finrank Real E : Real)⁻¹) x = _
    rw [gradientFun_sub (I := I) g
      ((Q.contMDiff x).mdifferentiableAt (by simp)) mdifferentiableAt_const,
      gradientFun_const, sub_zero, Connection.gradient_eq_gradFun]
  rw [hgrad, hA, weightedLaplacian_sub_const]
  simpa [R, Q] using hratio

omit [NeZero (Module.finrank Real E)] [SigmaCompactSpace M] in
theorem gradientRicciSoliton_ricci_anisotropy_identity_of_curvature_eigenframe
    {g : SmoothRiemannianMetric I M} {f : C^∞⟮I, M; Real⟯} {σ : Real}
    (h : gradientRicciSoliton (I := I) g f σ)
    (hscalar : ∀ y : M, 0 < metricScalarAt (I := I) g y) (x : M)
    (basis : Module.Basis (Fin 3) Real (TangentSpace I x))
    (horth : OrthonormalBasisAt (I := I) g x basis)
    (lambda mu nu : Real)
    (hdiag : RicciDiagAt (I := I)
      (metricRicciAt (I := I) (M := M) g x)
      (metricScalarAt (I := I) (M := M) g x)
      ((mu + nu) / 2) ((lambda + nu) / 2) ((lambda + mu) / 2) basis) :
    let R : C^∞⟮I, M; Real⟯ :=
      ⟨fun y : M => metricScalarAt (I := I) g y,
        metricScalar_smooth (I := I) (M := M) g⟩
    weightedLaplacian (I := I) g f (ricciAnisotropy (I := I) g hscalar) x +
        2 * R x ^ (-1 : Real) *
          g.inner x (gradFun (I := I) g R x)
            (gradFun (I := I) g (ricciAnisotropy (I := I) g hscalar) x) =
      2 * R x ^ (-4 : Real) *
          normSq0S (I := I) g x 3 (ricciGradientCouplingAt (I := I) g x) +
        4 * R x ^ (-3 : Real) * curvatureReactionPolynomial3 lambda mu nu := by
  let R : C^∞⟮I, M; Real⟯ :=
    ⟨fun y : M => metricScalarAt (I := I) g y,
      metricScalar_smooth (I := I) (M := M) g⟩
  have hidentity := gradientRicciSoliton_ricci_anisotropy_identity
    (I := I) (M := M) h hscalar x
  change weightedLaplacian (I := I) g f (ricciAnisotropy (I := I) g hscalar) x +
        2 * R x ^ (-1 : Real) *
          g.inner x (gradFun (I := I) g R x)
            (gradFun (I := I) g (ricciAnisotropy (I := I) g hscalar) x) = _
  rw [hidentity]
  rw [ricciReactionDefectAt_eq_curvatureReactionPolynomial3
    (I := I) (M := M) g x basis horth lambda mu nu hdiag]

end DifferentialGeometry.Geometry
end
end
-- ====== end DifferentialGeometry/Geometry/Metric/RicciSoliton/Anisotropy.lean ======

-- ====== begin DifferentialGeometry/Geometry/Metric/RicciSoliton/CompactAnisotropy.lean ======
section


set_option autoImplicit false

noncomputable section

open Bundle Manifold Set MeasureTheory
open scoped Manifold ContDiff BigOperators

namespace DifferentialGeometry.Geometry

open Connection Curvature Operator
open DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Integral.DivergenceTheorem
open DifferentialGeometry.Integral.Measure

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
  [FiniteDimensional Real E]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [T2Space M] [I.Boundaryless]

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

theorem gradientRicciSoliton_ricciReactionDefectAt_eq_zero_of_compact_of_finrank_eq_three
    [CompactSpace M]
    {g : SmoothRiemannianMetric I M} {f : C^∞⟮I, M; Real⟯} {σ : Real}
    (h : gradientRicciSoliton (I := I) g f σ)
    (hscalar : ∀ y : M, 0 < metricScalarAt (I := I) g y)
    (hdim : Module.finrank Real E = 3) :
    ∀ x : M, ricciReactionDefectAt (I := I) g x = 0 := by
  let _ : NeZero (Module.finrank Real E) := ⟨by rw [hdim]; norm_num⟩
  let R : C^∞⟮I, M; Real⟯ :=
    ⟨fun y : M => metricScalarAt (I := I) g y,
      metricScalar_smooth (I := I) (M := M) g⟩
  let A : C^∞⟮I, M; Real⟯ := ricciAnisotropy (I := I) g hscalar
  let U : C^∞⟮I, M; Real⟯ := R * R
  let k : M → Real := fun y =>
    (U y * weightedLaplacian (I := I) g f A y +
      g.inner y (gradFun (I := I) g U y) (gradFun (I := I) g A y)) *
        Real.exp (-f y)
  let μ := riemannianVolumeMeasure (I := I) (M := M) g
  have hintegral : ∫ y, k y ∂μ = 0 := by
    simpa only [k, μ] using
      (integral_mul_weightedLaplacian_add_inner_grad_eq_zero_of_compact
        (I := I) (M := M) g f U A)
  let V : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯ := gradG (I := I) g A
  have hweighted : ContMDiff I (modelWithCornersSelf Real Real) ∞
      (weightedLaplacian (I := I) g f A) :=
    weightedLaplacian_contMDiff (I := I) g f A
  have hinner : ContMDiff I (modelWithCornersSelf Real Real) ∞
      (fun y : M =>
        g.inner y (gradFun (I := I) g U y) (gradFun (I := I) g A y)) := by
    have hact := tangentSectionAction_contMDiff (I := I) V U.contMDiff
    have heq : (fun y : M =>
        g.inner y (gradFun (I := I) g U y) (gradFun (I := I) g A y)) =
        tangentSectionAction (I := I) V U := by
      funext y
      rw [tangentSectionAction_eq_inner_grad_g (I := I) g U V y]
      simp only [V, grad_g_apply]
      exact g.symm y _ _
    rw [heq]
    exact hact
  have hkcont : Continuous k := by
    exact ((U.contMDiff.continuous.mul hweighted.continuous).add hinner.continuous).mul
      (Real.continuous_exp.comp f.contMDiff.continuous.neg)
  have hkint : Integrable k μ := by
    exact Continuous.integrable_of_hasCompactSupport_riemannianVolumeMeasure
      (I := I) g hkcont (HasCompactSupport.of_compactSpace _)
  have hkformula (y : M) :
      k y =
        R y ^ 2 *
          (2 * R y ^ (-4 : Real) *
              normSq0S (I := I) g y 3 (ricciGradientCouplingAt (I := I) g y) +
            4 * R y ^ (-3 : Real) * ricciReactionDefectAt (I := I) g y) *
          Real.exp (-f y) := by
    have hRpos : 0 < R y := by
      change 0 < metricScalarAt (I := I) g y
      exact hscalar y
    have hidentity := gradientRicciSoliton_ricci_anisotropy_identity
      (I := I) (M := M) h hscalar y
    change weightedLaplacian (I := I) g f A y +
          2 * R y ^ (-1 : Real) *
            g.inner y (gradFun (I := I) g R y) (gradFun (I := I) g A y) =
        2 * R y ^ (-4 : Real) *
            normSq0S (I := I) g y 3 (ricciGradientCouplingAt (I := I) g y) +
          4 * R y ^ (-3 : Real) * ricciReactionDefectAt (I := I) g y at hidentity
    have hRdiff : MDifferentiableAt I (modelWithCornersSelf Real Real)
        (R : M → Real) y :=
      (R.contMDiff y).mdifferentiableAt (by simp)
    have hgradU :
        gradFun (I := I) g U y =
          (2 * R y) • gradFun (I := I) g R y := by
      change gradientFun (I := I) g (fun z : M => R z * R z) y = _
      simpa only [Connection.gradient_eq_gradFun] using
        (gradientFun_mul_self (I := I) g hRdiff)
    have hUval : U y = R y * R y := rfl
    dsimp only [k]
    rw [hUval, hgradU]
    simp only [map_smul, smul_apply, smul_eq_mul]
    rw [← hidentity, Real.rpow_neg_one]
    field_simp [hRpos.ne']
  have hknonneg : 0 ≤ k := by
    intro y
    rw [hkformula y]
    have hRpos : 0 < R y := by
      change 0 < metricScalarAt (I := I) g y
      exact hscalar y
    have hdimy : Module.finrank Real (TangentSpace I y) = 3 := by
      rw [show Module.finrank Real (TangentSpace I y) = Module.finrank Real E from rfl]
      exact hdim
    have hdefect : 0 ≤ ricciReactionDefectAt (I := I) g y :=
      ricciReactionDefectAt_nonneg_of_finrank_eq_three (I := I) (M := M) g y hdimy
    have hnorm :
        0 ≤ normSq0S (I := I) g y 3 (ricciGradientCouplingAt (I := I) g y) :=
      normSq0S_nonneg (I := I) g y 3 _
    have hm4 : 0 ≤ R y ^ (-4 : Real) := Real.rpow_nonneg hRpos.le _
    have hm3 : 0 ≤ R y ^ (-3 : Real) := Real.rpow_nonneg hRpos.le _
    positivity
  have hae : k =ᵐ[μ] 0 :=
    (MeasureTheory.integral_eq_zero_iff_of_nonneg hknonneg hkint).mp hintegral
  let _ : μ.IsOpenPosMeasure :=
    riemannianVolumeMeasure_isOpenPosMeasure (I := I) (M := M) g
  have heq : k = 0 := (Continuous.ae_eq_iff_eq μ hkcont continuous_const).mp hae
  intro x
  have hkzero : k x = 0 := congrFun heq x
  rw [hkformula x] at hkzero
  have hRpos : 0 < R x := by
    change 0 < metricScalarAt (I := I) g x
    exact hscalar x
  have hexp : 0 < Real.exp (-f x) := Real.exp_pos _
  have hsumzero :
      2 * R x ^ (-4 : Real) *
          normSq0S (I := I) g x 3 (ricciGradientCouplingAt (I := I) g x) +
        4 * R x ^ (-3 : Real) * ricciReactionDefectAt (I := I) g x = 0 := by
    rcases mul_eq_zero.mp hkzero with hleft | hexpzero
    · rcases mul_eq_zero.mp hleft with hRzero | hsum
      · exact False.elim ((pow_ne_zero 2 hRpos.ne') hRzero)
      · exact hsum
    · exact False.elim (hexp.ne' hexpzero)
  have hdimx : Module.finrank Real (TangentSpace I x) = 3 := by
    rw [show Module.finrank Real (TangentSpace I x) = Module.finrank Real E from rfl]
    exact hdim
  have hdefect : 0 ≤ ricciReactionDefectAt (I := I) g x :=
    ricciReactionDefectAt_nonneg_of_finrank_eq_three (I := I) (M := M) g x hdimx
  have hnorm :
      0 ≤ normSq0S (I := I) g x 3 (ricciGradientCouplingAt (I := I) g x) :=
    normSq0S_nonneg (I := I) g x 3 _
  have hm4 : 0 ≤ R x ^ (-4 : Real) := Real.rpow_nonneg hRpos.le _
  have hfirst :
      0 ≤ 2 * R x ^ (-4 : Real) *
        normSq0S (I := I) g x 3 (ricciGradientCouplingAt (I := I) g x) := by
    positivity
  have hm3 : 0 ≤ R x ^ (-3 : Real) := Real.rpow_nonneg hRpos.le _
  have hsecond :
      0 ≤ 4 * R x ^ (-3 : Real) * ricciReactionDefectAt (I := I) g x := by
    positivity
  have hsecondzero :
      4 * R x ^ (-3 : Real) * ricciReactionDefectAt (I := I) g x = 0 := by
    nlinarith [hfirst, hsecond]
  have hcoefficient : 4 * R x ^ (-3 : Real) ≠ 0 := by
    positivity
  exact (mul_eq_zero.mp hsecondzero).resolve_left hcoefficient

end DifferentialGeometry.Geometry
end
end
-- ====== end DifferentialGeometry/Geometry/Metric/RicciSoliton/CompactAnisotropy.lean ======

-- ====== begin DifferentialGeometry/Geometry/Metric/RicciSoliton/PositiveRoundness.lean ======
section


set_option autoImplicit false

noncomputable section

open Bundle Manifold Set MeasureTheory
open scoped Manifold ContDiff

namespace DifferentialGeometry.Geometry

open Connection Curvature Operator
open DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Integral.DivergenceTheorem
open DifferentialGeometry.Integral.Measure

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
  [FiniteDimensional Real E]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [T2Space M] [I.Boundaryless]

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

private theorem compact_positive_three_gradientRicciSoliton_einstein_scalar
    [CompactSpace M] [ConnectedSpace M] [Nonempty M]
    {g : SmoothRiemannianMetric I M} {f : C^∞⟮I, M; Real⟯} {sigma : Real}
    (h : gradientRicciSoliton (I := I) g f sigma)
    (hdim : Module.finrank Real E = 3)
    (hsec : ∀ (x : M) (v w : TangentSpace I x),
      LinearIndependent Real (vec2 (I := I) v w) →
        0 < metricRm04StandardAt (I := I) (M := M) g x v w w v) :
    (∀ (x : M) (v w : TangentSpace I x),
      metricRicciAt (I := I) (M := M) g x (vec2 (I := I) v w) =
        (metricScalarAt (I := I) (M := M) g x / 3) * g.inner x v w) ∧
      (∀ x : M,
        metricScalarAt (I := I) (M := M) g x = 3 * sigma / 2) := by
  have hdimAt (x : M) : Module.finrank Real (TangentSpace I x) = 3 := by
    rw [show Module.finrank Real (TangentSpace I x) = Module.finrank Real E from rfl]
    exact hdim
  have hscalar : ∀ x : M, 0 < metricScalarAt (I := I) (M := M) g x := by
    intro x
    exact metricScalarAt_pos_of_sectional_pos_of_finrank_eq_three
      (I := I) (M := M) g x (hdimAt x) (hsec x)
  have hdefect : ∀ x : M, ricciReactionDefectAt (I := I) g x = 0 :=
    gradientRicciSoliton_ricciReactionDefectAt_eq_zero_of_compact_of_finrank_eq_three
      (I := I) (M := M) h hscalar hdim
  have hEin : ∀ (x : M) (v w : TangentSpace I x),
      metricRicciAt (I := I) (M := M) g x (vec2 (I := I) v w) =
        (metricScalarAt (I := I) (M := M) g x / 3) * g.inner x v w := by
    intro x
    exact metricRicciAt_eq_scalar_div_three_of_ricciReactionDefectAt_eq_zero_of_sectional_pos
      (I := I) (M := M) g x (hdimAt x) (hdefect x) (hsec x)
  have hdScalar :
      ∀ x : M, ∀ X : TangentSpace I x,
        differential1FormFun (I := I)
            (fun y : M => metricScalarAt (I := I) (M := M) g y)
            x (fun _ : Fin 1 => X) = 0 := by
    intro x X
    obtain ⟨basis, _lambda, _mu, _nu, horth, _hdiag⟩ :=
      exists_orthonormal_curvature_eigenframe
        (I := I) (M := M) g x (hdimAt x)
    have hinv : MetricInverseInBasis (I := I) g x basis delta3 :=
      orthonormal_invBasis3 (I := I) g basis horth
    exact dScalar_zero_ein3_at (I := I) (M := M) g basis delta3 hinv hEin X
  obtain ⟨R0, hR0⟩ :=
    metricScalar_const_of_dScalar_zero (I := I) (M := M) g hdScalar
  let mu : Measure M := riemannianVolumeMeasure (I := I) (M := M) g
  let _ : IsFiniteMeasure mu :=
    riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace (I := I) (M := M) g
  let _ : mu.IsOpenPosMeasure :=
    riemannianVolumeMeasure_isOpenPosMeasure (I := I) (M := M) g
  have hmuPos : 0 < mu.real univ := by
    apply ENNReal.toReal_pos
    · exact (isOpen_univ.measure_pos mu univ_nonempty).ne'
    · exact measure_ne_top mu univ
  have hf :
      (⟨fun x : M => f x, f.contMDiff⟩ : C^∞⟮I, M; Real⟯) = f := by
    ext x
    rfl
  have hlap :
      ∫ x, ΔG (I := I) g f x ∂mu = 0 := by
    simpa only [mu, hf] using
      laplacian_integral_eq_zero (I := I) (M := M) g f.contMDiff
  have hlapPoint (x : M) :
      ΔG (I := I) g f x = 3 * sigma / 2 - R0 := by
    have htrace := gradientRicciSoliton_trace (I := I) h x
    rw [hR0 x, hdim] at htrace
    norm_num at htrace ⊢
    linarith
  have hlapConst :
      ∫ x, ΔG (I := I) g f x ∂mu =
        mu.real univ * (3 * sigma / 2 - R0) := by
    calc
      ∫ x, ΔG (I := I) g f x ∂mu =
          ∫ _x : M, 3 * sigma / 2 - R0 ∂mu := by
            apply integral_congr_ae
            exact Filter.Eventually.of_forall hlapPoint
      _ = mu.real univ * (3 * sigma / 2 - R0) := by
        rw [MeasureTheory.integral_const, smul_eq_mul]
  have hR0sigma : R0 = 3 * sigma / 2 := by
    rw [hlap] at hlapConst
    nlinarith
  exact ⟨hEin, fun x => by rw [hR0 x, hR0sigma]⟩

theorem gradientRicciSoliton_metricScalarAt_eq_three_mul_sigma_div_two_of_compact_of_finrank_eq_three_of_sectional_pos
    [CompactSpace M] [ConnectedSpace M]
    {g : SmoothRiemannianMetric I M} {f : C^∞⟮I, M; Real⟯} {sigma : Real}
    (h : gradientRicciSoliton (I := I) g f sigma)
    (hdim : Module.finrank Real E = 3)
    (hsec : ∀ (x : M) (v w : TangentSpace I x),
      LinearIndependent Real (vec2 (I := I) v w) →
        0 < metricRm04StandardAt (I := I) (M := M) g x v w w v) :
    ∀ x : M, metricScalarAt (I := I) (M := M) g x = 3 * sigma / 2 := by
  cases isEmpty_or_nonempty M
  · intro x
    exact isEmptyElim x
  · exact (compact_positive_three_gradientRicciSoliton_einstein_scalar
      (I := I) (M := M) h hdim hsec).2

theorem normalizedGradientRicciSoliton_potential_eq_three_div_two_of_compact_of_finrank_eq_three_of_sectional_pos
    [CompactSpace M] [ConnectedSpace M]
    {g : SmoothRiemannianMetric I M} {f : C^∞⟮I, M; Real⟯}
    (h : normalizedGradientRicciSoliton (I := I) g f)
    (hdim : Module.finrank Real E = 3)
    (hsec : ∀ (x : M) (v w : TangentSpace I x),
      LinearIndependent Real (vec2 (I := I) v w) →
        0 < metricRm04StandardAt (I := I) (M := M) g x v w w v) :
    ∀ x : M, f x = 3 / 2 := by
  cases isEmpty_or_nonempty M
  · intro x
    exact isEmptyElim x
  · have hscalar :=
      gradientRicciSoliton_metricScalarAt_eq_three_mul_sigma_div_two_of_compact_of_finrank_eq_three_of_sectional_pos
        (I := I) (M := M) h.2.1 hdim hsec
    have hlap (x : M) : ΔG (I := I) g f x = 0 := by
      have htrace := gradientRicciSoliton_trace (I := I) h.2.1 x
      rw [hscalar x, hdim] at htrace
      linarith
    let mu : Measure M := riemannianVolumeMeasure (I := I) (M := M) g
    have henergy :
        ∫ x, normGradSqFun (I := I) g f x ∂mu = 0 := by
      have hgreen :=
        green_first_integral_inner_grad_eq_neg_integral_smul_laplacian
          (I := I) g f.contMDiff f.contMDiff
            (HasCompactSupport.of_compactSpace _)
      change ∫ x, normGradSqFun (I := I) g f x ∂mu =
          -∫ x, f x * ΔG (I := I) g f x ∂mu at hgreen
      rw [show (∫ x, f x * ΔG (I := I) g f x ∂mu) = 0 by
        apply integral_eq_zero_of_ae
        exact Filter.Eventually.of_forall fun x => by
          simp only [Pi.zero_apply, hlap x, mul_zero]] at hgreen
      simpa using hgreen
    have henergyIntegrable : Integrable (normGradSqFun (I := I) g f) mu :=
      Continuous.integrable_of_hasCompactSupport_riemannianVolumeMeasure
        (I := I) g (normGradSqFun_continuous (I := I) g f.contMDiff)
          (HasCompactSupport.of_compactSpace _)
    have hae : normGradSqFun (I := I) g f =ᵐ[mu] 0 :=
      (MeasureTheory.integral_eq_zero_iff_of_nonneg
        (normGradSqFun_nonneg (I := I) g f) henergyIntegrable).mp henergy
    let _ : mu.IsOpenPosMeasure :=
      riemannianVolumeMeasure_isOpenPosMeasure (I := I) (M := M) g
    have hgradNorm : normGradSqFun (I := I) g f = 0 :=
      (Continuous.ae_eq_iff_eq mu
        (normGradSqFun_continuous (I := I) g f.contMDiff) continuous_const).mp hae
    intro x
    have hpotential := normalizedGradientRicciSoliton_potential_equation (I := I) h x
    have hnorm :
        g.inner x (gradFun (I := I) g f x) (gradFun (I := I) g f x) = 0 := by
      exact congrFun hgradNorm x
    rw [hscalar x, hnorm] at hpotential
    norm_num at hpotential ⊢
    linarith

theorem gradientRicciSoliton_constant_sectional_curvature_of_compact_of_finrank_eq_three_of_sectional_pos
    [CompactSpace M] [ConnectedSpace M]
    {g : SmoothRiemannianMetric I M} {f : C^∞⟮I, M; Real⟯} {sigma : Real}
    (h : gradientRicciSoliton (I := I) g f sigma)
    (hdim : Module.finrank Real E = 3)
    (hsec : ∀ (x : M) (v w : TangentSpace I x),
      LinearIndependent Real (vec2 (I := I) v w) →
        0 < metricRm04StandardAt (I := I) (M := M) g x v w w v) :
    ∀ (x : M) (v w : TangentSpace I x),
      metricRm04StandardAt (I := I) (M := M) g x v w w v =
        (sigma / 4) *
          (g.inner x v v * g.inner x w w -
            g.inner x v w * g.inner x v w) := by
  cases isEmpty_or_nonempty M
  · intro x
    exact isEmptyElim x
  · have hdimAt (x : M) : Module.finrank Real (TangentSpace I x) = 3 := by
      rw [show Module.finrank Real (TangentSpace I x) = Module.finrank Real E from rfl]
      exact hdim
    obtain ⟨hEin, hscalar⟩ :=
      compact_positive_three_gradientRicciSoliton_einstein_scalar
        (I := I) (M := M) h hdim hsec
    intro x v w
    calc
      metricRm04StandardAt (I := I) (M := M) g x v w w v =
          (metricScalarAt (I := I) (M := M) g x / 6) *
            (g.inner x v v * g.inner x w w -
              g.inner x v w * g.inner x v w) :=
        metricRm04StdAt_eq_scalar_div_six_of_finrank_eq_three_of_einstein
          (I := I) (M := M) g x (hdimAt x) (hEin x) v w
      _ = (sigma / 4) *
            (g.inner x v v * g.inner x w w -
              g.inner x v w * g.inner x v w) := by
        rw [hscalar x]
        ring

end DifferentialGeometry.Geometry
end
end
-- ====== end DifferentialGeometry/Geometry/Metric/RicciSoliton/PositiveRoundness.lean ======

-- ====== begin DifferentialGeometry/Geometry/Metric/RicciSoliton/PositiveModelCover.lean ======
section


set_option autoImplicit false

noncomputable section

open Bundle Manifold Metric MeasureTheory
open scoped ContDiff Manifold

namespace DifferentialGeometry.Geometry

open Connection Curvature Operator
open DifferentialGeometry.Integral.DivergenceTheorem
open DifferentialGeometry.Integral.Measure

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
  [FiniteDimensional Real E]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [T2Space M] [I.Boundaryless]

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

private theorem normalizedGradientRicciSoliton_potential_eq_one_of_compact_of_finrank_eq_two_of_constant_sectional_curvature
    [CompactSpace M]
    {g : SmoothRiemannianMetric I M} {f : C^∞⟮I, M; Real⟯}
    (h : normalizedGradientRicciSoliton (I := I) g f)
    (hdim : Module.finrank Real E = 2)
    (hsec : ∀ x : M, ∀ v w : TangentSpace I x,
      metricRm04StandardAt (I := I) (M := M) g x v w w v =
        (1 / 2 : Real) * (g.inner x v v * g.inner x w w -
          g.inner x v w * g.inner x v w)) :
    ∀ x : M, f x = 1 := by
  let _ : CompleteSpace E := FiniteDimensional.complete Real E
  let _ : NeZero (Module.finrank Real E) := ⟨by omega⟩
  have hscalar : ∀ x : M,
      metricScalarAt (I := I) (M := M) g x = 1 := by
    intro x
    let i : Fin (Module.finrank Real E) := ⟨0, by omega⟩
    let v : TangentSpace I x := smoothOrthoFrame (I := I) g x i x
    have hv : g.inner x v v = 1 := by
      simpa only [v, i, ite_eq_left] using
        smoothOrthoFrame_orthonormal_at_center (I := I) g x i i
    have hRicDim :=
      ricciTensor_eq_half_metricScalarAt_mul_inner_of_finrank_eq_two
        (I := I) g hdim x v v
    have hRicSec := Curvature.ricci_of_sec (I := I) g (1 / 2 : Real)
      hsec x v v
    rw [hdim, hRicDim, hv] at hRicSec
    norm_num at hRicSec
    linarith
  have hlap : ∀ x : M, ΔG (I := I) g f x = 0 := by
    intro x
    have htrace := gradientRicciSoliton_trace (I := I) h.2.1 x
    have hrhs : (Module.finrank Real E : Real) * 1 / 2 = 1 := by
      rw [hdim]
      norm_num
    rw [hscalar x, hrhs] at htrace
    apply add_left_cancel (a := (1 : Real))
    simpa only [add_zero] using htrace
  let mu : Measure M := riemannianVolumeMeasure (I := I) (M := M) g
  have henergy : ∫ x, normGradSqFun (I := I) g f x ∂mu = 0 := by
    have hgreen :=
      green_first_integral_inner_grad_eq_neg_integral_smul_laplacian
        (I := I) g f.contMDiff f.contMDiff
          (HasCompactSupport.of_compactSpace _)
    change ∫ x, normGradSqFun (I := I) g f x ∂mu =
        -∫ x, f x * ΔG (I := I) g f x ∂mu at hgreen
    rw [show (∫ x, f x * ΔG (I := I) g f x ∂mu) = 0 by
      apply integral_eq_zero_of_ae
      exact Filter.Eventually.of_forall fun x => by
        change f x * ΔG (I := I) g f x = (0 : Real)
        simp only [hlap x, mul_zero]] at hgreen
    simpa using hgreen
  have henergyIntegrable : Integrable (normGradSqFun (I := I) g f) mu :=
    Continuous.integrable_of_hasCompactSupport_riemannianVolumeMeasure
      (I := I) g (normGradSqFun_continuous (I := I) g f.contMDiff)
        (HasCompactSupport.of_compactSpace _)
  have hae : normGradSqFun (I := I) g f =ᵐ[mu] 0 :=
    (MeasureTheory.integral_eq_zero_iff_of_nonneg
      (normGradSqFun_nonneg (I := I) g f) henergyIntegrable).mp henergy
  let _ : mu.IsOpenPosMeasure :=
    riemannianVolumeMeasure_isOpenPosMeasure (I := I) (M := M) g
  have hgradNorm : normGradSqFun (I := I) g f = 0 :=
    (Continuous.ae_eq_iff_eq mu
      (normGradSqFun_continuous (I := I) g f.contMDiff) continuous_const).mp hae
  intro x
  have hpotential := normalizedGradientRicciSoliton_potential_equation (I := I) h x
  have hnorm := congrFun hgradNorm x
  change g.inner x (gradFun (I := I) g f x)
      (gradFun (I := I) g f x) = 0 at hnorm
  rw [hscalar x, hnorm] at hpotential
  linarith

theorem exists_roundTwoSphere_solitonModelQuotientCovering_of_compact_of_finrank_eq_two_of_constant_sectional_curvature
    [CompactSpace M] [ConnectedSpace M]
    {g : SmoothRiemannianMetric I M} {f : C^∞⟮I, M; Real⟯}
    (h : normalizedGradientRicciSoliton (I := I) g f)
    (hdim : Module.finrank Real E = 2)
    (hsec : ∀ x : M, ∀ v w : TangentSpace I x,
      metricRm04StandardAt (I := I) (M := M) g x v w w v =
        (1 / 2 : Real) * (g.inner x v v * g.inner x w w -
          g.inner x v w * g.inner x v w)) :
    ∃ cover : Metric.sphere (0 : EuclideanSpace Real (Fin 3)) 1 → M,
      solitonModelCovering roundTwoSphereShrinkerMetric
        roundTwoSphereShrinkerPotential g f cover ∧
      IsQuotientCoveringMap cover (coveringDeckGroup cover) := by
  obtain ⟨cover, hcoverLocal, hquotient, hcoverMetric⟩ :=
    exists_round_two_sphere_quotient_cover_of_constant_positive_sectional_curvature
      (I := I) (M := M) inferInstance inferInstance inferInstance hdim g
        (1 / 2) (by norm_num) hsec
  have hpotential :=
    normalizedGradientRicciSoliton_potential_eq_one_of_compact_of_finrank_eq_two_of_constant_sectional_curvature
      (I := I) h hdim hsec
  refine ⟨cover, ?_, hquotient⟩
  refine ⟨normalizedGradientRicciSoliton_roundTwoSphere, h,
    hcoverLocal, hquotient.surjective, hquotient.isCoveringMap, ?_, ?_⟩
  · intro x v w
    have hmetric := hcoverMetric x v w
    rw [scaleMetric_inner] at hmetric
    rw [roundTwoSphereShrinkerMetric, roundSphereShrinkerMetric,
      scaleMetric_inner]
    norm_num [roundSphereShrinkerRadius] at hmetric ⊢
    linarith
  · intro x
    rw [roundTwoSphereShrinkerPotential_apply, hpotential (cover x)]

theorem exists_roundTwoSphere_solitonModelCovering_of_compact_of_finrank_eq_two_of_constant_sectional_curvature
    [CompactSpace M] [ConnectedSpace M]
    {g : SmoothRiemannianMetric I M} {f : C^∞⟮I, M; Real⟯}
    (h : normalizedGradientRicciSoliton (I := I) g f)
    (hdim : Module.finrank Real E = 2)
    (hsec : ∀ x : M, ∀ v w : TangentSpace I x,
      metricRm04StandardAt (I := I) (M := M) g x v w w v =
        (1 / 2 : Real) * (g.inner x v v * g.inner x w w -
          g.inner x v w * g.inner x v w)) :
    ∃ cover : Metric.sphere (0 : EuclideanSpace Real (Fin 3)) 1 → M,
      solitonModelCovering roundTwoSphereShrinkerMetric
        roundTwoSphereShrinkerPotential g f cover := by
  obtain ⟨cover, hcover, _⟩ :=
    exists_roundTwoSphere_solitonModelQuotientCovering_of_compact_of_finrank_eq_two_of_constant_sectional_curvature
      (I := I) (M := M) h hdim hsec
  exact ⟨cover, hcover⟩

theorem exists_roundThreeSphere_solitonModelQuotientCovering_of_compact_of_finrank_eq_three_of_sectional_pos
    [CompactSpace M] [ConnectedSpace M]
    {g : SmoothRiemannianMetric I M} {f : C^∞⟮I, M; Real⟯}
    (h : normalizedGradientRicciSoliton (I := I) g f)
    (hdim : Module.finrank Real E = 3)
    (hsec : ∀ (x : M) (v w : TangentSpace I x),
      LinearIndependent Real (vec2 (I := I) v w) →
        0 < metricRm04StandardAt (I := I) (M := M) g x v w w v) :
    ∃ cover : Metric.sphere (0 : EuclideanSpace Real (Fin 4)) 1 → M,
      solitonModelCovering roundThreeSphereShrinkerMetric
        roundThreeSphereShrinkerPotential g f cover ∧
      IsQuotientCoveringMap cover (coveringDeckGroup cover) := by
  have hround :=
    gradientRicciSoliton_constant_sectional_curvature_of_compact_of_finrank_eq_three_of_sectional_pos
      (I := I) (M := M) h.2.1 hdim hsec
  obtain ⟨cover, hcoverLocal, hquotient, hcoverMetric⟩ :=
    exists_round_sphere_quotient_cover_of_constant_positive_sectional_curvature
      (I := I) (M := M) (n := 3) (by omega) inferInstance inferInstance inferInstance hdim g
        (1 / 4) (by norm_num) (by simpa using hround)
  have hpotential :=
    normalizedGradientRicciSoliton_potential_eq_three_div_two_of_compact_of_finrank_eq_three_of_sectional_pos
      (I := I) (M := M) h hdim hsec
  refine ⟨cover, ?_, hquotient⟩
  refine ⟨normalizedGradientRicciSoliton_roundThreeSphere, h,
    hcoverLocal, hquotient.surjective, hquotient.isCoveringMap, ?_, ?_⟩
  · intro x v w
    have hmetric := hcoverMetric x v w
    rw [scaleMetric_inner] at hmetric
    rw [roundThreeSphereShrinkerMetric, roundSphereShrinkerMetric,
      scaleMetric_inner]
    norm_num [roundSphereShrinkerRadius] at hmetric ⊢
    linarith
  · intro x
    rw [roundThreeSphereShrinkerPotential_apply, hpotential (cover x)]

theorem exists_roundThreeSphere_solitonModelCovering_of_compact_of_finrank_eq_three_of_sectional_pos
    [CompactSpace M] [ConnectedSpace M]
    {g : SmoothRiemannianMetric I M} {f : C^∞⟮I, M; Real⟯}
    (h : normalizedGradientRicciSoliton (I := I) g f)
    (hdim : Module.finrank Real E = 3)
    (hsec : ∀ (x : M) (v w : TangentSpace I x),
      LinearIndependent Real (vec2 (I := I) v w) →
        0 < metricRm04StandardAt (I := I) (M := M) g x v w w v) :
    ∃ cover : Metric.sphere (0 : EuclideanSpace Real (Fin 4)) 1 → M,
      solitonModelCovering roundThreeSphereShrinkerMetric
        roundThreeSphereShrinkerPotential g f cover := by
  obtain ⟨cover, hcover, _⟩ :=
    exists_roundThreeSphere_solitonModelQuotientCovering_of_compact_of_finrank_eq_three_of_sectional_pos
      (I := I) (M := M) h hdim hsec
  exact ⟨cover, hcover⟩

theorem exists_roundTwoSphere_solitonModelQuotientCovering_with_target_homeomorphism_of_compact_of_finrank_eq_two_of_constant_sectional_curvature
    [CompactSpace M] [ConnectedSpace M]
    {g : SmoothRiemannianMetric I M} {f : C^∞⟮I, M; Real⟯}
    (h : normalizedGradientRicciSoliton (I := I) g f)
    (hdim : Module.finrank Real E = 2)
    (hsec : ∀ x : M, ∀ v w : TangentSpace I x,
      metricRm04StandardAt (I := I) (M := M) g x v w w v =
        (1 / 2 : Real) * (g.inner x v v * g.inner x w w -
          g.inner x v w * g.inner x v w)) :
    ∃ cover : Metric.sphere (0 : EuclideanSpace Real (Fin 3)) 1 → M,
      solitonModelCovering roundTwoSphereShrinkerMetric
          roundTwoSphereShrinkerPotential g f cover ∧
        IsQuotientCoveringMap cover (coveringDeckGroup cover) ∧
        ((∃ e : Metric.sphere
            (0 : EuclideanSpace Real (Fin 3)) 1 ≃ₜ M,
            ∀ x, e x = cover x) ∨
          (∃ e : RealProjectivePlane ≃ₜ M,
            ∀ x, e (realProjectivePlaneQuotientMap x) = cover x)) := by
  obtain ⟨cover, hcover, hquotient⟩ :=
    exists_roundTwoSphere_solitonModelQuotientCovering_of_compact_of_finrank_eq_two_of_constant_sectional_curvature
      (I := I) (M := M) h hdim hsec
  exact ⟨cover, hcover, hquotient,
    solitonModelCovering_target_homeomorphic_two_sphere_or_real_projective_plane_of_isQuotientCoveringMap
      hcover hquotient⟩

theorem exists_roundTwoSphere_solitonModelQuotientCovering_with_target_homeomorphism_of_compact_of_finrank_eq_two_of_scalar_eq_one
    [CompactSpace M] [ConnectedSpace M]
    {g : SmoothRiemannianMetric I M} {f : C^∞⟮I, M; Real⟯}
    (h : normalizedGradientRicciSoliton (I := I) g f)
    (hdim : Module.finrank Real E = 2)
    (hscalar : ∀ x : M, metricScalarAt (I := I) (M := M) g x = 1) :
    ∃ cover : Metric.sphere (0 : EuclideanSpace Real (Fin 3)) 1 → M,
      solitonModelCovering roundTwoSphereShrinkerMetric
          roundTwoSphereShrinkerPotential g f cover ∧
        IsQuotientCoveringMap cover (coveringDeckGroup cover) ∧
        ((∃ e : Metric.sphere
            (0 : EuclideanSpace Real (Fin 3)) 1 ≃ₜ M,
            ∀ x, e x = cover x) ∨
          (∃ e : RealProjectivePlane ≃ₜ M,
            ∀ x, e (realProjectivePlaneQuotientMap x) = cover x)) := by
  apply exists_roundTwoSphere_solitonModelQuotientCovering_with_target_homeomorphism_of_compact_of_finrank_eq_two_of_constant_sectional_curvature
    (I := I) (M := M) h hdim
  intro x v w
  rw [Curvature.metricRm04StdAt_eq_scalar_div_two_of_finrank_eq_two
    (I := I) g hdim x v w w v, hscalar x, g.symm x w v]

end DifferentialGeometry.Geometry
end
end
-- ====== end DifferentialGeometry/Geometry/Metric/RicciSoliton/PositiveModelCover.lean ======
