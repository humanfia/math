-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Geometry/Flow/RicciFlow/Extinction/Width/CanonicalClass.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Extinction/Width/SurgeryWidthEvolution.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Extinction/Families/ObservedComparison.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/Topology/ControlledExtinctionAssembly.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Extinction/Families/ObservedComparisonRecord.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Geometry.Flow.RicciFlow.Extinction.Width.Comparison
import Submission.DG.Geometry.Flow.RicciFlow.Surgery.Topology.FreeLoopClass
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Submission.DG.Geometry.Flow.RicciFlow.Surgery.Topology.Ancestry
import Submission.DG.Geometry.Flow.RicciFlow.Surgery.Topology.LocalClassRealizationTransport
import Submission.DG.Geometry.Flow.RicciFlow.Surgery.Topology.ChildComparison
import Submission.DG.Geometry.Flow.RicciFlow.Surgery.Topology.History
import Submission.DG.Topology.Manifold.PartialDiffeomorph.Opens
import Submission.DG.Topology.Manifold.InverseFunctionTheorem.ManifoldDerivative
import Submission.DG.Geometry.Flow.RicciFlow.Extinction.Families.ScalarComparison
import Submission.DG.Geometry.Flow.RicciFlow.Surgery.Topology.FiniteHistory
import Submission.DG.Geometry.Flow.RicciFlow.Surgery.Contract.Reconstruction
import Submission.DG.Geometry.Flow.RicciFlow.Surgery.Contract.Terminal
import Submission.DG.Geometry.Flow.RicciFlow.Surgery.Topology.ControlledExtinction
import Submission.DG.Geometry.Flow.RicciFlow.Surgery.Topology.EventBridge
import Submission.DG.Topology.ThreeManifold.PoincareStandard
import Submission.DG.Topology.VanKampen.FullGroupoid
import Submission.DG.Geometry.Flow.RicciFlow.Preservation.ScalarLowerBound

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Extinction/Width/CanonicalClass.lean ======
section


noncomputable section

universe u uK

open Bundle Manifold Set Topology
open scoped Manifold ContDiff Topology ENNReal NNReal

namespace DifferentialGeometry.PDE.RicciFlow.Extinction.Width

open Surgery.Topology

variable {M : Type u} [TopologicalSpace M] [ChartedSpace ThreeSpace M]
  [IsManifold ThreeModel ∞ M] [T2Space M] [CompactSpace M]
  [ConnectedSpace M] [SimplyConnectedSpace M]

def canonicalWidth (g : SmoothRiemannianMetric ThreeModel M)
    (o : TangentOrientationSection M) : ℝ :=
  classWidth g (positiveFreeContractibleClass o)

theorem canonicalWidth_nonneg (g : SmoothRiemannianMetric ThreeModel M)
    (o : TangentOrientationSection M) : 0 ≤ canonicalWidth g o :=
  classWidth_nonneg g (positiveFreeContractibleClass o)


theorem canonical_regularRepresentative_nonempty (o : TangentOrientationSection M) :
    Nonempty (RegularRepresentative (I := ThreeModel) (positiveFreeContractibleClass o)) :=
  regularRepresentative_nonempty (I := ThreeModel) (positiveFreeContractibleClass o)

theorem canonicalWidth_smooth_near_minimizer (g : SmoothRiemannianMetric ThreeModel M)
    (o : TangentOrientationSection M) {n : ℕ}
    (e : SmoothLoopEmbedding (I := ThreeModel) (Q := M) n) {η : ℝ} (hη : 0 < η) :
    ∃ Γ : RegularRepresentative (I := ThreeModel) (positiveFreeContractibleClass o),
      familyMaximum g Γ.1 < canonicalWidth g o + η ∧
        HasContinuousSmoothLoopJets e Γ.1 :=
  rfs_width_finiteness g (positiveFreeContractibleClass o) e hη


theorem canonical_regularRepresentative_not_null
    (o : TangentOrientationSection M)
    (Γ : RegularRepresentative (I := ThreeModel) (positiveFreeContractibleClass o)) (q : M) :
    ¬ ContinuousMap.Homotopic (contractibleRegularLoopInclusion.comp Γ.1)
      (ContinuousMap.const (Sphere 2)
        (⟨constantLoops q, isContractibleLoop_constant q⟩ : ContractibleContinuousLoop M)) := by
  intro h
  apply positiveFreeContractibleClass_nontrivial o q
  exact Γ.2.symm.trans ((FreeHomotopyClass.mk_eq_mk_iff _ _).mpr h)

theorem rfs_canonical_short_loop_fillings (g : SmoothRiemannianMetric ThreeModel M)
    (o : TangentOrientationSection M) :
    ∃ σ K₀ : ℝ, 0 < σ ∧ 0 ≤ K₀ ∧
      (∀ (γ : ContinuousFreeLoop M), IsLipschitzLoop g γ → loopLength g γ < σ →
        ∃ u : DiskCompetitor g γ, diskArea g u.1.map ≤ K₀ * loopLength g γ ^ 2) ∧
      (∀ (K : Type uK) [TopologicalSpace K] [CompactSpace K]
        (Γ : RegularFamily (I := ThreeModel) (Q := M) K),
        (∀ k, loopLength g (Γ k).1.toContinuousLoop < σ) →
        ∃ F : C(Icc (0 : ℝ) 1 × K,
            ContractibleRegularLoop (I := ThreeModel) (Q := M)),
          (∀ k, F (⟨0, by simp⟩, k) = Γ k) ∧
          ∀ k, F (⟨1, by simp⟩, k) = constantContractibleRegularLoop ((Γ k).1 0)) ∧
      (∀ Γ : RegularRepresentative (I := ThreeModel) (positiveFreeContractibleClass o),
        ∃ k : Sphere 2, σ ≤ loopLength g (Γ.1 k).1.toContinuousLoop) := by
  classical
  obtain ⟨σ, K₀, hσ, hK₀, hfill, hcontract, hnull⟩ := rfs_short_loop_fillings.{uK} g
  refine ⟨σ, K₀, hσ, hK₀, hfill, hcontract, ?_⟩
  intro Γ
  by_contra h
  have hshort : ∀ k, loopLength g (Γ.1 k).1.toContinuousLoop < σ := by
    intro k
    exact lt_of_not_ge (fun hk => h ⟨k, hk⟩)
  obtain ⟨q, hq⟩ := hnull (fun q => (rfs_homotopy_groups q).1) Γ.1 hshort
  exact canonical_regularRepresentative_not_null o Γ q hq

theorem canonicalWidth_scale (g : SmoothRiemannianMetric ThreeModel M)
    (o : TangentOrientationSection M) {c : ℝ} (hc : 0 < c) :
    canonicalWidth (scaleMetric c hc g) o = c * canonicalWidth g o :=
  classWidth_scale g hc (positiveFreeContractibleClass o)

variable {N : Type u} [TopologicalSpace N] [ChartedSpace ThreeSpace N]
  [IsManifold ThreeModel ∞ N] [T2Space N] [CompactSpace N]
  [ConnectedSpace N] [SimplyConnectedSpace N]

theorem rfs_canonical_width_lipschitz
    (g : SmoothRiemannianMetric ThreeModel M) (h : SmoothRiemannianMetric ThreeModel N)
    (oM : TangentOrientationSection M) (oN : TangentOrientationSection N)
    (f : C(M, N)) (hdegree : orientedDegree oM oN f = 1) (L : ℝ≥0)
    (hf : ∀ x y, riemannianEDistOf h (f x) (f y) ≤
      (L : ℝ≥0∞) * riemannianEDistOf g x y) :
    canonicalWidth h oN ≤ (L : ℝ) ^ 2 * canonicalWidth g oM := by
  have hw := rfs_width_lipschitz g h f L hf (positiveFreeContractibleClass oM)
  rw [positiveFreeContractibleClass_natural oM oN f hdegree] at hw
  exact hw

end DifferentialGeometry.PDE.RicciFlow.Extinction.Width
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Extinction/Width/CanonicalClass.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Extinction/Width/SurgeryWidthEvolution.lean ======
section


noncomputable section

universe u v

open Bundle Manifold Set Filter MeasureTheory CategoryTheory
open scoped Manifold ContDiff Topology ENNReal NNReal

namespace DifferentialGeometry.PDE.RicciFlow.Extinction.Width

open Surgery.Topology

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
private theorem riemannianEDist_le_of_metric_pullback
    {M : Type u} {N : Type v}
    [TopologicalSpace M] [ChartedSpace ThreeSpace M] [IsManifold ThreeModel ∞ M]
    [TopologicalSpace N] [ChartedSpace ThreeSpace N] [IsManifold ThreeModel ∞ N]
    (g : SmoothRiemannianMetric ThreeModel M) (h : SmoothRiemannianMetric ThreeModel N)
    (f : M → N) (hf : ContMDiff ThreeModel ThreeModel ∞ f)
    (hmetric : ∀ x v w, h.inner (f x)
      (mfderiv ThreeModel ThreeModel f x v) (mfderiv ThreeModel ThreeModel f x w) =
        g.inner x v w) (x y : M) :
    riemannianEDistOf h (f x) (f y) ≤ riemannianEDistOf g x y := by
  rw [edistOf_iInf, edistOf_iInf]
  refine le_iInf fun γ => le_iInf fun hγ => ?_
  have hmap : ContMDiff (𝓡∂ 1) ThreeModel 1 (γ.map hf.continuous) := by
    change ContMDiff (𝓡∂ 1) ThreeModel 1 (f ∘ γ)
    exact (hf.of_le (by simp)).comp hγ
  refine iInf_le_of_le (γ.map hf.continuous) (iInf_le_of_le hmap ?_)
  apply le_of_eq
  apply lintegral_congr
  intro t
  have hderiv : mfderiv (𝓡∂ 1) ThreeModel (γ.map hf.continuous) t 1 =
      mfderiv ThreeModel ThreeModel f (γ t) (mfderiv (𝓡∂ 1) ThreeModel γ t 1) := by
    change mfderiv (𝓡∂ 1) ThreeModel (f ∘ γ) t 1 = _
    exact mfderiv_comp_apply t ((hf.mdifferentiable (by simp)) (γ t))
      ((hγ.mdifferentiable one_ne_zero) t) 1
  change ENNReal.ofReal (Real.sqrt (h.inner (f (γ t))
    (mfderiv (𝓡∂ 1) ThreeModel (γ.map hf.continuous) t 1) (mfderiv (𝓡∂ 1) ThreeModel (γ.map hf.continuous) t 1))) = _
  rw [hderiv, hmetric]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
private theorem riemannianEDist_eq_of_diffeomorph_metric_pullback
    {M : Type u} {N : Type v}
    [TopologicalSpace M] [ChartedSpace ThreeSpace M] [IsManifold ThreeModel ∞ M]
    [TopologicalSpace N] [ChartedSpace ThreeSpace N] [IsManifold ThreeModel ∞ N]
    (g : SmoothRiemannianMetric ThreeModel M) (h : SmoothRiemannianMetric ThreeModel N)
    (e : M ≃ₘ⟮ThreeModel, ThreeModel⟯ N)
    (hmetric : ∀ x v w, h.inner (e x)
      (mfderiv ThreeModel ThreeModel e x v) (mfderiv ThreeModel ThreeModel e x w) =
        g.inner x v w) (x y : M) :
    riemannianEDistOf h (e x) (e y) = riemannianEDistOf g x y := by
  have hsymm : ∀ z v w, g.inner (e.symm z)
      (mfderiv ThreeModel ThreeModel e.symm z v)
      (mfderiv ThreeModel ThreeModel e.symm z w) = h.inner z v w := by
    intro z v w
    have hd := (e.toOpenPartialHomeomorph_mdifferentiable (by simp)).comp_symm_deriv
      (x := z) (by trivial)
    have hdv := congrArg (fun L => L v) hd
    have hdw := congrArg (fun L => L w) hd
    change mfderiv ThreeModel ThreeModel e (e.symm z)
      (mfderiv ThreeModel ThreeModel e.symm z v) = v at hdv
    change mfderiv ThreeModel ThreeModel e (e.symm z)
      (mfderiv ThreeModel ThreeModel e.symm z w) = w at hdw
    have hh := hmetric (e.symm z)
      (mfderiv ThreeModel ThreeModel e.symm z v)
      (mfderiv ThreeModel ThreeModel e.symm z w)
    calc
      g.inner (e.symm z) (mfderiv ThreeModel ThreeModel e.symm z v)
          (mfderiv ThreeModel ThreeModel e.symm z w) = h.inner (e (e.symm z)) v w := by
        simpa only [hdv, hdw] using hh.symm
      _ = h.inner z v w := congrArg
        (fun q => (h.inner q : ThreeSpace →L[ℝ] ThreeSpace →L[ℝ] ℝ) v w)
        (e.apply_symm_apply z)
  apply le_antisymm
  · exact riemannianEDist_le_of_metric_pullback g h e e.contMDiff hmetric x y
  · simpa only [e.symm_apply_apply] using
      riemannianEDist_le_of_metric_pullback h g e.symm e.symm.contMDiff hsymm (e x) (e y)

private theorem integralHomologyMap_comp_apply {X Y Z : Type u}
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    (n : ℕ) (f : C(X, Y)) (g : C(Y, Z)) (a : IntegralHomology X n) :
    integralHomologyMap n g (integralHomologyMap n f a) =
      integralHomologyMap n (g.comp f) a := by
  have h := (integralHomologyFunctor n).map_comp (TopCat.ofHom f) (TopCat.ofHom g)
  exact congrArg (fun F => F a) h.symm

private theorem integralHomologyMap_id_apply {X : Type u} [TopologicalSpace X]
    (n : ℕ) (a : IntegralHomology X n) :
    integralHomologyMap n (ContinuousMap.id X) a = a := by
  have h := (integralHomologyFunctor n).map_id (TopCat.of X)
  exact congrArg (fun F => F a) h

theorem canonicalWidth_eq_of_isometry
    {M N : Type u} [TopologicalSpace M] [ChartedSpace ThreeSpace M]
    [IsManifold ThreeModel ∞ M] [T2Space M] [CompactSpace M]
    [ConnectedSpace M] [SimplyConnectedSpace M]
    [TopologicalSpace N] [ChartedSpace ThreeSpace N]
    [IsManifold ThreeModel ∞ N] [T2Space N] [CompactSpace N]
    [ConnectedSpace N] [SimplyConnectedSpace N]
    (g : SmoothRiemannianMetric ThreeModel M) (h : SmoothRiemannianMetric ThreeModel N)
    (oM : TangentOrientationSection M) (oN : TangentOrientationSection N)
    (e : M ≃ₜ N)
    (he : ∀ x y, riemannianEDistOf h (e x) (e y) = riemannianEDistOf g x y)
    (horient : integralHomologyMap 3 (e : C(M, N)) (fundamentalClass oM) =
      fundamentalClass oN) : canonicalWidth h oN = canonicalWidth g oM := by
  have hcomp : (e.symm : C(N, M)).comp (e : C(M, N)) = ContinuousMap.id M := by
    ext x
    exact e.symm_apply_apply x
  have hinverse : integralHomologyMap 3 (e.symm : C(N, M)) (fundamentalClass oN) =
      fundamentalClass oM := by
    rw [← horient, integralHomologyMap_comp_apply, hcomp, integralHomologyMap_id_apply]
  have hdegree : orientedDegree oM oN (e : C(M, N)) = 1 :=
    (orientedDegree_eq_iff oM oN (e : C(M, N)) 1).mpr (by simpa using horient)
  have hdegreeSymm : orientedDegree oN oM (e.symm : C(N, M)) = 1 :=
    (orientedDegree_eq_iff oN oM (e.symm : C(N, M)) 1).mpr (by simpa using hinverse)
  have hforward := rfs_canonical_width_lipschitz g h oM oN (e : C(M, N)) hdegree 1
    (fun x y => calc
      riemannianEDistOf h ((e : C(M, N)) x) ((e : C(M, N)) y) =
          riemannianEDistOf g x y := he x y
      _ ≤ (1 : ℝ≥0∞) * riemannianEDistOf g x y := by simp only [one_mul, le_refl])
  have hbackward := rfs_canonical_width_lipschitz h g oN oM (e.symm : C(N, M)) hdegreeSymm 1
    (fun x y => calc
      riemannianEDistOf g ((e.symm : C(N, M)) x) ((e.symm : C(N, M)) y) =
          riemannianEDistOf h x y := by
        convert! (he (e.symm x) (e.symm y)).symm using 1;
          simp only [e.apply_symm_apply]
      _ ≤ (1 : ℝ≥0∞) * riemannianEDistOf h x y := by simp only [one_mul, le_refl])
  exact le_antisymm (by simpa using hforward) (by simpa using hbackward)

def componentDiffeomorph (P : OrientedThreeStage.{u}) [ConnectedSpace P.Carrier]
    (c : ConnectedComponents P.Carrier) :
    (P.component c).Carrier ≃ₘ⟮ThreeModel, ThreeModel⟯ P.Carrier where
  toFun := Subtype.val
  invFun x := ⟨x, Subsingleton.elim _ _⟩
  left_inv x := Subtype.ext rfl
  right_inv _ := rfl
  contMDiff_toFun := contMDiff_subtype_val
  contMDiff_invFun := by
    intro x
    exact codRestr_contMDiffAt (V := P.componentOpen c)
      (f := id) (fun _ => Subsingleton.elim _ _) contMDiffAt_id


theorem componentDiffeomorph_metric (P : OrientedThreeStage.{u}) [ConnectedSpace P.Carrier]
    (g : P.Metric) (c : ConnectedComponents P.Carrier)
    (x : (P.component c).Carrier) (v w : TangentSpace ThreeModel x) :
    g.inner (componentDiffeomorph P c x)
      (mfderiv ThreeModel ThreeModel (componentDiffeomorph P c) x v)
      (mfderiv ThreeModel ThreeModel (componentDiffeomorph P c) x w) =
      (P.componentMetric g c).inner x v w := by
  have hv := mfderiv_subtype_val_apply (I := ThreeModel) (P.componentOpen c) x v
  have hw := mfderiv_subtype_val_apply (I := ThreeModel) (P.componentOpen c) x w
  exact congrArg₂ (fun a b : ThreeSpace =>
    (g.inner x.1 : ThreeSpace →L[ℝ] ThreeSpace →L[ℝ] ℝ) a b) hv hw


theorem componentDiffeomorph_positive (P : OrientedThreeStage.{u}) [ConnectedSpace P.Carrier]
    (c : ConnectedComponents P.Carrier) :
    PreservesTangentOrientation (P.component c).orientation P.orientation
      (componentDiffeomorph P c) := by
  refine ⟨(componentDiffeomorph P c).contMDiff, ?_⟩
  intro x
  have hd : mfderiv ThreeModel ThreeModel (componentDiffeomorph P c) x =
      ContinuousLinearMap.id ℝ ThreeSpace :=
    mfderiv_subtype_val (P.componentOpen c) x
  have hbij : Function.Bijective (mfderiv ThreeModel ThreeModel (componentDiffeomorph P c) x) := by
    rw [hd]
    exact Function.bijective_id
  refine ⟨hbij, ?_⟩
  unfold PreservesTangentOrientationAt
  have he : LinearEquiv.ofBijective
      (mfderiv ThreeModel ThreeModel (componentDiffeomorph P c) x).toLinearMap hbij =
      LinearEquiv.refl ℝ ThreeSpace := by
    ext v
    change mfderiv ThreeModel ThreeModel (componentDiffeomorph P c) x v = v
    rw [hd]
    rfl
  have hm := congrArg (fun e : ThreeSpace ≃ₗ[ℝ] ThreeSpace =>
    Orientation.map (Fin 3) e (P.orientation.orientation x.1)) he
  have hr := congrArg (fun e : Orientation ℝ ThreeSpace (Fin 3) ≃
      Orientation ℝ ThreeSpace (Fin 3) => e (P.orientation.orientation x.1))
    (Orientation.map_refl (R := ℝ) (M := ThreeSpace) (Fin 3))
  exact hm.trans hr

private theorem le_liminf_of_eventually_le_mul {a : ℝ≥0∞} {t : ℝ}
    {v : ℝ → ℝ≥0∞} {ell : ℝ → ℝ}
    (hell : Tendsto ell (𝓝[<] t) (𝓝 1))
    (h : ∀ᶠ s in 𝓝[<] t, a ≤ ENNReal.ofReal ((ell s) ^ 2) * v s) :
    a ≤ liminf v (𝓝[<] t) := by
  let m : ℝ → ℝ≥0∞ := fun s => ENNReal.ofReal ((ell s) ^ 2)
  have hm : Tendsto m (𝓝[<] t) (𝓝 1) := by
    simpa only [m, Function.comp_def, one_pow, ENNReal.ofReal_one] using
      ENNReal.continuous_ofReal.continuousAt.tendsto.comp (hell.pow 2)
  have hsup : limsup m (𝓝[<] t) = 1 := hm.limsup_eq
  have hprod : liminf (m * v) (𝓝[<] t) ≤ liminf v (𝓝[<] t) := by
    have hmul := ENNReal.liminf_mul_le (u := m) (v := v) (f := 𝓝[<] t)
      (Or.inl (by rw [hsup]; exact one_ne_zero))
      (Or.inl (by rw [hsup]; exact ENNReal.one_ne_top))
    simpa only [hsup, one_mul] using hmul
  exact (Filter.le_liminf_of_le (by isBoundedDefault) h).trans hprod

section FixedCarriers

variable {M N : Type u} [TopologicalSpace M] [ChartedSpace ThreeSpace M]
  [IsManifold ThreeModel ∞ M] [T2Space M] [CompactSpace M]
  [ConnectedSpace M] [SimplyConnectedSpace M]
  [TopologicalSpace N] [ChartedSpace ThreeSpace N]
  [IsManifold ThreeModel ∞ N] [T2Space N] [CompactSpace N]
  [ConnectedSpace N] [SimplyConnectedSpace N]

theorem rfs_comparison_width_transition
    (oM : TangentOrientationSection M) (oN : TangentOrientationSection N)
    (hcomposition : ∀ (g : SmoothRiemannianMetric ThreeModel M)
      (h : SmoothRiemannianMetric ThreeModel N) (f : C(M, N)) (L : ℝ≥0),
      FreeHomotopyClass.map (contractibleLoopPostcompose f)
        (positiveFreeContractibleClass oM) = positiveFreeContractibleClass oN →
      (∀ x y, riemannianEDistOf h (f x) (f y) ≤
        (L : ℝ≥0∞) * riemannianEDistOf g x y) →
      canonicalWidth h oN ≤ (L : ℝ) ^ 2 * canonicalWidth g oM)
    (g : ℝ → SmoothRiemannianMetric ThreeModel M)
    (h : SmoothRiemannianMetric ThreeModel N) (f : C(M, N))
    (hclass : FreeHomotopyClass.map (contractibleLoopPostcompose f)
      (positiveFreeContractibleClass oM) = positiveFreeContractibleClass oN)
    {t : ℝ} (ell : ℝ → ℝ) (hell : Tendsto ell (𝓝[<] t) (𝓝 1))
    (hlip : ∀ᶠ s in 𝓝[<] t, 0 ≤ ell s ∧
      ∀ x y, riemannianEDistOf h (f x) (f y) ≤
        ENNReal.ofReal (ell s) * riemannianEDistOf (g s) x y) :
    ENNReal.ofReal (canonicalWidth h oN) ≤
      liminf (fun s => ENNReal.ofReal (canonicalWidth (g s) oM)) (𝓝[<] t) := by
  apply le_liminf_of_eventually_le_mul hell
  filter_upwards [hlip] with s hs
  let L : ℝ≥0 := ⟨ell s, hs.1⟩
  have hf : ∀ x y, riemannianEDistOf h (f x) (f y) ≤
      (L : ℝ≥0∞) * riemannianEDistOf (g s) x y := by
    have hcast : (L : ℝ≥0∞) = ENNReal.ofReal (ell s) := ENNReal.coe_nnreal_eq L
    intro x y
    calc
      riemannianEDistOf h (f x) (f y) ≤
          ENNReal.ofReal (ell s) * riemannianEDistOf (g s) x y := hs.2 x y
      _ = (L : ℝ≥0∞) * riemannianEDistOf (g s) x y :=
        congrArg (fun z : ℝ≥0∞ => z * riemannianEDistOf (g s) x y) hcast.symm
  have hw := hcomposition (g s) h f L hclass hf
  have he := ENNReal.ofReal_le_ofReal hw
  change ENNReal.ofReal (canonicalWidth h oN) ≤
    ENNReal.ofReal ((ell s) ^ 2 * canonicalWidth (g s) oM) at he
  simpa only [ENNReal.ofReal_mul (sq_nonneg (ell s))] using he

end FixedCarriers

def componentWidth (P : OrientedThreeStage.{u}) (g : P.Metric)
    (c : ConnectedComponents P.Carrier)
    (hSC : SimplyConnectedSpace (P.component c).Carrier) : ℝ :=
  let := P.component_connected c
  let := hSC
  canonicalWidth (P.componentMetric g c) (P.component c).orientation

theorem componentWidth_nonneg (P : OrientedThreeStage.{u}) (g : P.Metric)
    (c : ConnectedComponents P.Carrier)
    (hSC : SimplyConnectedSpace (P.component c).Carrier) :
    0 ≤ componentWidth P g c hSC := by
  let := P.component_connected c
  let := hSC
  exact canonicalWidth_nonneg (P.componentMetric g c) (P.component c).orientation

theorem continuousOn_componentWidth_metricFamily (P : OrientedThreeStage.{u})
    (D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval)
    (g : ℝ → P.Metric)
    (hg : DifferentialGeometry.Geometry.Curvature.MetricFamilySmoothOn D g)
    (c : ConnectedComponents P.Carrier)
    (hSC : SimplyConnectedSpace (P.component c).Carrier) :
    ContinuousOn (fun t => componentWidth P (g t) c hSC) D.carrier := by
  let := P.component_connected c
  let := hSC
  apply continuousOn_iff_continuous_domRestrict.mpr
  rw [continuous_iff_continuousAt]
  intro t₀
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let A := componentWidth P (g t₀) c hSC
  have hA : 0 ≤ A := componentWidth_nonneg P (g t₀) c hSC
  let δ := min (1 / 2 : ℝ) (ε / (A + 1))
  have hδ : 0 < δ := lt_min (by norm_num) (div_pos hε (by positivity))
  have hδone : δ < 1 := (min_le_left _ _).trans_lt (by norm_num)
  have hδA : δ * A < ε := by
    have hh := (le_div_iff₀ (show 0 < A + 1 by positivity)).mp
      (show δ ≤ ε / (A + 1) from min_le_right _ _)
    nlinarith
  filter_upwards [eventually_uniform_relative_metric_bound D g hg t₀ hδ] with t ht
  have hrestrict : ∀ q (v : TangentSpace ThreeModel q),
      |(P.componentMetric (g t) c).inner q v v -
        (P.componentMetric (g t₀) c).inner q v v| ≤
      δ * (P.componentMetric (g t₀) c).inner q v v := by
    intro q v
    exact ht q.1 v
  rw [Real.dist_eq]
  exact (classWidth_relative_metric_bound (P.componentMetric (g t₀) c)
    (P.componentMetric (g t) c) hδ.le hδone hrestrict
    (positiveFreeContractibleClass (P.component c).orientation)).trans_lt hδA

theorem rfs_actual_width_jump {H : ObservedHistory.{u}} {i : Fin H.eventCount}
    {parameters : CutoffParameters} (G : GeometricCutoffRecord H i parameters)
    (hSC : ∀ p : ConnectedComponents (H.stage i.castSucc).Carrier,
      SimplyConnectedSpace ((H.stage i.castSucc).component p).Carrier)
    (c : ConnectedComponents (H.stage i.succ).Carrier) :
    letI := hSC (G.transition.childParent c)
    ENNReal.ofReal (componentWidth (H.stage i.succ) (H.event i).outputMetric c
      (G.transition.child_simplyConnected c)) ≤
      liminf (fun s => ENNReal.ofReal
        (componentWidth (H.stage i.castSucc) ((H.event i).incoming.flow.base.metric s)
          (G.transition.childParent c) (hSC (G.transition.childParent c))))
        (𝓝[<] (H.time i.succ)) := by
  let := (H.stage i.castSucc).component_connected (G.transition.childParent c)
  let := (H.stage i.succ).component_connected c
  let := hSC (G.transition.childParent c)
  let := G.transition.child_simplyConnected c
  obtain ⟨f, _hsupport, hdegree, s₀, hs₀, ell, hell, hlim, hlip⟩ :=
    G.rfs_child_comparison hSC
  have hdeg : orientedDegree (G.Parent c).orientation (G.Child c).orientation (f c) = 1 := by
    apply (orientedDegree_eq_iff _ _ _ 1).mpr
    simpa only [one_smul] using hdegree c
  have hcomp : ∀ (g : (G.Parent c).Metric) (h : (G.Child c).Metric)
      (f : C((G.Parent c).Carrier, (G.Child c).Carrier)) (L : ℝ≥0),
      FreeHomotopyClass.map (contractibleLoopPostcompose f)
          (positiveFreeContractibleClass (G.Parent c).orientation) =
        positiveFreeContractibleClass (G.Child c).orientation →
      (∀ x y, riemannianEDistOf h (f x) (f y) ≤
        (L : ℝ≥0∞) * riemannianEDistOf g x y) →
      canonicalWidth h (G.Child c).orientation ≤
        (L : ℝ) ^ 2 * canonicalWidth g (G.Parent c).orientation := by
    intro g h f L hclass hf
    have hw := rfs_width_lipschitz g h f L hf
      (positiveFreeContractibleClass (G.Parent c).orientation)
    rw [hclass] at hw
    exact hw
  apply rfs_comparison_width_transition (G.Parent c).orientation (G.Child c).orientation
    hcomp _ _ (f c)
    (positiveFreeContractibleClass_natural _ _ (f c) hdeg) ell hlim
  filter_upwards [Ioo_mem_nhdsLT hs₀.2] with s hs
  exact ⟨le_trans zero_le_one (hell s hs), hlip c s hs⟩

def historyStageAt (H : ObservedHistory.{u}) (t : Icc (0 : ℝ) H.horizon) :
    Fin (H.eventCount + 1) :=
  (Finset.univ.filter (fun j => H.time j ≤ t.1)).max' (by
    refine ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    simpa only [H.time_zero] using t.2.1)


def historyStageTime (H : ObservedHistory.{u}) (j : Fin (H.eventCount + 1)) :
    Icc (0 : ℝ) H.horizon :=
  ⟨H.time j, by
    constructor
    · rw [← H.time_zero]
      exact H.time_strictMono.monotone (Fin.zero_le j)
    · exact (H.time_strictMono.monotone (Fin.le_last j)).trans H.time_le_horizon⟩

theorem historyStageAt_stageTime (H : ObservedHistory.{u})
    (j : Fin (H.eventCount + 1)) : historyStageAt H (historyStageTime H j) = j := by
  apply le_antisymm
  · apply Finset.max'_le
    intro k hk
    exact H.time_strictMono.le_iff_le.mp (Finset.mem_filter.mp hk).2
  · apply Finset.le_max'
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl⟩

def historyStageMetric (H : ObservedHistory.{u}) (j : Fin (H.eventCount + 1)) :
    ℝ → (H.stage j).Metric :=
  Fin.lastCases
    (if h : H.time (Fin.last H.eventCount) < H.horizon then
      (H.finalSlab h).flow.base.metric
    else fun _ => H.initialMetric (Fin.last H.eventCount))
    (fun i => (H.event i).incoming.flow.base.metric) j

def historyWidth (H : ObservedHistory.{u})
    (h0 : ∀ c : ConnectedComponents (H.stage 0).Carrier,
      SimplyConnectedSpace ((H.stage 0).component c).Carrier)
    (terminal : ConnectedComponents (H.stage (Fin.last H.eventCount)).Carrier)
    (t : Icc (0 : ℝ) H.horizon) : ℝ :=
  let j := historyStageAt H t
  let c := (finiteAncestorChain H terminal).component j
  componentWidth (H.stage j) (historyStageMetric H j t.1) c
    (rfs_simply_connected_history H h0 j c)

theorem historyWidth_nonneg (H : ObservedHistory.{u})
    (h0 : ∀ c : ConnectedComponents (H.stage 0).Carrier,
      SimplyConnectedSpace ((H.stage 0).component c).Carrier)
    (terminal : ConnectedComponents (H.stage (Fin.last H.eventCount)).Carrier)
    (t : Icc (0 : ℝ) H.horizon) : 0 ≤ historyWidth H h0 terminal t := by
  exact componentWidth_nonneg _ _ _ _

section InitialData

variable {M N : Type u} [TopologicalSpace M] [ChartedSpace ThreeSpace M]
  [IsManifold ThreeModel ∞ M] [T2Space M] [CompactSpace M]
  [ConnectedSpace M] [SimplyConnectedSpace M]
  [TopologicalSpace N] [ChartedSpace ThreeSpace N]
  [IsManifold ThreeModel ∞ N] [T2Space N] [CompactSpace N]
  [ConnectedSpace N] [SimplyConnectedSpace N]

omit [ConnectedSpace M] [ConnectedSpace N]
  [SimplyConnectedSpace M] [SimplyConnectedSpace N] in
theorem integralHomologyMap_fundamentalClass_of_preservesTangentOrientation
    (oM : TangentOrientationSection M) (oN : TangentOrientationSection N)
    (e : M ≃ₜ N) (he : PreservesTangentOrientation oM oN e) :
    integralHomologyMap 3 (e : C(M, N)) (fundamentalClass oM) = fundamentalClass oN := by
  have hlocOn : IsLocalDiffeomorphOn ThreeModel ThreeModel ∞ (e : M → N) Set.univ :=
    ContMDiffOn.isLocalDiffeomorphOn_of_isInvertible_mfderiv
      (fun x _ => (he.1 x).contMDiffWithinAt) isOpen_univ (by simp)
      (fun x _ => by
        obtain ⟨hbij, -⟩ := he.2 x
        let L : TangentSpace ThreeModel x ≃ₗ[ℝ] TangentSpace ThreeModel (e x) :=
          LinearEquiv.ofBijective
            (mfderiv ThreeModel ThreeModel (e : M → N) x).toLinearMap hbij
        refine ⟨L.toContinuousLinearEquiv,
          ContinuousLinearMap.ext fun v => rfl⟩)
  have hloc : IsLocalDiffeomorph ThreeModel ThreeModel ∞ (e : M → N) :=
    fun x => hlocOn ⟨x, Set.mem_univ x⟩
  let E : M ≃ₘ⟮ThreeModel, ThreeModel⟯ N :=
    hloc.diffeomorphOfBijective e.bijective
  have hE : PreservesTangentOrientation oM oN E := he
  have hcm : (⟨⇑E, E.continuous⟩ : C(M, N)) = (e : C(M, N)) := by
    ext x
    rfl
  have hnat := fundamentalClass_natural_diffeomorph oM oN E hE
  rw [hcm] at hnat
  exact hnat

omit [SimplyConnectedSpace M] in
theorem familyMaximum_scale (g : SmoothRiemannianMetric ThreeModel M)
    (Γ : RegularFamily (I := ThreeModel) (Q := M) (Sphere 2)) {c : ℝ} (hc : 0 < c) :
    familyMaximum (scaleMetric c hc g) Γ = c * familyMaximum g Γ := by
  have hpoint (k : Sphere 2) :
      regularLeastArea (scaleMetric c hc g) (Γ k) = c * regularLeastArea g (Γ k) :=
    leastArea_scale g hc (Γ k).1.toContinuousLoop (Γ k).2 ((Γ k).1.isLipschitz g)
  apply le_antisymm
  · exact familyMaximum_le_mul g (scaleMetric c hc g) hc.le Γ (fun k => (hpoint k).le)
  · obtain ⟨k, hk⟩ := familyMaximum_attained g Γ
    rw [hk, ← hpoint k]
    exact regularLeastArea_le_familyMaximum (scaleMetric c hc g) Γ k

theorem initial_regular_width_data (g₀ : SmoothRiemannianMetric ThreeModel M)
    (o : TangentOrientationSection M) :
    ∃ Γ₀ : RegularRepresentative (I := ThreeModel) (positiveFreeContractibleClass o),
      0 ≤ canonicalWidth g₀ o ∧ canonicalWidth g₀ o ≤ familyMaximum g₀ Γ₀.1 ∧
      ∀ (lam : ℝ) (hlam : 0 < lam),
        familyMaximum (scaleMetric lam hlam g₀) Γ₀.1 = lam * familyMaximum g₀ Γ₀.1 := by
  obtain ⟨Γ₀⟩ := canonical_regularRepresentative_nonempty o
  exact ⟨Γ₀, canonicalWidth_nonneg g₀ o,
    classWidth_le_familyMaximum g₀ (positiveFreeContractibleClass o) Γ₀,
    fun _ hlam => familyMaximum_scale g₀ Γ₀.1 hlam⟩

end InitialData

theorem historyStageAt_of_mem_incoming (H : ObservedHistory.{u})
    (i : Fin H.eventCount) (t : Icc (0 : ℝ) H.horizon)
    (ht : t.1 ∈ Ico (H.time i.castSucc) (H.time i.succ)) :
    historyStageAt H t = i.castSucc := by
  apply le_antisymm
  · apply Finset.max'_le
    intro k hk
    have hkt : H.time k < H.time i.succ := (Finset.mem_filter.mp hk).2.trans_lt ht.2
    have hki : k < i.succ := H.time_strictMono.lt_iff_lt.mp hkt
    have hcast : i.castSucc.val = i.val := rfl
    have hsucc : i.succ.val = i.val + 1 := rfl
    have hval : k.val < i.succ.val := hki
    change k.val ≤ i.castSucc.val
    omega
  · apply Finset.le_max'
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht.1⟩

theorem historyStageAt_of_mem_final (H : ObservedHistory.{u})
    (t : Icc (0 : ℝ) H.horizon) (ht : H.time (Fin.last H.eventCount) ≤ t.1) :
    historyStageAt H t = Fin.last H.eventCount := by
  apply le_antisymm (Fin.le_last _)
  apply Finset.le_max'
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht⟩

theorem historyStageMetric_initial (H : ObservedHistory.{u})
    (j : Fin (H.eventCount + 1)) :
    historyStageMetric H j (H.time j) = H.initialMetric j := by
  cases j using Fin.lastCases with
  | last =>
    simp only [historyStageMetric, Fin.lastCases_last]
    split_ifs with h
    · exact H.final_initial h
    · rfl
  | cast i =>
    simpa only [historyStageMetric, Fin.lastCases_castSucc] using H.event_initial i

theorem historyWidth_stageTime (H : ObservedHistory.{u})
    (h0 : ∀ c : ConnectedComponents (H.stage 0).Carrier,
      SimplyConnectedSpace ((H.stage 0).component c).Carrier)
    (terminal : ConnectedComponents (H.stage (Fin.last H.eventCount)).Carrier)
    (j : Fin (H.eventCount + 1)) :
    historyWidth H h0 terminal (historyStageTime H j) =
      componentWidth (H.stage j) (H.initialMetric j)
        ((finiteAncestorChain H terminal).component j)
        (rfs_simply_connected_history H h0 j _) := by
  let W : Fin (H.eventCount + 1) → ℝ → ℝ := fun k s =>
    componentWidth (H.stage k) (historyStageMetric H k s)
      ((finiteAncestorChain H terminal).component k)
      (rfs_simply_connected_history H h0 k _)
  change W (historyStageAt H (historyStageTime H j)) (H.time j) = _
  rw [historyStageAt_stageTime]
  exact congrArg (fun g : (H.stage j).Metric => componentWidth (H.stage j) g
    ((finiteAncestorChain H terminal).component j)
    (rfs_simply_connected_history H h0 j _)) (historyStageMetric_initial H j)

theorem historyWidth_incoming (H : ObservedHistory.{u})
    (h0 : ∀ c : ConnectedComponents (H.stage 0).Carrier,
      SimplyConnectedSpace ((H.stage 0).component c).Carrier)
    (terminal : ConnectedComponents (H.stage (Fin.last H.eventCount)).Carrier)
    (i : Fin H.eventCount) (t : Icc (0 : ℝ) H.horizon)
    (ht : t.1 ∈ Ico (H.time i.castSucc) (H.time i.succ)) :
    historyWidth H h0 terminal t =
      componentWidth (H.stage i.castSucc) ((H.event i).incoming.flow.base.metric t.1)
        ((finiteAncestorChain H terminal).component i.castSucc)
        (rfs_simply_connected_history H h0 i.castSucc _) := by
  let W : Fin (H.eventCount + 1) → ℝ → ℝ := fun k s =>
    componentWidth (H.stage k) (historyStageMetric H k s)
      ((finiteAncestorChain H terminal).component k)
      (rfs_simply_connected_history H h0 k _)
  change W (historyStageAt H t) t.1 = _
  rw [historyStageAt_of_mem_incoming H i t ht]
  simp only [W, historyStageMetric, Fin.lastCases_castSucc]

def historyStageDomain (H : ObservedHistory.{u}) (j : Fin (H.eventCount + 1)) : Set ℝ :=
  Fin.lastCases (Icc (H.time (Fin.last H.eventCount)) H.horizon)
    (fun i => Ico (H.time i.castSucc) (H.time i.succ)) j

theorem historyStageAt_mem (H : ObservedHistory.{u}) (t : Icc (0 : ℝ) H.horizon) :
    t.1 ∈ historyStageDomain H (historyStageAt H t) := by
  have hmem : historyStageAt H t ∈ Finset.univ.filter (fun k => H.time k ≤ t.1) := by
    unfold historyStageAt
    exact Finset.max'_mem _ _
  have hstart : H.time (historyStageAt H t) ≤ t.1 := (Finset.mem_filter.mp hmem).2
  generalize hj : historyStageAt H t = j at *
  cases j using Fin.lastCases with
  | last =>
    simp only [historyStageDomain, Fin.lastCases_last, Set.mem_Icc]
    exact ⟨hstart, t.2.2⟩
  | cast i =>
    simp only [historyStageDomain, Fin.lastCases_castSucc, Set.mem_Ico]
    refine ⟨hstart, ?_⟩
    by_contra h
    have hmem : i.succ ∈ Finset.univ.filter (fun k => H.time k ≤ t.1) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_of_not_gt h⟩
    have hle : i.succ ≤ historyStageAt H t := Finset.le_max' _ _ hmem
    rw [hj] at hle
    have hcast : i.castSucc.val = i.val := rfl
    have hsucc : i.succ.val = i.val + 1 := rfl
    have hval : i.succ.val ≤ i.castSucc.val := hle
    omega

theorem historyStageAt_eventually_eq_of_not_event (H : ObservedHistory.{u})
    (t : Icc (0 : ℝ) H.horizon)
    (ht : ∀ i : Fin H.eventCount, t.1 ≠ H.time i.succ) :
    ∀ᶠ s in 𝓝 t, historyStageAt H s = historyStageAt H t := by
  have hall : ∀ᶠ s in 𝓝 t, ∀ k : Fin (H.eventCount + 1),
      H.time k ≤ s.1 ↔ H.time k ≤ t.1 := by
    apply eventually_all.mpr
    intro k
    by_cases hk : k = 0
    · subst k
      exact Eventually.of_forall fun s => by simp [H.time_zero, s.2.1, t.2.1]
    have hne : H.time k ≠ t.1 := by
      obtain ⟨i, rfl⟩ := Fin.exists_succ_eq_of_ne_zero hk
      exact (ht i).symm
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · filter_upwards [(continuous_subtype_val.tendsto t).eventually (eventually_gt_nhds hlt)]
        with s hs
      simp [hs.le, hlt.le]
    · filter_upwards [(continuous_subtype_val.tendsto t).eventually (eventually_lt_nhds hgt)]
        with s hs
      simp [not_le.mpr hs, not_le.mpr hgt]
  filter_upwards [hall] with s hs
  have he : Finset.univ.filter (fun k => H.time k ≤ s.1) =
      Finset.univ.filter (fun k => H.time k ≤ t.1) := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, hs k]
  unfold historyStageAt
  simp only [he]

theorem historyStageAt_eventually_eq_right (H : ObservedHistory.{u})
    (t : Icc (0 : ℝ) H.horizon) :
    ∀ᶠ s in 𝓝[Ici t] t, historyStageAt H s = historyStageAt H t := by
  have hall : ∀ᶠ s in 𝓝[Ici t] t, ∀ k : Fin (H.eventCount + 1),
      H.time k ≤ s.1 ↔ H.time k ≤ t.1 := by
    apply eventually_all.mpr
    intro k
    by_cases hk : H.time k ≤ t.1
    · filter_upwards [self_mem_nhdsWithin] with s hs
      exact iff_of_true (hk.trans hs) hk
    · have hlt : t.1 < H.time k := lt_of_not_ge hk
      have he := (continuous_subtype_val.tendsto t).eventually (eventually_lt_nhds hlt)
      filter_upwards [he.filter_mono inf_le_left] with s hs
      exact iff_of_false (not_le.mpr hs) hk
  filter_upwards [hall] with s hs
  have he : Finset.univ.filter (fun k => H.time k ≤ s.1) =
      Finset.univ.filter (fun k => H.time k ≤ t.1) := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, hs k]
  unfold historyStageAt
  simp only [he]

theorem continuousOn_historyStageComponentWidth (H : ObservedHistory.{u})
    (j : Fin (H.eventCount + 1)) (c : ConnectedComponents (H.stage j).Carrier)
    (hSC : SimplyConnectedSpace ((H.stage j).component c).Carrier) :
    ContinuousOn (fun t => componentWidth (H.stage j) (historyStageMetric H j t) c hSC)
      (historyStageDomain H j) := by
  cases j using Fin.lastCases with
  | last =>
    simp only [historyStageMetric, historyStageDomain, Fin.lastCases_last]
    split_ifs with h
    · exact continuousOn_componentWidth_metricFamily _ _ _ (H.finalSlab h).equation.smoothMetric c hSC
    · exact continuous_const.continuousOn
  | cast i =>
    have hc := continuousOn_componentWidth_metricFamily _ _ _
      (H.event i).incoming.equation.smoothMetric c hSC
    change ContinuousOn (fun s => componentWidth (H.stage i.castSucc)
      ((H.event i).incoming.flow.base.metric s) c hSC)
      (Ico (H.time i.castSucc) (H.time i.succ)) at hc
    simpa only [historyStageMetric, historyStageDomain, Fin.lastCases_castSucc] using hc

private theorem historyWidth_tendsto_of_stage_eventually_constant (H : ObservedHistory.{u})
    (h0 : ∀ c : ConnectedComponents (H.stage 0).Carrier,
      SimplyConnectedSpace ((H.stage 0).component c).Carrier)
    (terminal : ConnectedComponents (H.stage (Fin.last H.eventCount)).Carrier)
    (t : Icc (0 : ℝ) H.horizon) (F : Filter (Icc (0 : ℝ) H.horizon))
    (hF : F ≤ 𝓝 t)
    (hstage : ∀ᶠ s in F, historyStageAt H s = historyStageAt H t) :
    Tendsto (historyWidth H h0 terminal) F (𝓝 (historyWidth H h0 terminal t)) := by
  let j := historyStageAt H t
  let c := (finiteAncestorChain H terminal).component j
  let hSC := rfs_simply_connected_history H h0 j c
  let f : ℝ → ℝ := fun s => componentWidth (H.stage j) (historyStageMetric H j s) c hSC
  have hc : ContinuousWithinAt f (historyStageDomain H j) t.1 :=
    continuousOn_historyStageComponentWidth H j c hSC t.1 (historyStageAt_mem H t)
  have hcoe : Tendsto (fun s : Icc (0 : ℝ) H.horizon => s.1) F
      (𝓝[historyStageDomain H j] t.1) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨(continuous_subtype_val.tendsto t).mono_left hF, ?_⟩
    filter_upwards [hstage] with s hs
    simpa only [hs] using historyStageAt_mem H s
  have heq : (fun s : Icc (0 : ℝ) H.horizon => f s.1) =ᶠ[F]
      historyWidth H h0 terminal := by
    filter_upwards [hstage] with s hs
    let W : Fin (H.eventCount + 1) → ℝ := fun k =>
      componentWidth (H.stage k) (historyStageMetric H k s.1)
        ((finiteAncestorChain H terminal).component k)
        (rfs_simply_connected_history H h0 k _)
    change W (historyStageAt H t) = W (historyStageAt H s)
    exact congrArg W hs.symm
  exact (Filter.Tendsto.comp hc hcoe).congr' heq

theorem historyWidth_initial_eq_of_isometry
    {M : Type u} [TopologicalSpace M] [ChartedSpace ThreeSpace M]
    [IsManifold ThreeModel ∞ M] [T2Space M] [CompactSpace M]
    [ConnectedSpace M] [SimplyConnectedSpace M]
    (g₀ : SmoothRiemannianMetric ThreeModel M) (o : TangentOrientationSection M)
    (H : ObservedHistory.{u})
    (h0 : ∀ c : ConnectedComponents (H.stage 0).Carrier,
      SimplyConnectedSpace ((H.stage 0).component c).Carrier)
    (e : M ≃ₜ (H.stage 0).Carrier)
    (he : ∀ x y, riemannianEDistOf (H.initialMetric 0) (e x) (e y) =
      riemannianEDistOf g₀ x y)
    (horient : integralHomologyMap 3 (e : C(M, (H.stage 0).Carrier)) (fundamentalClass o) =
      fundamentalClass (H.stage 0).orientation)
    (terminal : ConnectedComponents (H.stage (Fin.last H.eventCount)).Carrier) :
    historyWidth H h0 terminal (historyStageTime H 0) = canonicalWidth g₀ o := by
  let : ConnectedSpace (H.stage 0).Carrier := e.connectedSpace_iff.mp inferInstance
  let : SimplyConnectedSpace (H.stage 0).Carrier :=
    e.symm.toHomotopyEquiv.simplyConnectedSpace
  let c := (finiteAncestorChain H terminal).component 0
  let := (H.stage 0).component_connected c
  let := h0 c
  let d := componentDiffeomorph (H.stage 0) c
  have hd : ∀ x y, riemannianEDistOf (H.initialMetric 0) (d x) (d y) =
      riemannianEDistOf ((H.stage 0).componentMetric (H.initialMetric 0) c) x y :=
    riemannianEDist_eq_of_diffeomorph_metric_pullback _ _ d
      (componentDiffeomorph_metric (H.stage 0) (H.initialMetric 0) c)
  have hpositive : integralHomologyMap 3
      (d : C(((H.stage 0).component c).Carrier, (H.stage 0).Carrier))
      (fundamentalClass ((H.stage 0).component c).orientation) =
        fundamentalClass (H.stage 0).orientation :=
    fundamentalClass_natural_diffeomorph ((H.stage 0).component c).orientation
      (H.stage 0).orientation d (componentDiffeomorph_positive (H.stage 0) c)
  have hw := canonicalWidth_eq_of_isometry _ _ _ _ d.toHomeomorph hd hpositive
  rw [historyWidth_stageTime]
  change canonicalWidth ((H.stage 0).componentMetric (H.initialMetric 0) c)
    ((H.stage 0).component c).orientation = canonicalWidth g₀ o
  exact hw.symm.trans (canonicalWidth_eq_of_isometry g₀ (H.initialMetric 0)
    o (H.stage 0).orientation e he horient)

theorem historyWidth_continuousAt_of_not_event (H : ObservedHistory.{u})
    (h0 : ∀ c : ConnectedComponents (H.stage 0).Carrier,
      SimplyConnectedSpace ((H.stage 0).component c).Carrier)
    (terminal : ConnectedComponents (H.stage (Fin.last H.eventCount)).Carrier)
    (t : Icc (0 : ℝ) H.horizon)
    (ht : ∀ i : Fin H.eventCount, t.1 ≠ H.time i.succ) :
    ContinuousAt (historyWidth H h0 terminal) t := by
  exact historyWidth_tendsto_of_stage_eventually_constant H h0 terminal t (𝓝 t) le_rfl
    (historyStageAt_eventually_eq_of_not_event H t ht)

theorem historyWidth_rightContinuousAt_event (H : ObservedHistory.{u})
    (h0 : ∀ c : ConnectedComponents (H.stage 0).Carrier,
      SimplyConnectedSpace ((H.stage 0).component c).Carrier)
    (terminal : ConnectedComponents (H.stage (Fin.last H.eventCount)).Carrier)
    (i : Fin H.eventCount) (_hi : H.time i.succ < H.horizon) :
    ContinuousWithinAt (historyWidth H h0 terminal)
      (Ici (historyStageTime H i.succ)) (historyStageTime H i.succ) := by
  exact historyWidth_tendsto_of_stage_eventually_constant H h0 terminal _ _ inf_le_left
    (historyStageAt_eventually_eq_right H _)

theorem historyWidth_event_jump (H : ObservedHistory.{u})
    (parameters : CutoffParameters)
    (cutoff : ∀ i : Fin H.eventCount, GeometricCutoffRecord H i parameters)
    (h0 : ∀ c : ConnectedComponents (H.stage 0).Carrier,
      SimplyConnectedSpace ((H.stage 0).component c).Carrier)
    (terminal : ConnectedComponents (H.stage (Fin.last H.eventCount)).Carrier)
    (i : Fin H.eventCount) :
    ENNReal.ofReal (historyWidth H h0 terminal (historyStageTime H i.succ)) ≤
      liminf (fun t => ENNReal.ofReal (historyWidth H h0 terminal t))
        (𝓝[<] (historyStageTime H i.succ)) := by
  let chain := finiteAncestorChain H terminal
  let SC := rfs_simply_connected_history H h0
  let G := cutoff i
  let c := chain.component i.succ
  let p := G.transition.childParent c
  let w : ℝ → ℝ≥0∞ := fun s => ENNReal.ofReal
    (componentWidth (H.stage i.castSucc) ((H.event i).incoming.flow.base.metric s) p
      (SC i.castSucc p))
  have hleft : ENNReal.ofReal (historyWidth H h0 terminal (historyStageTime H i.succ)) =
      ENNReal.ofReal (componentWidth (H.stage i.succ) (H.event i).outputMetric c
        (SC i.succ c)) := by
    rw [historyWidth_stageTime, ← H.event_output i]
  rw [hleft]
  have h₁ : ENNReal.ofReal (componentWidth (H.stage i.succ) (H.event i).outputMetric c
      (SC i.succ c)) ≤ liminf w (𝓝[<] (H.time i.succ)) :=
    rfs_actual_width_jump G (SC i.castSucc) c
  have hcoe : Tendsto (fun t : Icc (0 : ℝ) H.horizon => t.1)
      (𝓝[<] (historyStageTime H i.succ)) (𝓝[<] (H.time i.succ)) := by
    apply tendsto_nhdsWithin_iff.mpr
    exact ⟨(continuous_subtype_val.tendsto (historyStageTime H i.succ)).mono_left inf_le_left,
      self_mem_nhdsWithin⟩
  have h₂ := hcoe.liminf_le_liminf_comp (u := w)
  have heq : (w ∘ fun t : Icc (0 : ℝ) H.horizon => t.1) =ᶠ[𝓝[<] (historyStageTime H i.succ)]
      (fun t => ENNReal.ofReal (historyWidth H h0 terminal t)) := by
    filter_upwards [hcoe.eventually (Ioo_mem_nhdsLT (H.event i).incoming.lt)] with t ht
    rw [historyWidth_incoming H h0 terminal i t ⟨ht.1.le, ht.2⟩]
    change w t.1 = ENNReal.ofReal (componentWidth (H.stage i.castSucc)
      ((H.event i).incoming.flow.base.metric t.1) (chain.component i.castSucc)
      (SC i.castSucc _))
    rw [chain.parent_eq i]
  exact h₁.trans (h₂.trans_eq (liminf_congr heq))

theorem rfs_initial_width_data_of_homeomorph
    {M : Type u} [TopologicalSpace M] [ChartedSpace ThreeSpace M]
    [IsManifold ThreeModel ∞ M] [T2Space M] [CompactSpace M]
    [ConnectedSpace M] [SimplyConnectedSpace M]
    (g₀ : SmoothRiemannianMetric ThreeModel M) (o : TangentOrientationSection M) :
    ∃ Γ₀ : RegularRepresentative (I := ThreeModel) (positiveFreeContractibleClass o),
      let A := familyMaximum g₀ Γ₀.1
      (0 ≤ canonicalWidth g₀ o ∧ canonicalWidth g₀ o ≤ A ∧ ENNReal.ofReal A < ⊤) ∧
      (∀ (lam : ℝ) (hlam : 0 < lam),
        familyMaximum (scaleMetric lam hlam g₀) Γ₀.1 = lam * A ∧
          canonicalWidth (scaleMetric lam hlam g₀) o ≤ lam * A) ∧
      ∀ (H : ObservedHistory.{u})
        (h0 : ∀ c : ConnectedComponents (H.stage 0).Carrier,
          SimplyConnectedSpace ((H.stage 0).component c).Carrier)
        (e : M ≃ₜ (H.stage 0).Carrier),
        (∀ x y, riemannianEDistOf (H.initialMetric 0) (e x) (e y) =
          riemannianEDistOf g₀ x y) →
        integralHomologyMap 3 (e : C(M, (H.stage 0).Carrier)) (fundamentalClass o) =
          fundamentalClass (H.stage 0).orientation →
        ∀ (parameters : CutoffParameters)
          (_cutoff : ∀ i : Fin H.eventCount, GeometricCutoffRecord H i parameters)
          (terminal : ConnectedComponents (H.stage (Fin.last H.eventCount)).Carrier),
          (∀ t, 0 ≤ historyWidth H h0 terminal t ∧
            ENNReal.ofReal (historyWidth H h0 terminal t) < ⊤) ∧
          historyWidth H h0 terminal (historyStageTime H 0) ≤ A ∧
          (∀ t, (∀ i : Fin H.eventCount, t.1 ≠ H.time i.succ) →
            ContinuousAt (historyWidth H h0 terminal) t) ∧
          (∀ i : Fin H.eventCount,
            ENNReal.ofReal (historyWidth H h0 terminal (historyStageTime H i.succ)) ≤
              liminf (fun t => ENNReal.ofReal (historyWidth H h0 terminal t))
                (𝓝[<] (historyStageTime H i.succ))) ∧
          ∀ i : Fin H.eventCount, H.time i.succ < H.horizon →
            ContinuousWithinAt (historyWidth H h0 terminal)
              (Ici (historyStageTime H i.succ)) (historyStageTime H i.succ) := by
  obtain ⟨Γ₀, hnonneg, hbound, hscale⟩ := initial_regular_width_data g₀ o
  refine ⟨Γ₀, ⟨hnonneg, hbound, ENNReal.ofReal_lt_top⟩, ?_, ?_⟩
  · intro lam hlam
    refine ⟨hscale lam hlam, ?_⟩
    rw [canonicalWidth_scale g₀ o hlam]
    exact mul_le_mul_of_nonneg_left hbound hlam.le
  · intro H h0 e he horient parameters cutoff terminal
    refine ⟨fun t => ⟨historyWidth_nonneg H h0 terminal t, ENNReal.ofReal_lt_top⟩,
      ?_, ?_, ?_, ?_⟩
    · rw [historyWidth_initial_eq_of_isometry g₀ o H h0 e he horient terminal]
      exact hbound
    · exact fun t ht => historyWidth_continuousAt_of_not_event H h0 terminal t ht
    · exact fun i => historyWidth_event_jump H parameters cutoff h0 terminal i
    · exact fun i hi => historyWidth_rightContinuousAt_event H h0 terminal i hi

theorem initialIdentification_riemannianEDist_eq (P : OrientedThreeStage.{u}) (g : P.Metric)
    (H : ObservedHistory.{u}) (d : InitialIdentification P g H) (x y : P.Carrier) :
    riemannianEDistOf (H.initialMetric 0) (d.map x) (d.map y) =
      riemannianEDistOf g x y := by
  exact riemannianEDist_eq_of_diffeomorph_metric_pullback g (H.initialMetric 0)
    d.map d.metric_eq x y

theorem initialIdentification_fundamentalClass (P : OrientedThreeStage.{u})
    (g : P.Metric)
    (H : ObservedHistory.{u}) (d : InitialIdentification P g H) :
    integralHomologyMap 3 (d.map : C(P.Carrier, (H.stage 0).Carrier))
      (fundamentalClass P.orientation) = fundamentalClass (H.stage 0).orientation := by
  exact fundamentalClass_natural_diffeomorph P.orientation (H.stage 0).orientation d.map d.positive

theorem initialIdentification_components_simplyConnected
    (P : OrientedThreeStage.{u}) [ConnectedSpace P.Carrier]
    [SimplyConnectedSpace P.Carrier] (g : P.Metric)
    (H : ObservedHistory.{u}) (d : InitialIdentification P g H)
    (c : ConnectedComponents (H.stage 0).Carrier) :
    SimplyConnectedSpace ((H.stage 0).component c).Carrier := by
  let : ConnectedSpace (H.stage 0).Carrier :=
    d.map.toHomeomorph.connectedSpace_iff.mp inferInstance
  let : SimplyConnectedSpace (H.stage 0).Carrier :=
    d.map.toHomeomorph.symm.toHomotopyEquiv.simplyConnectedSpace
  exact (componentDiffeomorph (H.stage 0) c).toHomeomorph.toHomotopyEquiv.simplyConnectedSpace

theorem rfs_initial_width_data (P : OrientedThreeStage.{u})
    [ConnectedSpace P.Carrier] [SimplyConnectedSpace P.Carrier] (g₀ : P.Metric) :
    ∃ Γ₀ : RegularRepresentative (I := ThreeModel) (positiveFreeContractibleClass P.orientation),
      let A := familyMaximum g₀ Γ₀.1
      (0 ≤ canonicalWidth g₀ P.orientation ∧ canonicalWidth g₀ P.orientation ≤ A ∧
        ENNReal.ofReal A < ⊤) ∧
      (∀ (lam : ℝ) (hlam : 0 < lam),
        familyMaximum (scaleMetric lam hlam g₀) Γ₀.1 = lam * A ∧
        canonicalWidth (scaleMetric lam hlam g₀) P.orientation ≤ lam * A ∧
        ∀ (H : ObservedHistory.{u}) (d : InitialIdentification P (scaleMetric lam hlam g₀) H)
          (terminal : ConnectedComponents (H.stage (Fin.last H.eventCount)).Carrier),
          historyWidth H
            (initialIdentification_components_simplyConnected P (scaleMetric lam hlam g₀) H d)
            terminal (historyStageTime H 0) ≤ lam * A) ∧
      ∀ (H : ObservedHistory.{u}) (d : InitialIdentification P g₀ H),
        let h0 := initialIdentification_components_simplyConnected P g₀ H d
        ∀ (parameters : CutoffParameters)
          (_cutoff : ∀ i : Fin H.eventCount, GeometricCutoffRecord H i parameters)
          (terminal : ConnectedComponents (H.stage (Fin.last H.eventCount)).Carrier),
          (∀ t, 0 ≤ historyWidth H h0 terminal t ∧
            ENNReal.ofReal (historyWidth H h0 terminal t) < ⊤) ∧
          historyWidth H h0 terminal (historyStageTime H 0) ≤ A ∧
          (∀ t, (∀ i : Fin H.eventCount, t.1 ≠ H.time i.succ) →
            ContinuousAt (historyWidth H h0 terminal) t) ∧
          (∀ i : Fin H.eventCount,
            ENNReal.ofReal (historyWidth H h0 terminal (historyStageTime H i.succ)) ≤
              liminf (fun t => ENNReal.ofReal (historyWidth H h0 terminal t))
                (𝓝[<] (historyStageTime H i.succ))) ∧
          ∀ i : Fin H.eventCount, H.time i.succ < H.horizon →
            ContinuousWithinAt (historyWidth H h0 terminal)
              (Ici (historyStageTime H i.succ)) (historyStageTime H i.succ) := by
  obtain ⟨Γ₀, hbound, hscale, hhistory⟩ := rfs_initial_width_data_of_homeomorph g₀ P.orientation
  refine ⟨Γ₀, hbound, ?_, ?_⟩
  · intro lam hlam
    refine ⟨(hscale lam hlam).1, (hscale lam hlam).2, ?_⟩
    intro H d terminal
    rw [historyWidth_initial_eq_of_isometry (scaleMetric lam hlam g₀) P.orientation H
      (initialIdentification_components_simplyConnected P (scaleMetric lam hlam g₀) H d)
      d.map.toHomeomorph
      (initialIdentification_riemannianEDist_eq P (scaleMetric lam hlam g₀) H d)
      (initialIdentification_fundamentalClass P (scaleMetric lam hlam g₀) H d) terminal]
    exact (hscale lam hlam).2
  · intro H d
    dsimp only
    intro parameters cutoff terminal
    exact hhistory H (initialIdentification_components_simplyConnected P g₀ H d)
      d.map.toHomeomorph (initialIdentification_riemannianEDist_eq P g₀ H d)
      (initialIdentification_fundamentalClass P g₀ H d) parameters cutoff terminal

end DifferentialGeometry.PDE.RicciFlow.Extinction.Width
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Extinction/Width/SurgeryWidthEvolution.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Extinction/Families/ObservedComparison.lean ======
section


noncomputable section

open Set Filter
open scoped Topology

namespace DifferentialGeometry.PDE.RicciFlow.Surgery.Topology

open DifferentialGeometry.PDE.RicciFlow.Extinction.Families

universe u

namespace ObservedHistory

theorem eventTimes_finite (H : ObservedHistory.{u}) : H.eventTimes.Finite :=
  Set.finite_range _

theorem eventTimes_subset_Ioc (H : ObservedHistory.{u}) :
    H.eventTimes ⊆ Ioc 0 H.horizon := by
  rintro _ ⟨i, rfl⟩
  refine ⟨?_, H.time_le_horizon_at i.succ⟩
  rw [← H.time_zero]
  exact H.time_strictMono (by change 0 < i.val + 1; omega)

end ObservedHistory

structure ObservedComparisonRecord (H : ObservedHistory.{u}) (c A : ℝ) where
  value : ℝ → ℝ
  hypotheses : ScalarComparisonHypotheses c H.horizon H.eventTimes value
  initial_le : value 0 ≤ A

namespace ObservedComparisonRecord

variable {H : ObservedHistory.{u}} {c A : ℝ}

theorem bound_nonneg (R : ObservedComparisonRecord H c A) : 0 ≤ A :=
  (R.hypotheses.nonneg 0 ⟨le_rfl, R.hypotheses.horizon_pos.le⟩).trans R.initial_le

theorem horizon_le_threshold (R : ObservedComparisonRecord H c A) :
    H.horizon ≤ extinctionThreshold c A := by
  apply (scalarComparison_horizon_le_threshold R.hypotheses).trans
  apply (extinctionThreshold_strictMonoOn R.hypotheses.c_pos).monotoneOn
  · exact R.hypotheses.nonneg 0 ⟨le_rfl, R.hypotheses.horizon_pos.le⟩
  · exact R.bound_nonneg
  · exact R.initial_le

theorem isEmpty_of_threshold_lt {H : ObservedHistory.{u}} {c A : ℝ}
    (h : extinctionThreshold c A < H.horizon) :
    IsEmpty (ObservedComparisonRecord H c A) :=
  ⟨fun R => not_lt_of_ge R.horizon_le_threshold h⟩

theorem integrated_bound (R : ObservedComparisonRecord H c A)
    {t : ℝ} (ht : t ∈ Icc 0 H.horizon) :
    R.value t / (t + c) ^ (3 / 4 : ℝ) ≤ A / c ^ (3 / 4 : ℝ) -
      8 * Real.pi * ((t + c) ^ (1 / 4 : ℝ) - c ^ (1 / 4 : ℝ)) := by
  apply (scalarComparison_integrated_bound R.hypotheses ht).trans
  exact sub_le_sub_right
    (div_le_div_of_nonneg_right R.initial_le (Real.rpow_nonneg R.hypotheses.c_pos.le _)) _

end ObservedComparisonRecord

namespace ObservedHistory

theorem final_empty_of_uniform_records (H : ObservedHistory.{u}) {c A : ℝ}
    (hH : extinctionThreshold c A < H.horizon)
    (records : ∀ _Q : ConnectedComponents (H.stage (Fin.last H.eventCount)).Carrier,
      Nonempty (ObservedComparisonRecord H c A)) :
    IsEmpty (H.stage (Fin.last H.eventCount)).Carrier := by
  refine ⟨fun x => ?_⟩
  obtain ⟨R⟩ := records (ConnectedComponents.mk x)
  exact (not_lt_of_ge R.horizon_le_threshold) hH

theorem exists_extinct_prefix_of_uniform_records
    (H : ObservedHistory.{u}) {P : OrientedThreeStage.{u}} {g : P.Metric}
    [Nonempty P.Carrier] (A₀ : InitialIdentification P g H) {c A : ℝ}
    (hH : extinctionThreshold c A < H.horizon)
    (records : ∀ _Q : ConnectedComponents (H.stage (Fin.last H.eventCount)).Carrier,
      Nonempty (ObservedComparisonRecord H c A)) :
    ∃ hn : 0 < H.eventCount,
      0 < (H.toFiniteHistory hn).1.horizon ∧
      (H.toFiniteHistory hn).1.horizon ≤ H.horizon ∧
      IsEmpty ((H.toFiniteHistory hn).1.stage
        (Fin.last (H.toFiniteHistory hn).1.eventCount)).Carrier ∧
      (A₀.toFiniteHistory hn).IsPrefixOf A₀ := by
  let _ := A₀.initial_nonempty
  let _ := H.final_empty_of_uniform_records hH records
  let hn := H.eventCount_pos_of_final_empty
  refine ⟨hn, H.last_time_pos hn, H.time_le_horizon, ?_, A₀.toFiniteHistory_isPrefixOf hn⟩
  rw [H.toFiniteHistory_finalStage hn]
  infer_instance

end ObservedHistory

end DifferentialGeometry.PDE.RicciFlow.Surgery.Topology
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Extinction/Families/ObservedComparison.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/Topology/ControlledExtinctionAssembly.lean ======
section


set_option autoImplicit false

noncomputable section

open Bundle Manifold Set Topology
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.PDE.RicciFlow.Surgery.Topology

universe u

theorem disjointBoundaryCollarFamily_holds :
    disjointBoundaryCollarFamily.{u} := by
  intro X _ _ ι _ S _ _ e c hc h0 hdisj
  exact DifferentialGeometry.Topology.Collar.disjointBoundaryCollarFamily hc h0 hdisj

theorem seifertVanKampenPushout_holds :
    seifertVanKampenPushout.{u} := by
  intro X _ U V hU hV hcover
  exact DifferentialGeometry.Topology.VanKampen.seifertVanKampen U V hU hV hcover

def TangentOrientationSection.toManifoldOrientation {M : Type u} [TopologicalSpace M]
    [ChartedSpace ThreeSpace M] [IsManifold ThreeModel ∞ M]
    (o : TangentOrientationSection M) : ManifoldOrientation ThreeModel M 3 where
  dimension_eq := by simp
  orientation := o.orientation
  locally_constant := o.locally_constant

theorem mfderivToContinuousLinearEquiv_toLinearEquiv_eq_ofBijective
    {M N : Type u} [TopologicalSpace M] [ChartedSpace ThreeSpace M]
    [TopologicalSpace N] [ChartedSpace ThreeSpace N]
    (f : M ≃ₘ⟮ThreeModel, ThreeModel⟯ N) (x : M)
    (hf : Function.Bijective (mfderiv ThreeModel ThreeModel f x)) :
    (f.mfderivToContinuousLinearEquiv (by simp) x).toLinearEquiv =
      LinearEquiv.ofBijective (mfderiv ThreeModel ThreeModel f x).toLinearMap hf := by
  ext v
  rw [LinearEquiv.ofBijective_apply]
  change (f.mfderivToContinuousLinearEquiv (by simp) x :
    TangentSpace ThreeModel x → TangentSpace ThreeModel (f x)) v =
    mfderiv ThreeModel ThreeModel f x v
  rfl

theorem preservesOrientation_of_preservesTangentOrientation
    {M : Type u} [TopologicalSpace M] [ChartedSpace ThreeSpace M]
    [IsManifold ThreeModel ∞ M] (oM : TangentOrientationSection M)
    {N : Type u} [TopologicalSpace N] [ChartedSpace ThreeSpace N]
    [IsManifold ThreeModel ∞ N] (oN : TangentOrientationSection N)
    (f : M ≃ₘ⟮ThreeModel, ThreeModel⟯ N)
    (h : PreservesTangentOrientation oM oN f) :
    f.preservesOrientation oM.toManifoldOrientation oN.toManifoldOrientation := by
  intro x
  obtain ⟨hf, hfx⟩ := h.2 x
  rw [mfderivToContinuousLinearEquiv_toLinearEquiv_eq_ofBijective f x hf]
  exact hfx

theorem OrientedThreeStage.preservesOrientation_toClosedOrientedManifold
    {P Q : OrientedThreeStage.{u}} {f : P.Carrier ≃ₘ⟮ThreeModel, ThreeModel⟯ Q.Carrier}
    (h : PreservesTangentOrientation P.orientation Q.orientation f) :
    f.preservesOrientation P.toClosedOrientedManifold.orientation
      Q.toClosedOrientedManifold.orientation := by
  intro x
  exact preservesOrientation_of_preservesTangentOrientation
    P.orientation Q.orientation f h x

def InitialIdentification.toFiniteSurgeryHistory
    {P : OrientedThreeStage.{u}} {g : P.Metric} {H : ObservedHistory.{u}}
    (A : InitialIdentification P g H) (hn : 0 < H.eventCount)
    (bridge : (i : Fin H.eventCount) →
      DifferentialGeometry.PDE.RicciFlow.Surgery.MetricCutCapEvent
        (H.stage i.castSucc).toClosedOrientedManifold
        (H.stage i.succ).toClosedOrientedManifold
        (H.time i.castSucc) (H.time i.succ))
    (hbridge_initial : ∀ i : Fin H.eventCount,
      (bridge i).incoming.flow.base.metric (H.time i.castSucc) = H.initialMetric i.castSucc)
    (hbridge_output : ∀ i : Fin H.eventCount,
      (bridge i).outputMetric = H.initialMetric i.succ) :
    (H.toSurgeryFiniteSurgeryHistory hn bridge hbridge_initial hbridge_output).InitialIdentification
      P.toClosedOrientedManifold g where
  diffeomorph := A.map
  orientation_preserving :=
    OrientedThreeStage.preservesOrientation_toClosedOrientedManifold A.positive
  metric_eq := A.metric_eq

theorem exists_poincare_controlled_extinction_of_observedHistory
    (P : OrientedThreeStage.{u}) (g : P.Metric) (H : ObservedHistory.{u})
    (A : InitialIdentification P g H) [Nonempty P.Carrier]
    (hc : (i : Fin H.eventCount) → SmoothCutCapCompletion (H.event i).transition)
    (hout : (i : Fin H.eventCount) →
      letI : ChartedSpace (EuclideanHalfSpace 3) (H.event i).old := (H.event i).oldCharts
      IsSmoothEmbedding (𝓡∂ 3) ThreeModel ∞
        (fun x : (H.event i).old => (H.event i).transition.trace.capping.coreInclusion x.1))
    (hctrl : ∀ i : Fin H.eventCount, ∀ c : ConnectedComponents (H.event i).discarded.Carrier,
      DifferentialGeometry.Topology.isPoincareStandard
        ((H.event i).discarded.toClosedOrientedManifold.component c).Carrier)
    (hempty : IsEmpty (H.stage (Fin.last H.eventCount)).Carrier) :
    Nonempty (PoincareControlledExtinction P.toClosedOrientedManifold g) := by
  have hn : 0 < H.eventCount :=
    @ObservedHistory.eventCount_pos_of_final_empty H A.initial_nonempty hempty
  refine ⟨{ history := H.toSurgeryFiniteSurgeryHistoryOfCutCapCompletion hn hc hout
            time := H.time (Fin.last H.eventCount)
            time_pos := H.last_time_pos hn
            initial := A.toFiniteSurgeryHistory hn (H.toSurgeryEvents hc hout)
              (H.toSurgeryEvents_initial hc hout) (H.toSurgeryEvents_output hc hout)
            controlled := ?_
            extinct := ?_ }⟩
  · intro i
    exact SphericalCutCapTransition.ofSmoothCutCapTransition_poincareControlled
      (H.event i).transition (hc i) (hctrl i)
  · exact ⟨rfl, hempty⟩

end DifferentialGeometry.PDE.RicciFlow.Surgery.Topology
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/Topology/ControlledExtinctionAssembly.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Extinction/Families/ObservedComparisonRecord.lean ======
section


set_option autoImplicit false

noncomputable section

open Set Filter
open Bundle Manifold
open DifferentialGeometry.Geometry.Curvature
open scoped Topology ENNReal Manifold ContDiff

open DifferentialGeometry.PDE.RicciFlow.Extinction.Families

namespace DifferentialGeometry.PDE.RicciFlow.Surgery.Topology

universe u

theorem Ici_eq_Icc_union_Ioi {e H : ℝ} (heb : e ≤ H) : Ici e = Icc e H ∪ Ioi H := by
  ext y
  constructor
  · intro hy
    rcases lt_or_ge y H with h | h
    · exact Or.inl ⟨hy, h.le⟩
    · rcases eq_or_lt_of_le h with heq | hlt
      · exact Or.inl ⟨hy, heq.ge⟩
      · exact Or.inr hlt
  · rintro (⟨h1, _⟩ | h2)
    · exact h1
    · exact heb.trans h2.le

def horizonClamp (H t : ℝ) : ℝ := max 0 (min t H)

theorem horizonClamp_mem {H : ℝ} (hH : 0 ≤ H) (t : ℝ) :
    horizonClamp H t ∈ Icc (0 : ℝ) H :=
  ⟨le_max_left 0 (min t H), max_le hH (min_le_right t H)⟩

theorem horizonClamp_eq_self {H t : ℝ} (ht : t ∈ Icc (0 : ℝ) H) :
    horizonClamp H t = t := by
  unfold horizonClamp
  rw [min_eq_left ht.2, max_eq_right ht.1]

theorem continuous_horizonClamp (H : ℝ) : Continuous (horizonClamp H) := by
  unfold horizonClamp
  fun_prop

def horizonExtend (H : ℝ) (hH : 0 ≤ H) (f : Icc (0 : ℝ) H → ℝ) : ℝ → ℝ :=
  fun t => f ⟨horizonClamp H t, horizonClamp_mem hH t⟩

theorem horizonExtend_apply {H : ℝ} (hH : 0 ≤ H) (f : Icc (0 : ℝ) H → ℝ)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) H) :
    horizonExtend H hH f t = f ⟨t, ht⟩ := by
  rw [horizonExtend]
  exact congrArg f (Subtype.ext (horizonClamp_eq_self ht))

theorem horizonExtend_nonneg {H : ℝ} (hH : 0 ≤ H) (f : Icc (0 : ℝ) H → ℝ)
    (hf : ∀ t, 0 ≤ f t) (t : ℝ) : 0 ≤ horizonExtend H hH f t :=
  hf _

theorem continuousWithinAt_horizonExtend_Icc {H : ℝ} (hH : 0 ≤ H) {f : Icc (0 : ℝ) H → ℝ}
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) H) (hf : ContinuousAt f ⟨t, ht⟩) :
    ContinuousWithinAt (horizonExtend H hH f) (Icc (0 : ℝ) H) t := by
  rw [continuousWithinAt_iff_continuousAt_domRestrict _ ht]
  have heq : (Icc (0 : ℝ) H).domRestrict (horizonExtend H hH f) = f :=
    funext fun y => horizonExtend_apply hH f y.2
  rw [heq]
  exact hf

theorem continuousAt_horizonClamp_subtype {H : ℝ} (hH : 0 ≤ H) (t : ℝ) :
    ContinuousAt (fun s : ℝ => (⟨horizonClamp H s, horizonClamp_mem hH s⟩ : Icc (0 : ℝ) H)) t := by
  rw [ContinuousAt, nhds_subtype (Icc (0 : ℝ) H), tendsto_comap_iff]
  have hfun : Subtype.val ∘ (fun s : ℝ =>
      (⟨horizonClamp H s, horizonClamp_mem hH s⟩ : Icc (0 : ℝ) H)) = horizonClamp H := rfl
  rw [hfun]
  exact (continuous_horizonClamp H).continuousAt

theorem continuousAt_horizonExtend {H : ℝ} (hH : 0 ≤ H) {f : Icc (0 : ℝ) H → ℝ}
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) H) (hf : ContinuousAt f ⟨t, ht⟩) :
    ContinuousAt (horizonExtend H hH f) t := by
  have hsub : (⟨horizonClamp H t, horizonClamp_mem hH t⟩ : Icc (0 : ℝ) H) = ⟨t, ht⟩ :=
    Subtype.ext (horizonClamp_eq_self ht)
  have hf' : ContinuousAt f (⟨horizonClamp H t, horizonClamp_mem hH t⟩ : Icc (0 : ℝ) H) := by
    rw [hsub]
    exact hf
  exact hf'.comp (continuousAt_horizonClamp_subtype hH t)

theorem image_subtype_val_Ici_Icc {H e : ℝ} (he : e ∈ Icc (0 : ℝ) H) :
    (Subtype.val : Icc (0 : ℝ) H → ℝ) '' Ici (⟨e, he⟩ : Icc (0 : ℝ) H) = Icc e H := by
  ext y
  constructor
  · rintro ⟨z, hz, hyz⟩
    rw [← hyz]
    exact ⟨hz, z.2.2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨⟨y, he.1.trans h1, h2⟩, h1, rfl⟩

theorem map_subtype_val_Ici {H e : ℝ} (he : e ∈ Icc (0 : ℝ) H) :
    map (Subtype.val : Icc (0 : ℝ) H → ℝ) (𝓝[Ici (⟨e, he⟩ : Icc (0 : ℝ) H)] ⟨e, he⟩) =
      𝓝[Icc e H] e := by
  rw [nhdsWithin_subtype, map_comap, image_subtype_val_Ici_Icc he]
  refine inf_eq_left.mpr (le_trans inf_le_right (principal_mono.mpr ?_))
  rintro y ⟨h1, h2⟩
  exact ⟨⟨y, he.1.trans h1, h2⟩, rfl⟩

theorem continuousWithinAt_horizonExtend_Ici {H : ℝ} (hH : 0 ≤ H) {f : Icc (0 : ℝ) H → ℝ}
    {e : ℝ} (he : e ∈ Ico (0 : ℝ) H)
    (hr : ContinuousWithinAt f (Ici (⟨e, ⟨he.1, he.2.le⟩⟩ : Icc (0 : ℝ) H))
      (⟨e, ⟨he.1, he.2.le⟩⟩ : Icc (0 : ℝ) H)) :
    ContinuousWithinAt (horizonExtend H hH f) (Ici e) e := by
  have heIcc : e ∈ Icc (0 : ℝ) H := ⟨he.1, he.2.le⟩
  have hp : (⟨e, ⟨he.1, he.2.le⟩⟩ : Icc (0 : ℝ) H) = ⟨e, heIcc⟩ := Subtype.ext rfl
  have hr' : ContinuousWithinAt f (Ici (⟨e, heIcc⟩ : Icc (0 : ℝ) H)) ⟨e, heIcc⟩ := by
    rw [← hp]
    exact hr
  have hIcc : Tendsto (horizonExtend H hH f) (𝓝[Icc e H] e)
      (𝓝 (horizonExtend H hH f e)) := by
    rw [← map_subtype_val_Ici heIcc, tendsto_map'_iff]
    have hfun : (horizonExtend H hH f) ∘ (Subtype.val : Icc (0 : ℝ) H → ℝ) = f :=
      funext fun y => horizonExtend_apply hH f y.2
    rw [hfun, horizonExtend_apply hH f heIcc]
    exact hr'
  have hunion : 𝓝[Icc e H] e = 𝓝[Ici e] e := by
    rw [Ici_eq_Icc_union_Ioi he.2.le, nhdsWithin_union]
    have hbot : 𝓝[Ioi H] e = ⊥ := by
      rw [nhdsWithin_restrict (Ioi H) (t := Iio H) he.2 isOpen_Iio]
      simp [Set.Ioi_inter_Iio]
    rw [hbot, sup_bot_eq]
  rw [ContinuousWithinAt, ← hunion]
  exact hIcc

theorem image_subtype_val_Iio_Ico {H e : ℝ} (he : e ∈ Ioc (0 : ℝ) H) :
    (Subtype.val : Icc (0 : ℝ) H → ℝ) '' Iio (⟨e, ⟨he.1.le, he.2⟩⟩ : Icc (0 : ℝ) H) =
      Ico 0 e := by
  ext y
  constructor
  · rintro ⟨z, hz, hyz⟩
    rw [← hyz]
    exact ⟨z.2.1, hz⟩
  · rintro ⟨h1, h2⟩
    exact ⟨⟨y, h1, h2.le.trans he.2⟩, h2, rfl⟩

theorem map_subtype_val_Iio {H e : ℝ} (he : e ∈ Ioc (0 : ℝ) H) :
    map (Subtype.val : Icc (0 : ℝ) H → ℝ)
        (𝓝[Iio (⟨e, ⟨he.1.le, he.2⟩⟩ : Icc (0 : ℝ) H)]
          (⟨e, ⟨he.1.le, he.2⟩⟩ : Icc (0 : ℝ) H)) = 𝓝[Iio e] e := by
  have hset : Ico (0 : ℝ) e ∩ Ioi (0 : ℝ) = Iio e ∩ Ioi (0 : ℝ) := by
    ext y
    simp only [mem_inter_iff, mem_Ico, mem_Iio, mem_Ioi]
    constructor
    · rintro ⟨⟨_, h2⟩, h3⟩
      exact ⟨h2, h3⟩
    · rintro ⟨h2, h3⟩
      exact ⟨⟨h3.le, h2⟩, h3⟩
  have hIco : 𝓝[Ico 0 e] e = 𝓝[Iio e] e :=
    nhdsWithin_eq_nhdsWithin (t := Ico 0 e) (u := Iio e) he.1 isOpen_Ioi hset
  rw [nhdsWithin_subtype, map_comap, image_subtype_val_Iio_Ico he]
  have hle : 𝓝[Ico 0 e] e ≤ 𝓟 (range (Subtype.val : Icc (0 : ℝ) H → ℝ)) :=
    le_trans inf_le_right (principal_mono.mpr (by
      rintro y ⟨h1, h2⟩
      exact ⟨⟨y, h1, h2.le.trans he.2⟩, rfl⟩))
  rw [inf_eq_left.mpr hle, hIco]

theorem liminf_coe_ennreal {α : Type*} {l : Filter α} [l.NeBot] {u : α → ℝ≥0∞} :
    ((l.liminf u : ℝ≥0∞) : EReal) = l.liminf (fun a => ((u a : ℝ≥0∞) : EReal)) :=
  Monotone.map_liminf_of_continuousAt EReal.coe_ennreal_strictMono.monotone u
    continuous_coe_ennreal_ereal.continuousAt
    (⟨⊤, fun _ _ => le_top⟩ : l.IsCoboundedUnder (fun x1 x2 : ℝ≥0∞ => x1 ≥ x2) u)
    (⟨⊥, Eventually.of_forall fun x => (bot_le : (⊥ : ℝ≥0∞) ≤ x)⟩ :
      l.IsBoundedUnder (fun x1 x2 : ℝ≥0∞ => x1 ≥ x2) u)

theorem liminf_coe_ofReal_toEReal {α : Type*} {l : Filter α} {w : α → ℝ}
    (hw : ∀ a, 0 ≤ w a) :
    l.liminf (fun a => ((ENNReal.ofReal (w a) : ℝ≥0∞) : EReal)) =
      l.liminf (fun a => (w a : EReal)) :=
  Filter.liminf_congr (Eventually.of_forall fun a => by
    rw [EReal.coe_ennreal_ofReal, max_eq_left (hw a)])

theorem horizonExtend_eventJump_ereal {H : ℝ} (hH : 0 ≤ H) {f : Icc (0 : ℝ) H → ℝ}
    (hf0 : ∀ t, 0 ≤ f t) {e : ℝ} (he : e ∈ Ioc (0 : ℝ) H)
    (hbase : ENNReal.ofReal (f ⟨e, ⟨he.1.le, he.2⟩⟩) ≤
      liminf (fun t : Icc (0 : ℝ) H => ENNReal.ofReal (f t))
        (𝓝[<] (⟨e, ⟨he.1.le, he.2⟩⟩ : Icc (0 : ℝ) H))) :
    ((horizonExtend H hH f e : ℝ) : EReal) ≤
      liminf (fun s : ℝ => ((horizonExtend H hH f s : ℝ) : EReal)) (𝓝[<] e) := by
  set v : ℝ → ℝ := horizonExtend H hH f with hv
  have hv0 : ∀ s, 0 ≤ v s := fun s => horizonExtend_nonneg hH f hf0 s
  have hve : ∀ t : Icc (0 : ℝ) H, v t.1 = f t := fun t => horizonExtend_apply hH f t.2
  have hmap : map (Subtype.val : Icc (0 : ℝ) H → ℝ)
      (𝓝[<] (⟨e, ⟨he.1.le, he.2⟩⟩ : Icc (0 : ℝ) H)) = 𝓝[<] e :=
    map_subtype_val_Iio he
  have hlim : liminf (fun s : ℝ => ENNReal.ofReal (v s)) (𝓝[<] e) =
      liminf (fun t : Icc (0 : ℝ) H => ENNReal.ofReal (f t))
        (𝓝[<] (⟨e, ⟨he.1.le, he.2⟩⟩ : Icc (0 : ℝ) H)) := by
    rw [← hmap, ← liminf_comp (u := fun s : ℝ => ENNReal.ofReal (v s))
      (v := (Subtype.val : Icc (0 : ℝ) H → ℝ))
      (f := 𝓝[<] (⟨e, ⟨he.1.le, he.2⟩⟩ : Icc (0 : ℝ) H))]
    exact liminf_congr (Eventually.of_forall fun t => by
      rw [Function.comp_apply, hve t])
  have hbase' : ENNReal.ofReal (v e) ≤
      liminf (fun s : ℝ => ENNReal.ofReal (v s)) (𝓝[<] e) := by
    rw [hve ⟨e, ⟨he.1.le, he.2⟩⟩, hlim]
    exact hbase
  have hmono := EReal.coe_ennreal_strictMono.monotone hbase'
  rw [liminf_coe_ennreal] at hmono
  rw [liminf_coe_ofReal_toEReal (w := v) hv0] at hmono
  rw [EReal.coe_ennreal_ofReal, max_eq_left (hv0 e)] at hmono
  exact hmono

theorem historyWidth_eventJump_ereal (H : ObservedHistory.{u}) (parameters : CutoffParameters)
    (cutoff : ∀ i : Fin H.eventCount, GeometricCutoffRecord H i parameters)
    (h0 : ∀ c : ConnectedComponents (H.stage 0).Carrier,
      SimplyConnectedSpace ((H.stage 0).component c).Carrier)
    (terminal : ConnectedComponents (H.stage (Fin.last H.eventCount)).Carrier)
    (i : Fin H.eventCount) :
    ((horizonExtend H.horizon H.horizon_nonneg (Extinction.Width.historyWidth H h0 terminal)
        (H.time i.succ) : ℝ) : EReal) ≤
      liminf (fun s : ℝ => ((horizonExtend H.horizon H.horizon_nonneg
        (Extinction.Width.historyWidth H h0 terminal) s : ℝ) : EReal))
        (𝓝[<] (H.time i.succ)) := by
  have he : H.time i.succ ∈ Ioc (0 : ℝ) H.horizon :=
    ObservedHistory.eventTimes_subset_Ioc H ⟨i, rfl⟩
  have hp : Extinction.Width.historyStageTime H i.succ =
      (⟨H.time i.succ, ⟨he.1.le, he.2⟩⟩ : Icc (0 : ℝ) H.horizon) :=
    Subtype.ext rfl
  have hbase := Extinction.Width.historyWidth_event_jump H parameters cutoff h0 terminal i
  rw [hp] at hbase
  exact horizonExtend_eventJump_ereal H.horizon_nonneg
    (fun t => Extinction.Width.historyWidth_nonneg H h0 terminal t) he hbase


def observedHistoryWidthValue (H : ObservedHistory.{u})
    (h0 : ∀ c : ConnectedComponents (H.stage 0).Carrier,
      SimplyConnectedSpace ((H.stage 0).component c).Carrier)
    (terminal : ConnectedComponents (H.stage (Fin.last H.eventCount)).Carrier) : ℝ → ℝ :=
  horizonExtend H.horizon H.horizon_nonneg (Extinction.Width.historyWidth H h0 terminal)

theorem observedHistoryWidthValue_apply (H : ObservedHistory.{u})
    (h0 : ∀ c : ConnectedComponents (H.stage 0).Carrier,
      SimplyConnectedSpace ((H.stage 0).component c).Carrier)
    (terminal : ConnectedComponents (H.stage (Fin.last H.eventCount)).Carrier)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) H.horizon) :
    observedHistoryWidthValue H h0 terminal t =
      Extinction.Width.historyWidth H h0 terminal ⟨t, ht⟩ :=
  horizonExtend_apply H.horizon_nonneg _ ht

theorem observedHistoryWidthValue_initial (H : ObservedHistory.{u})
    (h0 : ∀ c : ConnectedComponents (H.stage 0).Carrier,
      SimplyConnectedSpace ((H.stage 0).component c).Carrier)
    (terminal : ConnectedComponents (H.stage (Fin.last H.eventCount)).Carrier) :
    observedHistoryWidthValue H h0 terminal 0 =
      Extinction.Width.historyWidth H h0 terminal (Extinction.Width.historyStageTime H 0) := by
  have hmem : (0 : ℝ) ∈ Icc (0 : ℝ) H.horizon := ⟨le_rfl, H.horizon_nonneg⟩
  have hstage : Extinction.Width.historyStageTime H 0 =
      (⟨0, hmem⟩ : Icc (0 : ℝ) H.horizon) := Subtype.ext H.time_zero
  rw [observedHistoryWidthValue, horizonExtend_apply H.horizon_nonneg _ hmem, ← hstage]

theorem observedHistoryWidthValue_not_event_continuousAt (H : ObservedHistory.{u})
    (h0 : ∀ c : ConnectedComponents (H.stage 0).Carrier,
      SimplyConnectedSpace ((H.stage 0).component c).Carrier)
    (terminal : ConnectedComponents (H.stage (Fin.last H.eventCount)).Carrier)
    (t : Icc (0 : ℝ) H.horizon) (ht : t.1 ∉ H.eventTimes) :
    ContinuousAt (Extinction.Width.historyWidth H h0 terminal) t :=
  Extinction.Width.historyWidth_continuousAt_of_not_event H h0 terminal t
    (fun i h => ht ⟨i, h.symm⟩)

theorem observedHistoryWidthValue_nonneg (H : ObservedHistory.{u})
    (h0 : ∀ c : ConnectedComponents (H.stage 0).Carrier,
      SimplyConnectedSpace ((H.stage 0).component c).Carrier)
    (terminal : ConnectedComponents (H.stage (Fin.last H.eventCount)).Carrier)
    (t : ℝ) : 0 ≤ observedHistoryWidthValue H h0 terminal t :=
  horizonExtend_nonneg H.horizon_nonneg _
    (fun s => Extinction.Width.historyWidth_nonneg H h0 terminal s) t

theorem observedComparisonRecord_of_historyWidth (H : ObservedHistory.{u})
    (h0 : ∀ c : ConnectedComponents (H.stage 0).Carrier,
      SimplyConnectedSpace ((H.stage 0).component c).Carrier)
    (terminal : ConnectedComponents (H.stage (Fin.last H.eventCount)).Carrier)
    {c A : ℝ} (hc : 0 < c) (hHpos : 0 < H.horizon)
    (hinitial : Extinction.Width.historyWidth H h0 terminal
      (Extinction.Width.historyStageTime H 0) ≤ A)
    (hcont : ∀ t : Icc (0 : ℝ) H.horizon, t.1 ∉ H.eventTimes →
      ContinuousAt (Extinction.Width.historyWidth H h0 terminal) t)
    (hrcont : ∀ i : Fin H.eventCount, H.time i.succ < H.horizon →
      ContinuousWithinAt (Extinction.Width.historyWidth H h0 terminal)
        (Ici (Extinction.Width.historyStageTime H i.succ))
        (Extinction.Width.historyStageTime H i.succ))
    (hjump : ∀ i : Fin H.eventCount,
      ENNReal.ofReal (Extinction.Width.historyWidth H h0 terminal
          (Extinction.Width.historyStageTime H i.succ)) ≤
        liminf (fun t : Icc (0 : ℝ) H.horizon =>
          ENNReal.ofReal (Extinction.Width.historyWidth H h0 terminal t))
          (𝓝[<] (Extinction.Width.historyStageTime H i.succ)))
    (hdini : ∀ t ∈ Ico (0 : ℝ) H.horizon, t ∉ H.eventTimes →
      UpperRightDiniLE (observedHistoryWidthValue H h0 terminal) t
        (-2 * Real.pi + 3 * observedHistoryWidthValue H h0 terminal t / (4 * (t + c)))) :
    Nonempty (ObservedComparisonRecord H c A) :=
  ⟨{ value := observedHistoryWidthValue H h0 terminal
     hypotheses :=
       { c_pos := hc
         horizon_pos := hHpos
         finite_events := ObservedHistory.eventTimes_finite H
         events_subset := ObservedHistory.eventTimes_subset_Ioc H
         nonneg := fun t ht => by
           rw [observedHistoryWidthValue_apply H h0 terminal ht]
           exact Extinction.Width.historyWidth_nonneg H h0 terminal ⟨t, ht⟩
         continuous := fun t ht htE =>
           continuousWithinAt_horizonExtend_Icc H.horizon_nonneg ht
             (hcont ⟨t, ht⟩ htE)
         right_continuous := fun t ht => by
           by_cases htE : t ∈ H.eventTimes
           · obtain ⟨i, hi⟩ := htE
             have he0 : 0 ≤ H.time i.succ :=
               (ObservedHistory.eventTimes_subset_Ioc H ⟨i, rfl⟩).1.le
             have hlt : H.time i.succ < H.horizon := hi.trans_lt ht.2
             have hp : Extinction.Width.historyStageTime H i.succ =
                 (⟨H.time i.succ, ⟨he0, hlt.le⟩⟩ : Icc (0 : ℝ) H.horizon) :=
               Subtype.ext rfl
             rw [← hi]
             exact continuousWithinAt_horizonExtend_Ici H.horizon_nonneg
               ⟨he0, hlt⟩ (hp ▸ hrcont i hlt)
           · refine (continuousAt_horizonExtend H.horizon_nonneg
               (⟨ht.1, ht.2.le⟩ : t ∈ Icc (0 : ℝ) H.horizon)
               (hcont (⟨t, ⟨ht.1, ht.2.le⟩⟩ : Icc (0 : ℝ) H.horizon) htE)).continuousWithinAt
         incoming_jump := fun e he => by
           obtain ⟨i, hi⟩ := he
           have heIoc : H.time i.succ ∈ Ioc (0 : ℝ) H.horizon :=
             ObservedHistory.eventTimes_subset_Ioc H ⟨i, rfl⟩
           have hp : Extinction.Width.historyStageTime H i.succ =
               (⟨H.time i.succ, ⟨heIoc.1.le, heIoc.2⟩⟩ : Icc (0 : ℝ) H.horizon) :=
             Subtype.ext rfl
           rw [← hi]
           exact horizonExtend_eventJump_ereal H.horizon_nonneg
             (fun t => Extinction.Width.historyWidth_nonneg H h0 terminal t) heIoc
             (hp ▸ hjump i)
         dini := hdini }
     initial_le := by
       rw [observedHistoryWidthValue_initial H h0 terminal]
       exact hinitial }⟩


theorem upperRightDiniLE_of_incrementBound {V W : ℝ → ℝ} {t m c : ℝ} (hc : 0 < c) (ht0 : 0 ≤ t)
    (hVW : V =ᶠ[𝓝[>] t] W) (hVt : V t = W t) (hWt : 0 ≤ W t)
    (hm : -3 / (4 * (t + c)) ≤ m)
    (hbound : ∀ ε > 0, ∃ δ > 0, ∀ h ∈ Ioo (0 : ℝ) δ,
      (W (t + h) - W t) / h ≤ -2 * Real.pi - m * W t + ε) :
    UpperRightDiniLE V t (-2 * Real.pi + 3 * V t / (4 * (t + c))) := by
  have htc : 0 < 4 * (t + c) := by linarith
  have hmul : -m * W t ≤ 3 * V t / (4 * (t + c)) := by
    have h1 : -W t * m ≤ -W t * (-3 / (4 * (t + c))) :=
      mul_le_mul_of_nonpos_left hm (neg_nonpos.mpr hWt)
    have h2 : -W t * (-3 / (4 * (t + c))) = 3 * W t / (4 * (t + c)) := by
      field_simp
    rw [h2] at h1
    rw [hVt]
    linarith
  intro ε hε
  obtain ⟨δ, hδpos, hb⟩ := hbound (ε / 2) (by linarith)
  filter_upwards [hVW, Ioo_mem_nhdsGT (show t < t + δ by linarith)] with y hVy hy
  obtain ⟨hy1, hy2⟩ := hy
  have hsub : y - t ∈ Ioo (0 : ℝ) δ := ⟨by linarith, by linarith⟩
  have hstep := hb (y - t) hsub
  have hyt2 : t + (y - t) = y := by ring
  rw [hyt2] at hstep
  have hslope : slope V t y = (W y - W t) / (y - t) := by
    rw [slope_def_field, hVy, hVt]
  rw [hslope]
  linarith


theorem scalarLowerBarrier_three_neg_inv {c t : ℝ} (hc : c ≠ 0) (htc : t + c ≠ 0) :
    scalarLowerBarrier 3 (-3 / (2 * c)) t = -3 / (2 * (t + c)) := by
  unfold scalarLowerBarrier
  have hden : 1 - (2 / 3 : ℝ) * (-3 / (2 * c)) * t = (t + c) / c := by
    field_simp
    ring
  rw [hden]
  field_simp

def HistoryScalarLowerBound (H : ObservedHistory.{u}) (c : ℝ) : Prop :=
  ∀ t : Icc (0 : ℝ) H.horizon, t.1 ∉ H.eventTimes →
    ∀ x : (H.stage (Extinction.Width.historyStageAt H t)).Carrier,
      -3 / (2 * (t.1 + c)) ≤
        metricScalarAt (Extinction.Width.historyStageMetric H
          (Extinction.Width.historyStageAt H t) t.1) x

theorem historyScalarLowerBound_half {H : ObservedHistory.{u}} {c : ℝ} (hc : 0 < c)
    (h : HistoryScalarLowerBound H c) {t : Icc (0 : ℝ) H.horizon}
    (ht : t.1 ∉ H.eventTimes) (x : (H.stage (Extinction.Width.historyStageAt H t)).Carrier) :
    -3 / (4 * (t.1 + c)) ≤
      metricScalarAt (Extinction.Width.historyStageMetric H
        (Extinction.Width.historyStageAt H t) t.1) x / 2 := by
  have hb := h t ht x
  have htc : 0 < 2 * (t.1 + c) := by linarith [t.2.1, hc]
  have h2 : -3 / (4 * (t.1 + c)) = (-3 / (2 * (t.1 + c))) / 2 := by
    field_simp
    ring
  rw [h2]
  exact div_le_div_of_nonneg_right hb (by norm_num)

namespace ObservedComparisonRecord

variable {H : ObservedHistory.{u}} {c A : ℝ}

theorem not_nonempty_of_threshold_lt (h : extinctionThreshold c A < H.horizon) :
    ¬ Nonempty (ObservedComparisonRecord H c A) :=
  fun hne => (isEmpty_of_threshold_lt h).false hne.some

end ObservedComparisonRecord

end DifferentialGeometry.PDE.RicciFlow.Surgery.Topology
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Extinction/Families/ObservedComparisonRecord.lean ======
