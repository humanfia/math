-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Geometry/Metric/WarpedProduct.lean, DifferentialGeometry/Geometry/Metric/Product/VerticalCoefficient.lean, DifferentialGeometry/Geometry/Metric/WarpedProduct/Symmetry.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Geometry.Metric.Product
import Submission.DG.Geometry.Metric.Scaling
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Submission.DG.Geometry.Metric.Cylinder
import Submission.DG.Geometry.Metric.ProductSlice
import Submission.DG.Geometry.Metric.Euclidean
import Submission.DG.Topology.Manifold.EuclideanBoundaryCoordinates
import Submission.DG.Geometry.Metric.Pullback.Cross

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Geometry/Metric/WarpedProduct.lean ======
section


set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry

open Bundle
open scoped Manifold ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace G N] [IsManifold J ∞ N] [T2Space N]

private def warpedInner
    (g : SmoothRiemannianMetric I M) (h : SmoothRiemannianMetric J N) (f : M → ℝ)
    (x : M × N) : TangentSpace (I.prod J) x →L[ℝ]
      TangentSpace (I.prod J) x →L[ℝ] ℝ :=
  localPullInner g Prod.fst x + f x.1 ^ 2 • localPullInner h Prod.snd x

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [T2Space M] [T2Space N] in
private theorem warpedInner_apply
    (g : SmoothRiemannianMetric I M) (h : SmoothRiemannianMetric J N) (f : M → ℝ)
    (x : M × N) (v w : TangentSpace (I.prod J) x) :
    warpedInner g h f x v w =
      g.inner x.1 v.1 w.1 + f x.1 ^ 2 * h.inner x.2 v.2 w.2 := by
  simp only [warpedInner, add_apply, smul_apply, smul_eq_mul, localPullInner_apply,
    mfderiv_fst, mfderiv_snd]
  rfl

private theorem warpedInner_eq_product_inner
    (g : SmoothRiemannianMetric I M) (h : SmoothRiemannianMetric J N) (f : M → ℝ)
    (hf : ∀ x, 0 < f x) (x : M × N) :
    warpedInner g h f x =
      (g.prod (scaleMetric (f x.1 ^ 2) (sq_pos_of_pos (hf x.1)) h)).inner x := by
  ext v w
  rw [warpedInner_apply, SmoothRiemannianMetric.prod_inner]
  rfl

def SmoothRiemannianMetric.warpedProduct
    (g : SmoothRiemannianMetric I M) (h : SmoothRiemannianMetric J N) (f : M → ℝ)
    (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) (hpos : ∀ x, 0 < f x) :
    SmoothRiemannianMetric (I.prod J) (M × N) where
  inner := warpedInner g h f
  symm x := by
    rw [warpedInner_eq_product_inner g h f hpos x]
    exact (g.prod (scaleMetric (f x.1 ^ 2) (sq_pos_of_pos (hpos x.1)) h)).symm x
  pos x := by
    rw [warpedInner_eq_product_inner g h f hpos x]
    exact (g.prod (scaleMetric (f x.1 ^ 2) (sq_pos_of_pos (hpos x.1)) h)).pos x
  isVonNBounded x := by
    simp only [warpedInner_eq_product_inner g h f hpos x]
    exact (g.prod (scaleMetric (f x.1 ^ 2) (sq_pos_of_pos (hpos x.1)) h)).isVonNBounded x
  contMDiff :=
    (contMDiff_localPullInner g Prod.fst contMDiff_fst).add_section
      (((hf.comp contMDiff_fst).pow 2).smul_section
        (contMDiff_localPullInner h Prod.snd contMDiff_snd))

@[simp]
theorem SmoothRiemannianMetric.warpedProduct_inner
    (g : SmoothRiemannianMetric I M) (h : SmoothRiemannianMetric J N) (f : M → ℝ)
    (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) (hpos : ∀ x, 0 < f x)
    (x : M × N) (v w : TangentSpace (I.prod J) x) :
    (g.warpedProduct h f hf hpos).inner x v w =
      g.inner x.1 v.1 w.1 + f x.1 ^ 2 * h.inner x.2 v.2 w.2 :=
  warpedInner_apply g h f x v w

theorem SmoothRiemannianMetric.warpedProduct_const
    (g : SmoothRiemannianMetric I M) (h : SmoothRiemannianMetric J N)
    (c : ℝ) (hc : 0 < c) :
    g.warpedProduct h (fun _ => c) contMDiff_const (fun _ => hc) =
      g.prod (scaleMetric (c ^ 2) (sq_pos_of_pos hc) h) := by
  apply SmoothRiemannianMetric.ext_inner
  intro x v w
  rw [SmoothRiemannianMetric.warpedProduct_inner, SmoothRiemannianMetric.prod_inner]
  rfl

@[simp]
theorem SmoothRiemannianMetric.warpedProduct_one
    (g : SmoothRiemannianMetric I M) (h : SmoothRiemannianMetric J N) :
    g.warpedProduct h (fun _ => 1) contMDiff_const (fun _ => zero_lt_one) =
      g.prod h := by
  apply SmoothRiemannianMetric.ext_inner
  intro x v w
  simp only [SmoothRiemannianMetric.warpedProduct_inner,
    SmoothRiemannianMetric.prod_inner, one_pow, one_mul]

end DifferentialGeometry
end
end
-- ====== end DifferentialGeometry/Geometry/Metric/WarpedProduct.lean ======

-- ====== begin DifferentialGeometry/Geometry/Metric/Product/VerticalCoefficient.lean ======
section


noncomputable section

open Bundle Manifold
open scoped Manifold ContDiff

namespace DifferentialGeometry.SmoothRiemannianMetric

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

theorem contMDiff_vertical_inner
    (g : SmoothRiemannianMetric (I.prod 𝓘(ℝ, ℝ)) (M × ℝ)) (t : ℝ) :
    ContMDiff I 𝓘(ℝ, ℝ) ∞ (fun x : M => g.inner (x, t) (0, 1) (0, 1)) := by
  let s : M → M × ℝ := fun x => (x, t)
  have hs : ContMDiff I (I.prod 𝓘(ℝ, ℝ)) ∞ s :=
    contMDiff_id.prodMk contMDiff_const
  have hV : ContMDiff I ((I.prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, E × ℝ)) ∞
      (fun x : M => (⟨s x, (0, 1)⟩ : TangentBundle (I.prod 𝓘(ℝ, ℝ)) (M × ℝ))) :=
    DifferentialGeometry.Geometry.Metric.contMDiff_cylinderAxis.comp hs
  have htotal : ContMDiff I ((I.prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) ∞
      (fun x : M => TotalSpace.mk' ℝ (E := Bundle.Trivial (M × ℝ) ℝ) (s x)
        (g.inner (s x) (0, 1) (0, 1))) :=
    ContMDiff.clm_bundle_apply₂ (g.contMDiff.comp hs) hV hV
  intro x
  have hx := htotal x
  rw [contMDiffAt_totalSpace] at hx
  exact hx.2

theorem vertical_inner_pos
    (g : SmoothRiemannianMetric (I.prod 𝓘(ℝ, ℝ)) (M × ℝ)) (x : M) (t : ℝ) :
    0 < g.inner (x, t) (0, 1) (0, 1) := by
  apply g.pos
  intro hzero
  have h := congrArg Prod.snd hzero
  exact one_ne_zero h

theorem contMDiff_sqrt_vertical_inner
    (g : SmoothRiemannianMetric (I.prod 𝓘(ℝ, ℝ)) (M × ℝ)) (t : ℝ) :
    ContMDiff I 𝓘(ℝ, ℝ) ∞
      (fun x : M => Real.sqrt (g.inner (x, t) (0, 1) (0, 1))) := by
  intro x
  exact (Real.contDiffAt_sqrt (g.vertical_inner_pos x t).ne').contMDiffAt.comp x
    (g.contMDiff_vertical_inner t).contMDiffAt

theorem sqrt_vertical_inner_pos
    (g : SmoothRiemannianMetric (I.prod 𝓘(ℝ, ℝ)) (M × ℝ)) (x : M) (t : ℝ) :
    0 < Real.sqrt (g.inner (x, t) (0, 1) (0, 1)) :=
  Real.sqrt_pos.mpr (g.vertical_inner_pos x t)

end DifferentialGeometry.SmoothRiemannianMetric
end
end
-- ====== end DifferentialGeometry/Geometry/Metric/Product/VerticalCoefficient.lean ======

-- ====== begin DifferentialGeometry/Geometry/Metric/WarpedProduct/Symmetry.lean ======
section


set_option autoImplicit false
noncomputable section

namespace DifferentialGeometry

open scoped Manifold ContDiff
open DifferentialGeometry.Geometry.Curvature

private theorem bilinear_prod_eq_of_reflection
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (B : (E × ℝ) →L[ℝ] (E × ℝ) →L[ℝ] ℝ)
    (hreflect : ∀ v w : E × ℝ, B (v.1, -v.2) (w.1, -w.2) = B v w)
    (v w : E × ℝ) :
    B v w = B (v.1, 0) (w.1, 0) + v.2 * w.2 * B (0, 1) (0, 1) := by
  have hleft (u : E) : B (u, 0) (0, 1) = 0 := by
    have h := hreflect (u, 0) (0, 1)
    change B (u, -(0 : ℝ)) ((0 : E), -(1 : ℝ)) = B (u, 0) (0, 1) at h
    rw [neg_zero] at h
    have hneg : ((0 : E), -(1 : ℝ)) = -((0 : E), (1 : ℝ)) := by simp
    rw [hneg, map_neg] at h
    linarith
  have hright (u : E) : B (0, 1) (u, 0) = 0 := by
    have h := hreflect (0, 1) (u, 0)
    change B ((0 : E), -(1 : ℝ)) (u, -(0 : ℝ)) = B (0, 1) (u, 0) at h
    rw [neg_zero] at h
    have hneg : ((0 : E), -(1 : ℝ)) = -((0 : E), (1 : ℝ)) := by simp
    rw [hneg, map_neg, neg_apply] at h
    linarith
  have hv : v = (v.1, 0) + v.2 • ((0 : E), (1 : ℝ)) := by
    ext <;> simp
  have hw : w = (w.1, 0) + w.2 • ((0 : E), (1 : ℝ)) := by
    ext <;> simp
  calc
    B v w = B ((v.1, 0) + v.2 • ((0 : E), (1 : ℝ)))
        ((w.1, 0) + w.2 • ((0 : E), (1 : ℝ))) := congrArg₂ (fun a b => B a b) hv hw
    _ = _ := by
      simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul, hleft, hright]
      ring

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

theorem SmoothRiemannianMetric.inner_eq_sliceFst_add_vertical_of_translation_reflection
    (G : SmoothRiemannianMetric (I.prod 𝓘(ℝ, ℝ)) (M × ℝ))
    (htranslate : ∀ (x : M) (r c : ℝ) (v w : E × ℝ),
      G.inner (x, r + c) v w = G.inner (x, r) v w)
    (hreflect : ∀ (x : M) (r : ℝ) (v w : E × ℝ),
      G.inner (x, -r) (v.1, -v.2) (w.1, -w.2) = G.inner (x, r) v w)
    (x : M) (r : ℝ) (v w : E × ℝ) :
    G.inner (x, r) v w = (G.sliceFst 0).inner x v.1 w.1 +
      v.2 * w.2 * G.inner (x, 0) (0, 1) (0, 1) := by
  have hzero (v w : E × ℝ) : G.inner (x, r) v w = G.inner (x, 0) v w := by
    have h := htranslate x 0 r v w
    let B : M × ℝ → (E × ℝ) →L[ℝ] (E × ℝ) →L[ℝ] ℝ := fun p => G.inner p
    change B (x, 0 + r) v w = B (x, 0) v w at h
    rw [zero_add] at h
    exact h
  change G.inner (x, r) (v : E × ℝ) (w : E × ℝ) = _
  rw [hzero v w]
  change G.inner (x, 0) v w = G.inner (x, 0) (v.1, 0) (w.1, 0) + _
  exact bilinear_prod_eq_of_reflection (G.inner (x, 0))
    (fun v w => by
      have h := hreflect x 0 v w
      let B : M × ℝ → (E × ℝ) →L[ℝ] (E × ℝ) →L[ℝ] ℝ := fun p => G.inner p
      change B (x, -0) (v.1, -v.2) (w.1, -w.2) = B (x, 0) v w at h
      rw [neg_zero] at h
      exact h) v w

theorem SmoothRiemannianMetric.eq_warpedProduct_of_translation_reflection
    (G : SmoothRiemannianMetric (I.prod 𝓘(ℝ, ℝ)) (M × ℝ))
    (htranslate : ∀ (x : M) (r c : ℝ) (v w : E × ℝ),
      G.inner (x, r + c) v w = G.inner (x, r) v w)
    (hreflect : ∀ (x : M) (r : ℝ) (v w : E × ℝ),
      G.inner (x, -r) (v.1, -v.2) (w.1, -w.2) = G.inner (x, r) v w) :
    G = (G.sliceFst 0).warpedProduct (euclideanMetric (E := ℝ))
      (fun x => Real.sqrt (G.inner (x, 0) (0, 1) (0, 1)))
      (G.contMDiff_sqrt_vertical_inner 0) (fun x => G.sqrt_vertical_inner_pos x 0) := by
  apply SmoothRiemannianMetric.ext_inner
  rintro ⟨x, r⟩ v w
  change E × ℝ at v w
  erw [G.inner_eq_sliceFst_add_vertical_of_translation_reflection htranslate hreflect,
    SmoothRiemannianMetric.warpedProduct_inner,
    Real.sq_sqrt (G.vertical_inner_pos x 0).le]
  change _ = _ + _ * (w.2 * v.2)
  ring

end DifferentialGeometry

end

set_option autoImplicit false
noncomputable section

namespace DifferentialGeometry

open scoped Manifold ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [T2Space M] in
private theorem mfderiv_prod_translation (c : ℝ) (p : M × ℝ) (v : E × ℝ) :
    mfderiv (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, ℝ))
      (fun z : M × ℝ => (z.1, z.2 + c)) p v = v := by
  have hadd : MDifferentiableAt (I.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ)
      (fun z : M × ℝ => z.2 + c) p := mdifferentiableAt_snd.add mdifferentiableAt_const
  erw [mfderiv_prodMk mdifferentiableAt_fst hadd]
  have hd : mfderiv (I.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ)
      (fun z : M × ℝ => z.2 + c) p =
        ContinuousLinearMap.snd ℝ (TangentSpace I p.1) ℝ := by
    change mfderiv (I.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ)
      (Prod.snd + fun _ : M × ℝ => c) p = _
    erw [mfderiv_add mdifferentiableAt_snd mdifferentiableAt_const, mfderiv_const,
      add_zero, mfderiv_snd]
    rfl
  erw [hd, mfderiv_fst]
  rfl

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [T2Space M] in
private theorem mfderiv_prod_reflection (p : M × ℝ) (v : E × ℝ) :
    mfderiv (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, ℝ))
      (fun z : M × ℝ => (z.1, -z.2)) p v = (v.1, -v.2) := by
  erw [mfderiv_prodMk mdifferentiableAt_fst mdifferentiableAt_snd.neg]
  change ((mfderiv (I.prod 𝓘(ℝ, ℝ)) I Prod.fst p).prod
    (mfderiv (I.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) (-Prod.snd) p)) v = _
  erw [mfderiv_neg, mfderiv_snd, mfderiv_fst]
  rfl

theorem SmoothRiemannianMetric.eq_warpedProduct_of_pullback_translation_reflection
    (G : SmoothRiemannianMetric (I.prod 𝓘(ℝ, ℝ)) (M × ℝ))
    (htranslate : ∀ c : ℝ,
      Diffeomorph.pullbackMetricCross G
        ((Diffeomorph.refl I M ∞).prodCongr (Topology.translateDiffeomorph c)) = G)
    (hreflect : Diffeomorph.pullbackMetricCross G
      ((Diffeomorph.refl I M ∞).prodCongr
        (LinearIsometryEquiv.neg ℝ : ℝ ≃ₗᵢ[ℝ] ℝ).toContinuousLinearEquiv.toDiffeomorph) = G) :
    G = (G.sliceFst 0).warpedProduct (euclideanMetric (E := ℝ))
      (fun x => Real.sqrt (G.inner (x, 0) (0, 1) (0, 1)))
      (G.contMDiff_sqrt_vertical_inner 0) (fun x => G.sqrt_vertical_inner_pos x 0) := by
  apply G.eq_warpedProduct_of_translation_reflection
  · intro x r c v w
    have h := congrArg (fun g : SmoothRiemannianMetric (I.prod 𝓘(ℝ, ℝ)) (M × ℝ) =>
      g.inner (x, r) v w) (htranslate c)
    erw [Diffeomorph.pullbackMetricCross_inner] at h
    change G.inner (x, r + c)
      (mfderiv (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, ℝ))
        (fun z : M × ℝ => (z.1, z.2 + c)) (x, r) v)
      (mfderiv (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, ℝ))
        (fun z : M × ℝ => (z.1, z.2 + c)) (x, r) w) = _ at h
    erw [mfderiv_prod_translation, mfderiv_prod_translation] at h
    exact h
  · intro x r v w
    have h := congrArg (fun g : SmoothRiemannianMetric (I.prod 𝓘(ℝ, ℝ)) (M × ℝ) =>
      g.inner (x, r) v w) hreflect
    erw [Diffeomorph.pullbackMetricCross_inner] at h
    change G.inner (x, -r)
      (mfderiv (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, ℝ))
        (fun z : M × ℝ => (z.1, -z.2)) (x, r) v)
      (mfderiv (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, ℝ))
        (fun z : M × ℝ => (z.1, -z.2)) (x, r) w) = _ at h
    erw [mfderiv_prod_reflection, mfderiv_prod_reflection] at h
    exact h

end DifferentialGeometry
end
end
-- ====== end DifferentialGeometry/Geometry/Metric/WarpedProduct/Symmetry.lean ======
