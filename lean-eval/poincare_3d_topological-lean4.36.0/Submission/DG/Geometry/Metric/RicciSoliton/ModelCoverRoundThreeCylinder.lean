-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Geometry/Metric/Cylinder/IsometryExtension.lean, DifferentialGeometry/Geometry/Metric/RicciSoliton/ModelCoverRoundThreeCylinder.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Mathlib.Analysis.Normed.Operator.Prod
import Submission.DG.Geometry.Metric.Sphere.Isometry.Extension
import Submission.DG.Geometry.Metric.Product
import Submission.DG.Geometry.Metric.Scaling
import Submission.DG.Geometry.Metric.Euclidean
import Submission.DG.Geometry.Metric.RicciSoliton.ModelCover
import Submission.DG.Geometry.Metric.RicciSoliton.PotentialSplitting
import Submission.DG.Geometry.Geodesic.Naturality.LocalIsometry.Rigidity
import Submission.DG.Geometry.Operator.Pullback

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Geometry/Metric/Cylinder/IsometryExtension.lean ======
section


set_option autoImplicit false
noncomputable section
open scoped Manifold ContDiff

namespace DifferentialGeometry.Geometry

section

variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace Real V]
  [NormedAddCommGroup W] [NormedSpace Real W]

private theorem prod_linear_snd_zero
    (L : (V × Real) ≃L[Real] (W × Real))
    (hsnd : ∀ u v, (L u).2 * (L v).2 = u.2 * v.2) (v : V) :
    (L (v, 0)).2 = 0 := by
  have h := hsnd (v, 0) (v, 0)
  nlinarith

private theorem prod_linear_symm_snd_zero
    (L : (V × Real) ≃L[Real] (W × Real))
    (hsnd : ∀ u v, (L u).2 * (L v).2 = u.2 * v.2) (w : W) :
    (L.symm (w, 0)).2 = 0 := by
  have h := hsnd (L.symm (w, 0)) (L.symm (w, 0))
  rw [L.apply_symm_apply] at h
  nlinarith

private def prodLinearHorizontal
    (L : (V × Real) ≃L[Real] (W × Real))
    (hsnd : ∀ u v, (L u).2 * (L v).2 = u.2 * v.2) : V ≃L[Real] W where
  toFun v := (L (v, 0)).1
  invFun w := (L.symm (w, 0)).1
  left_inv v := by
    have h := L.symm_apply_apply (v, 0)
    have hz := prod_linear_snd_zero L hsnd v
    have hpair : ((L (v, 0)).1, 0) = L (v, 0) := Prod.ext rfl hz.symm
    dsimp only
    rw [hpair]
    exact congrArg Prod.fst h
  right_inv w := by
    have h := L.apply_symm_apply (w, 0)
    have hz := prod_linear_symm_snd_zero L hsnd w
    have hpair : ((L.symm (w, 0)).1, 0) = L.symm (w, 0) := Prod.ext rfl hz.symm
    dsimp only
    rw [hpair]
    exact congrArg Prod.fst h
  map_add' v w := by
    have h := congrArg Prod.fst (L.map_add (v, 0) (w, 0))
    simpa using h
  map_smul' a v := by
    have h := congrArg Prod.fst (L.map_smul a (v, 0))
    simpa using h
  continuous_toFun := continuous_fst.comp (L.continuous.comp
    (continuous_id.prodMk continuous_const))
  continuous_invFun := continuous_fst.comp (L.symm.continuous.comp
    (continuous_id.prodMk continuous_const))

private theorem prod_linear_isometry_splitting
    (b : V →L[Real] V →L[Real] Real) (c : W →L[Real] W →L[Real] Real)
    (hc : ∀ w : W, w ≠ 0 → 0 < c w w)
    (L : (V × Real) ≃L[Real] (W × Real))
    (hmetric : ∀ u v, c (L u).1 (L v).1 + (L u).2 * (L v).2 =
      b u.1 v.1 + u.2 * v.2)
    (hsnd : ∀ u v, (L u).2 * (L v).2 = u.2 * v.2) :
    ∃ A : V ≃L[Real] W, ∃ ε : Real,
      (ε = 1 ∨ ε = -1) ∧
      (∀ v s, L (v, s) = (A v, ε * s)) ∧
      ∀ v w, c (A v) (A w) = b v w := by
  let A := prodLinearHorizontal L hsnd
  let ε := (L (0, 1)).2
  have heps : ε = 1 ∨ ε = -1 := by
    have h := hsnd (0, 1) (0, 1)
    change ε * ε = 1 * 1 at h
    have hfactor : (ε - 1) * (ε + 1) = 0 := by nlinarith
    rcases mul_eq_zero.mp hfactor with h | h
    · exact Or.inl (by linarith)
    · exact Or.inr (by linarith)
  have hvzero : (L (0, 1)).1 = 0 := by
    by_contra hne
    have hpos := hc _ hne
    have h := hmetric (0, 1) (0, 1)
    rw [hsnd] at h
    simp only [map_zero] at h
    linarith
  have hvertical (s : Real) : L (0, s) = (0, ε * s) := by
    have hpair : ((0 : V), s) = s • ((0 : V), (1 : Real)) := by simp
    rw [hpair, map_smul]
    apply Prod.ext
    · simp [hvzero]
    · change s * ε = ε * s
      exact mul_comm _ _
  refine ⟨A, ε, heps, ?_, ?_⟩
  · intro v s
    have hpair : (v, s) = (v, 0) + (0, s) := by simp
    rw [hpair, map_add, hvertical]
    apply Prod.ext
    · change (L (v, 0)).1 + 0 = A v
      exact add_zero _
    · change (L (v, 0)).2 + ε * s = ε * s
      rw [prod_linear_snd_zero L hsnd, zero_add]
  · intro v w
    have h := hmetric (v, 0) (w, 0)
    rw [hsnd] at h
    change c (L (v, 0)).1 (L (w, 0)).1 = b v w
    simpa only [mul_zero, add_zero] using h

end


private def realAffineIsometryDiffeomorph (ε : Real) (hε : ε = 1 ∨ ε = -1) (a b : Real) :
    Real ≃ₘ⟮𝓘(Real, Real), 𝓘(Real, Real)⟯ Real where
  toFun s := b + ε * (s - a)
  invFun t := a + ε * (t - b)
  left_inv s := by
    rcases hε with rfl | rfl <;> ring
  right_inv t := by
    rcases hε with rfl | rfl <;> ring
  contMDiff_toFun := (contDiff_const.add (contDiff_const.mul
    (contDiff_id.sub contDiff_const))).contMDiff
  contMDiff_invFun := (contDiff_const.add (contDiff_const.mul
    (contDiff_id.sub contDiff_const))).contMDiff

private theorem realAffineIsometryDiffeomorph_mfderiv
    (ε : Real) (hε : ε = 1 ∨ ε = -1) (a b s v : Real) :
    mfderiv 𝓘(Real, Real) 𝓘(Real, Real) (realAffineIsometryDiffeomorph ε hε a b) s v = ε * v := by
  rw [mfderiv_eq_fderiv]
  have h : HasDerivAt (fun s : Real => b + ε * (s - a)) ε s := by
    simpa using (((hasDerivAt_id s).sub_const a).const_mul ε).const_add b
  change (fderiv Real (fun s : Real => b + ε * (s - a)) s) v = _
  rw [h.hasFDerivAt.fderiv]
  simp [mul_comm]

variable {A : Type*} [NormedAddCommGroup A] [InnerProductSpace Real A]
  {n : Nat} [Fact (Module.finrank Real A = n + 1)]

private theorem round_cylinder_inner (c : Real) (hc : 0 < c)
    (x : Metric.sphere (0 : A) 1 × Real)
    (u v : TangentSpace ((𝓡 n).prod 𝓘(Real, Real)) x) :
    ((scaleMetric c hc (roundMetric (E := A) (n := n))).prod
      (euclideanMetric (E := Real))).inner x u v =
    c * (roundMetric (E := A) (n := n)).inner x.1 u.1 v.1 + u.2 * v.2 := by
  rw [SmoothRiemannianMetric.prod_inner]
  erw [scaleMetric_inner]
  have he : (euclideanMetric (E := Real)).inner x.2 u.2 v.2 = u.2 * v.2 := by
    change v.2 * u.2 = u.2 * v.2
    exact mul_comm _ _
  exact congrArg (_ + ·) he

theorem exists_diffeomorph_of_round_cylinder_tangent_isometry_preserving_vertical
    (c : Real) (hc : 0 < c) (x y : Metric.sphere (0 : A) 1 × Real)
    (L : TangentSpace ((𝓡 n).prod 𝓘(Real, Real)) x ≃L[Real]
      TangentSpace ((𝓡 n).prod 𝓘(Real, Real)) y)
    (hmetric : ∀ u v,
      ((scaleMetric c hc (roundMetric (E := A) (n := n))).prod
        (euclideanMetric (E := Real))).inner y (L u) (L v) =
      ((scaleMetric c hc (roundMetric (E := A) (n := n))).prod
        (euclideanMetric (E := Real))).inner x u v)
    (hsnd : ∀ u v, (L u).2 * (L v).2 = u.2 * v.2) :
    ∃ Φ : (Metric.sphere (0 : A) 1 × Real) ≃ₘ⟮
        (𝓡 n).prod 𝓘(Real, Real), (𝓡 n).prod 𝓘(Real, Real)⟯
        (Metric.sphere (0 : A) 1 × Real),
      Φ x = y ∧
      (∀ u, mfderiv ((𝓡 n).prod 𝓘(Real, Real)) ((𝓡 n).prod 𝓘(Real, Real)) Φ x u = L u) ∧
      ∀ z u v,
        ((scaleMetric c hc (roundMetric (E := A) (n := n))).prod
          (euclideanMetric (E := Real))).inner (Φ z)
          (mfderiv ((𝓡 n).prod 𝓘(Real, Real)) ((𝓡 n).prod 𝓘(Real, Real)) Φ z u)
          (mfderiv ((𝓡 n).prod 𝓘(Real, Real)) ((𝓡 n).prod 𝓘(Real, Real)) Φ z v) =
        ((scaleMetric c hc (roundMetric (E := A) (n := n))).prod
          (euclideanMetric (E := Real))).inner z u v := by
  let _ : FiniteDimensional Real A :=
    FiniteDimensional.of_finrank_eq_succ (Fact.out : Module.finrank Real A = n + 1)
  let g := scaleMetric c hc (roundMetric (E := A) (n := n))
  let L' : (TangentSpace (𝓡 n) x.1 × Real) ≃L[Real]
      (TangentSpace (𝓡 n) y.1 × Real) := L
  obtain ⟨B, ε, hε, hL, hB⟩ := prod_linear_isometry_splitting
    (g.inner x.1) (g.inner y.1) (fun w hw => g.pos y.1 w hw) L'
    (by
      intro u v
      have h := hmetric u v
      erw [round_cylinder_inner, round_cylinder_inner] at h
      exact h)
    hsnd
  have hBround : ∀ u v,
      (roundMetric (E := A) (n := n)).inner y.1 (B u) (B v) =
      (roundMetric (E := A) (n := n)).inner x.1 u v := by
    intro u v
    have h := hB u v
    change c * (roundMetric (E := A) (n := n)).inner y.1 (B u) (B v) =
      c * (roundMetric (E := A) (n := n)).inner x.1 u v at h
    exact (mul_left_cancel₀ hc.ne') h
  obtain ⟨e, he, hde⟩ := ambient_iso_of_tan x.1 y.1 B hBround
  let ψ := realAffineIsometryDiffeomorph ε hε x.2 y.2
  let Φ := (sphereDiffeo (n := n) e).prodCongr ψ
  have hΦD (z : Metric.sphere (0 : A) 1 × Real)
      (u : TangentSpace ((𝓡 n).prod 𝓘(Real, Real)) z) :
      mfderiv ((𝓡 n).prod 𝓘(Real, Real)) ((𝓡 n).prod 𝓘(Real, Real)) Φ z u =
        (mfderiv (𝓡 n) (𝓡 n) (sphereDiffeo (n := n) e) z.1 u.1, ε * u.2) := by
    change mfderiv _ _ (Prod.map (sphereDiffeo (n := n) e) ψ) z u = _
    rw [mfderiv_prodMap
      ((sphereDiffeo (n := n) e).contMDiff.mdifferentiableAt (by simp))
      (ψ.contMDiff.mdifferentiableAt (by simp))]
    apply Prod.ext
    · rfl
    · exact realAffineIsometryDiffeomorph_mfderiv ε hε x.2 y.2 z.2 u.2
  refine ⟨Φ, ?_, ?_, ?_⟩
  · apply Prod.ext
    · exact Subtype.ext he
    · change y.2 + ε * (x.2 - x.2) = y.2
      ring
  · intro u
    erw [hΦD, hde]
    exact (hL u.1 u.2).symm
  · intro z u v
    rw [round_cylinder_inner, round_cylinder_inner, hΦD, hΦD]
    have hround := roundInner_sphereDiffeo e z.1 u.1 v.1
    change c * (roundMetric (E := A) (n := n)).inner (sphereDiffeo (n := n) e z.1)
      (mfderiv (𝓡 n) (𝓡 n) (sphereDiffeo (n := n) e) z.1 u.1)
      (mfderiv (𝓡 n) (𝓡 n) (sphereDiffeo (n := n) e) z.1 v.1) +
      (ε * u.2) * (ε * v.2) = _
    change c * roundInner (n := n) (sphereDiffeo (n := n) e z.1)
      (mfderiv (𝓡 n) (𝓡 n) (sphereDiffeo (n := n) e) z.1 u.1)
      (mfderiv (𝓡 n) (𝓡 n) (sphereDiffeo (n := n) e) z.1 v.1) +
      (ε * u.2) * (ε * v.2) = c * roundInner (n := n) z.1 u.1 v.1 + u.2 * v.2
    erw [hround]
    rcases hε with rfl | rfl <;> ring

end DifferentialGeometry.Geometry
end
end
-- ====== end DifferentialGeometry/Geometry/Metric/Cylinder/IsometryExtension.lean ======

-- ====== begin DifferentialGeometry/Geometry/Metric/RicciSoliton/ModelCoverRoundThreeCylinder.lean ======
section


set_option autoImplicit false
noncomputable section
open Bundle Metric
open scoped Manifold ContDiff

namespace DifferentialGeometry.Geometry

private instance euclideanThreeFinrankFact :
    Fact (Module.finrank Real (EuclideanSpace Real (Fin 3)) = 2 + 1) := ⟨by simp⟩

private theorem tangent_cast_equiv_inner
    {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners Real E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    (g : SmoothRiemannianMetric I M)
    {V : Type*} [NormedAddCommGroup V] [NormedSpace Real V]
    {z z' : M} (h : z = z') (D : V ≃L[Real] TangentSpace I z) (v w : V) :
    g.inner z (D v) (D w) = g.inner z' ((h ▸ D) v) ((h ▸ D) w) := by
  cases h
  rfl

private theorem tangent_cast_equiv_apply
    {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners Real E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    {V : Type*} [NormedAddCommGroup V] [NormedSpace Real V]
    {z z' : M} (h : z = z') (D : V ≃L[Real] TangentSpace I z) (v : V) :
    D v = (h ▸ D) v := by
  cases h
  rfl

private theorem roundThreeCylinderShrinkerMetric_eq_product :
    roundThreeCylinderShrinkerMetric =
      (scaleMetric 2 (by norm_num)
        (roundMetric (E := EuclideanSpace Real (Fin 3)) (n := 2))).prod
        (euclideanMetric (E := Real)) := by
  have hs : roundTwoSphereShrinkerMetric =
      scaleMetric 2 (by norm_num)
        (roundMetric (E := EuclideanSpace Real (Fin 3)) (n := 2)) := by
    apply SmoothRiemannianMetric.ext_inner
    intro x v w
    simp only [roundTwoSphereShrinkerMetric, roundSphereShrinkerMetric, scaleMetric_inner,
      roundSphereShrinkerRadius_sq (by decide : 2 ≤ 2)]
    norm_num
  rw [roundThreeCylinderShrinkerMetric, hs]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
  [FiniteDimensional Real E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners Real E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [SigmaCompactSpace M] [T2Space M]

private theorem solitonModelCovering_cylinder_hessian
    {g : SmoothRiemannianMetric I M} {f : C^∞⟮I, M; Real⟯}
    {p : Metric.sphere (0 : EuclideanSpace Real (Fin 3)) 1 × Real → M}
    (hp : solitonModelCovering roundThreeCylinderShrinkerMetric
      roundThreeCylinderShrinkerPotential g f p)
    (x : Metric.sphere (0 : EuclideanSpace Real (Fin 3)) 1 × Real)
    (u v : TangentSpace ((𝓡 2).prod 𝓘(Real, Real)) x) :
    (1 / 2 : Real) * (u.2 * v.2) = Operator.hessFun (I := I) g f (p x)
      (mfderiv ((𝓡 2).prod 𝓘(Real, Real)) I p x u)
      (mfderiv ((𝓡 2).prod 𝓘(Real, Real)) I p x v) := by
  have hh := Operator.hessFun_localPull g p
    (solitonModelCovering_isLocalDiffeomorph hp) f x u v
  rw [← solitonModelCovering_metric_eq_localPull hp] at hh
  have hf : (f : M → Real) ∘ p = roundThreeCylinderShrinkerPotential :=
    (funext (solitonModelCovering_potential hp)).symm
  rw [hf, roundThreeCylinderShrinkerPotential_hessian] at hh
  change (1 / 2 : Real) * (v.2 * u.2) = _ at hh
  simpa only [mul_comm] using hh

theorem exists_coveringDeckGroup_apply_eq_of_solitonModelCovering_roundThreeCylinder
    {g : SmoothRiemannianMetric I M} {f : C^∞⟮I, M; Real⟯}
    {p : Metric.sphere (0 : EuclideanSpace Real (Fin 3)) 1 × Real → M}
    (hcover : solitonModelCovering roundThreeCylinderShrinkerMetric
      roundThreeCylinderShrinkerPotential g f p)
    {x y : Metric.sphere (0 : EuclideanSpace Real (Fin 3)) 1 × Real} (hxy : p x = p y) :
    ∃ gamma : coveringDeckGroup p, gamma.1 x = y := by
  let _ : PreconnectedSpace (sphere (0 : EuclideanSpace Real (Fin 3)) 1) :=
    Subtype.preconnectedSpace (isPreconnected_sphere
      (Module.one_lt_rank_of_one_lt_finrank (by simp)) 0 1)
  have hp := solitonModelCovering_isLocalDiffeomorph hcover
  let D (z : sphere (0 : EuclideanSpace Real (Fin 3)) 1 × Real) :=
    hp.mfderivToContinuousLinearEquiv (by simp) z
  let Dy : TangentSpace ((𝓡 2).prod 𝓘(Real, Real)) y ≃L[Real] TangentSpace I (p x) :=
    hxy.symm ▸ D y
  let L := (D x).trans Dy.symm
  have hD (v) : D y (L v) = D x v :=
    (tangent_cast_equiv_apply hxy.symm (D y) (L v)).trans (Dy.apply_symm_apply _)
  have hL : ∀ u v,
      roundThreeCylinderShrinkerMetric.inner y (L u) (L v) =
        roundThreeCylinderShrinkerMetric.inner x u v := by
    intro u v
    rw [solitonModelCovering_metric hcover, solitonModelCovering_metric hcover]
    have heval : g.inner (p y) (D y (L u)) (D y (L v)) =
        g.inner (p x) (Dy (L u)) (Dy (L v)) :=
      tangent_cast_equiv_inner g hxy.symm (D y) (L u) (L v)
    change g.inner (p y) (D y (L u)) (D y (L v)) = _
    have hu : Dy (L u) = D x u := Dy.apply_symm_apply _
    have hv : Dy (L v) = D x v := Dy.apply_symm_apply _
    rw [heval, hu, hv]
    rfl
  have hsnd : ∀ u v, (L u).2 * (L v).2 = u.2 * v.2 := by
    intro u v
    have hx := solitonModelCovering_cylinder_hessian hcover x u v
    have hy := solitonModelCovering_cylinder_hessian hcover y (L u) (L v)
    change (1 / 2 : Real) * ((L u).2 * (L v).2) =
      Operator.hessFun (I := I) g f (p y) (D y (L u)) (D y (L v)) at hy
    erw [hD, hD, ← hxy] at hy
    change (1 / 2 : Real) * (u.2 * v.2) =
      Operator.hessFun (I := I) g f (p x) (D x u) (D x v) at hx
    linarith [hx, hy]
  obtain ⟨Φ, hΦ, hdΦ, hΦmetric⟩ := exists_diffeomorph_of_round_cylinder_tangent_isometry_preserving_vertical
    2 (by norm_num) x y L (by
      simpa only [← roundThreeCylinderShrinkerMetric_eq_product] using hL) hsnd
  have hΦmetric' : ∀ z u v,
      roundThreeCylinderShrinkerMetric.inner (Φ z)
        (mfderiv ((𝓡 2).prod 𝓘(Real, Real)) ((𝓡 2).prod 𝓘(Real, Real)) Φ z u)
        (mfderiv ((𝓡 2).prod 𝓘(Real, Real)) ((𝓡 2).prod 𝓘(Real, Real)) Φ z v) =
      roundThreeCylinderShrinkerMetric.inner z u v := by
    simpa only [← roundThreeCylinderShrinkerMetric_eq_product] using hΦmetric
  have hcomp : p ∘ Φ = p := by
    apply Riemannian.localIso_rigid roundThreeCylinderShrinkerMetric g
      (isLocalDiffeomorph_comp hp Φ.isLocalDiffeomorph) hp (p := x)
    · intro z u v
      rw [mfderiv_comp_apply z (hp.contMDiff.mdifferentiableAt (by simp))
        (Φ.contMDiff.mdifferentiableAt (by simp)),
        mfderiv_comp_apply z (hp.contMDiff.mdifferentiableAt (by simp))
        (Φ.contMDiff.mdifferentiableAt (by simp))]
      exact (hΦmetric' z u v).symm.trans (solitonModelCovering_metric hcover (Φ z) _ _)
    · exact solitonModelCovering_metric hcover
    · exact (congrArg p hΦ).trans hxy.symm
    · ext v
      rw [mfderiv_comp_apply x (hp.contMDiff.mdifferentiableAt (by simp))
        (Φ.contMDiff.mdifferentiableAt (by simp)), hΦ]
      erw [hdΦ]
      exact hD v
  exact ⟨⟨Φ.toEquiv, Φ.contMDiff.continuous, Φ.symm.contMDiff.continuous, congrFun hcomp⟩, hΦ⟩

theorem solitonModelCovering_roundThreeCylinder_isQuotientCoveringMap
    {g : SmoothRiemannianMetric I M} {f : C^∞⟮I, M; Real⟯}
    {p : Metric.sphere (0 : EuclideanSpace Real (Fin 3)) 1 × Real → M}
    (hcover : solitonModelCovering roundThreeCylinderShrinkerMetric
      roundThreeCylinderShrinkerPotential g f p) :
    IsQuotientCoveringMap p (coveringDeckGroup p) := by
  let _ : PreconnectedSpace (sphere (0 : EuclideanSpace Real (Fin 3)) 1) :=
    Subtype.preconnectedSpace (isPreconnected_sphere
      (Module.one_lt_rank_of_one_lt_finrank (by simp)) 0 1)
  exact isQuotientCoveringMap_coveringDeckGroup_of_fiber_transitive
    (solitonModelCovering_isCoveringMap hcover) (solitonModelCovering_surjective hcover)
    (fun hxy => exists_coveringDeckGroup_apply_eq_of_solitonModelCovering_roundThreeCylinder hcover hxy.symm)

end DifferentialGeometry.Geometry
end
end
-- ====== end DifferentialGeometry/Geometry/Metric/RicciSoliton/ModelCoverRoundThreeCylinder.lean ======
