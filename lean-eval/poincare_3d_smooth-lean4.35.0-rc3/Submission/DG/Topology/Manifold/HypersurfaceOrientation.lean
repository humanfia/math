-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Topology/Manifold/BoundaryOrientationContraction.lean, DifferentialGeometry/Topology/Manifold/BoundaryOrientationFrameChange.lean, DifferentialGeometry/Topology/Manifold/BoundaryOrientationVariation.lean, DifferentialGeometry/Topology/Manifold/HypersurfaceOrientation.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Mathlib.LinearAlgebra.Orientation
import Mathlib.LinearAlgebra.Basis.Prod
import Mathlib.LinearAlgebra.Alternating.Curry
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FinCases
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.Tactic.NormNum
import Submission.DG.Topology.Manifold.SmoothOrientationPullback
import Mathlib.Geometry.Manifold.Instances.Real

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Topology/Manifold/BoundaryOrientationContraction.lean ======
section


set_option autoImplicit false
noncomputable section
open Function Module
namespace DifferentialGeometry.Topology.Manifold
variable {E F G : Type*} [AddCommGroup E] [Module ℝ E]
variable [AddCommGroup F] [Module ℝ F] [AddCommGroup G] [Module ℝ G]

private def normalFirstBasis (e : (ℝ × F) ≃ₗ[ℝ] E) (b : Basis (Fin 2) ℝ F) : Basis (Fin 3) ℝ E :=
  (((Basis.singleton (Fin 1) ℝ).prod b).reindex finSumFinEquiv).map e

private theorem normalFirstBasis_zero (e : (ℝ × F) ≃ₗ[ℝ] E) (b : Basis (Fin 2) ℝ F) :
    normalFirstBasis e b 0 = e (1, 0) := by
  simp only [normalFirstBasis, Basis.map_apply, Basis.coe_reindex]
  change e (((Basis.singleton (Fin 1) ℝ).prod b) (Sum.inl 0)) = e (1, 0)
  simp [Basis.prod_apply]

private theorem normalFirstBasis_succ (e : (ℝ × F) ≃ₗ[ℝ] E) (b : Basis (Fin 2) ℝ F) (i : Fin 2) :
    normalFirstBasis e b i.succ = e (0, b i) := by
  simp only [normalFirstBasis, Basis.map_apply, Basis.coe_reindex]
  fin_cases i
  · change e (((Basis.singleton (Fin 1) ℝ).prod b) (Sum.inr 0)) = e (0, b 0)
    simp [Basis.prod_apply]
  · change e (((Basis.singleton (Fin 1) ℝ).prod b) (Sum.inr 1)) = e (0, b 1)
    simp [Basis.prod_apply]

def normalFirstContraction (e : (ℝ × F) ≃ₗ[ℝ] E) :
    (E [⋀^Fin 3]→ₗ[ℝ] ℝ) →ₗ[ℝ] (F [⋀^Fin 2]→ₗ[ℝ] ℝ) where
  toFun ω := (ω.curryLeft (e (1, 0))).compLinearMap
    (e.toLinearMap.comp (LinearMap.inr ℝ ℝ F))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem normalFirstContraction_apply (e : (ℝ × F) ≃ₗ[ℝ] E)
    (ω : E [⋀^Fin 3]→ₗ[ℝ] ℝ) (v : Fin 2 → F) :
    normalFirstContraction e ω v = ω (Matrix.vecCons (e (1, 0)) (fun i => e (0, v i))) := rfl

theorem normalFirstContraction_ne_zero (e : (ℝ × F) ≃ₗ[ℝ] E) (b : Basis (Fin 2) ℝ F)
    (ω : E [⋀^Fin 3]→ₗ[ℝ] ℝ) (hω : ω ≠ 0) : normalFirstContraction e ω ≠ 0 := by
  intro hz
  have hval : normalFirstContraction e ω b = ω (normalFirstBasis e b) := by
    rw [normalFirstContraction_apply]
    congr 1
    funext i
    cases i using Fin.cases with
    | zero => exact (normalFirstBasis_zero e b).symm
    | succ i => exact (normalFirstBasis_succ e b i).symm
  have hne := (ω.map_basis_ne_zero_iff (normalFirstBasis e b)).mpr hω
  apply hne
  rw [← hval, hz]
  rfl

def normalFirstOrientation (e : (ℝ × F) ≃ₗ[ℝ] E) (b : Basis (Fin 2) ℝ F) :
    Orientation ℝ E (Fin 3) → Orientation ℝ F (Fin 2) :=
  Quotient.map (fun ω => (⟨normalFirstContraction e ω.val,
    normalFirstContraction_ne_zero e b ω.val ω.property⟩ : RayVector ℝ (F [⋀^Fin 2]→ₗ[ℝ] ℝ)))
    (fun _ _ h => h.map (normalFirstContraction e))

theorem normalFirstOrientation_apply (e : (ℝ × F) ≃ₗ[ℝ] E) (b : Basis (Fin 2) ℝ F)
    (ω : E [⋀^Fin 3]→ₗ[ℝ] ℝ) (hω : ω ≠ 0) :
    normalFirstOrientation e b (rayOfNeZero ℝ ω hω) =
      rayOfNeZero ℝ (normalFirstContraction e ω) (normalFirstContraction_ne_zero e b ω hω) := rfl

theorem normalFirstOrientation_basis_independent (e : (ℝ × F) ≃ₗ[ℝ] E)
    (b b' : Basis (Fin 2) ℝ F) (o : Orientation ℝ E (Fin 3)) :
    normalFirstOrientation e b o = normalFirstOrientation e b' o := rfl

theorem normalFirstOrientation_neg (e : (ℝ × F) ≃ₗ[ℝ] E) (b : Basis (Fin 2) ℝ F)
    (o : Orientation ℝ E (Fin 3)) : normalFirstOrientation e b (-o) = -normalFirstOrientation e b o := by
  induction o using Module.Ray.ind with
  | h ω hω =>
    rw [neg_rayOfNeZero, normalFirstOrientation_apply, normalFirstOrientation_apply, neg_rayOfNeZero]
    congr 1

def normalFirstReflection : (ℝ × F) ≃ₗ[ℝ] (ℝ × F) :=
  (LinearEquiv.neg ℝ : ℝ ≃ₗ[ℝ] ℝ).prodCongr (LinearEquiv.refl ℝ F)

private theorem normalFirstContraction_reflect (e : (ℝ × F) ≃ₗ[ℝ] E)
    (ω : E [⋀^Fin 3]→ₗ[ℝ] ℝ) :
    normalFirstContraction (normalFirstReflection.trans e) ω = -normalFirstContraction e ω := by
  ext v
  simp only [normalFirstContraction_apply, normalFirstReflection, LinearEquiv.trans_apply,
    LinearEquiv.prodCongr_apply, LinearEquiv.neg_apply, LinearEquiv.refl_apply, neg_zero,
    AlternatingMap.neg_apply]
  change ω.curryLeft (e (-1, 0)) (fun i => e (0, v i)) =
    -(ω.curryLeft (e (1, 0)) (fun i => e (0, v i)))
  have he : e (-1, 0) = -e (1, 0) := by
    have h := map_neg e (1, (0 : F))
    simpa only [Prod.neg_mk, neg_zero] using h
  rw [he, map_neg]
  rfl

theorem normalFirstOrientation_reflect_normal (e : (ℝ × F) ≃ₗ[ℝ] E)
    (b : Basis (Fin 2) ℝ F) (o : Orientation ℝ E (Fin 3)) :
    normalFirstOrientation (normalFirstReflection.trans e) b o = -normalFirstOrientation e b o := by
  induction o using Module.Ray.ind with
  | h ω hω =>
    rw [normalFirstOrientation_apply, normalFirstOrientation_apply, neg_rayOfNeZero]
    congr 1
    exact normalFirstContraction_reflect e ω

theorem normalFirstOrientation_map (e : (ℝ × F) ≃ₗ[ℝ] E) (g : E ≃ₗ[ℝ] G)
    (b : Basis (Fin 2) ℝ F) (o : Orientation ℝ E (Fin 3)) :
    normalFirstOrientation (e.trans g) b (Orientation.map (Fin 3) g o) = normalFirstOrientation e b o := by
  induction o using Module.Ray.ind with
  | h ω hω =>
    rw [Orientation.map_apply, normalFirstOrientation_apply, normalFirstOrientation_apply]
    congr 1
    ext v
    simp only [normalFirstContraction_apply, AlternatingMap.compLinearMap_apply]
    congr 1
    funext i
    cases i using Fin.cases <;> simp
end DifferentialGeometry.Topology.Manifold
end
end
-- ====== end DifferentialGeometry/Topology/Manifold/BoundaryOrientationContraction.lean ======

-- ====== begin DifferentialGeometry/Topology/Manifold/BoundaryOrientationFrameChange.lean ======
section


set_option autoImplicit false
noncomputable section
open Function Module
namespace DifferentialGeometry.Topology.Manifold
variable {E F G : Type*} [AddCommGroup E] [Module ℝ E]
variable [AddCommGroup F] [Module ℝ F] [AddCommGroup G] [Module ℝ G]

theorem normalFirstContraction_tangent_zero (e : (ℝ × F) ≃ₗ[ℝ] E)
    (b : Basis (Fin 2) ℝ F) (w : F) (ω : E [⋀^Fin 3]→ₗ[ℝ] ℝ) :
    (ω.curryLeft (e (0, w))).compLinearMap
      (e.toLinearMap.comp (LinearMap.inr ℝ ℝ F)) = 0 := by
  let : FiniteDimensional ℝ F := b.finiteDimensional_of_finite
  let ωF : F [⋀^Fin 3]→ₗ[ℝ] ℝ :=
    ω.compLinearMap (e.toLinearMap.comp (LinearMap.inr ℝ ℝ F))
  have hz (u : Fin 3 → F) : ωF u = 0 := by
    apply ωF.map_linearDependent
    intro hi
    have hcard := hi.fintype_card_le_finrank
    rw [Module.finrank_eq_card_basis b] at hcard
    norm_num at hcard
  ext v
  have h := hz (Matrix.vecCons w v)
  change ω (fun i => e (0, Matrix.vecCons w v i)) = 0 at h
  change ω (Matrix.vecCons (e (0, w)) (fun i => e (0, v i))) = 0
  convert h using 1
  congr 1
  funext i
  cases i using Fin.cases <;> rfl

theorem normalFirstContraction_change_normal (e e' : (ℝ × F) ≃ₗ[ℝ] E)
    (b : Basis (Fin 2) ℝ F) (c : ℝ) (w : F)
    (hn : e' (1, 0) = c • e (1, 0) + e (0, w))
    (ht : ∀ v : F, e' (0, v) = e (0, v)) (ω : E [⋀^Fin 3]→ₗ[ℝ] ℝ) :
    normalFirstContraction e' ω = c • normalFirstContraction e ω := by
  ext v
  rw [normalFirstContraction_apply, hn]
  simp_rw [ht]
  change ω.curryLeft (c • e (1, 0) + e (0, w)) (fun i => e (0, v i)) =
    c • ω.curryLeft (e (1, 0)) (fun i => e (0, v i))
  have hz := congrArg (fun a : F [⋀^Fin 2]→ₗ[ℝ] ℝ => a v)
    (normalFirstContraction_tangent_zero e b w ω)
  change ω.curryLeft (e (0, w)) (fun i => e (0, v i)) = 0 at hz
  rw [map_add, map_smul]
  change c • ω.curryLeft (e (1, 0)) (fun i => e (0, v i)) +
    ω.curryLeft (e (0, w)) (fun i => e (0, v i)) = _
  rw [hz, add_zero]

theorem normalFirstOrientation_change_positive_normal (e e' : (ℝ × F) ≃ₗ[ℝ] E)
    (b : Basis (Fin 2) ℝ F) (c : ℝ) (hc : 0 < c) (w : F)
    (hn : e' (1, 0) = c • e (1, 0) + e (0, w))
    (ht : ∀ v : F, e' (0, v) = e (0, v)) (o : Orientation ℝ E (Fin 3)) :
    normalFirstOrientation e' b o = normalFirstOrientation e b o := by
  induction o using Module.Ray.ind with
  | h ω hω =>
    rw [normalFirstOrientation_apply, normalFirstOrientation_apply]
    apply (ray_eq_iff _ _).mpr
    rw [normalFirstContraction_change_normal e e' b c w hn ht ω]
    exact SameRay.sameRay_pos_smul_left _ hc

theorem normalFirstOrientation_change_boundary (e : (ℝ × F) ≃ₗ[ℝ] E)
    (g : G ≃ₗ[ℝ] F) (b : Basis (Fin 2) ℝ F) (b' : Basis (Fin 2) ℝ G)
    (o : Orientation ℝ E (Fin 3)) :
    normalFirstOrientation (((LinearEquiv.refl ℝ ℝ).prodCongr g).trans e) b' o =
      Orientation.map (Fin 2) g.symm (normalFirstOrientation e b o) := by
  induction o using Module.Ray.ind with
  | h ω hω =>
    rw [normalFirstOrientation_apply, normalFirstOrientation_apply, Orientation.map_apply]
    congr 1
    ext v
    simp only [normalFirstContraction_apply, AlternatingMap.compLinearMap_apply,
      LinearEquiv.trans_apply, LinearEquiv.prodCongr_apply, LinearEquiv.refl_apply,
      map_zero, LinearEquiv.symm_symm]
    rfl
end DifferentialGeometry.Topology.Manifold
end
end
-- ====== end DifferentialGeometry/Topology/Manifold/BoundaryOrientationFrameChange.lean ======

-- ====== begin DifferentialGeometry/Topology/Manifold/BoundaryOrientationVariation.lean ======
section


set_option autoImplicit false
noncomputable section
open Function Module Filter
open scoped Topology
namespace DifferentialGeometry.Topology.Manifold
variable {X E F : Type*} [TopologicalSpace X]
variable [NormedAddCommGroup E] [NormedSpace ℝ E]
variable [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem normalFirstOrientation_eventually_eq (e : X → (ℝ × F) ≃L[ℝ] E)
    (b : Basis (Fin 2) ℝ F) (x : X)
    (he : ContinuousAt (fun y => (e y : (ℝ × F) →L[ℝ] E)) x)
    (o : Orientation ℝ E (Fin 3)) :
    ∀ᶠ y in 𝓝 x, normalFirstOrientation (e y).toLinearEquiv b o =
      normalFirstOrientation (e x).toLinearEquiv b o := by
  let : FiniteDimensional ℝ F := b.finiteDimensional_of_finite
  let : FiniteDimensional ℝ E :=
    FiniteDimensional.of_injective (e x).symm.toLinearMap (e x).symm.injective
  let c : X → E ≃L[ℝ] E := fun y => (e x).symm.trans (e y)
  have hc : ContinuousAt (fun y => (c y : E →L[ℝ] E)) x := by
    change ContinuousAt (fun y => (e y : (ℝ × F) →L[ℝ] E).comp ((e x).symm : E →L[ℝ] (ℝ × F))) x
    exact he.clm_comp continuousAt_const
  have hcx : c x = ContinuousLinearEquiv.refl ℝ E := by
    apply ContinuousLinearEquiv.ext
    funext v
    exact (e x).apply_symm_apply v
  have hpos : 0 < (c x : E →L[ℝ] E).det := by
    rw [hcx]
    change 0 < LinearMap.det (LinearMap.id : E →ₗ[ℝ] E)
    rw [LinearMap.det_id]
    exact zero_lt_one
  have hd := ContinuousLinearMap.continuous_det.continuousAt.comp hc
  have hdim : Fintype.card (Fin 3) = Module.finrank ℝ E := by
    rw [← (e x).toLinearEquiv.finrank_eq, Module.finrank_prod, Module.finrank_eq_card_basis b]
    simp
  filter_upwards [hd.eventually (lt_mem_nhds hpos)] with y hy
  have ho : Orientation.map (Fin 3) (c y).toLinearEquiv o = o :=
    (Orientation.map_eq_iff_det_pos o (c y).toLinearEquiv hdim).mpr hy
  have h := normalFirstOrientation_map (e x).toLinearEquiv (c y).toLinearEquiv b o
  rw [ho] at h
  have heq : (e x).toLinearEquiv.trans (c y).toLinearEquiv = (e y).toLinearEquiv := by
    apply LinearEquiv.ext
    intro v
    change e y ((e x).symm ((e x) v)) = e y v
    rw [(e x).symm_apply_apply]
  rw [heq] at h
  exact h

theorem normalFirstOrientation_isLocallyConstant (e : X → (ℝ × F) ≃L[ℝ] E)
    (b : Basis (Fin 2) ℝ F) (he : Continuous (fun y => (e y : (ℝ × F) →L[ℝ] E)))
    (o : Orientation ℝ E (Fin 3)) :
    IsLocallyConstant (fun y => normalFirstOrientation (e y).toLinearEquiv b o) :=
  (IsLocallyConstant.iff_eventually_eq _).mpr fun x =>
    normalFirstOrientation_eventually_eq e b x he.continuousAt o

theorem normalFirstOrientation_locallyConstant_field (e : X → (ℝ × F) ≃L[ℝ] E)
    (b : Basis (Fin 2) ℝ F) (he : Continuous (fun y => (e y : (ℝ × F) →L[ℝ] E)))
    (o : X → Orientation ℝ E (Fin 3)) (ho : IsLocallyConstant o) :
    IsLocallyConstant (fun y => normalFirstOrientation (e y).toLinearEquiv b (o y)) := by
  apply (IsLocallyConstant.iff_eventually_eq _).mpr
  intro x
  filter_upwards [ho.eventually_eq x, normalFirstOrientation_eventually_eq e b x he.continuousAt (o x)] with y hy heq
  rw [hy]
  exact heq
end DifferentialGeometry.Topology.Manifold
end
end
-- ====== end DifferentialGeometry/Topology/Manifold/BoundaryOrientationVariation.lean ======

-- ====== begin DifferentialGeometry/Topology/Manifold/HypersurfaceOrientation.lean ======
section


set_option autoImplicit false
noncomputable section
open Set Function Filter Module Manifold TopologicalSpace
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.Topology.Manifold
private abbrev E2 := EuclideanSpace ℝ (Fin 2)
private abbrev E3 := EuclideanSpace ℝ (Fin 3)
private def surfaceBasis : Basis (Fin 2) ℝ E2 := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
private def surfaceIndex : Fin 2 ≃ Fin (Module.finrank ℝ E2) := finCongr (by simp)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace E2 M] [IsManifold (𝓡 2) ∞ M]

private def surfaceDerivative (f : M → E3) (p : M) : E2 →L[ℝ] E3 :=
  mfderiv (𝓡 2) (𝓡 3) f p

def hypersurfaceNormalFrame (f N : M → E3) (p : M) : (ℝ × E2) →L[ℝ] E3 :=
  (ContinuousLinearMap.fst ℝ ℝ E2).smulRight (N p) +
    (surfaceDerivative f p).comp (ContinuousLinearMap.snd ℝ ℝ E2)

omit [IsManifold (𝓡 2) ∞ M] in
theorem hypersurfaceNormalFrame_apply (f N : M → E3) (p : M) (v : ℝ × E2) :
    let D : E2 →L[ℝ] E3 := mfderiv (𝓡 2) (𝓡 3) f p
    hypersurfaceNormalFrame f N p v = v.1 • N p + D v.2 := rfl

def hypersurfaceNormalFrameEquiv (f N : M → E3)
    (h : ∀ p, Bijective (hypersurfaceNormalFrame f N p)) (p : M) : (ℝ × E2) ≃L[ℝ] E3 :=
  (LinearEquiv.ofBijective (hypersurfaceNormalFrame f N p).toLinearMap (h p)).toContinuousLinearEquiv

private theorem derivative_in_chart (f : M → E3) (p x : M) (hx : x ∈ (chartAt E2 p).source) :
    inTangentCoordinates (𝓡 2) (𝓡 3) id f (fun y => (surfaceDerivative f y)) p x =
      (surfaceDerivative f x).comp
        ((preferredChartTangentEquiv (𝓡 2) p x hx).symm : E2 →L[ℝ] E2) := by
  have hy : f x ∈ (chartAt E3 (f p)).source := Set.mem_univ _
  have h := inTangentCoordinates_eq_mfderiv_comp (I := 𝓡 2) (I' := 𝓡 3)
    (f := id) (g := f) (ϕ := mfderiv (𝓡 2) (𝓡 3) f) hx hy
  have hc : (mfderiv (𝓡 3) (𝓡 3) (extChartAt (𝓡 3) (f p)) (f x) : E3 →L[ℝ] E3) = ContinuousLinearMap.id ℝ E3 := by
    rw [extChartAt_model_space_eq_id]
    change (mfderiv (𝓡 3) (𝓡 3) (id : E3 → E3) (f x) : E3 →L[ℝ] E3) = _
    rw [mfderiv_id]
    rfl
  apply ContinuousLinearMap.ext
  intro v
  have hv := congrArg (fun A : E2 →L[ℝ] E3 => A v) h
  change inTangentCoordinates (𝓡 2) (𝓡 3) id f (fun y => (surfaceDerivative f y)) p x v =
    (mfderiv (𝓡 3) (𝓡 3) (extChartAt (𝓡 3) (f p)) (f x) : E3 →L[ℝ] E3)
      ((surfaceDerivative f x)
        (mfderivWithin (𝓡 2) (𝓡 2) (extChartAt (𝓡 2) p).symm (range (𝓡 2)) (extChartAt (𝓡 2) p x) v)) at hv
  rw [hc] at hv
  exact hv.trans (congrArg (surfaceDerivative f x)
    (preferredChartTangentEquiv_symm_apply (𝓡 2) p x hx v).symm)

private theorem derivative_in_chart_continuousAt (f : M → E3)
    (hf : ContMDiff (𝓡 2) (𝓡 3) ∞ f) (p : M) :
    ContinuousAt (fun x : (chartAt E2 p).source =>
      (surfaceDerivative f x.val).comp
        ((preferredChartTangentEquiv (𝓡 2) p x.val x.property).symm : E2 →L[ℝ] E2))
      (⟨p, mem_chart_source E2 p⟩ : (chartAt E2 p).source) := by
  have h : ContinuousAt (inTangentCoordinates (𝓡 2) (𝓡 3) id f (fun y => (surfaceDerivative f y)) p) p :=
    (hf.contMDiffAt.mfderiv_const (m := 0) (by simp)).continuousAt
  have he : (fun x : (chartAt E2 p).source =>
      (surfaceDerivative f x.val).comp
        ((preferredChartTangentEquiv (𝓡 2) p x.val x.property).symm : E2 →L[ℝ] E2)) =
      (fun x : (chartAt E2 p).source => inTangentCoordinates (𝓡 2) (𝓡 3) id f (fun y => (surfaceDerivative f y)) p x.val) := by
    funext x
    exact (derivative_in_chart f p x.val x.property).symm
  rw [he]
  exact h.comp (continuous_subtype_val.continuousAt
    (x := (⟨p, mem_chart_source E2 p⟩ : (chartAt E2 p).source)))

private def normalFrameInChart (f N : M → E3)
    (h : ∀ p, Bijective (hypersurfaceNormalFrame f N p)) (p : M) (x : (chartAt E2 p).source) :
    (ℝ × E2) ≃L[ℝ] E3 :=
  ((ContinuousLinearEquiv.refl ℝ ℝ).prodCongr
    (preferredChartTangentEquiv (𝓡 2) p x.val x.property).symm).trans
      (hypersurfaceNormalFrameEquiv f N h x.val)

private theorem normalFrameInChart_continuousAt (f N : M → E3)
    (hf : ContMDiff (𝓡 2) (𝓡 3) ∞ f) (hN : Continuous N)
    (h : ∀ p, Bijective (hypersurfaceNormalFrame f N p)) (p : M) :
    ContinuousAt (fun x : (chartAt E2 p).source => (normalFrameInChart f N h p x : (ℝ × E2) →L[ℝ] E3))
      (⟨p, mem_chart_source E2 p⟩ : (chartAt E2 p).source) := by
  have he : (fun x : (chartAt E2 p).source => (normalFrameInChart f N h p x : (ℝ × E2) →L[ℝ] E3)) =
      (fun x : (chartAt E2 p).source =>
        (ContinuousLinearMap.fst ℝ ℝ E2).smulRight (N x.val) +
        ((surfaceDerivative f x.val).comp
          ((preferredChartTangentEquiv (𝓡 2) p x.val x.property).symm : E2 →L[ℝ] E2)).comp
            (ContinuousLinearMap.snd ℝ ℝ E2)) := by
    funext x
    apply ContinuousLinearMap.ext
    intro v
    rfl
  rw [he]
  exact (((ContinuousLinearMap.smulRightL ℝ (ℝ × E2) E3 (ContinuousLinearMap.fst ℝ ℝ E2)).continuous.continuousAt).comp
    (hN.comp continuous_subtype_val).continuousAt).add
    ((derivative_in_chart_continuousAt f hf p).clm_comp continuousAt_const)

private def hypersurfaceOrientationField (f N : M → E3)
    (h : ∀ p, Bijective (hypersurfaceNormalFrame f N p)) (o : Orientation ℝ E3 (Fin 3))
    (p : M) : Orientation ℝ E2 (Fin (Module.finrank ℝ E2)) :=
  Orientation.reindex ℝ E2 surfaceIndex
    (normalFirstOrientation (hypersurfaceNormalFrameEquiv f N h p).toLinearEquiv surfaceBasis o)

private theorem hypersurface_chart_representation (f N : M → E3)
    (h : ∀ p, Bijective (hypersurfaceNormalFrame f N p)) (o : Orientation ℝ E3 (Fin 3))
    (p : M) (x : (chartAt E2 p).source) :
    Orientation.map _ (preferredChartTangentEquiv (𝓡 2) p x.val x.property).toLinearEquiv
      (hypersurfaceOrientationField f N h o x.val) =
      Orientation.reindex ℝ E2 surfaceIndex
        (normalFirstOrientation (normalFrameInChart f N h p x).toLinearEquiv surfaceBasis o) := by
  have hchange := normalFirstOrientation_change_boundary
    (hypersurfaceNormalFrameEquiv f N h x.val).toLinearEquiv
    (preferredChartTangentEquiv (𝓡 2) p x.val x.property).symm.toLinearEquiv surfaceBasis surfaceBasis o
  have hm : ∀ (A : E2 ≃ₗ[ℝ] E2) (q : Orientation ℝ E2 (Fin 2)),
      Orientation.map (Fin (Module.finrank ℝ E2)) A (Orientation.reindex ℝ E2 surfaceIndex q) =
        Orientation.reindex ℝ E2 surfaceIndex (Orientation.map (Fin 2) A q) := by
    intro A q
    induction q using Module.Ray.ind
    rfl
  rw [hypersurfaceOrientationField, hm]
  exact congrArg (Orientation.reindex ℝ E2 surfaceIndex) hchange.symm

def hypersurfaceSmoothOrientation (f N : M → E3)
    (hf : ContMDiff (𝓡 2) (𝓡 3) ∞ f) (hN : Continuous N)
    (h : ∀ p, Bijective (hypersurfaceNormalFrame f N p)) (o : Orientation ℝ E3 (Fin 3)) :
    SmoothOrientation (𝓡 2) M := by
  apply smoothOrientationOfLocalRepresentations (𝓡 2) (hypersurfaceOrientationField f N h o)
  intro p
  let S : Opens M := ⟨(chartAt E2 p).source, (chartAt E2 p).open_source⟩
  let pS : S := ⟨p, mem_chart_source E2 p⟩
  let g : S → Orientation ℝ E2 (Fin (Module.finrank ℝ E2)) := fun x =>
    Orientation.map _ (preferredChartTangentEquiv (𝓡 2) p x.val x.property).toLinearEquiv
      (hypersurfaceOrientationField f N h o x.val)
  have hg : ∀ᶠ x in 𝓝 pS, g x = g pS := by
    have he := normalFirstOrientation_eventually_eq (normalFrameInChart f N h p) surfaceBasis pS
      (normalFrameInChart_continuousAt f N hf hN h p) o
    filter_upwards [he] with x hx
    exact (hypersurface_chart_representation f N h o p x).trans
      ((congrArg (Orientation.reindex ℝ E2 surfaceIndex) hx).trans
        (hypersurface_chart_representation f N h o p pS).symm)
  obtain ⟨U, hU, hp, hloc⟩ := locallyConstant_neighborhood_of_eventually_eq S pS g hg
  exact ⟨U, hU, hp, hloc⟩

theorem hypersurfaceSmoothOrientation_apply (f N : M → E3)
    (hf : ContMDiff (𝓡 2) (𝓡 3) ∞ f) (hN : Continuous N)
    (h : ∀ p, Bijective (hypersurfaceNormalFrame f N p)) (o : Orientation ℝ E3 (Fin 3)) (p : M) :
    (hypersurfaceSmoothOrientation f N hf hN h o).val p =
      Orientation.reindex ℝ E2 surfaceIndex
        (normalFirstOrientation (hypersurfaceNormalFrameEquiv f N h p).toLinearEquiv surfaceBasis o) := rfl
end DifferentialGeometry.Topology.Manifold
end
end
-- ====== end DifferentialGeometry/Topology/Manifold/HypersurfaceOrientation.lean ======
