-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Topology/LocalDegree/SphereMapParameter.lean, DifferentialGeometry/Topology/LocalDegree/AffineCoordinate.lean, DifferentialGeometry/Topology/LocalDegree/SphereSuspension/Geometry.lean, DifferentialGeometry/Topology/LocalDegree/SphereSuspension.lean, DifferentialGeometry/Topology/LocalDegree/Product/Geometry.lean, DifferentialGeometry/Topology/LocalDegree/Product.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Topology.LocalDegree.SphereMap
import Submission.DG.Topology.LocalDegree.LinearSphere
import Submission.DG.Topology.LocalDegree.Euclidean
import Submission.DG.Topology.LocalDegree.SphereSuspension.RadialExtension
import Submission.DG.Topology.LocalDegree.SphereCover
import Submission.DG.Topology.LocalDegree.SphereDegree
import Submission.DG.Topology.Homology.Reduced.MayerVietorisNaturality

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Topology/LocalDegree/SphereMapParameter.lean ======
section


set_option autoImplicit false
open Metric Set
open scoped unitInterval
noncomputable section
namespace DifferentialGeometry.LocalDegree
variable {E F K : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace K]
  (f : E → F) (x : E) (R : ℝ)
  (hf : ContinuousOn f (closedBall x R))
  (hz : ∀ y ∈ closedBall x R, y ≠ x → f y ≠ 0)


def sphereMapParameter (r : C(K, Ioc (0 : ℝ) R)) (v : C(K, sphere (0 : E) 1)) :
    C(K, sphere (0 : F) 1) :=
  (sphereMapFamily f x R hf hz).comp
    ⟨fun z => (r z, v z), r.continuous.prodMk v.continuous⟩


@[simp]
theorem sphereMapParameter_apply (r : C(K, Ioc (0 : ℝ) R))
    (v : C(K, sphere (0 : E) 1)) (z : K) :
    (sphereMapParameter f x R hf hz r v z : F) =
      ‖f (x + (r z : ℝ) • (v z : E))‖⁻¹ • f (x + (r z : ℝ) • (v z : E)) :=
  sphereMapFamily_apply f x R hf hz (r z) (v z)


@[simp]
theorem sphereMapParameter_const (r : Ioc (0 : ℝ) R) (v : C(K, sphere (0 : E) 1)) :
    sphereMapParameter f x R hf hz (ContinuousMap.const K r) v =
      (sphereMap f x R hf hz r).comp v := rfl

private def interpolatedRadius (r₀ r₁ : C(K, Ioc (0 : ℝ) R)) :
    C(I × K, Ioc (0 : ℝ) R) where
  toFun p := ⟨(1 - (p.1 : ℝ)) * (r₀ p.2 : ℝ) + (p.1 : ℝ) * (r₁ p.2 : ℝ),
    (convex_Ioc (0 : ℝ) R) (r₀ p.2).property (r₁ p.2).property
      (sub_nonneg.mpr p.1.property.2) p.1.property.1 (sub_add_cancel _ _)⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    exact ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
      (continuous_subtype_val.comp (r₀.continuous.comp continuous_snd))).add
      ((continuous_subtype_val.comp continuous_fst).mul
        (continuous_subtype_val.comp (r₁.continuous.comp continuous_snd)))

def sphereMapParameterHomotopy (r₀ r₁ : C(K, Ioc (0 : ℝ) R))
    (v : C(K, sphere (0 : E) 1)) :
    (sphereMapParameter f x R hf hz r₀ v).Homotopy
      (sphereMapParameter f x R hf hz r₁ v) where
  toFun p := sphereMapFamily f x R hf hz (interpolatedRadius R r₀ r₁ p, v p.2)
  continuous_toFun := (sphereMapFamily f x R hf hz).continuous.comp
    ((interpolatedRadius R r₀ r₁).continuous.prodMk (v.continuous.comp continuous_snd))
  map_zero_left z := by
    change sphereMapFamily f x R hf hz (interpolatedRadius R r₀ r₁ (0, z), v z) =
      sphereMapFamily f x R hf hz (r₀ z, v z)
    congr 1
    apply Prod.ext
    · apply Subtype.ext
      simp [interpolatedRadius]
    · rfl
  map_one_left z := by
    change sphereMapFamily f x R hf hz (interpolatedRadius R r₀ r₁ (1, z), v z) =
      sphereMapFamily f x R hf hz (r₁ z, v z)
    congr 1
    apply Prod.ext
    · apply Subtype.ext
      simp [interpolatedRadius]
    · rfl


@[simp]
theorem sphereMapParameterHomotopy_apply (r₀ r₁ : C(K, Ioc (0 : ℝ) R))
    (v : C(K, sphere (0 : E) 1)) (t : I) (z : K) :
    (sphereMapParameterHomotopy f x R hf hz r₀ r₁ v (t, z) : F) =
      ‖f (x + ((1 - (t : ℝ)) * (r₀ z : ℝ) + (t : ℝ) * (r₁ z : ℝ)) • (v z : E))‖⁻¹ •
        f (x + ((1 - (t : ℝ)) * (r₀ z : ℝ) + (t : ℝ) * (r₁ z : ℝ)) • (v z : E)) :=
  sphereMapFamily_apply f x R hf hz (interpolatedRadius R r₀ r₁ (t, z)) (v z)

end DifferentialGeometry.LocalDegree
end
end
-- ====== end DifferentialGeometry/Topology/LocalDegree/SphereMapParameter.lean ======

-- ====== begin DifferentialGeometry/Topology/LocalDegree/AffineCoordinate.lean ======
section


set_option autoImplicit false
open Filter Metric Set
open scoped Topology
noncomputable section
namespace DifferentialGeometry.LocalDegree
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

private theorem normalize_pos_smul (z : E) {a : ℝ} (ha : 0 < a) :
    ‖a • z‖⁻¹ • (a • z) = ‖z‖⁻¹ • z := by
  rw [norm_smul, Real.norm_of_nonneg ha.le, mul_inv_rev, smul_smul,
    mul_assoc, inv_mul_cancel₀ ha.ne', mul_one]

theorem exists_affineCoordinate_closedBall (A : E ≃L[ℝ] F) (x : E) (y : F)
    {S : ℝ} (hS : 0 < S) :
    ∃ R > 0, MapsTo (fun z => y + A (z - x)) (closedBall x R) (closedBall y S) := by
  have hc : Continuous (fun z : E => y + A (z - x)) :=
    continuous_const.add (A.continuous.comp (continuous_id.sub continuous_const))
  have hn : (fun z => y + A (z - x)) ⁻¹' ball y S ∈ 𝓝 x :=
    hc.continuousAt.preimage_mem_nhds (by simpa using ball_mem_nhds y hS)
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hn
  refine ⟨ε / 2, by positivity, ?_⟩
  intro z hz
  exact ball_subset_closedBall (hball (closedBall_subset_ball (by linarith) hz))

private theorem affineRadius_mem (A : E ≃L[ℝ] F) (x : E) (y : F) {R S : ℝ}
    (hball : MapsTo (fun z => y + A (z - x)) (closedBall x R) (closedBall y S))
    (r : Ioc (0 : ℝ) R) (v : sphere (0 : E) 1) : (r : ℝ) * ‖A v‖ ∈ Ioc (0 : ℝ) S := by
    have hv : (v : E) ≠ 0 := by
      intro he
      have hn := norm_eq_of_mem_sphere v
      rw [he, norm_zero] at hn
      exact zero_ne_one hn
    refine ⟨mul_pos r.property.1 (norm_pos_iff.mpr (mt A.map_eq_zero_iff.mp hv)), ?_⟩
    have hmem : x + (r : ℝ) • (v : E) ∈ closedBall x R := by
      rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg r.property.1.le, norm_eq_of_mem_sphere v, mul_one]
      exact r.property.2
    have hh := hball hmem
    simpa only [mem_closedBall, dist_eq_norm, add_sub_cancel_left, map_smul,
      norm_smul, Real.norm_of_nonneg r.property.1.le] using hh

private def affineRadius (A : E ≃L[ℝ] F) (x : E) (y : F) {R S : ℝ}
    (hball : MapsTo (fun z => y + A (z - x)) (closedBall x R) (closedBall y S))
    (r : Ioc (0 : ℝ) R) : C(sphere (0 : E) 1, Ioc (0 : ℝ) S) where
  toFun v := ⟨(r : ℝ) * ‖A v‖, affineRadius_mem A x y hball r v⟩
  continuous_toFun := (continuous_const.mul
    (A.continuous.comp continuous_subtype_val).norm).subtype_mk _

private theorem affineRadius_direction (A : E ≃L[ℝ] F) (x : E) (y : F) {R S : ℝ}
    (hball : MapsTo (fun z => y + A (z - x)) (closedBall x R) (closedBall y S))
    (r : Ioc (0 : ℝ) R) (v : sphere (0 : E) 1) :
    (affineRadius A x y hball r v : ℝ) • (linearSphereMap A v : F) =
      A ((r : ℝ) • (v : E)) := by
  have hn : ‖A v‖ ≠ 0 := by
    have hp := (affineRadius A x y hball r v).property.1
    change 0 < (r : ℝ) * ‖A v‖ at hp
    intro hh
    rw [hh, mul_zero] at hp
    exact lt_irrefl 0 hp
  change ((r : ℝ) * ‖A v‖) • (linearSphereMap A v : F) = _
  rw [linearSphereMap_apply, map_smul, smul_smul, mul_assoc, mul_inv_cancel₀ hn, mul_one]

theorem sphereMap_affineCoordinate_homotopy (A : E ≃L[ℝ] F) (x : E) (y : F)
    {V : F → F} {R S : ℝ} (hS : 0 < S)
    (hV : ContinuousOn V (closedBall y S))
    (hz : ∀ z ∈ closedBall y S, z ≠ y → V z ≠ 0)
    (hball : MapsTo (fun z => y + A (z - x)) (closedBall x R) (closedBall y S))
    (hP : ContinuousOn (fun z => A.symm (V (y + A (z - x)))) (closedBall x R))
    (hPz : ∀ z ∈ closedBall x R, z ≠ x → A.symm (V (y + A (z - x))) ≠ 0)
    (r : Ioc (0 : ℝ) R) :
    Nonempty ((sphereMap (fun z => A.symm (V (y + A (z - x)))) x R hP hPz r).Homotopy
      ((linearSphereMap A.symm).comp
        ((sphereMap V y S hV hz ⟨S, hS, le_rfl⟩).comp (linearSphereMap A)))) := by
  let rv := affineRadius A x y hball r
  let H := sphereMapParameterHomotopy V y S hV hz rv
    (ContinuousMap.const _ ⟨S, hS, le_rfl⟩) (linearSphereMap A)
  have heq : (linearSphereMap A.symm).comp
      (sphereMapParameter V y S hV hz rv (linearSphereMap A)) =
      sphereMap (fun z => A.symm (V (y + A (z - x)))) x R hP hPz r := by
    apply ContinuousMap.ext
    intro v
    apply Subtype.ext
    have harg : y + (rv v : ℝ) • (linearSphereMap A v : F) =
        y + A ((r : ℝ) • (v : E)) := by
      rw [affineRadius_direction]
    have hnorm : 0 < ‖V (y + A ((r : ℝ) • (v : E)))‖ := by
      have hh := (sphereMapParameter V y S hV hz rv (linearSphereMap A) v).property
      rw [mem_sphere, dist_zero_right] at hh
      by_contra hn
      have he : V (y + A ((r : ℝ) • (v : E))) = 0 :=
        norm_eq_zero.mp (le_antisymm (le_of_not_gt hn) (norm_nonneg _))
      have he' : (sphereMapParameter V y S hV hz rv (linearSphereMap A) v : F) = 0 := by
        rw [sphereMapParameter_apply, harg, he, smul_zero]
      rw [he', norm_zero] at hh
      exact zero_ne_one hh
    rw [ContinuousMap.comp_apply, linearSphereMap_apply, sphereMapParameter_apply, harg]
    simp only [map_smul, sphereMap_apply, add_sub_cancel_left]
    simpa only [map_smul] using
      normalize_pos_smul (A.symm (V (y + A ((r : ℝ) • (v : E))))) (inv_pos.mpr hnorm)
  exact ⟨((ContinuousMap.Homotopy.refl (linearSphereMap A.symm)).comp H).cast heq
    (by rw [sphereMapParameter_const])⟩

theorem isolatedZero_affineCoordinate (A : E ≃L[ℝ] F) (x : E) (y : F)
    {V : F → F} (hV : isolatedZero V y) :
    isolatedZero (fun z => A.symm (V (y + A (z - x)))) x := by
  obtain ⟨S, hS⟩ := hV
  obtain ⟨R, hR, hball⟩ := exists_affineCoordinate_closedBall A x y hS.pos
  refine ⟨R, hR, ?_, ?_⟩
  · exact A.symm.continuous.comp_continuousOn (hS.continuousOn.comp
      (continuous_const.add (A.continuous.comp (continuous_id.sub continuous_const))).continuousOn
      hball)
  · intro z hz
    rw [A.symm.map_eq_zero_iff, hS.zero_iff _ (hball hz)]
    simp only [add_eq_left, A.map_eq_zero_iff, sub_eq_zero]

variable {d : ℕ}


theorem euclideanSphereDegree_linear_inverse
    (A : EuclideanSpace ℝ (Fin (d + 1)) ≃L[ℝ] EuclideanSpace ℝ (Fin (d + 1))) :
    euclideanSphereDegree (linearSphereMap A.symm) *
      euclideanSphereDegree (linearSphereMap A) = 1 := by
  rw [← euclideanSphereDegree_comp]
  have he : (linearSphereMap A.symm).comp (linearSphereMap A) = ContinuousMap.id _ := by
    apply ContinuousMap.ext
    exact linearSphereMap_symm_apply A
  rw [he, euclideanSphereDegree_id]

theorem euclideanLocalDegree_affineCoordinate
    (A : EuclideanSpace ℝ (Fin (d + 1)) ≃L[ℝ] EuclideanSpace ℝ (Fin (d + 1)))
    (x y : EuclideanSpace ℝ (Fin (d + 1)))
    {V : EuclideanSpace ℝ (Fin (d + 1)) → EuclideanSpace ℝ (Fin (d + 1))}
    (hV : isolatedZero V y) :
    euclideanLocalDegree (fun z => A.symm (V (y + A (z - x)))) x
        (isolatedZero_affineCoordinate A x y hV) = euclideanLocalDegree V y hV := by
  obtain ⟨S, hS⟩ := hV
  obtain ⟨R, hR, hball⟩ := exists_affineCoordinate_closedBall A x y hS.pos
  have hP : IsolatingRadius (fun z => A.symm (V (y + A (z - x)))) x R := by
    refine ⟨hR, ?_, ?_⟩
    · exact A.symm.continuous.comp_continuousOn (hS.continuousOn.comp
        (continuous_const.add (A.continuous.comp (continuous_id.sub continuous_const))).continuousOn
        hball)
    · intro z hz
      rw [A.symm.map_eq_zero_iff, hS.zero_iff _ (hball hz)]
      simp only [add_eq_left, A.map_eq_zero_iff, sub_eq_zero]
  erw [euclideanLocalDegree_eq_sphereDegree _ hP ⟨R, hR, le_rfl⟩,
    euclideanLocalDegree_eq_sphereDegree _ hS ⟨S, hS.pos, le_rfl⟩]
  obtain ⟨H⟩ := sphereMap_affineCoordinate_homotopy A x y hS.pos hS.continuousOn
    hS.nonzero hball hP.continuousOn hP.nonzero ⟨R, hR, le_rfl⟩
  rw [euclideanSphereDegree_eq_of_homotopy H, euclideanSphereDegree_comp,
    euclideanSphereDegree_comp]
  have hi := euclideanSphereDegree_linear_inverse A
  calc
    _ = (euclideanSphereDegree (linearSphereMap A.symm) *
        euclideanSphereDegree (linearSphereMap A)) *
        euclideanSphereDegree (sphereMap V y S hS.continuousOn hS.nonzero ⟨S, hS.pos, le_rfl⟩) :=
      by ring
    _ = _ := by rw [hi, one_mul]

end DifferentialGeometry.LocalDegree
end
end
-- ====== end DifferentialGeometry/Topology/LocalDegree/AffineCoordinate.lean ======

-- ====== begin DifferentialGeometry/Topology/LocalDegree/SphereSuspension/Geometry.lean ======
section


set_option autoImplicit false
open Metric Set
open scoped RealInnerProductSpace
noncomputable section
namespace DifferentialGeometry.LocalDegree
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  (K : Submodule ℝ E) [K.HasOrthogonalProjection]


def orthogonalRadialExtension (f : C(sphere (0 : K) 1, sphere (0 : K) 1)) : C(E, E) where
  toFun x := (sphereRadialExtension f (K.orthogonalProjectionOnto x) : E) + Kᗮ.starProjection x
  continuous_toFun :=
    (continuous_subtype_val.comp ((sphereRadialExtension f).continuous.comp
      K.orthogonalProjectionOnto.continuous)).add Kᗮ.starProjection.continuous


@[simp]
theorem orthogonalRadialExtension_norm
    (f : C(sphere (0 : K) 1, sphere (0 : K) 1)) (x : E) :
    ‖orthogonalRadialExtension K f x‖ = ‖x‖ := by
  have hi : ⟪(sphereRadialExtension f (K.orthogonalProjectionOnto x) : E),
      Kᗮ.starProjection x⟫ = 0 :=
    (K.mem_orthogonal _).mp (Kᗮ.starProjection_apply_mem x) _ (Subtype.coe_prop _)
  have hn := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ hi
  simp only [← sq] at hn
  change ‖orthogonalRadialExtension K f x‖ ^ 2 =
    ‖sphereRadialExtension f (K.orthogonalProjectionOnto x)‖ ^ 2 +
      ‖Kᗮ.orthogonalProjectionOnto x‖ ^ 2 at hn
  rw [sphereRadialExtension_norm, ← Submodule.norm_sq_eq_add_norm_sq_projection] at hn
  nlinarith [norm_nonneg (orthogonalRadialExtension K f x), norm_nonneg x]


@[simp]
theorem orthogonalRadialExtension_projection
    (f : C(sphere (0 : K) 1, sphere (0 : K) 1)) (x : E) :
    K.orthogonalProjectionOnto (orthogonalRadialExtension K f x) =
      sphereRadialExtension f (K.orthogonalProjectionOnto x) := by
  change K.orthogonalProjectionOnto (_ + _) = _
  rw [map_add, Submodule.orthogonalProjectionOnto_mem_subspace_eq_self,
    Submodule.orthogonalProjectionOnto_apply_of_mem_orthogonal (Kᗮ.starProjection_apply_mem x), add_zero]


theorem orthogonalRadialExtension_orthogonalProjection
    (f : C(sphere (0 : K) 1, sphere (0 : K) 1)) (x : E) :
    Kᗮ.starProjection (orthogonalRadialExtension K f x) = Kᗮ.starProjection x := by
  rw [Submodule.starProjection_orthogonal_val]
  change ((sphereRadialExtension f (K.orthogonalProjectionOnto x) : E) + Kᗮ.starProjection x) -
    (K.orthogonalProjectionOnto (orthogonalRadialExtension K f x) : E) = _
  rw [orthogonalRadialExtension_projection, add_sub_cancel_left]


@[simp]
theorem orthogonalRadialExtension_of_mem_orthogonal
    (f : C(sphere (0 : K) 1, sphere (0 : K) 1)) {x : E} (hx : x ∈ Kᗮ) :
    orthogonalRadialExtension K f x = x := by
  change (sphereRadialExtension f (K.orthogonalProjectionOnto x) : E) + Kᗮ.starProjection x = x
  rw [Submodule.orthogonalProjectionOnto_apply_of_mem_orthogonal hx,
    sphereRadialExtension_zero, Submodule.coe_zero, zero_add,
    (Kᗮ.starProjection_eq_self_iff).mpr hx]


theorem orthogonalRadialExtension_eq_of_mem_orthogonal_iff
    (f : C(sphere (0 : K) 1, sphere (0 : K) 1)) {x z : E} (hz : z ∈ Kᗮ) :
    orthogonalRadialExtension K f x = z ↔ x = z := by
  constructor
  · intro h
    have hp := congrArg K.orthogonalProjectionOnto h
    rw [orthogonalRadialExtension_projection,
      Submodule.orthogonalProjectionOnto_apply_of_mem_orthogonal hz] at hp
    have hn := congrArg norm hp
    rw [sphereRadialExtension_norm, norm_zero, norm_eq_zero] at hn
    have hx : x ∈ Kᗮ := (K.orthogonalProjectionOnto_eq_zero_iff).mp hn
    rwa [orthogonalRadialExtension_of_mem_orthogonal K f hx] at h
  · intro h
    rw [h]
    exact orthogonalRadialExtension_of_mem_orthogonal K f hz


def orthogonalSphereSuspension (f : C(sphere (0 : K) 1, sphere (0 : K) 1)) :
    C(sphere (0 : E) 1, sphere (0 : E) 1) := by
  let g : C(E, E) := orthogonalRadialExtension K f
  have hg : ∀ x : sphere (0 : E) 1, g x ∈ sphere (0 : E) 1 := by
    intro x
    rw [mem_sphere, dist_zero_right]
    exact (orthogonalRadialExtension_norm K f x).trans (norm_eq_of_mem_sphere x)
  exact ⟨fun x ↦ ⟨g x, hg x⟩,
    (g.continuous.comp continuous_subtype_val).subtype_mk hg⟩


@[simp]
theorem orthogonalSphereSuspension_apply
    (f : C(sphere (0 : K) 1, sphere (0 : K) 1)) (x : sphere (0 : E) 1) :
    (orthogonalSphereSuspension K f x : E) =
      (sphereRadialExtension f (K.orthogonalProjectionOnto x) : E) + Kᗮ.starProjection x := rfl


theorem orthogonalRadialExtension_sphere
    (f : C(sphere (0 : K) 1, sphere (0 : K) 1)) (v : sphere (0 : K) 1) :
    orthogonalRadialExtension K f (v.val : E) = (f v).val := by
  change (sphereRadialExtension f (K.orthogonalProjectionOnto v.val) : E) +
    Kᗮ.starProjection v.val = _
  rw [Submodule.orthogonalProjectionOnto_mem_subspace_eq_self,
    sphereRadialExtension_sphere, Submodule.starProjection_orthogonal_apply_eq_zero v.val.property,
    add_zero]


def equatorSphereSuspension (v : sphere (0 : E) 1)
    (f : C(EquatorialSphere v, EquatorialSphere v)) : C(sphere (0 : E) 1, sphere (0 : E) 1) :=
  orthogonalSphereSuspension (ℝ ∙ (v : E))ᗮ f

private theorem pole_mem_doubleOrthogonal (v : sphere (0 : E) 1) :
    (v : E) ∈ (ℝ ∙ (v : E))ᗮᗮ :=
  (ℝ ∙ (v : E)).le_orthogonal_orthogonal (Submodule.mem_span_singleton_self _)


@[simp]
theorem equatorSphereSuspension_eq_north_iff (v : sphere (0 : E) 1)
    (f : C(EquatorialSphere v, EquatorialSphere v)) (x : sphere (0 : E) 1) :
    equatorSphereSuspension v f x = v ↔ x = v := by
  rw [Subtype.ext_iff, Subtype.ext_iff]
  exact orthogonalRadialExtension_eq_of_mem_orthogonal_iff _ f (pole_mem_doubleOrthogonal v)


@[simp]
theorem equatorSphereSuspension_eq_south_iff (v : sphere (0 : E) 1)
    (f : C(EquatorialSphere v, EquatorialSphere v)) (x : sphere (0 : E) 1) :
    equatorSphereSuspension v f x = -v ↔ x = -v := by
  rw [Subtype.ext_iff, Subtype.ext_iff]
  exact orthogonalRadialExtension_eq_of_mem_orthogonal_iff _ f
    ((ℝ ∙ (v : E))ᗮᗮ.neg_mem (pole_mem_doubleOrthogonal v))


theorem equatorSphereSuspension_height (v : sphere (0 : E) 1)
    (f : C(EquatorialSphere v, EquatorialSphere v)) (x : sphere (0 : E) 1) :
    ⟪(v : E), (equatorSphereSuspension v f x : E)⟫ = ⟪(v : E), (x : E)⟫ := by
  let K : Submodule ℝ E := (ℝ ∙ (v : E))ᗮ
  have hv : Kᗮ.starProjection (v : E) = v :=
    Kᗮ.starProjection_eq_self_iff.mpr (pole_mem_doubleOrthogonal v)
  calc
    _ = ⟪Kᗮ.starProjection (v : E), (equatorSphereSuspension v f x : E)⟫ := by rw [hv]
    _ = ⟪(v : E), Kᗮ.starProjection (equatorSphereSuspension v f x : E)⟫ :=
      Submodule.inner_starProjection_left_eq_right Kᗮ _ _
    _ = ⟪(v : E), Kᗮ.starProjection (x : E)⟫ := by
      change ⟪(v : E), Kᗮ.starProjection (orthogonalRadialExtension K f x)⟫ = _
      rw [orthogonalRadialExtension_orthogonalProjection]
    _ = ⟪Kᗮ.starProjection (v : E), (x : E)⟫ :=
      (Submodule.inner_starProjection_left_eq_right Kᗮ _ _).symm
    _ = _ := by rw [hv]

end DifferentialGeometry.LocalDegree
end
end
-- ====== end DifferentialGeometry/Topology/LocalDegree/SphereSuspension/Geometry.lean ======

-- ====== begin DifferentialGeometry/Topology/LocalDegree/SphereSuspension.lean ======
section


set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits Metric Set
noncomputable section
universe u
namespace DifferentialGeometry.LocalDegree
open DifferentialGeometry.Homology
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]


theorem equatorSphereSuspension_maps_first (v : sphere (0 : E) 1)
    (f : C(EquatorialSphere v, EquatorialSphere v)) :
    MapsTo (equatorSphereSuspension v f) (poleComplement v : Set (sphere (0 : E) 1))
      (poleComplement v : Set (sphere (0 : E) 1)) := by
  intro x hx
  exact mt (equatorSphereSuspension_eq_north_iff v f x).mp hx


theorem equatorSphereSuspension_maps_second (v : sphere (0 : E) 1)
    (f : C(EquatorialSphere v, EquatorialSphere v)) :
    MapsTo (equatorSphereSuspension v f) (poleComplement (-v) : Set (sphere (0 : E) 1))
      (poleComplement (-v) : Set (sphere (0 : E) 1)) := by
  intro x hx
  exact mt (equatorSphereSuspension_eq_south_iff v f x).mp hx


def poleOverlapSuspension (v : sphere (0 : E) 1)
    (f : C(EquatorialSphere v, EquatorialSphere v)) :
    TopCat.of (poleIntersection v) ⟶ TopCat.of (poleIntersection v) :=
  relativeSubspaceMap (TopCat.ofHom (equatorSphereSuspension v f))
    ((equatorSphereSuspension_maps_first v f).inter_inter
      (equatorSphereSuspension_maps_second v f))


theorem poleIntersectionHomotopyEquiv_inv_suspension (v : sphere (0 : E) 1)
    (f : C(EquatorialSphere v, EquatorialSphere v)) :
    TopCat.ofHom (poleIntersectionHomotopyEquiv v).invFun ≫ poleOverlapSuspension v f =
      TopCat.ofHom f ≫ TopCat.ofHom (poleIntersectionHomotopyEquiv v).invFun := by
  ext x
  change orthogonalRadialExtension (ℝ ∙ (v : E))ᗮ f
    (((poleIntersectionHomotopyEquiv v).symm x).val : E) =
      (((poleIntersectionHomotopyEquiv v).symm (f x)).val : E)
  rw [poleIntersectionHomotopyEquiv_symm_apply, poleIntersectionHomotopyEquiv_symm_apply,
    orthogonalRadialExtension_sphere]

variable {k : Type u} [Ring k] (R : ModuleCat.{u} k)


theorem poleIntersectionHomologyIso_suspension (v : sphere (0 : E) 1)
    (f : C(EquatorialSphere v, EquatorialSphere v)) (n : ℕ) :
    reducedSingularHomologyMap R (poleOverlapSuspension v f) n ≫
      (reducedSingularHomologyIso R (poleIntersectionHomotopyEquiv v) n).hom =
    (reducedSingularHomologyIso R (poleIntersectionHomotopyEquiv v) n).hom ≫
      reducedSingularHomologyMap R (TopCat.ofHom f) n := by
  let e : reducedSingularHomology R (TopCat.of (poleIntersection v)) n ≅
      reducedSingularHomology R (TopCat.of (EquatorialSphere v)) n :=
    reducedSingularHomologyIso R (poleIntersectionHomotopyEquiv v) n
  have hh := congrArg (fun g ↦ reducedSingularHomologyMap R g n)
    (poleIntersectionHomotopyEquiv_inv_suspension v f)
  simp only [reducedSingularHomologyMap_comp] at hh
  change e.inv ≫ reducedSingularHomologyMap R (poleOverlapSuspension v f) n =
    reducedSingularHomologyMap R (TopCat.ofHom f) n ≫ e.inv at hh
  apply (cancel_epi e.inv).mp
  change e.inv ≫ (_ ≫ e.hom) = e.inv ≫ (e.hom ≫ _)
  rw [← Category.assoc, hh, Category.assoc, e.inv_hom_id, Category.comp_id,
    ← Category.assoc, e.inv_hom_id, Category.id_comp]

private theorem poleCover (v : sphere (0 : E) 1) : ∀ x : sphere (0 : E) 1,
    x ∈ (poleComplement v : Set (sphere (0 : E) 1)) ∨
      x ∈ (poleComplement (-v) : Set (sphere (0 : E) 1)) := by
  intro x
  have h : x ∈ (poleComplement v ⊔ poleComplement (-v)) := by
    rw [poleComplement_sup]
    trivial
  exact h

theorem sphereEquatorReducedHomologyIso_suspension (v : sphere (0 : E) 1)
    (f : C(EquatorialSphere v, EquatorialSphere v)) (n : ℕ) :
    reducedSingularHomologyMap R (TopCat.ofHom (equatorSphereSuspension v f)) (n + 1) ≫
      (sphereEquatorReducedHomologyIso R v n).hom =
    (sphereEquatorReducedHomologyIso R v n).hom ≫
      reducedSingularHomologyMap R (TopCat.ofHom f) n := by
  have hs := contractibleSpace_poleComplement v
  have ht := contractibleSpace_poleComplement (-v)
  have h := reducedMayerVietorisConnectingMap_naturality R
    (TopCat.ofHom (equatorSphereSuspension v f))
    (equatorSphereSuspension_maps_first v f) (equatorSphereSuspension_maps_second v f)
    (poleComplement v).isOpen (poleComplement (-v)).isOpen (poleCover v)
    (poleComplement v).isOpen (poleComplement (-v)).isOpen (poleCover v) n
  rw [reducedMayerVietorisConnectingMap_eq_iso] at h
  change _ ≫ (_ ≫ _) = (_ ≫ _) ≫ _
  rw [← Category.assoc, h, Category.assoc]
  have hh := poleIntersectionHomologyIso_suspension R v f n
  have hhh := congrArg (fun g ↦
    (reducedMayerVietorisConnectingIso R (TopCat.of (sphere (0 : E) 1))
      (poleComplement v : Set (sphere (0 : E) 1))
      (poleComplement (-v) : Set (sphere (0 : E) 1))
      (poleComplement v).isOpen (poleComplement (-v)).isOpen (poleCover v) n).hom ≫ g) hh
  simpa only [Category.assoc] using! hhh


def euclideanSuspensionEquatorHomeomorph (d : ℕ) :
    EquatorialSphere (euclideanNorth (d + 1)) ≃ₜ EuclideanSphere d := by
  let : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin ((d + 1) + 1))) = (d + 1) + 1) := ⟨by simp⟩
  exact equatorialSphereHomeomorph (d + 1) (euclideanNorth (d + 1))


def euclideanSuspensionEquatorMap {d : ℕ} (f : C(EuclideanSphere d, EuclideanSphere d)) :
    C(EquatorialSphere (euclideanNorth (d + 1)), EquatorialSphere (euclideanNorth (d + 1))) :=
  (euclideanSuspensionEquatorHomeomorph d).symm.toHomotopyEquiv.toFun.comp
    (f.comp (euclideanSuspensionEquatorHomeomorph d).toHomotopyEquiv.toFun)

def euclideanSphereSuspension {d : ℕ} (f : C(EuclideanSphere d, EuclideanSphere d)) :
    C(EuclideanSphere (d + 1), EuclideanSphere (d + 1)) :=
  equatorSphereSuspension (euclideanNorth (d + 1)) (euclideanSuspensionEquatorMap f)


def euclideanSphereEquatorInclusion (d : ℕ) :
    C(EuclideanSphere d, EuclideanSphere (d + 1)) where
  toFun x := ((poleIntersectionHomotopyEquiv (euclideanNorth (d + 1))).invFun
    ((euclideanSuspensionEquatorHomeomorph d).symm x)).val
  continuous_toFun := continuous_subtype_val.comp
    ((poleIntersectionHomotopyEquiv (euclideanNorth (d + 1))).invFun.continuous.comp
      (euclideanSuspensionEquatorHomeomorph d).symm.continuous)


theorem euclideanSphereSuspension_equator {d : ℕ} (f : C(EuclideanSphere d, EuclideanSphere d)) :
    (euclideanSphereSuspension f).comp (euclideanSphereEquatorInclusion d) =
      (euclideanSphereEquatorInclusion d).comp f := by
  apply ContinuousMap.ext
  intro x
  apply Subtype.ext
  change orthogonalRadialExtension (ℝ ∙ (euclideanNorth (d + 1)).val)ᗮ
      (euclideanSuspensionEquatorMap f)
      (((poleIntersectionHomotopyEquiv (euclideanNorth (d + 1))).symm
        ((euclideanSuspensionEquatorHomeomorph d).symm x)).val : EuclideanSpace ℝ (Fin ((d + 1) + 1))) =
    (((poleIntersectionHomotopyEquiv (euclideanNorth (d + 1))).symm
      ((euclideanSuspensionEquatorHomeomorph d).symm (f x))).val : EuclideanSpace ℝ (Fin ((d + 1) + 1)))
  rw [poleIntersectionHomotopyEquiv_symm_apply, poleIntersectionHomotopyEquiv_symm_apply,
    orthogonalRadialExtension_sphere]
  change (((euclideanSuspensionEquatorHomeomorph d).symm
    (f ((euclideanSuspensionEquatorHomeomorph d)
      ((euclideanSuspensionEquatorHomeomorph d).symm x)))).val : EuclideanSpace ℝ (Fin ((d + 1) + 1))) = _
  rw [Homeomorph.apply_symm_apply]


@[simp]
theorem euclideanSphereSuspension_north {d : ℕ} (f : C(EuclideanSphere d, EuclideanSphere d)) :
    euclideanSphereSuspension f (euclideanNorth (d + 1)) = euclideanNorth (d + 1) :=
  (equatorSphereSuspension_eq_north_iff _ _ _).mpr rfl


@[simp]
theorem euclideanSphereSuspension_south {d : ℕ} (f : C(EuclideanSphere d, EuclideanSphere d)) :
    euclideanSphereSuspension f (-euclideanNorth (d + 1)) = -euclideanNorth (d + 1) :=
  (equatorSphereSuspension_eq_south_iff _ _ _).mpr rfl


theorem euclideanSphereSuspension_height {d : ℕ} (f : C(EuclideanSphere d, EuclideanSphere d))
    (x : EuclideanSphere (d + 1)) :
    inner ℝ (euclideanNorth (d + 1)).val (euclideanSphereSuspension f x).val =
      inner ℝ (euclideanNorth (d + 1)).val x.val :=
  equatorSphereSuspension_height _ _ _


theorem euclideanSuspensionEquatorMap_naturality {d : ℕ}
    (f : C(EuclideanSphere d, EuclideanSphere d)) :
    TopCat.ofHom (euclideanSuspensionEquatorMap f) ≫
        TopCat.ofHom (euclideanSuspensionEquatorHomeomorph d).toHomotopyEquiv.toFun =
      TopCat.ofHom (euclideanSuspensionEquatorHomeomorph d).toHomotopyEquiv.toFun ≫
        TopCat.ofHom f := by
  ext x : 1
  exact (euclideanSuspensionEquatorHomeomorph d).apply_symm_apply _

theorem euclideanSphereReducedHomologySuccIso_suspension {k : Type} [Ring k] (R : ModuleCat k)
    {d : ℕ} (f : C(EuclideanSphere d, EuclideanSphere d)) (n : ℕ) :
    reducedSingularHomologyMap R (TopCat.ofHom (euclideanSphereSuspension f)) (n + 1) ≫
      (euclideanSphereReducedHomologySuccIso R (d + 1) n).hom =
    (euclideanSphereReducedHomologySuccIso R (d + 1) n).hom ≫
      reducedSingularHomologyMap R (TopCat.ofHom f) n := by
  have hh := congrArg (fun g ↦ reducedSingularHomologyMap R g n)
    (euclideanSuspensionEquatorMap_naturality f)
  simp only [reducedSingularHomologyMap_comp] at hh
  change reducedSingularHomologyMap R
      (TopCat.ofHom (equatorSphereSuspension (euclideanNorth (d + 1))
        (euclideanSuspensionEquatorMap f))) (n + 1) ≫ (_ ≫ _) = (_ ≫ _) ≫ _
  rw [← Category.assoc, sphereEquatorReducedHomologyIso_suspension, Category.assoc]
  have hhh := congrArg (fun g ↦
    (sphereEquatorReducedHomologyIso R (euclideanNorth (d + 1)) n).hom ≫ g) hh
  simpa only [Category.assoc] using! hhh


theorem euclideanSphereDegree_suspension {d : ℕ} (f : C(EuclideanSphere d, EuclideanSphere d)) :
    euclideanSphereDegree (euclideanSphereSuspension f) = euclideanSphereDegree f := by
  change euclideanSphereTopReducedHomologyEquiv (d + 1) _ = _
  rw [euclideanSphereTopReducedHomologyEquiv_succ]
  change euclideanSphereTopReducedHomologyEquiv d
    ((reducedSingularHomologyMap (ModuleCat.of ℤ ℤ)
      (TopCat.ofHom (euclideanSphereSuspension f)) (d + 1) ≫
      (euclideanSphereReducedHomologySuccIso (ModuleCat.of ℤ ℤ) (d + 1) d).hom)
        (euclideanSphereTopGenerator (d + 1))) = _
  rw [euclideanSphereReducedHomologySuccIso_suspension]
  change euclideanSphereTopReducedHomologyEquiv d
    (reducedSingularHomologyMap (ModuleCat.of ℤ ℤ) (TopCat.ofHom f) d
      ((euclideanSphereReducedHomologySuccIso (ModuleCat.of ℤ ℤ) (d + 1) d).hom
        (euclideanSphereTopGenerator (d + 1)))) = _
  rw [euclideanSphereTopGenerator_connecting]
  rfl

end DifferentialGeometry.LocalDegree
end
end
-- ====== end DifferentialGeometry/Topology/LocalDegree/SphereSuspension.lean ======

-- ====== begin DifferentialGeometry/Topology/LocalDegree/Product/Geometry.lean ======
section


set_option autoImplicit false
open Metric Set
open scoped Topology unitInterval
noncomputable section
namespace DifferentialGeometry.LocalDegree
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  (K : Submodule ℝ E) [K.HasOrthogonalProjection]


def orthogonalProductField (F : K → K) (x : E) : E :=
  (F (K.orthogonalProjectionOnto x) : E) + Kᗮ.starProjection x


@[simp]
theorem orthogonalProductField_projection (F : K → K) (x : E) :
    K.orthogonalProjectionOnto (orthogonalProductField K F x) = F (K.orthogonalProjectionOnto x) := by
  change K.orthogonalProjectionOnto (_ + _) = _
  rw [map_add, Submodule.orthogonalProjectionOnto_mem_subspace_eq_self,
    Submodule.orthogonalProjectionOnto_apply_of_mem_orthogonal (Kᗮ.starProjection_apply_mem x), add_zero]


theorem orthogonalProductField_orthogonalProjection (F : K → K) (x : E) :
    Kᗮ.starProjection (orthogonalProductField K F x) = Kᗮ.starProjection x := by
  rw [Submodule.starProjection_orthogonal_val]
  change ((F (K.orthogonalProjectionOnto x) : E) + Kᗮ.starProjection x) -
    (K.orthogonalProjectionOnto (orthogonalProductField K F x) : E) = _
  rw [orthogonalProductField_projection, add_sub_cancel_left]

private theorem projection_closedBall {R : ℝ} :
    MapsTo K.orthogonalProjectionOnto (closedBall (0 : E) R) (closedBall (0 : K) R) := by
  intro x hx
  rw [mem_closedBall, dist_zero_right] at hx ⊢
  exact (K.norm_orthogonalProjectionOnto_apply_le x).trans hx


theorem IsolatingRadius.orthogonalProduct {F : K → K} {R : ℝ} (h : IsolatingRadius F 0 R) :
    IsolatingRadius (orthogonalProductField K F) 0 R where
  pos := h.pos
  continuousOn :=
    (continuous_subtype_val.comp_continuousOn
      (h.continuousOn.comp K.orthogonalProjectionOnto.continuous.continuousOn
        (projection_closedBall K))).add Kᗮ.starProjection.continuous.continuousOn
  zero_iff x hx := by
    constructor
    · intro hz
      have hp := congrArg K.orthogonalProjectionOnto hz
      rw [orthogonalProductField_projection, map_zero,
        h.zero_iff _ (projection_closedBall K hx)] at hp
      have hq := congrArg Kᗮ.starProjection hz
      rw [orthogonalProductField_orthogonalProjection, map_zero] at hq
      have hd := K.starProjection_add_starProjection_orthogonal x
      rw [Submodule.starProjection_apply, hp, Submodule.coe_zero, hq, add_zero] at hd
      exact hd.symm
    · intro hx
      subst x
      simp [orthogonalProductField, h.zero]

private theorem sphere_scaled_mem {R : ℝ} (r : Ioc (0 : ℝ) R) (v : sphere (0 : E) 1) :
    (r : ℝ) • (v : E) ∈ closedBall (0 : E) R := by
  rw [mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg r.property.1.le,
    norm_eq_of_mem_sphere v, mul_one]
  exact r.property.2


def orthogonalProductInterpolation {F : K → K} {R : ℝ} (h : IsolatingRadius F 0 R)
    (r : Ioc (0 : ℝ) R) : C(I × sphere (0 : E) 1, E) where
  toFun p := (1 - (p.1 : ℝ)) • orthogonalProductField K F ((r : ℝ) • (p.2 : E)) +
    (p.1 : ℝ) • ((r : ℝ) • (orthogonalSphereSuspension K
      (sphereMap F 0 R h.continuousOn h.nonzero r) p.2 : E))
  continuous_toFun := by
    have hp : Continuous (fun v : sphere (0 : E) 1 ↦
        orthogonalProductField K F ((r : ℝ) • (v : E))) :=
      (h.orthogonalProduct K).continuousOn.comp_continuous
        (continuous_const.smul continuous_subtype_val) (sphere_scaled_mem r)
    exact (continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul
        (hp.comp continuous_snd) |>.add
      ((continuous_subtype_val.comp continuous_fst).smul
        (continuous_const.smul (continuous_subtype_val.comp
          ((orthogonalSphereSuspension K (sphereMap F 0 R h.continuousOn h.nonzero r)).continuous.comp
            continuous_snd))))


theorem orthogonalProductInterpolation_orthogonalProjection {F : K → K} {R : ℝ}
    (h : IsolatingRadius F 0 R) (r : Ioc (0 : ℝ) R) (t : I) (x : sphere (0 : E) 1) :
    Kᗮ.starProjection (orthogonalProductInterpolation K h r (t, x)) =
      (r : ℝ) • Kᗮ.starProjection (x : E) := by
  change Kᗮ.starProjection ((1 - (t : ℝ)) • orthogonalProductField K F ((r : ℝ) • (x : E)) +
    (t : ℝ) • ((r : ℝ) • orthogonalRadialExtension K
      (sphereMap F 0 R h.continuousOn h.nonzero r) x)) = _
  rw [map_add, map_smul, map_smul, map_smul, orthogonalProductField_orthogonalProjection,
    map_smul, orthogonalRadialExtension_orthogonalProjection, ← add_smul,
    sub_add_cancel, one_smul]


theorem orthogonalProductInterpolation_equator {F : K → K} {R : ℝ}
    (h : IsolatingRadius F 0 R) (r : Ioc (0 : ℝ) R) (t : I)
    (u : sphere (0 : K) 1) (x : sphere (0 : E) 1) (hx : (x : E) = (u.val : E)) :
    orthogonalProductInterpolation K h r (t, x) =
      ((1 - (t : ℝ)) + (t : ℝ) * (r : ℝ) * ‖F ((r : ℝ) • u.val)‖⁻¹) •
        (F ((r : ℝ) • u.val) : E) := by
  change (1 - (t : ℝ)) • orthogonalProductField K F ((r : ℝ) • (x : E)) +
    (t : ℝ) • ((r : ℝ) • orthogonalRadialExtension K
      (sphereMap F 0 R h.continuousOn h.nonzero r) x) = _
  rw [hx, orthogonalRadialExtension_sphere]
  simp only [orthogonalProductField, map_smul,
    Submodule.orthogonalProjectionOnto_mem_subspace_eq_self,
    Submodule.starProjection_orthogonal_apply_eq_zero u.val.property,
    smul_zero, add_zero, sphereMap_apply, zero_add, Submodule.coe_smul_of_tower,
    smul_smul, add_smul, mul_assoc]


theorem orthogonalProductInterpolation_ne_zero {F : K → K} {R : ℝ}
    (h : IsolatingRadius F 0 R) (r : Ioc (0 : ℝ) R) (p : I × sphere (0 : E) 1) :
    orthogonalProductInterpolation K h r p ≠ 0 := by
  intro hz
  have hq := congrArg Kᗮ.starProjection hz
  rw [orthogonalProductInterpolation_orthogonalProjection, map_zero] at hq
  have hxq : Kᗮ.starProjection (p.2 : E) = 0 :=
    (smul_eq_zero.mp hq).resolve_left r.property.1.ne'
  have hd := K.starProjection_add_starProjection_orthogonal (p.2 : E)
  rw [hxq, add_zero] at hd
  have hxK : (p.2 : E) ∈ K := hd ▸ K.starProjection_apply_mem (p.2 : E)
  let u : sphere (0 : K) 1 := ⟨⟨p.2.val, hxK⟩, p.2.property⟩
  have hF : F ((r : ℝ) • u.val) ≠ 0 :=
    h.nonzero _ (sphere_scaled_mem r u)
      (smul_ne_zero r.property.1.ne' (ne_zero_of_mem_unit_sphere u))
  have ha : 0 < ((1 - (p.1 : ℝ)) + (p.1 : ℝ) * (r : ℝ) * ‖F ((r : ℝ) • u.val)‖⁻¹) := by
    have hn : 0 < ‖F ((r : ℝ) • u.val)‖⁻¹ := inv_pos.mpr (norm_pos_iff.mpr hF)
    by_cases ht : (p.1 : ℝ) = 0
    · simp [ht]
    · exact add_pos_of_nonneg_of_pos (sub_nonneg.mpr p.1.property.2)
        (mul_pos (mul_pos (lt_of_le_of_ne p.1.property.1 (Ne.symm ht)) r.property.1) hn)
  rw [orthogonalProductInterpolation_equator K h r p.1 u p.2 rfl] at hz
  have he : (F ((r : ℝ) • u.val) : E) = 0 := (smul_eq_zero.mp hz).resolve_left ha.ne'
  exact hF (Subtype.ext he)


def orthogonalProductSphereHomotopy {F : K → K} {R : ℝ}
    (h : IsolatingRadius F 0 R) (r : Ioc (0 : ℝ) R) :
    (sphereMap (orthogonalProductField K F) 0 R (h.orthogonalProduct K).continuousOn
      (h.orthogonalProduct K).nonzero r).Homotopy
        (orthogonalSphereSuspension K (sphereMap F 0 R h.continuousOn h.nonzero r)) where
  toFun p := (homeomorphUnitSphereProd E
    ⟨orthogonalProductInterpolation K h r p, orthogonalProductInterpolation_ne_zero K h r p⟩).1
  continuous_toFun := (homeomorphUnitSphereProd E).continuous.fst.comp
    ((orthogonalProductInterpolation K h r).continuous.subtype_mk
      (orthogonalProductInterpolation_ne_zero K h r))
  map_zero_left x := by
    apply Subtype.ext
    rw [homeomorphUnitSphereProd_apply_fst_coe, sphereMap_apply]
    change ‖(1 - (0 : ℝ)) • orthogonalProductField K F ((r : ℝ) • (x : E)) +
      (0 : ℝ) • ((r : ℝ) • _)‖⁻¹ •
      ((1 - (0 : ℝ)) • orthogonalProductField K F ((r : ℝ) • (x : E)) +
        (0 : ℝ) • ((r : ℝ) • _)) = _
    simp
  map_one_left x := by
    apply Subtype.ext
    rw [homeomorphUnitSphereProd_apply_fst_coe]
    change ‖(1 - (1 : ℝ)) • orthogonalProductField K F ((r : ℝ) • (x : E)) +
      (1 : ℝ) • ((r : ℝ) • (orthogonalSphereSuspension K
        (sphereMap F 0 R h.continuousOn h.nonzero r) x : E))‖⁻¹ •
      ((1 - (1 : ℝ)) • orthogonalProductField K F ((r : ℝ) • (x : E)) +
        (1 : ℝ) • ((r : ℝ) • (orthogonalSphereSuspension K
          (sphereMap F 0 R h.continuousOn h.nonzero r) x : E))) = _
    simp only [sub_self, zero_smul, zero_add, smul_smul, one_mul, norm_smul,
      Real.norm_of_nonneg r.property.1.le, norm_eq_of_mem_sphere, mul_one,
      inv_mul_cancel₀ r.property.1.ne', one_smul]


@[simp]
theorem orthogonalProductSphereHomotopy_apply {F : K → K} {R : ℝ}
    (h : IsolatingRadius F 0 R) (r : Ioc (0 : ℝ) R) (p : I × sphere (0 : E) 1) :
    (orthogonalProductSphereHomotopy K h r p : E) =
      ‖orthogonalProductInterpolation K h r p‖⁻¹ • orthogonalProductInterpolation K h r p :=
  homeomorphUnitSphereProd_apply_fst_coe E _

end DifferentialGeometry.LocalDegree
end
end
-- ====== end DifferentialGeometry/Topology/LocalDegree/Product/Geometry.lean ======

-- ====== begin DifferentialGeometry/Topology/LocalDegree/Product.lean ======
section


set_option autoImplicit false
open Metric Set
noncomputable section
namespace DifferentialGeometry.LocalDegree


abbrev EuclideanProductEquator (d : ℕ) := (ℝ ∙ (euclideanNorth (d + 1)).val)ᗮ


def euclideanProductCoordinates (d : ℕ) :
    EuclideanProductEquator d ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (d + 1)) := by
  let : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin ((d + 1) + 1))) = (d + 1) + 1) := ⟨by simp⟩
  exact (OrthonormalBasis.fromOrthogonalSpanSingleton (d + 1)
    (ne_zero_of_mem_unit_sphere (euclideanNorth (d + 1)))).repr


@[simp]
theorem euclideanProductCoordinates_sphere (d : ℕ)
    (v : sphere (0 : EuclideanProductEquator d) 1) :
    (euclideanSuspensionEquatorHomeomorph d v).val = euclideanProductCoordinates d v.val := rfl


@[simp]
theorem euclideanProductCoordinates_symm_sphere (d : ℕ) (v : EuclideanSphere d) :
    ((euclideanSuspensionEquatorHomeomorph d).symm v).val =
      (euclideanProductCoordinates d).symm v.val := rfl


def euclideanEquatorialField {d : ℕ}
    (F : EuclideanSpace ℝ (Fin (d + 1)) → EuclideanSpace ℝ (Fin (d + 1)))
    (x : EuclideanProductEquator d) : EuclideanProductEquator d :=
  (euclideanProductCoordinates d).symm (F (euclideanProductCoordinates d x))


def euclideanProductField {d : ℕ}
    (F : EuclideanSpace ℝ (Fin (d + 1)) → EuclideanSpace ℝ (Fin (d + 1))) :
    EuclideanSpace ℝ (Fin ((d + 1) + 1)) → EuclideanSpace ℝ (Fin ((d + 1) + 1)) :=
  orthogonalProductField (EuclideanProductEquator d) (euclideanEquatorialField F)


def euclideanProductPoint (d : ℕ) (v : EuclideanSpace ℝ (Fin (d + 1))) (t : ℝ) :
    EuclideanSpace ℝ (Fin ((d + 1) + 1)) :=
  ((euclideanProductCoordinates d).symm v : EuclideanSpace ℝ (Fin ((d + 1) + 1))) +
    t • (euclideanNorth (d + 1)).val


@[simp]
theorem euclideanProductPoint_projection (d : ℕ) (v : EuclideanSpace ℝ (Fin (d + 1))) (t : ℝ) :
    (EuclideanProductEquator d).orthogonalProjectionOnto (euclideanProductPoint d v t) =
      (euclideanProductCoordinates d).symm v := by
  simp [euclideanProductPoint, map_add, map_smul,
    Submodule.orthogonalProjectionOnto_orthogonalComplement_singleton_eq_zero]


theorem euclideanProductPoint_orthogonalProjection (d : ℕ)
    (v : EuclideanSpace ℝ (Fin (d + 1))) (t : ℝ) :
    (EuclideanProductEquator d)ᗮ.starProjection (euclideanProductPoint d v t) =
      t • (euclideanNorth (d + 1)).val := by
  rw [Submodule.starProjection_orthogonal_val]
  change euclideanProductPoint d v t -
    ((EuclideanProductEquator d).orthogonalProjectionOnto (euclideanProductPoint d v t) :
      EuclideanSpace ℝ (Fin ((d + 1) + 1))) = _
  rw [euclideanProductPoint_projection]
  exact add_sub_cancel_left _ _


@[simp]
theorem euclideanProductField_point {d : ℕ}
    (F : EuclideanSpace ℝ (Fin (d + 1)) → EuclideanSpace ℝ (Fin (d + 1)))
    (v : EuclideanSpace ℝ (Fin (d + 1))) (t : ℝ) :
    euclideanProductField F (euclideanProductPoint d v t) = euclideanProductPoint d (F v) t := by
  change ((euclideanProductCoordinates d).symm
    (F (euclideanProductCoordinates d
      ((EuclideanProductEquator d).orthogonalProjectionOnto (euclideanProductPoint d v t)))) :
        EuclideanSpace ℝ (Fin ((d + 1) + 1))) +
    (EuclideanProductEquator d)ᗮ.starProjection (euclideanProductPoint d v t) = _
  rw [euclideanProductPoint_projection, LinearIsometryEquiv.apply_symm_apply,
    euclideanProductPoint_orthogonalProjection]
  rfl


@[simp]
theorem euclideanProductPoint_height (d : ℕ) (v : EuclideanSpace ℝ (Fin (d + 1))) (t : ℝ) :
    inner ℝ (euclideanNorth (d + 1)).val (euclideanProductPoint d v t) = t := by
  have hi := Submodule.mem_orthogonal_singleton_iff_inner_right.mp
    ((euclideanProductCoordinates d).symm v).property
  change inner ℝ (euclideanNorth (d + 1)).val
    (((euclideanProductCoordinates d).symm v : EuclideanSpace ℝ (Fin ((d + 1) + 1))) +
      t • (euclideanNorth (d + 1)).val) = t
  rw [inner_add_right, hi, inner_smul_right]
  simp [norm_eq_of_mem_sphere]


theorem euclideanProduct_orthogonalProjection (d : ℕ)
    (y : EuclideanSpace ℝ (Fin ((d + 1) + 1))) :
    (EuclideanProductEquator d)ᗮ.starProjection y =
      inner ℝ (euclideanNorth (d + 1)).val y • (euclideanNorth (d + 1)).val := by
  change (ℝ ∙ (euclideanNorth (d + 1)).val)ᗮᗮ.starProjection y = _
  simp only [Submodule.orthogonal_orthogonal,
    Submodule.starProjection_unit_singleton ℝ (norm_eq_of_mem_sphere (euclideanNorth (d + 1)))]


theorem euclideanProductPoint_reconstruct (d : ℕ)
    (y : EuclideanSpace ℝ (Fin ((d + 1) + 1))) :
    euclideanProductPoint d
      (euclideanProductCoordinates d ((EuclideanProductEquator d).orthogonalProjectionOnto y))
      (inner ℝ (euclideanNorth (d + 1)).val y) = y := by
  unfold euclideanProductPoint
  rw [LinearIsometryEquiv.symm_apply_apply, ← euclideanProduct_orthogonalProjection]
  exact (EuclideanProductEquator d).starProjection_add_starProjection_orthogonal y


def euclideanProductChart (d : ℕ) :
    EuclideanSpace ℝ (Fin ((d + 1) + 1)) ≃L[ℝ] (EuclideanSpace ℝ (Fin (d + 1)) × ℝ) :=
  LinearEquiv.toContinuousLinearEquiv {
    toFun := fun y ↦ (euclideanProductCoordinates d
      ((EuclideanProductEquator d).orthogonalProjectionOnto y),
      inner ℝ (euclideanNorth (d + 1)).val y)
    invFun := fun p ↦ euclideanProductPoint d p.1 p.2
    left_inv := euclideanProductPoint_reconstruct d
    right_inv := by intro p; ext <;> simp
    map_add' := by intro x y; ext <;> simp [map_add, inner_add_right]
    map_smul' := by intro c x; ext <;> simp [map_smul, inner_smul_right] }


@[simp]
theorem euclideanProductChart_symm_apply (d : ℕ) (p : EuclideanSpace ℝ (Fin (d + 1)) × ℝ) :
    (euclideanProductChart d).symm p = euclideanProductPoint d p.1 p.2 := rfl


theorem euclideanProductChart_field {d : ℕ}
    (F : EuclideanSpace ℝ (Fin (d + 1)) → EuclideanSpace ℝ (Fin (d + 1)))
    (p : EuclideanSpace ℝ (Fin (d + 1)) × ℝ) :
    euclideanProductChart d (euclideanProductField F ((euclideanProductChart d).symm p)) =
      (F p.1, p.2) := by
  rw [euclideanProductChart_symm_apply, euclideanProductField_point]
  exact (euclideanProductChart d).apply_symm_apply (F p.1, p.2)


theorem IsolatingRadius.euclideanEquator {d : ℕ}
    {F : EuclideanSpace ℝ (Fin (d + 1)) → EuclideanSpace ℝ (Fin (d + 1))}
    {R : ℝ} (h : IsolatingRadius F 0 R) :
    IsolatingRadius (euclideanEquatorialField F) 0 R := by
  have hm : MapsTo (euclideanProductCoordinates d)
      (closedBall (0 : EuclideanProductEquator d) R)
      (closedBall (0 : EuclideanSpace ℝ (Fin (d + 1))) R) := by
    intro x hx
    simpa only [mem_closedBall, dist_zero_right, LinearIsometryEquiv.norm_map] using hx
  refine ⟨h.pos, ?_, ?_⟩
  · exact (euclideanProductCoordinates d).symm.continuous.comp_continuousOn
      (h.continuousOn.comp (euclideanProductCoordinates d).continuous.continuousOn hm)
  · intro x hx
    change (euclideanProductCoordinates d).symm (F (euclideanProductCoordinates d x)) = 0 ↔ x = 0
    rw [(euclideanProductCoordinates d).symm.map_eq_zero_iff, h.zero_iff _ (hm hx),
      (euclideanProductCoordinates d).map_eq_zero_iff]


theorem IsolatingRadius.euclideanProduct {d : ℕ}
    {F : EuclideanSpace ℝ (Fin (d + 1)) → EuclideanSpace ℝ (Fin (d + 1))}
    {R : ℝ} (h : IsolatingRadius F 0 R) :
    IsolatingRadius (euclideanProductField F) 0 R :=
  h.euclideanEquator.orthogonalProduct (EuclideanProductEquator d)


theorem isolatedZero_euclideanProduct {d : ℕ}
    {F : EuclideanSpace ℝ (Fin (d + 1)) → EuclideanSpace ℝ (Fin (d + 1))}
    (h : isolatedZero F 0) : isolatedZero (euclideanProductField F) 0 :=
  ⟨h.choose, h.choose_spec.euclideanProduct⟩


theorem sphereMap_euclideanEquatorialField {d : ℕ}
    {F : EuclideanSpace ℝ (Fin (d + 1)) → EuclideanSpace ℝ (Fin (d + 1))}
    {R : ℝ} (h : IsolatingRadius F 0 R) (r : Ioc (0 : ℝ) R) :
    sphereMap (euclideanEquatorialField F) 0 R h.euclideanEquator.continuousOn
        h.euclideanEquator.nonzero r =
      euclideanSuspensionEquatorMap (sphereMap F 0 R h.continuousOn h.nonzero r) := by
  apply ContinuousMap.ext
  intro v
  apply Subtype.ext
  rw [sphereMap_apply]
  change ‖(euclideanProductCoordinates d).symm
      (F (euclideanProductCoordinates d (0 + (r : ℝ) • v.val)))‖⁻¹ •
      (euclideanProductCoordinates d).symm
        (F (euclideanProductCoordinates d (0 + (r : ℝ) • v.val))) =
    (euclideanProductCoordinates d).symm
      (sphereMap F 0 R h.continuousOn h.nonzero r (euclideanSuspensionEquatorHomeomorph d v)).val
  rw [sphereMap_apply, zero_add, zero_add, map_smul,
    LinearIsometryEquiv.norm_map, euclideanProductCoordinates_sphere, map_smul]


def euclideanProductSphereHomotopy {d : ℕ}
    {F : EuclideanSpace ℝ (Fin (d + 1)) → EuclideanSpace ℝ (Fin (d + 1))}
    {R : ℝ} (h : IsolatingRadius F 0 R) (r : Ioc (0 : ℝ) R) :
    (sphereMap (euclideanProductField F) 0 R h.euclideanProduct.continuousOn
        h.euclideanProduct.nonzero r).Homotopy
      (euclideanSphereSuspension (sphereMap F 0 R h.continuousOn h.nonzero r)) :=
  (orthogonalProductSphereHomotopy (EuclideanProductEquator d) h.euclideanEquator r).cast
    rfl (by rw [sphereMap_euclideanEquatorialField h r]; rfl)


theorem euclideanLocalDegree_product_zero {d : ℕ}
    {F : EuclideanSpace ℝ (Fin (d + 1)) → EuclideanSpace ℝ (Fin (d + 1))}
    (h : isolatedZero F 0) :
    euclideanLocalDegree (euclideanProductField F) 0 (isolatedZero_euclideanProduct h) =
      euclideanLocalDegree F 0 h := by
  have hR := h.choose_spec
  let r : Ioc (0 : ℝ) h.choose := ⟨h.choose, hR.pos, le_rfl⟩
  rw [euclideanLocalDegree_eq_sphereDegree _ hR.euclideanProduct r,
    euclideanLocalDegree_eq_sphereDegree h hR r,
    euclideanSphereDegree_eq_of_homotopy (euclideanProductSphereHomotopy hR r),
    euclideanSphereDegree_suspension]


theorem euclideanProductField_translate {d : ℕ}
    (F : EuclideanSpace ℝ (Fin (d + 1)) → EuclideanSpace ℝ (Fin (d + 1)))
    (x : EuclideanSpace ℝ (Fin (d + 1))) (y : EuclideanSpace ℝ (Fin ((d + 1) + 1))) :
    euclideanProductField F (euclideanProductPoint d x 0 + y) =
      euclideanProductField (fun v ↦ F (x + v)) y := by
  change ((euclideanProductCoordinates d).symm
    (F (euclideanProductCoordinates d ((EuclideanProductEquator d).orthogonalProjectionOnto
      (euclideanProductPoint d x 0 + y)))) : EuclideanSpace ℝ (Fin ((d + 1) + 1))) +
    (EuclideanProductEquator d)ᗮ.starProjection (euclideanProductPoint d x 0 + y) = _
  rw [map_add, euclideanProductPoint_projection, map_add,
    LinearIsometryEquiv.apply_symm_apply, map_add, euclideanProductPoint_orthogonalProjection,
    zero_smul, zero_add]
  rfl

private theorem isolatedZero_translate {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
    {F : D → D} {x : D} (h : isolatedZero F x) : isolatedZero (fun y ↦ F (x + y)) 0 := by
  simpa using isolatedZero_affineCoordinate (ContinuousLinearEquiv.refl ℝ D) 0 x h

private theorem localDegree_translate {d : ℕ}
    {F : EuclideanSpace ℝ (Fin (d + 1)) → EuclideanSpace ℝ (Fin (d + 1))}
    {x : EuclideanSpace ℝ (Fin (d + 1))} (h : isolatedZero F x) :
    euclideanLocalDegree (fun y ↦ F (x + y)) 0 (isolatedZero_translate h) =
      euclideanLocalDegree F x h := by
  simpa using euclideanLocalDegree_affineCoordinate
    (ContinuousLinearEquiv.refl ℝ (EuclideanSpace ℝ (Fin (d + 1)))) 0 x h


theorem isolatedZero_euclideanProduct_at {d : ℕ}
    {F : EuclideanSpace ℝ (Fin (d + 1)) → EuclideanSpace ℝ (Fin (d + 1))}
    {x : EuclideanSpace ℝ (Fin (d + 1))} (h : isolatedZero F x) :
    isolatedZero (euclideanProductField F) (euclideanProductPoint d x 0) := by
  have hshift := isolatedZero_euclideanProduct (isolatedZero_translate h)
  have hh := isolatedZero_affineCoordinate
    (ContinuousLinearEquiv.refl ℝ (EuclideanSpace ℝ (Fin ((d + 1) + 1))))
    (euclideanProductPoint d x 0) 0 hshift
  have heq : (fun y ↦ euclideanProductField (fun v ↦ F (x + v))
      (y - euclideanProductPoint d x 0)) = euclideanProductField F := by
    funext y
    rw [← euclideanProductField_translate, add_sub_cancel]
  simpa only [ContinuousLinearEquiv.refl_apply, ContinuousLinearEquiv.refl_symm, zero_add, heq] using hh


theorem euclideanLocalDegree_product {d : ℕ}
    {F : EuclideanSpace ℝ (Fin (d + 1)) → EuclideanSpace ℝ (Fin (d + 1))}
    {x : EuclideanSpace ℝ (Fin (d + 1))} (h : isolatedZero F x) :
    euclideanLocalDegree (euclideanProductField F) (euclideanProductPoint d x 0)
        (isolatedZero_euclideanProduct_at h) = euclideanLocalDegree F x h := by
  have heq : (fun y ↦ euclideanProductField F (euclideanProductPoint d x 0 + y)) =
      euclideanProductField (fun v ↦ F (x + v)) :=
    funext (euclideanProductField_translate F x)
  have hp := localDegree_translate (isolatedZero_euclideanProduct_at h)
  have hp' : euclideanLocalDegree (euclideanProductField (fun v ↦ F (x + v))) 0
      (isolatedZero_euclideanProduct (isolatedZero_translate h)) =
    euclideanLocalDegree (euclideanProductField F) (euclideanProductPoint d x 0)
      (isolatedZero_euclideanProduct_at h) := by
    simpa only [heq] using hp
  rw [← hp', euclideanLocalDegree_product_zero (isolatedZero_translate h), localDegree_translate h]

end DifferentialGeometry.LocalDegree
end
end
-- ====== end DifferentialGeometry/Topology/LocalDegree/Product.lean ======
