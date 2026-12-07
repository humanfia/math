-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Topology/LocalDegree/Product/Negative.lean, DifferentialGeometry/Topology/LocalDegree/HalfSpace.lean, DifferentialGeometry/Topology/LocalDegree/HalfSpaceOpen.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Topology.LocalDegree.Product
import Submission.DG.Topology.LocalDegree.OrthogonalDegree
import Submission.DG.Topology.LocalDegree.InjectiveDeterminantSign
import Submission.DG.Topology.LocalDegree.EmbeddingParity

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Topology/LocalDegree/Product/Negative.lean ======
section


set_option autoImplicit false
open Metric Set
noncomputable section
namespace DifferentialGeometry.LocalDegree


def euclideanNegativeProductField {d : ℕ}
    (F : EuclideanSpace ℝ (Fin (d + 1)) → EuclideanSpace ℝ (Fin (d + 1)))
    (y : EuclideanSpace ℝ (Fin ((d + 1) + 1))) : EuclideanSpace ℝ (Fin ((d + 1) + 1)) :=
  (EuclideanProductEquator d).reflection (euclideanProductField F y)


@[simp]
theorem euclideanNegativeProductField_point {d : ℕ}
    (F : EuclideanSpace ℝ (Fin (d + 1)) → EuclideanSpace ℝ (Fin (d + 1)))
    (v : EuclideanSpace ℝ (Fin (d + 1))) (t : ℝ) :
    euclideanNegativeProductField F (euclideanProductPoint d v t) =
      euclideanProductPoint d (F v) (-t) := by
  unfold euclideanNegativeProductField
  rw [euclideanProductField_point]
  unfold euclideanProductPoint
  rw [map_add, Submodule.reflection_mem_subspace_eq_self
    ((euclideanProductCoordinates d).symm (F v)).property, map_smul,
    Submodule.reflection_orthogonalComplement_singleton_eq_neg]
  simp only [smul_neg, neg_smul]

private theorem IsolatingRadius.reflection_comp {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (K : Submodule ℝ E) [K.HasOrthogonalProjection]
    {F : E → E} {x : E} {R : ℝ} (h : IsolatingRadius F x R) :
    IsolatingRadius (fun y ↦ K.reflection (F y)) x R where
  pos := h.pos
  continuousOn := K.reflection.continuous.comp_continuousOn h.continuousOn
  zero_iff y hy := K.reflection.map_eq_zero_iff.trans (h.zero_iff y hy)


theorem IsolatingRadius.euclideanNegativeProduct {d : ℕ}
    {F : EuclideanSpace ℝ (Fin (d + 1)) → EuclideanSpace ℝ (Fin (d + 1))}
    {x : EuclideanSpace ℝ (Fin ((d + 1) + 1))} {R : ℝ}
    (h : IsolatingRadius (euclideanProductField F) x R) :
    IsolatingRadius (euclideanNegativeProductField F) x R :=
  h.reflection_comp (EuclideanProductEquator d)


theorem isolatedZero_euclideanNegativeProduct_at {d : ℕ}
    {F : EuclideanSpace ℝ (Fin (d + 1)) → EuclideanSpace ℝ (Fin (d + 1))}
    {x : EuclideanSpace ℝ (Fin (d + 1))} (h : isolatedZero F x) :
    isolatedZero (euclideanNegativeProductField F) (euclideanProductPoint d x 0) := by
  obtain ⟨R, hR⟩ := isolatedZero_euclideanProduct_at h
  exact ⟨R, hR.euclideanNegativeProduct⟩


theorem sphereMap_euclideanNegativeProduct {d : ℕ}
    {F : EuclideanSpace ℝ (Fin (d + 1)) → EuclideanSpace ℝ (Fin (d + 1))}
    {x : EuclideanSpace ℝ (Fin ((d + 1) + 1))} {R : ℝ}
    (h : IsolatingRadius (euclideanProductField F) x R) (r : Ioc (0 : ℝ) R) :
    sphereMap (euclideanNegativeProductField F) x R
        (h.euclideanNegativeProduct).continuousOn
        (h.euclideanNegativeProduct).nonzero r =
      (unitSphereReflection (euclideanNorth (d + 1)).val).comp
        (sphereMap (euclideanProductField F) x R h.continuousOn h.nonzero r) := by
  apply ContinuousMap.ext
  intro v
  apply Subtype.ext
  rw [sphereMap_apply, ContinuousMap.comp_apply, unitSphereReflection_apply]
  change ‖(EuclideanProductEquator d).reflection
      (euclideanProductField F (x + (r : ℝ) • v.val))‖⁻¹ •
      (EuclideanProductEquator d).reflection (euclideanProductField F (x + (r : ℝ) • v.val)) =
    (EuclideanProductEquator d).reflection
      (sphereMap (euclideanProductField F) x R h.continuousOn h.nonzero r v).val
  rw [sphereMap_apply, LinearIsometryEquiv.norm_map, map_smul]


theorem euclideanLocalDegree_negativeProduct {d : ℕ}
    {F : EuclideanSpace ℝ (Fin (d + 1)) → EuclideanSpace ℝ (Fin (d + 1))}
    {x : EuclideanSpace ℝ (Fin (d + 1))} (h : isolatedZero F x) :
    euclideanLocalDegree (euclideanNegativeProductField F) (euclideanProductPoint d x 0)
        (isolatedZero_euclideanNegativeProduct_at h) = -euclideanLocalDegree F x h := by
  have hp := isolatedZero_euclideanProduct_at h
  have hR := hp.choose_spec
  let r : Ioc (0 : ℝ) hp.choose := ⟨hp.choose, hR.pos, le_rfl⟩
  have he := euclideanLocalDegree_eq_sphereDegree hp hR r
  rw [euclideanLocalDegree_eq_sphereDegree _
    (hR.euclideanNegativeProduct) r,
    sphereMap_euclideanNegativeProduct hR r, euclideanSphereDegree_comp,
    euclideanSphereDegree_reflection_unit, neg_one_mul, ← he,
    euclideanLocalDegree_product h]

end DifferentialGeometry.LocalDegree
end
end
-- ====== end DifferentialGeometry/Topology/LocalDegree/Product/Negative.lean ======

-- ====== begin DifferentialGeometry/Topology/LocalDegree/HalfSpace.lean ======
section


open Set Metric
open scoped unitInterval

namespace DifferentialGeometry.LocalDegree

variable {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin (d + 1))

theorem euclideanLocalDegree_eq_of_same_sides_and_trace
    {f g : E → E} {R : ℝ}
    (hf : IsolatingRadius f 0 R) (hg : IsolatingRadius g 0 R)
    (ℓ m : E →ₗ[ℝ] ℝ)
    (htrace : ∀ y ∈ sphere 0 R, ℓ y = 0 → f y = g y)
    (hpos : ∀ y ∈ sphere 0 R, 0 < ℓ y → 0 < m (f y) ∧ 0 < m (g y))
    (hneg : ∀ y ∈ sphere 0 R, ℓ y < 0 → m (f y) < 0 ∧ m (g y) < 0) :
    euclideanLocalDegree f 0 ⟨R, hf⟩ = euclideanLocalDegree g 0 ⟨R, hg⟩ := by
  let H : I × E → E := fun p => (1 - (p.1 : ℝ)) • f p.2 + (p.1 : ℝ) • g p.2
  have hH : ContinuousOn H (univ ×ˢ sphere 0 R) := by
    have hfc : ContinuousOn (fun p : I × E => f p.2) (univ ×ˢ sphere 0 R) :=
      hf.continuousOn.comp continuous_snd.continuousOn
        (fun p hp => sphere_subset_closedBall hp.2)
    have hgc : ContinuousOn (fun p : I × E => g p.2) (univ ×ˢ sphere 0 R) :=
      hg.continuousOn.comp continuous_snd.continuousOn
        (fun p hp => sphere_subset_closedBall hp.2)
    exact ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).continuousOn.smul
      hfc).add ((continuous_subtype_val.comp continuous_fst).continuousOn.smul hgc)
  have hn : ∀ t y, y ∈ sphere 0 R → H (t, y) ≠ 0 := by
    intro t y hy hzero
    have ht0 := t.2.1
    have ht1 := t.2.2
    have heq := congrArg m hzero
    change m ((1 - (t : ℝ)) • f y + (t : ℝ) • g y) = m 0 at heq
    rw [map_add, map_smul, map_smul, map_zero] at heq
    change (1 - (t : ℝ)) * m (f y) + (t : ℝ) * m (g y) = 0 at heq
    rcases lt_trichotomy (ℓ y) 0 with hlt | he | hgt
    · obtain ⟨hfneg, hgneg⟩ := hneg y hy hlt
      nlinarith [mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr ht1) hfneg.le,
        mul_nonpos_of_nonneg_of_nonpos ht0 hgneg.le]
    · have hfg := htrace y hy he
      have hyne : y ≠ 0 := by
        intro hy0
        have hnorm := mem_sphere_zero_iff_norm.mp hy
        rw [hy0, norm_zero] at hnorm
        linarith [hf.pos]
      apply hg.nonzero y (sphere_subset_closedBall hy) hyne
      change (1 - (t : ℝ)) • f y + (t : ℝ) • g y = 0 at hzero
      rw [hfg, ← add_smul, sub_add_cancel, one_smul] at hzero
      exact hzero
    · obtain ⟨hfpos, hgpos⟩ := hpos y hy hgt
      nlinarith [mul_nonneg (sub_nonneg.mpr ht1) hfpos.le, mul_nonneg ht0 hgpos.le]
  exact euclideanLocalDegree_eq_of_boundaryHomotopy hf hg H hH hn
    (fun y _ => by simp [H]) (fun y _ => by simp [H])

private theorem productField_coordinates
    (f : EuclideanSpace ℝ (Fin (d + 1)) → EuclideanSpace ℝ (Fin (d + 1)))
    (y : EuclideanSpace ℝ (Fin ((d + 1) + 1))) :
    euclideanProductField f y = (euclideanProductChart d).symm
      (f (euclideanProductChart d y).1, (euclideanProductChart d y).2) := by
  have h := euclideanProductChart_field f (euclideanProductChart d y)
  rw [(euclideanProductChart d).symm_apply_apply] at h
  exact (euclideanProductChart d).toEquiv.eq_symm_apply.mpr h

private theorem negativeProductField_coordinates
    (f : EuclideanSpace ℝ (Fin (d + 1)) → EuclideanSpace ℝ (Fin (d + 1)))
    (y : EuclideanSpace ℝ (Fin ((d + 1) + 1))) :
    euclideanNegativeProductField f y = (euclideanProductChart d).symm
      (f (euclideanProductChart d y).1, -(euclideanProductChart d y).2) := by
  have h := euclideanNegativeProductField_point f
    (euclideanProductChart d y).1 (euclideanProductChart d y).2
  change euclideanNegativeProductField f
    ((euclideanProductChart d).symm (euclideanProductChart d y)) = _ at h
  rwa [(euclideanProductChart d).symm_apply_apply] at h

theorem euclideanLocalDegree_eq_of_preserves_normal_sides
    {f : EuclideanSpace ℝ (Fin (d + 1)) → EuclideanSpace ℝ (Fin (d + 1))}
    {F : EuclideanSpace ℝ (Fin ((d + 1) + 1)) → EuclideanSpace ℝ (Fin ((d + 1) + 1))}
    {R : ℝ} (hf : IsolatingRadius f 0 R) (hF : IsolatingRadius F 0 R)
    (htrace : ∀ y ∈ sphere 0 R, (euclideanProductChart d y).2 = 0 →
      F y = euclideanProductPoint d (f (euclideanProductChart d y).1) 0)
    (hpos : ∀ y ∈ sphere 0 R, 0 < (euclideanProductChart d y).2 →
      0 < (euclideanProductChart d (F y)).2)
    (hneg : ∀ y ∈ sphere 0 R, (euclideanProductChart d y).2 < 0 →
      (euclideanProductChart d (F y)).2 < 0) :
    euclideanLocalDegree F 0 ⟨R, hF⟩ = euclideanLocalDegree f 0 ⟨R, hf⟩ := by
  let ℓ := (LinearMap.snd ℝ (EuclideanSpace ℝ (Fin (d + 1))) ℝ).comp
    (euclideanProductChart d).toLinearMap
  have hheight (y) : ℓ (euclideanProductField f y) = ℓ y := by
    change (euclideanProductChart d (euclideanProductField f y)).2 = _
    rw [productField_coordinates, (euclideanProductChart d).apply_symm_apply]
    rfl
  have h := euclideanLocalDegree_eq_of_same_sides_and_trace hF hf.euclideanProduct ℓ ℓ
    (fun y hy hy0 => by
      rw [htrace y hy hy0, productField_coordinates, show (euclideanProductChart d y).2 = 0
        from hy0]
      rfl)
    (fun y hy hyp => ⟨hpos y hy hyp, by rw [hheight]; exact hyp⟩)
    (fun y hy hyn => ⟨hneg y hy hyn, by rw [hheight]; exact hyn⟩)
  exact h.trans (euclideanLocalDegree_product_zero ⟨R, hf⟩)

theorem euclideanLocalDegree_eq_neg_of_reverses_normal_sides
    {f : EuclideanSpace ℝ (Fin (d + 1)) → EuclideanSpace ℝ (Fin (d + 1))}
    {F : EuclideanSpace ℝ (Fin ((d + 1) + 1)) → EuclideanSpace ℝ (Fin ((d + 1) + 1))}
    {R : ℝ} (hf : IsolatingRadius f 0 R) (hF : IsolatingRadius F 0 R)
    (htrace : ∀ y ∈ sphere 0 R, (euclideanProductChart d y).2 = 0 →
      F y = euclideanProductPoint d (f (euclideanProductChart d y).1) 0)
    (hpos : ∀ y ∈ sphere 0 R, 0 < (euclideanProductChart d y).2 →
      (euclideanProductChart d (F y)).2 < 0)
    (hneg : ∀ y ∈ sphere 0 R, (euclideanProductChart d y).2 < 0 →
      0 < (euclideanProductChart d (F y)).2) :
    euclideanLocalDegree F 0 ⟨R, hF⟩ = -euclideanLocalDegree f 0 ⟨R, hf⟩ := by
  let ℓ := (LinearMap.snd ℝ (EuclideanSpace ℝ (Fin (d + 1))) ℝ).comp
    (euclideanProductChart d).toLinearMap
  have hheight (y) : (-ℓ) (euclideanNegativeProductField f y) = ℓ y := by
    change -(euclideanProductChart d (euclideanNegativeProductField f y)).2 = _
    rw [negativeProductField_coordinates, (euclideanProductChart d).apply_symm_apply, neg_neg]
    rfl
  have h := euclideanLocalDegree_eq_of_same_sides_and_trace
    hF hf.euclideanProduct.euclideanNegativeProduct ℓ (-ℓ)
    (fun y hy hy0 => by
      rw [htrace y hy hy0, negativeProductField_coordinates,
        show (euclideanProductChart d y).2 = 0 from hy0, neg_zero]
      rfl)
    (fun y hy hyp => ⟨neg_pos.mpr (hpos y hy hyp), by rw [hheight]; exact hyp⟩)
    (fun y hy hyn => ⟨neg_neg_of_pos (hneg y hy hyn), by rw [hheight]; exact hyn⟩)
  have hz : euclideanProductPoint d 0 0 = 0 := by simp [euclideanProductPoint]
  have hdegree := euclideanLocalDegree_negativeProduct (d := d) (⟨R, hf⟩ : isolatedZero f 0)
  apply h.trans
  simpa only [hz] using hdegree
theorem embeddingOrientationParity_eq_of_preserves_normal_sides
    {f : EuclideanSpace ℝ (Fin (d + 1)) → EuclideanSpace ℝ (Fin (d + 1))}
    {F : EuclideanSpace ℝ (Fin ((d + 1) + 1)) → EuclideanSpace ℝ (Fin ((d + 1) + 1))}
    {R : ℝ} (hf : IsolatingRadius f 0 R) (hF : IsolatingRadius F 0 R)
    (hfi : InjOn f (ball 0 R)) (hFi : InjOn F (ball 0 R))
    (htrace : ∀ y ∈ sphere 0 R, (euclideanProductChart d y).2 = 0 →
      F y = euclideanProductPoint d (f (euclideanProductChart d y).1) 0)
    (hpos : ∀ y ∈ sphere 0 R, 0 < (euclideanProductChart d y).2 →
      0 < (euclideanProductChart d (F y)).2)
    (hneg : ∀ y ∈ sphere 0 R, (euclideanProductChart d y).2 < 0 →
      (euclideanProductChart d (F y)).2 < 0) :
    embeddingOrientationParity isOpen_ball (hF.continuousOn.mono ball_subset_closedBall)
        hFi ⟨0, mem_ball_self hF.pos⟩ =
      embeddingOrientationParity isOpen_ball (hf.continuousOn.mono ball_subset_closedBall)
        hfi ⟨0, mem_ball_self hf.pos⟩ := by
  have hdegree := euclideanLocalDegree_eq_of_preserves_normal_sides hf hF htrace hpos hneg
  unfold embeddingOrientationParity
  simp only [hf.zero, hF.zero, sub_zero]
  rw [hdegree]

theorem embeddingOrientationParity_eq_add_one_of_reverses_normal_sides
    {f : EuclideanSpace ℝ (Fin (d + 1)) → EuclideanSpace ℝ (Fin (d + 1))}
    {F : EuclideanSpace ℝ (Fin ((d + 1) + 1)) → EuclideanSpace ℝ (Fin ((d + 1) + 1))}
    {R : ℝ} (hf : IsolatingRadius f 0 R) (hF : IsolatingRadius F 0 R)
    (hfi : InjOn f (ball 0 R)) (hFi : InjOn F (ball 0 R))
    (htrace : ∀ y ∈ sphere 0 R, (euclideanProductChart d y).2 = 0 →
      F y = euclideanProductPoint d (f (euclideanProductChart d y).1) 0)
    (hpos : ∀ y ∈ sphere 0 R, 0 < (euclideanProductChart d y).2 →
      (euclideanProductChart d (F y)).2 < 0)
    (hneg : ∀ y ∈ sphere 0 R, (euclideanProductChart d y).2 < 0 →
      0 < (euclideanProductChart d (F y)).2) :
    embeddingOrientationParity isOpen_ball (hF.continuousOn.mono ball_subset_closedBall)
        hFi ⟨0, mem_ball_self hF.pos⟩ =
      embeddingOrientationParity isOpen_ball (hf.continuousOn.mono ball_subset_closedBall)
        hfi ⟨0, mem_ball_self hf.pos⟩ + 1 := by
  have hdegree := euclideanLocalDegree_eq_neg_of_reverses_normal_sides hf hF htrace hpos hneg
  have hunit := euclideanLocalDegree_isUnit_of_isolatingRadius_injOn hf hfi
  unfold embeddingOrientationParity
  simp only [hf.zero, hF.zero, sub_zero]
  rw [hdegree]
  rcases Int.isUnit_iff.mp hunit with hp | hn
  · simp [hp]
  · simp [hn, show (1 : ZMod 2) + 1 = 0 from by decide]
end DifferentialGeometry.LocalDegree
end
-- ====== end DifferentialGeometry/Topology/LocalDegree/HalfSpace.lean ======

-- ====== begin DifferentialGeometry/Topology/LocalDegree/HalfSpaceOpen.lean ======
section


open Set Metric Filter
open scoped Topology

namespace DifferentialGeometry.LocalDegree

variable {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin (d + 1))
local notation "E'" => EuclideanSpace ℝ (Fin ((d + 1) + 1))

theorem embeddingOrientationParity_eq_of_preserves_halfspaces
    {f : E → E} {F : E' → E'} {V : Set E} {U : Set E'}
    (hV : IsOpen V) (hU : IsOpen U) (hf : ContinuousOn f V) (hfi : InjOn f V)
    (hF : ContinuousOn F U) (hFi : InjOn F U)
    (hV0 : (0 : E) ∈ V) (hU0 : (0 : E') ∈ U) (hf0 : f 0 = 0) (hF0 : F 0 = 0)
    (htrace : ∀ y ∈ U, (euclideanProductChart d y).2 = 0 →
      F y = euclideanProductPoint d (f (euclideanProductChart d y).1) 0)
    (hpos : ∀ y ∈ U, 0 < (euclideanProductChart d y).2 →
      0 < (euclideanProductChart d (F y)).2)
    (hneg : ∀ y ∈ U, (euclideanProductChart d y).2 < 0 →
      (euclideanProductChart d (F y)).2 < 0) :
    embeddingOrientationParity hU hF hFi ⟨0, hU0⟩ =
      embeddingOrientationParity hV hf hfi ⟨0, hV0⟩ := by
  obtain ⟨a, ha, haU⟩ := nhds_basis_closedBall.mem_iff.mp (hU.mem_nhds hU0)
  obtain ⟨b, hb, hbV⟩ := nhds_basis_closedBall.mem_iff.mp (hV.mem_nhds hV0)
  let R := min a b
  have hR : 0 < R := lt_min ha hb
  have hRU : closedBall (0 : E') R ⊆ U :=
    (closedBall_subset_closedBall (min_le_left a b)).trans haU
  have hRV : closedBall (0 : E) R ⊆ V :=
    (closedBall_subset_closedBall (min_le_right a b)).trans hbV
  have hfR : IsolatingRadius f 0 R := by
    simpa only [hf0, sub_zero] using isolatingRadius_sub_of_injOn hf hfi hR hRV
  have hFR : IsolatingRadius F 0 R := by
    simpa only [hF0, sub_zero] using isolatingRadius_sub_of_injOn hF hFi hR hRU
  have hfiR := hfi.mono (ball_subset_closedBall.trans hRV)
  have hFiR := hFi.mono (ball_subset_closedBall.trans hRU)
  have h₁ := embeddingOrientationParity_congr hU isOpen_ball hF hFi
    (hFR.continuousOn.mono ball_subset_closedBall) hFiR hU0 (mem_ball_self hR)
    Filter.EventuallyEq.rfl
  have h₂ := embeddingOrientationParity_congr isOpen_ball hV
    (hfR.continuousOn.mono ball_subset_closedBall) hfiR hf hfi (mem_ball_self hR) hV0
    Filter.EventuallyEq.rfl
  have hmiddle := embeddingOrientationParity_eq_of_preserves_normal_sides hfR hFR hfiR hFiR
    (fun y hy => htrace y (hRU (sphere_subset_closedBall hy)))
    (fun y hy => hpos y (hRU (sphere_subset_closedBall hy)))
    (fun y hy => hneg y (hRU (sphere_subset_closedBall hy)))
  exact h₁.trans (hmiddle.trans h₂)

end DifferentialGeometry.LocalDegree
end
-- ====== end DifferentialGeometry/Topology/LocalDegree/HalfSpaceOpen.lean ======
