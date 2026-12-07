-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Topology/Manifold/SphereCollarCoordinates.lean, DifferentialGeometry/Topology/ThreeManifold/RadialTube.lean, DifferentialGeometry/Topology/ThreeManifold/CoreBoundaryCollar.lean, DifferentialGeometry/Topology/ThreeManifold/CapBoundaryExtension.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Topology.Manifold.SmoothTwoSidedCollar
import Submission.DG.Topology.Manifold.SpherePolarCoordinates
import Mathlib.Geometry.Manifold.Instances.Icc
import Submission.DG.Topology.ThreeManifold.CutCap
import Submission.DG.Topology.Manifold.ImmersionDifferential
import Submission.DG.Topology.Manifold.InverseFunction.ContDiffOn
import Submission.DG.Topology.Manifold.HalfCollarExtension

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Topology/Manifold/SphereCollarCoordinates.lean ======
section


noncomputable section

open Set Manifold
open scoped Manifold ContDiff

namespace DifferentialGeometry.Topology.SmoothTwoSidedCollar

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {n : ℕ} [Fact (Module.finrank ℝ E = n + 1)]
  {F H M : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace H] {I : ModelWithCorners ℝ F H}
  [TopologicalSpace M] [ChartedSpace H M]
  {e : Metric.sphere (0 : E) 1 → M}
  (d : SmoothTwoSidedCollar (𝓡 n) I e)

private def reverseRadius : ℝ ≃ₘ[ℝ] ℝ where
  toFun r := 1 - r
  invFun r := 1 - r
  left_inv r := by dsimp; ring
  right_inv r := by dsimp; ring
  contMDiff_toFun := contMDiff_const.sub contMDiff_id
  contMDiff_invFun := contMDiff_const.sub contMDiff_id

private def reverseRadiusProd :
    (Metric.sphere (0 : E) 1 × ℝ) ≃ₘ⟮(𝓡 n).prod 𝓘(ℝ, ℝ), (𝓡 n).prod 𝓘(ℝ, ℝ)⟯
      (Metric.sphere (0 : E) 1 × ℝ) :=
  (Diffeomorph.refl (𝓡 n) _ ∞).prodCongr reverseRadius

def radialPartialDiffeomorph (v : Metric.sphere (0 : E) 1) :
    _root_.PartialDiffeomorph 𝓘(ℝ, E) I E M ∞ := by
  let _ : Nonempty (Metric.sphere (0 : E) 1) := ⟨v⟩
  exact ((Manifold.spherePolarChart (n := n) v).symm.trans
    (reverseRadiusProd (E := E) (n := n)).toPartialDiffeomorph).trans d.toPartialDiffeomorph

theorem radialPartialDiffeomorph_apply (v z : Metric.sphere (0 : E) 1) (r : ℝ)
    (hr : 0 < r) (ht : 1 - r ∈ Ioo (-d.radius) d.radius) :
    d.radialPartialDiffeomorph v (r • (z : E)) =
      d.toFun (z, ⟨1 - r, ht⟩) := by
  let _ : Nonempty (Metric.sphere (0 : E) 1) := ⟨v⟩
  change d.toPartialDiffeomorph ((reverseRadiusProd (E := E) (n := n))
    ((Manifold.spherePolarChart (n := n) v).symm (r • (z : E)))) = _
  rw [Manifold.spherePolarChart_symm_apply, Manifold.sphereDirection_pos_smul v z hr]
  have hn : ‖r • (z : E)‖ = r := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr, norm_eq_of_mem_sphere, mul_one]
  rw [hn]
  exact d.toPartialDiffeomorph_apply (z, ⟨1 - r, ht⟩)

theorem mem_radialPartialDiffeomorph_source (v z : Metric.sphere (0 : E) 1) (r : ℝ)
    (hr : 0 < r) (ht : 1 - r ∈ Ioo (-d.radius) d.radius) :
    r • (z : E) ∈ (d.radialPartialDiffeomorph v).source := by
  let _ : Nonempty (Metric.sphere (0 : E) 1) := ⟨v⟩
  refine ⟨⟨?_, trivial⟩, ?_⟩
  · exact smul_ne_zero (ne_of_gt hr) (ne_zero_of_mem_unit_sphere z)
  · change (reverseRadiusProd (E := E) (n := n))
      ((Manifold.spherePolarChart (n := n) v).symm (r • (z : E))) ∈ d.toPartialDiffeomorph.source
    rw [d.toPartialDiffeomorph_source, Manifold.spherePolarChart_symm_apply,
      Manifold.sphereDirection_pos_smul v z hr]
    have hn : ‖r • (z : E)‖ = r := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr, norm_eq_of_mem_sphere, mul_one]
    rw [hn]
    exact ⟨trivial, ht⟩

@[simp] theorem radialPartialDiffeomorph_sphere (v z : Metric.sphere (0 : E) 1) :
    d.radialPartialDiffeomorph v (z : E) = e z := by
  have h := d.radialPartialDiffeomorph_apply v z 1 zero_lt_one
    (by simp only [sub_self]; exact ⟨neg_lt_zero.mpr d.radius_pos, d.radius_pos⟩)
  simpa only [one_smul, sub_self, d.toFun_zero] using h

theorem sphere_subset_radialPartialDiffeomorph_source (v : Metric.sphere (0 : E) 1) :
    Metric.sphere (0 : E) 1 ⊆ (d.radialPartialDiffeomorph v).source := by
  intro x hx
  have h := d.mem_radialPartialDiffeomorph_source v ⟨x, hx⟩ 1 zero_lt_one
    (by simp only [sub_self]; exact ⟨neg_lt_zero.mpr d.radius_pos, d.radius_pos⟩)
  simpa only [one_smul] using h

theorem radialPartialDiffeomorph_symm_apply (v : Metric.sphere (0 : E) 1) (p : d.neighborhood) :
    (d.radialPartialDiffeomorph v).symm p.val =
      (1 - (d.toDiffeomorph.symm p).2.val) • ((d.toDiffeomorph.symm p).1 : E) := by
  let _ : Nonempty (Metric.sphere (0 : E) 1) := ⟨v⟩
  change Manifold.spherePolarChart (n := n) v
    ((reverseRadiusProd (E := E) (n := n)).symm (d.toPartialDiffeomorph.symm p.val)) = _
  rw [d.toPartialDiffeomorph_symm_apply p]
  rfl

theorem mem_radialPartialDiffeomorph_target (v : Metric.sphere (0 : E) 1)
    (hwidth : d.radius ≤ 1) (p : d.neighborhood) :
    p.val ∈ (d.radialPartialDiffeomorph v).target := by
  let _ : Nonempty (Metric.sphere (0 : E) 1) := ⟨v⟩
  refine ⟨?_, trivial, ?_⟩
  · change p.val ∈ d.toPartialDiffeomorph.target
    rw [d.toPartialDiffeomorph_target]
    exact p.property
  · change 0 < ((reverseRadiusProd (E := E) (n := n)).symm
      (d.toPartialDiffeomorph.symm p.val)).2
    rw [d.toPartialDiffeomorph_symm_apply p]
    change 0 < 1 - (d.toDiffeomorph.symm p).2.val
    linarith [(d.toDiffeomorph.symm p).2.property.2]

theorem norm_radialPartialDiffeomorph_symm (v : Metric.sphere (0 : E) 1)
    (hwidth : d.radius ≤ 1) (p : d.neighborhood) :
    ‖(d.radialPartialDiffeomorph v).symm p.val‖ = 1 - (d.toDiffeomorph.symm p).2.val := by
  rw [d.radialPartialDiffeomorph_symm_apply v p, norm_smul, Real.norm_eq_abs,
    abs_of_pos (by linarith [(d.toDiffeomorph.symm p).2.property.2] :
      0 < 1 - (d.toDiffeomorph.symm p).2.val), norm_eq_of_mem_sphere, mul_one]

theorem mem_radialPartialDiffeomorph_source_iff (v : Metric.sphere (0 : E) 1) (x : E) :
    x ∈ (d.radialPartialDiffeomorph v).source ↔
      x ≠ 0 ∧ 1 - ‖x‖ ∈ Ioo (-d.radius) d.radius := by
  let _ : Nonempty (Metric.sphere (0 : E) 1) := ⟨v⟩
  change ((x ∈ ((Manifold.spherePolarChart (n := n) v).symm.trans
    (reverseRadiusProd (E := E) (n := n)).toPartialDiffeomorph).source) ∧
    (reverseRadiusProd (E := E) (n := n))
      ((Manifold.spherePolarChart (n := n) v).symm x) ∈ d.toPartialDiffeomorph.source) ↔ _
  rw [d.toPartialDiffeomorph_source]
  change ((x ≠ 0 ∧ True) ∧ (True ∧ 1 - ‖x‖ ∈ Ioo (-d.radius) d.radius)) ↔ _
  simp

end DifferentialGeometry.Topology.SmoothTwoSidedCollar
end
end
-- ====== end DifferentialGeometry/Topology/Manifold/SphereCollarCoordinates.lean ======

-- ====== begin DifferentialGeometry/Topology/ThreeManifold/RadialTube.lean ======
section


set_option autoImplicit false
noncomputable section

open Set Manifold Filter Function
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Topology.SphericalTubeSystem

universe u
local notation "E1" => EuclideanSpace ℝ (Fin 1)
local notation "E2" => EuclideanSpace ℝ (Fin 2)
local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "Sphere" => Metric.sphere (0 : E3) 1
local notation "Interval" => Icc (-2 : ℝ) 2
local notation "CI" => ModelWithCorners.prod (𝓡 2) (𝓡∂ 1)
local notation "PI" => ModelWithCorners.prod (𝓡 2) 𝓘(ℝ, ℝ)
private local instance tubeBounds : Fact ((-2 : ℝ) < 2) := ⟨by norm_num⟩
private local instance sphereDimension : Fact (Module.finrank ℝ E3 = 2 + 1) := ⟨by simp⟩

private def tubeProjection : ℝ → Interval := projIcc (-2) 2 (by norm_num)

private theorem tubeProjection_val_eventually {t : ℝ} (ht : t ∈ Ioo (-2 : ℝ) 2) :
    (Subtype.val : Interval → ℝ) ∘ tubeProjection =ᶠ[𝓝 t] id := by
  filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
  change (projIcc (-2 : ℝ) 2 (by norm_num) s).val = s
  rw [projIcc_of_mem _ ⟨hs.1.le, hs.2.le⟩]

private theorem tubeProjection_contMDiffAt {t : ℝ} (ht : t ∈ Ioo (-2 : ℝ) 2) :
    ContMDiffAt 𝓘(ℝ, ℝ) (𝓡∂ 1) ∞ tubeProjection t := by
  apply (ContMDiffAt.iff_comp_isImmersionAt
    ((isSmoothEmbedding_subtypeVal_Icc (x := (-2 : ℝ)) (y := 2) (n := ∞)).isImmersion.isImmersionAt
      (tubeProjection t))).mpr
  exact ⟨continuous_projIcc.continuousAt,
    (tubeProjection_val_eventually ht).contMDiffAt_iff.mpr contMDiffAt_id⟩

private theorem tubeProjection_injective_mfderiv {t : ℝ} (ht : t ∈ Ioo (-2 : ℝ) 2) :
    Injective (mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 1) tubeProjection t) := by
  have hchain := mfderiv_comp t
    ((contMDiff_subtypeVal_Icc (x := (-2 : ℝ)) (y := 2) (n := ∞)).mdifferentiableAt (by simp))
    ((tubeProjection_contMDiffAt ht).mdifferentiableAt (by simp))
  rw [(tubeProjection_val_eventually ht).mfderiv_eq, mfderiv_id] at hchain
  replace hchain : ContinuousLinearMap.id ℝ (TangentSpace 𝓘(ℝ, ℝ) t) =
      (mfderiv (𝓡∂ 1) 𝓘(ℝ, ℝ) (Subtype.val : Interval → ℝ) (tubeProjection t)).comp
        (mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 1) tubeProjection t) :=
    (ContinuousLinearMap.ext fun _ => rfl).trans hchain
  have hinj : Injective (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) id t) := by
    rw [mfderiv_id]
    exact injective_id
  rw [mfderiv_id, hchain] at hinj
  change Injective ((mfderiv (𝓡∂ 1) 𝓘(ℝ, ℝ) (Subtype.val : Interval → ℝ) (tubeProjection t)) ∘
    mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 1) tubeProjection t) at hinj
  exact hinj.of_comp

variable {M : ClosedOrientedManifold.{u} 3} (T : SphericalTubeSystem M)

private def clampedTube (a : T.Index) (p : Sphere × ℝ) : M.Carrier :=
  T.tube a (p.1, tubeProjection p.2)

private theorem clampedTube_contMDiffAt (a : T.Index) {p : Sphere × ℝ}
    (hp : p.2 ∈ Ioo (-2 : ℝ) 2) :
    ContMDiffAt PI (𝓡 3) ∞ (T.clampedTube a) p :=
  (T.smooth a).contMDiff.contMDiffAt.comp p
    (contMDiffAt_id.prodMap (tubeProjection_contMDiffAt hp))

private theorem clampedTube_injective_mfderiv (a : T.Index) {p : Sphere × ℝ}
    (hp : p.2 ∈ Ioo (-2 : ℝ) 2) :
    Injective (mfderiv PI (𝓡 3) (T.clampedTube a) p) := by
  have hj : ContMDiffAt PI CI ∞ (Prod.map (id : Sphere → Sphere) tubeProjection) p :=
    contMDiffAt_id.prodMap (tubeProjection_contMDiffAt hp)
  change Injective (mfderiv PI (𝓡 3) ((T.tube a) ∘ Prod.map id tubeProjection) p)
  rw [mfderiv_comp p ((T.smooth a).contMDiff.mdifferentiableAt (by simp))
    (hj.mdifferentiableAt (by simp)),
    mfderiv_prodMap mdifferentiableAt_id ((tubeProjection_contMDiffAt hp).mdifferentiableAt (by simp)),
    mfderiv_id]
  exact ((T.smooth a).isImmersion.isImmersionAt _ |>.mfderiv_injective (by simp)).comp
    (injective_id.prodMap (tubeProjection_injective_mfderiv hp))

private theorem isLocalDiffeomorphAt_clampedTube (a : T.Index) {p : Sphere × ℝ}
    (hp : p.2 ∈ Ioo (-2 : ℝ) 2) :
    IsLocalDiffeomorphAt PI (𝓡 3) ∞ (T.clampedTube a) p := by
  let U : Set (Sphere × ℝ) := {q | q.2 ∈ Ioo (-2 : ℝ) 2}
  have hU : IsOpen U := isOpen_Ioo.preimage continuous_snd
  have hs : ContMDiffOn PI (𝓡 3) ∞ (T.clampedTube a) U :=
    fun q hq => (clampedTube_contMDiffAt T a hq).contMDiffWithinAt
  let D : (E2 × ℝ) →L[ℝ] E3 := mfderiv PI (𝓡 3) (T.clampedTube a) p
  have hD : Injective D := clampedTube_injective_mfderiv T a hp
  let A : (E2 × ℝ) ≃L[ℝ] E3 :=
    (D.toLinearMap.linearEquivOfInjective hD (by simp)).toContinuousLinearEquiv
  exact Manifold.isLocalDiffeomorphAt_of_contMDiffOn_of_hasMFDerivAt_equiv
    (T.clampedTube a) hs hU p hp A
    ((clampedTube_contMDiffAt T a hp).mdifferentiableAt (by simp)).hasMFDerivAt

private def axialSign (side : Bool) : Diffeomorph 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ℝ ℝ ∞ where
  toFun t := if side then t else -t
  invFun t := if side then t else -t
  left_inv t := by cases side <;> simp
  right_inv t := by cases side <;> simp
  contMDiff_toFun := by
    change ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ (fun t : ℝ => if side then t else -t)
    cases side <;> simp only [Bool.false_eq_true, ite_false, ite_true]
    · exact contMDiff_id.neg
    · exact contMDiff_id
  contMDiff_invFun := by
    change ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ (fun t : ℝ => if side then t else -t)
    cases side <;> simp only [Bool.false_eq_true, ite_false, ite_true]
    · exact contMDiff_id.neg
    · exact contMDiff_id

def radialTube (a : T.Index) (A : Sphere ≃ₘ⟮𝓡 2, 𝓡 2⟯ Sphere)
    (side : Bool) (v : Sphere) (x : E3) : M.Carrier :=
  T.tube a (A (Manifold.sphereDirection v x),
    projIcc (-2) 2 (by norm_num) (if side then ‖x‖ else -‖x‖))

theorem radialTube_apply (a : T.Index) (A : Sphere ≃ₘ⟮𝓡 2, 𝓡 2⟯ Sphere)
    (side : Bool) (v : Sphere) {x : E3} (hx : ‖x‖ < 2) :
    T.radialTube a A side v x = T.tube a
      (A (Manifold.sphereDirection v x),
        ⟨if side then ‖x‖ else -‖x‖, by
          cases side <;> simp only [Bool.false_eq_true, ite_false, ite_true] <;>
            constructor <;> linarith [norm_nonneg x]⟩) := by
  unfold radialTube
  rw [projIcc_of_mem]

theorem isLocalDiffeomorphAt_radialTube (a : T.Index)
    (A : Sphere ≃ₘ⟮𝓡 2, 𝓡 2⟯ Sphere) (side : Bool) (v : Sphere)
    {x : E3} (hx0 : 0 < ‖x‖) (hx2 : ‖x‖ < 2) :
    IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ (T.radialTube a A side v) x := by
  let P := Manifold.spherePolarChart (n := 2) v
  let R : Diffeomorph PI PI (Sphere × ℝ) (Sphere × ℝ) ∞ := A.prodCongr (axialSign side)
  have hP : IsLocalDiffeomorphAt (𝓡 3) PI ∞ P.symm x :=
    P.symm.isLocalDiffeomorphAt _ _ ∞ (norm_pos_iff.mp hx0)
  have hrange : (R (P.symm x)).2 ∈ Ioo (-2 : ℝ) 2 := by
    change (if side then ‖x‖ else -‖x‖) ∈ Ioo (-2 : ℝ) 2
    cases side <;> simp only [Bool.false_eq_true, ite_false, ite_true, mem_Ioo] <;>
      constructor <;> linarith
  have hR := hP.comp PI (Sphere × ℝ) (R.isLocalDiffeomorph (P.symm x))
  exact hR.comp (𝓡 3) M.Carrier (isLocalDiffeomorphAt_clampedTube T a hrange)

end DifferentialGeometry.Topology.SphericalTubeSystem
end
end
-- ====== end DifferentialGeometry/Topology/ThreeManifold/RadialTube.lean ======

-- ====== begin DifferentialGeometry/Topology/ThreeManifold/CoreBoundaryCollar.lean ======
section


set_option autoImplicit false
noncomputable section

open Set Manifold Function
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Topology

universe u
local notation "E1" => EuclideanSpace ℝ (Fin 1)
local notation "E2" => EuclideanSpace ℝ (Fin 2)
local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "Sphere" => Metric.sphere (0 : E3) 1
local notation "Half" => Ico (0 : ℝ) (1 / 2)
local notation "Interval" => Icc (-2 : ℝ) 2
local notation "CI" => ModelWithCorners.prod (𝓡 2) (𝓡∂ 1)

private local instance tubeBounds : Fact ((-2 : ℝ) < 2) := ⟨by norm_num⟩
private local instance halfCharts : ChartedSpace (EuclideanHalfSpace 1) Half :=
  Manifold.halfClosedIntervalChartedSpace (by norm_num : (0 : ℝ) < 1 / 2)
private local instance halfSmooth : IsManifold (𝓡∂ 1) ∞ Half :=
  Manifold.halfClosedInterval_isManifold (by norm_num : (0 : ℝ) < 1 / 2)

private def retainedTimeAffine (side : Bool) : Diffeomorph 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ℝ ℝ ∞ where
  toFun t := if side then 1 + t else -1 - t
  invFun t := if side then t - 1 else -1 - t
  left_inv t := by cases side <;> simp
  right_inv t := by cases side <;> simp
  contMDiff_toFun := by
    change ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ (fun t : ℝ => if side then 1 + t else -1 - t)
    cases side <;> simp only [Bool.false_eq_true, ite_false, ite_true] <;>
      apply ContDiff.contMDiff <;> fun_prop
  contMDiff_invFun := by
    change ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ (fun t : ℝ => if side then t - 1 else -1 - t)
    cases side <;> simp only [Bool.false_eq_true, ite_false, ite_true] <;>
      apply ContDiff.contMDiff <;> fun_prop

namespace SphericalTubeSystem

def coreCollarParameter (side : Bool) (t : Half) : Interval :=
  ⟨if side then 1 + t.val else -1 - t.val, by
    cases side <;> change -2 ≤ _ ∧ _ ≤ 2 <;> simp only [Bool.false_eq_true, ite_false, ite_true] <;>
      constructor <;> linarith [t.property.1, t.property.2]⟩

theorem coreCollarParameter_val (side : Bool) (t : Half) :
    (coreCollarParameter side t).val =
      (boundaryLevel side).val + (if side then t.val else -t.val) := by
  cases side <;> simp [coreCollarParameter, boundaryLevel]
  ring

@[simp] theorem coreCollarParameter_zero (side : Bool) :
    coreCollarParameter side (⟨0, by constructor <;> norm_num⟩ : Half) = boundaryLevel side := by
  apply Subtype.ext
  cases side <;> simp [coreCollarParameter, boundaryLevel]

private theorem coreCollarParameter_contMDiff (side : Bool) :
    ContMDiff (𝓡∂ 1) (𝓡∂ 1) ∞ (coreCollarParameter side) := by
  have hi := (Manifold.isSmoothEmbedding_halfClosedInterval_inclusion
    (by norm_num : (0 : ℝ) < 1 / 2)).contMDiff
  have h : ContMDiff (𝓡∂ 1) 𝓘(ℝ, ℝ) ∞
      (fun t : Half => retainedTimeAffine side t.val) :=
    (retainedTimeAffine side).contMDiff.comp hi
  exact (contMDiff_iff_comp_subtypeVal_Icc (n := ∞)).mpr ⟨h.continuous.subtype_mk _, h⟩

private theorem coreCollarParameter_injective_mfderiv (side : Bool) (t : Half) :
    Injective (mfderiv (𝓡∂ 1) (𝓡∂ 1) (coreCollarParameter side) t) := by
  have hi : IsSmoothEmbedding (𝓡∂ 1) 𝓘(ℝ, ℝ) ∞ (Subtype.val : Half → ℝ) :=
    Manifold.isSmoothEmbedding_halfClosedInterval_inclusion (by norm_num : (0 : ℝ) < 1 / 2)
  have hchain := mfderiv_comp t
    ((retainedTimeAffine side).contMDiff.mdifferentiableAt (by simp))
    (hi.contMDiff.mdifferentiableAt (by simp))
  have hj : Injective (mfderiv (𝓡∂ 1) 𝓘(ℝ, ℝ)
      ((Subtype.val : Interval → ℝ) ∘ coreCollarParameter side) t) := by
    rw [show (Subtype.val : Interval → ℝ) ∘ coreCollarParameter side =
      retainedTimeAffine side ∘ (Subtype.val : Half → ℝ) from rfl, hchain]
    exact ((retainedTimeAffine side).mfderivToContinuousLinearEquiv (by simp) t.val).injective.comp
      ((hi.isImmersion.isImmersionAt t).mfderiv_injective (by simp))
  rw [mfderiv_comp t
    ((contMDiff_subtypeVal_Icc (x := (-2 : ℝ)) (y := 2) (n := ∞)).mdifferentiableAt (by simp))
    ((coreCollarParameter_contMDiff side).mdifferentiableAt (by simp))] at hj
  change Injective ((mfderiv (𝓡∂ 1) 𝓘(ℝ, ℝ) (Subtype.val : Interval → ℝ)
    (coreCollarParameter side t)) ∘ mfderiv (𝓡∂ 1) (𝓡∂ 1) (coreCollarParameter side) t) at hj
  exact hj.of_comp

variable {M : ClosedOrientedManifold.{u} 3} (T : SphericalTubeSystem M)

theorem tube_coreCollarParameter_mem_core (b : T.Boundary) (z : Sphere) (t : Half) :
    T.tube b.1 (z, coreCollarParameter b.2 t) ∈ T.core := by
  intro h
  obtain ⟨a, y, hy, heq⟩ := by
    simpa only [core, mem_compl_iff, mem_iUnion, removedBand, mem_image] using h
  have ha : a = b.1 := by
    by_contra hne
    exact Set.disjoint_left.mp (T.disjoint hne) (Set.mem_range_self y)
      ⟨(z, coreCollarParameter b.2 t), heq.symm⟩
  subst a
  have htime := congrArg (fun q : Sphere × Interval => q.2.val)
    ((T.smooth b.1).isEmbedding.injective heq)
  rcases b with ⟨a, side⟩
  cases side <;> dsimp [coreCollarParameter, retainedTimeAffine] at htime <;>
    rcases hy with ⟨hlo, hhi⟩ <;> linarith [t.property.1]

end SphericalTubeSystem

namespace SphericalCapping

variable {M N : ClosedOrientedManifold.{u} 3} {T : SphericalTubeSystem M}
  (C : SphericalCapping M N T)

private local instance cellCharts : ChartedSpace (EuclideanHalfSpace 3) (ClosedCell 3) :=
  Handle.closedCellChartedSpaceSucc 2
private local instance cellSmooth : IsManifold (𝓡∂ 3) ∞ (ClosedCell 3) := Handle.closedCellIsManifold 2

def coreBoundaryHalfCollar (b : T.Boundary) (p : Sphere × Half) : T.core :=
  ⟨T.tube b.1 (C.attaching b p.1, SphericalTubeSystem.coreCollarParameter b.2 p.2),
    T.tube_coreCollarParameter_mem_core b (C.attaching b p.1) p.2⟩

theorem coreBoundaryHalfCollar_val (b : T.Boundary) (p : Sphere × Half) :
    (C.coreBoundaryHalfCollar b p).val =
      T.tube b.1 (C.attaching b p.1, SphericalTubeSystem.coreCollarParameter b.2 p.2) := rfl

@[simp] theorem coreBoundaryHalfCollar_zero (b : T.Boundary) (z : Sphere) :
    C.coreBoundaryHalfCollar b (z, ⟨0, by constructor <;> norm_num⟩) =
      T.coreBoundarySphere b (C.attaching b z) := by
  apply Subtype.ext
  change T.tube b.1 (C.attaching b z, SphericalTubeSystem.coreCollarParameter b.2 _) = _
  rw [SphericalTubeSystem.coreCollarParameter_zero]
  rfl

theorem coreBoundaryHalfCollar_contMDiff (b : T.Boundary) :
    let _ := C.coreCharts
    ContMDiff CI (𝓡∂ 3) ∞ (C.coreBoundaryHalfCollar b) := by
  let _ := C.coreCharts
  let _ := C.coreSmooth
  have h : ContMDiff CI (𝓡 3) ∞
      (fun p : Sphere × Half => T.tube b.1
        (C.attaching b p.1, SphericalTubeSystem.coreCollarParameter b.2 p.2)) :=
    (T.smooth b.1).contMDiff.comp
      ((C.attaching b).contMDiff.prodMap (SphericalTubeSystem.coreCollarParameter_contMDiff b.2))
  exact (ContMDiff.iff_comp_isImmersion C.core_induced.isImmersion).mpr
    ⟨h.continuous.subtype_mk _, h⟩

theorem coreBoundaryHalfCollar_mfderiv_bijective (b : T.Boundary) (p : Sphere × Half) :
    let _ := C.coreCharts
    Function.Bijective (mfderiv CI (𝓡∂ 3) (C.coreBoundaryHalfCollar b) p) := by
  let _ := C.coreCharts
  let _ := C.coreSmooth
  let k : Sphere × Half → Sphere × Interval :=
    Prod.map (C.attaching b) (SphericalTubeSystem.coreCollarParameter b.2)
  have hk : ContMDiff CI CI ∞ k := (C.attaching b).contMDiff.prodMap
    (SphericalTubeSystem.coreCollarParameter_contMDiff b.2)
  have hDk : Injective (mfderiv CI CI k p) := by
    rw [mfderiv_prodMap ((C.attaching b).contMDiff.mdifferentiableAt (by simp))
      ((SphericalTubeSystem.coreCollarParameter_contMDiff b.2).mdifferentiableAt (by simp))]
    exact ((C.attaching b).mfderivToContinuousLinearEquiv (by simp) p.1).injective.prodMap
      (SphericalTubeSystem.coreCollarParameter_injective_mfderiv b.2 p.2)
  have hD : Injective (mfderiv CI (𝓡 3)
      ((Subtype.val : T.core → M.Carrier) ∘ C.coreBoundaryHalfCollar b) p) := by
    change Injective (mfderiv CI (𝓡 3) ((T.tube b.1) ∘ k) p)
    rw [mfderiv_comp p ((T.smooth b.1).contMDiff.mdifferentiableAt (by simp))
      (hk.mdifferentiableAt (by simp))]
    exact ((T.smooth b.1).isImmersion.isImmersionAt _ |>.mfderiv_injective (by simp)).comp hDk
  rw [mfderiv_comp p (C.core_induced.contMDiff.mdifferentiableAt (by simp))
    ((C.coreBoundaryHalfCollar_contMDiff b).mdifferentiableAt (by simp))] at hD
  change Injective ((mfderiv (𝓡∂ 3) (𝓡 3) (Subtype.val : T.core → M.Carrier)
    (C.coreBoundaryHalfCollar b p)) ∘ mfderiv CI (𝓡∂ 3) (C.coreBoundaryHalfCollar b) p) at hD
  let L : (E2 × E1) →L[ℝ] E3 := mfderiv CI (𝓡∂ 3) (C.coreBoundaryHalfCollar b) p
  have hL : Injective L := hD.of_comp
  exact (L.toLinearMap.linearEquivOfInjective hL (by simp)).bijective

def coreInclusionHalfCollar (b : T.Boundary) : Sphere × Half → N.Carrier :=
  C.coreInclusion ∘ C.coreBoundaryHalfCollar b

@[simp] theorem coreInclusionHalfCollar_zero (b : T.Boundary) (z : Sphere) :
    C.coreInclusionHalfCollar b (z, ⟨0, by constructor <;> norm_num⟩) =
      C.cap b (sphereToClosedCell z) := by
  change C.coreInclusion (C.coreBoundaryHalfCollar b _) = _
  rw [C.coreBoundaryHalfCollar_zero, C.boundary_eq]

theorem coreInclusionHalfCollar_contMDiff (b : T.Boundary) :
    ContMDiff CI (𝓡 3) ∞ (C.coreInclusionHalfCollar b) :=
  by
    let _ := C.coreCharts
    let _ := C.coreSmooth
    exact C.core_embedding.contMDiff.comp (C.coreBoundaryHalfCollar_contMDiff b)

theorem coreInclusionHalfCollar_mfderiv_bijective (b : T.Boundary) (p : Sphere × Half) :
    Function.Bijective (mfderiv CI (𝓡 3) (C.coreInclusionHalfCollar b) p) := by
  let _ := C.coreCharts
  let _ := C.coreSmooth
  rw [coreInclusionHalfCollar, mfderiv_comp p
    (C.core_embedding.contMDiff.mdifferentiableAt (by simp))
    ((C.coreBoundaryHalfCollar_contMDiff b).mdifferentiableAt (by simp))]
  exact (Manifold.bijective_mfderiv_of_isImmersionAt (𝓡∂ 3) (𝓡 3) C.coreInclusion _
    (C.core_embedding.isImmersion.isImmersionAt _) rfl).comp
    (C.coreBoundaryHalfCollar_mfderiv_bijective b p)

theorem exists_coreBoundaryCollar (b : T.Boundary) :
    ∃ d : SmoothTwoSidedCollar (𝓡 2) (𝓡 3) (C.cap b ∘ sphereToClosedCell),
      ∃ hwidth : d.radius ≤ 1 / 2,
      ∀ (p : Sphere × symmetricOpenInterval d.radius) (hp : 0 ≤ p.2.val),
        d.toFun p = C.coreInclusionHalfCollar b
          (p.1, ⟨p.2.val, hp, p.2.property.2.trans_le hwidth⟩) := by
  have hinj : Function.Injective (fun z : Sphere =>
      C.coreInclusionHalfCollar b (z, (⟨0, by constructor <;> norm_num⟩ : Half))) := by
    intro z w h
    simp only [C.coreInclusionHalfCollar_zero] at h
    exact Subtype.ext (congrArg (fun x : ClosedCell 3 => x.val) ((C.cap_embedding b).isEmbedding.injective h))
  obtain ⟨d, hwidth, hd⟩ := exists_smoothTwoSidedCollar_of_halfClosedInterval
    (J := 𝓡 2) (I := 𝓡 3) (by norm_num : (0 : ℝ) < 1 / 2)
    (C.coreInclusionHalfCollar b) (C.coreInclusionHalfCollar_contMDiff b) hinj
    (fun z => C.coreInclusionHalfCollar_mfderiv_bijective b (z, _))
  let d' : SmoothTwoSidedCollar (𝓡 2) (𝓡 3) (C.cap b ∘ sphereToClosedCell) :=
    { radius := d.radius
      radius_pos := d.radius_pos
      neighborhood := d.neighborhood
      toDiffeomorph := d.toDiffeomorph
      zero_eq := fun z => (d.zero_eq z).trans (C.coreInclusionHalfCollar_zero b z) }
  exact ⟨d', hwidth, hd⟩

end SphericalCapping
end DifferentialGeometry.Topology
end
end
-- ====== end DifferentialGeometry/Topology/ThreeManifold/CoreBoundaryCollar.lean ======

-- ====== begin DifferentialGeometry/Topology/ThreeManifold/CapBoundaryExtension.lean ======
section


noncomputable section

open Set Manifold
open scoped Manifold ContDiff

namespace DifferentialGeometry.Topology.SphericalCapping

universe u
local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "S2" => Metric.sphere (0 : E3) 1
local notation "Half" => Ico (0 : ℝ) (1 / 2)

local instance : Fact (Module.finrank ℝ E3 = 2 + 1) := ⟨by simp⟩
local instance : Fact ((-2 : ℝ) < 2) := ⟨by norm_num⟩

variable {M N : ClosedOrientedManifold.{u} 3} {T : SphericalTubeSystem M}
  (C : SphericalCapping M N T) (b : T.Boundary)

def coreBoundaryExtension
    (e : SmoothTwoSidedCollar (𝓡 2) (𝓡 3) (C.cap b ∘ sphereToClosedCell)) (v : S2) :
    N.Carrier → M.Carrier :=
  (T.radialTube b.1 (C.attaching b) b.2 v) ∘ (e.reverse.radialPartialDiffeomorph v).symm

theorem isLocalDiffeomorphAt_coreBoundaryExtension
    (e : SmoothTwoSidedCollar (𝓡 2) (𝓡 3) (C.cap b ∘ sphereToClosedCell)) (v z : S2) :
    IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ (coreBoundaryExtension C b e v)
      (C.cap b (sphereToClosedCell z)) := by
  let P := e.reverse.radialPartialDiffeomorph v
  have hz : z.val ∈ P.source := e.reverse.sphere_subset_radialPartialDiffeomorph_source v z.property
  have hPz : P z.val = C.cap b (sphereToClosedCell z) := e.reverse.radialPartialDiffeomorph_sphere v z
  have hlocal := P.symm.isLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ (hPz ▸ P.map_source hz)
  have hsymm : P.symm (C.cap b (sphereToClosedCell z)) = z.val :=
    hPz ▸ P.left_inv hz
  have ht := T.isLocalDiffeomorphAt_radialTube b.1 (C.attaching b) b.2 v
    (by rw [norm_eq_of_mem_sphere]; norm_num : 0 < ‖z.val‖)
    (by rw [norm_eq_of_mem_sphere]; norm_num : ‖z.val‖ < 2)
  exact hlocal.comp (𝓡 3) M.Carrier (hsymm ▸ ht)

theorem coreBoundaryExtension_radial
    (e : SmoothTwoSidedCollar (𝓡 2) (𝓡 3) (C.cap b ∘ sphereToClosedCell)) (v : S2)
    (x : E3) (hx : x ∈ (e.reverse.radialPartialDiffeomorph v).source) :
    C.coreBoundaryExtension b e v (e.reverse.radialPartialDiffeomorph v x) =
      T.radialTube b.1 (C.attaching b) b.2 v x := by
  change T.radialTube b.1 (C.attaching b) b.2 v
    ((e.reverse.radialPartialDiffeomorph v).symm (e.reverse.radialPartialDiffeomorph v x)) = _
  exact congrArg (T.radialTube b.1 (C.attaching b) b.2 v)
    ((e.reverse.radialPartialDiffeomorph v).left_inv hx)

private theorem coreBoundaryExtension_core
    (e : SmoothTwoSidedCollar (𝓡 2) (𝓡 3) (C.cap b ∘ sphereToClosedCell)) (v : S2)
    (he : e.radius ≤ 1 / 2)
    (heq : ∀ (p : S2 × symmetricOpenInterval e.radius) (hp : 0 ≤ p.2.val),
      e.toFun p = C.coreInclusionHalfCollar b
        (p.1, ⟨p.2.val, hp, p.2.property.2.trans_le he⟩))
    (q : S2 × Half) (hq : q.2.val < e.radius) :
    coreBoundaryExtension C b e v (C.coreInclusionHalfCollar b q) =
      (C.coreBoundaryHalfCollar b q).val := by
  let p : S2 × symmetricOpenInterval e.radius :=
    (q.1, ⟨q.2.val, by constructor <;> linarith [q.2.property.1, e.radius_pos]⟩)
  have hp : e.toFun p = C.coreInclusionHalfCollar b q := heq p q.2.property.1
  have ht : 1 - (1 + q.2.val) ∈ Ioo (-e.reverse.radius) e.reverse.radius := by
    change -e.radius < 1 - (1 + q.2.val) ∧ 1 - (1 + q.2.val) < e.radius
    constructor <;> linarith [e.radius_pos, q.2.property.1]
  have hrad : e.reverse.radialPartialDiffeomorph v ((1 + q.2.val) • q.1.val) = e.toFun p := by
    rw [e.reverse.radialPartialDiffeomorph_apply v q.1 (1 + q.2.val) (by linarith [q.2.property.1]) ht]
    erw [e.reverse_toFun]
    apply congrArg e.toFun
    apply Prod.ext
    · rfl
    · apply Subtype.ext; dsimp [p]; ring
  have hsrc := e.reverse.mem_radialPartialDiffeomorph_source v q.1 (1 + q.2.val)
    (by linarith [q.2.property.1]) ht
  have hsymm : (e.reverse.radialPartialDiffeomorph v).symm (C.coreInclusionHalfCollar b q) =
      (1 + q.2.val) • q.1.val := by
    rw [← hp, ← hrad]
    exact (e.reverse.radialPartialDiffeomorph v).left_inv hsrc
  change T.radialTube b.1 (C.attaching b) b.2 v _ = _
  rw [hsymm]
  have hn : ‖(1 + q.2.val) • q.1.val‖ = 1 + q.2.val := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by linarith [q.2.property.1]), norm_eq_of_mem_sphere, mul_one]
  rw [T.radialTube_apply b.1 (C.attaching b) b.2 v (by rw [hn]; linarith [q.2.property.2]),
    Manifold.sphereDirection_pos_smul v q.1 (by linarith [q.2.property.1]),
    C.coreBoundaryHalfCollar_val]
  apply congrArg (T.tube b.1)
  apply Prod.ext
  · rfl
  apply Subtype.ext
  change (if b.2 then ‖(1 + q.2.val) • q.1.val‖ else -‖(1 + q.2.val) • q.1.val‖) =
    (SphericalTubeSystem.coreCollarParameter b.2 q.2).val
  rw [SphericalTubeSystem.coreCollarParameter_val, hn]
  cases b.2 <;> simp [SphericalTubeSystem.boundaryLevel]
  ring

theorem exists_capBoundary_extension (v : S2) :
    ∃ (G : N.Carrier → M.Carrier) (ε : ℝ), 0 < ε ∧ ε ≤ 1 / 2 ∧
      (∀ z : S2, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ G (C.cap b (sphereToClosedCell z))) ∧
      ∀ q : S2 × Half, q.2.val < ε →
        G (C.coreInclusionHalfCollar b q) = (C.coreBoundaryHalfCollar b q).val := by
  obtain ⟨e, he, heq⟩ := C.exists_coreBoundaryCollar b
  exact ⟨coreBoundaryExtension C b e v, e.radius, e.radius_pos, he,
    isLocalDiffeomorphAt_coreBoundaryExtension C b e v,
    coreBoundaryExtension_core C b e v he heq⟩

end DifferentialGeometry.Topology.SphericalCapping
end
end
-- ====== end DifferentialGeometry/Topology/ThreeManifold/CapBoundaryExtension.lean ======
