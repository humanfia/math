import Submission.Lib.SquareTubeGeometry.Concentric

/-! Radius and angle coordinates away from the central square. -/

noncomputable section

namespace Submission.Obl.Piccirillo__piOneInjectiveOfNestedTubeCore

open LeanEval.KnotTheory Submission.Lib.PolyhedralTorus Submission.Lib.SquareTubeGeometry
  Set Metric

abbrev PuncturedTube := ↥(tube \ core)
abbrev Radius := Ioc (0 : ℝ) 1
abbrev Angles := Square × Square

/-- Evaluate both square angles at a prescribed positive tube radius. -/
def pointAt : C(Radius × Angles, PuncturedTube) where
  toFun q := ⟨shellPoint q.1 q.2, by
    have hd := depth_shellPoint q.1.property.1.le (q.1.property.2.trans_lt (by norm_num)) q.2
    exact ⟨hd.le.trans q.1.property.2, (hd.symm ▸ q.1.property.1).ne'⟩⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    change Continuous (fun q : Radius × Angles => horizontalHeight.symm
      ((2 + ((q.1 : ℝ) • q.2.2.val).1) • q.2.1.val, ((q.1 : ℝ) • q.2.2.val).2))
    fun_prop

theorem pointAt_depth (r : Radius) (a : Angles) : depth (pointAt (r,a)).val = r.val :=
  depth_shellPoint r.property.1.le (r.property.2.trans_lt (by norm_num)) a

private theorem in_target (x : PuncturedTube) : x.val ∈ squareChart.target :=
  sublevel_target (by norm_num : (1 : ℝ) < 2) x.property.1

private theorem fiber_norm (x : PuncturedTube) : ‖(squareChart.symm x.val).2‖ = depth x.val := by
  rw [← squareChart_depth (squareChart.map_target (in_target x)), squareChart.right_inv (in_target x)]

private theorem depth_pos (x : PuncturedTube) : 0 < depth x.val :=
  lt_of_le_of_ne (depth_nonneg _) (Ne.symm x.property.2)

/-- Read the two square angles by normalizing the nonzero transverse vector. -/
def readPoint : C(PuncturedTube, Radius × Angles) := by
  let c : C(PuncturedTube, Square × Plane) := ⟨fun x => squareChart.symm x.val,
    squareChart.symm.continuousOn.comp_continuous continuous_subtype_val in_target⟩
  let v : C(PuncturedTube, ({0}ᶜ : Set Plane)) := ⟨fun x => ⟨(c x).2, by
    change (squareChart.symm x.val).2 ≠ 0
    exact norm_pos_iff.mp ((fiber_norm x).symm ▸ depth_pos x)⟩, by fun_prop⟩
  exact ⟨fun x => (⟨depth x.val, depth_pos x, x.property.1⟩,
      (c x).1, ((homeomorphUnitSphereProd Plane) (v x)).1),
    ((continuous_depth.comp continuous_subtype_val).subtype_mk _).prodMk
      (c.continuous.fst.prodMk ((homeomorphUnitSphereProd Plane).continuous.fst.comp v.continuous))⟩

private theorem pointAt_readPoint (x : PuncturedTube) : pointAt (readPoint x) = x := by
  apply Subtype.ext
  change squareChart ((squareChart.symm x.val).1,
    depth x.val • (1 : ℝ) • ‖(squareChart.symm x.val).2‖⁻¹ • (squareChart.symm x.val).2) = x.val
  rw [one_smul, fiber_norm, smul_inv_smul₀ (depth_pos x).ne', squareChart.right_inv (in_target x)]

private theorem pointAt_injective : Function.Injective pointAt := by
  rintro ⟨r,a⟩ ⟨s,b⟩ he
  have hd := congrArg (fun x : PuncturedTube => depth x.val) he
  have hrs : r = s := Subtype.ext (by simpa only [pointAt_depth] using hd)
  subst s
  exact Prod.ext rfl (shellPoint_injective r.property.1 (r.property.2.trans_lt (by norm_num))
    (congrArg Subtype.val he))

/-- The punctured model is a product of the positive radius interval with the two angles. -/
def puncturedParam : Radius × Angles ≃ₜ PuncturedTube where
  toFun := pointAt
  invFun := readPoint
  left_inv q := pointAt_injective (pointAt_readPoint (pointAt q))
  right_inv := pointAt_readPoint
  continuous_toFun := pointAt.continuous
  continuous_invFun := readPoint.continuous

/-- Capping the radius at a positive value fixes every point already below that level. -/
def capRadius (r : Radius) : C(PuncturedTube, PuncturedTube) := by
  let cap : C(Radius × Angles, Radius × Angles) :=
    ⟨fun q => (⟨min r.val q.1.val, lt_min r.property.1 q.1.property.1,
        (min_le_left _ _).trans r.property.2⟩, q.2),
      ((continuous_const.min (continuous_subtype_val.comp continuous_fst)).subtype_mk _).prodMk
        continuous_snd⟩
  exact pointAt.comp (cap.comp readPoint)

theorem capRadius_mem (r : Radius) (x : PuncturedTube) : (capRadius r x).val ∈ sublevel r :=
  (pointAt_depth _ _).le.trans (min_le_left _ _)

theorem capRadius_fixed (r : Radius) (x : PuncturedTube) (hx : x.val ∈ sublevel r) :
    capRadius r x = x := by
  refine Eq.trans (congrArg pointAt (Prod.ext (Subtype.ext (min_eq_right hx)) rfl)) (pointAt_readPoint x)

end Submission.Obl.Piccirillo__piOneInjectiveOfNestedTubeCore
