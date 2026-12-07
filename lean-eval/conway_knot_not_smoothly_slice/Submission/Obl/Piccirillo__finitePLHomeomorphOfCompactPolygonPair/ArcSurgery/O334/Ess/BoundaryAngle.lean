
import Mathlib
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.ArcSurgery.O044.CircleNullhomotopy
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.ArcSurgery.O109.LoopConj
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.ArcSurgery.O334.Basic
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.ArcSurgery.O334.Ess.AngleClass
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.ArcSurgery.O334.Essential
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.ArcSurgery.O334.HalfDisk

noncomputable section

open _root_.Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.SmoothDisk.Source.Obl

section
namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.ArcSurgery.Source.Obl.hs_neat_normal_disk_arc_reduction
open Set Metric
section

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.boundaryExp, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/Ess/BoundaryAngle.lean:25-29, lib 73afa41051ce.
/-- The point of angle `θ` of the boundary circle. -/
def boundaryExp : C(ℝ, Boundary) where
  toFun θ := ⟨Complex.exp (θ * Complex.I),
    mem_sphere_zero_iff_norm.mpr (Complex.norm_exp_ofReal_mul_I θ)⟩
  continuous_toFun := Continuous.subtype_mk (by fun_prop) _

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.boundaryExp_coe, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/Ess/BoundaryAngle.lean:31-32, lib 73afa41051ce.
@[simp] theorem boundaryExp_coe (θ : ℝ) :
    ((boundaryExp θ : Boundary) : ℂ) = Complex.exp (θ * Complex.I) := rfl

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.diskExp, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/Ess/BoundaryAngle.lean:34-35, lib 73afa41051ce.
/-- The point of angle `θ` of the boundary circle, as a point of the disk. -/
def diskExp : C(ℝ, Disk) := boundaryInclusion.comp boundaryExp

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.diskExp_coe, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/Ess/BoundaryAngle.lean:37-38, lib 73afa41051ce.
@[simp] theorem diskExp_coe (θ : ℝ) :
    ((diskExp θ : Disk) : ℂ) = Complex.exp (θ * Complex.I) := rfl

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.norm_diskExp, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/Ess/BoundaryAngle.lean:40-41, lib 73afa41051ce.
theorem norm_diskExp (θ : ℝ) : ‖((diskExp θ : Disk) : ℂ)‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I θ

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.diskExp_im, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/Ess/BoundaryAngle.lean:43-44, lib 73afa41051ce.
theorem diskExp_im (θ : ℝ) : ((diskExp θ : Disk) : ℂ).im = Real.sin θ :=
  Complex.exp_ofReal_mul_I_im θ

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.diskExp_add_two_pi, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/Ess/BoundaryAngle.lean:46-50, lib 73afa41051ce.
theorem diskExp_add_two_pi (θ : ℝ) : diskExp (θ + 2 * Real.pi) = diskExp θ := by
  apply Subtype.ext
  rw [diskExp_coe, diskExp_coe]
  push_cast
  exact Complex.exp_mul_I_periodic (θ : ℂ)

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.diskExp_two_pi, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/Ess/BoundaryAngle.lean:52-53, lib 73afa41051ce.
theorem diskExp_two_pi : diskExp (2 * Real.pi) = diskExp 0 := by
  simpa using diskExp_add_two_pi 0

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.diskExp_two_pi_sub, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/Ess/BoundaryAngle.lean:55-56, lib 73afa41051ce.
theorem diskExp_two_pi_sub (θ : ℝ) : diskExp (2 * Real.pi - θ) = diskExp (-θ) := by
  rw [show 2 * Real.pi - θ = -θ + 2 * Real.pi by ring, diskExp_add_two_pi]

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.diskReflect_diskExp, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/Ess/BoundaryAngle.lean:58-64, lib 73afa41051ce.
theorem diskReflect_diskExp (θ : ℝ) : diskReflect (diskExp θ) = diskExp (-θ) := by
  apply Subtype.ext
  change star (Complex.exp (θ * Complex.I)) = Complex.exp (((-θ : ℝ) : ℂ) * Complex.I)
  rw [show star (Complex.exp (θ * Complex.I)) = (starRingEnd ℂ) (Complex.exp (θ * Complex.I))
    from rfl, ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I]
  push_cast
  ring_nf

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.diskExp_arg, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/Ess/BoundaryAngle.lean:66-71, lib 73afa41051ce.
theorem diskExp_arg (w : Disk) (hw : ‖(w : ℂ)‖ = 1) : diskExp (Complex.arg (w : ℂ)) = w := by
  apply Subtype.ext
  rw [diskExp_coe]
  have h := Complex.norm_mul_exp_arg_mul_I (w : ℂ)
  rw [hw, Complex.ofReal_one, one_mul] at h
  exact h

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.arg_diskExp, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/Ess/BoundaryAngle.lean:73-77, lib 73afa41051ce.
theorem arg_diskExp {θ : ℝ} (hθ : θ ∈ Ioc (-Real.pi) Real.pi) :
    Complex.arg ((diskExp θ : Disk) : ℂ) = θ := by
  rw [diskExp_coe, Complex.arg_exp_mul_I, toIocMod_eq_self]
  refine ⟨hθ.1, ?_⟩
  linarith [hθ.2]

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.arg_mem_Icc_of_im_nonneg, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/Ess/BoundaryAngle.lean:79-81, lib 73afa41051ce.
/-- The angle of a point of the circle in the closed upper half plane is in `[0, π]`. -/
theorem arg_mem_Icc_of_im_nonneg {w : ℂ} (hw : 0 ≤ w.im) : Complex.arg w ∈ Icc 0 Real.pi :=
  ⟨Complex.arg_nonneg_iff.mpr hw, Complex.arg_le_pi w⟩

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.arg_mem_Ioo_of_im_pos, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/Ess/BoundaryAngle.lean:83-89, lib 73afa41051ce.
/-- The angle of a point in the open upper half plane is in `(0, π)`. -/
theorem arg_mem_Ioo_of_im_pos {w : ℂ} (hw : 0 < w.im) : Complex.arg w ∈ Ioo 0 Real.pi := by
  refine ⟨lt_of_le_of_ne (Complex.arg_nonneg_iff.mpr hw.le) ?_, ?_⟩
  · intro h
    have := (Complex.arg_eq_zero_iff.mp h.symm).2
    linarith
  · exact Complex.arg_lt_pi_iff.mpr (Or.inr hw.ne')

end
end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.ArcSurgery.Source.Obl.hs_neat_normal_disk_arc_reduction
end

section
namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.ArcSurgery.Source.Obl.hs_neat_normal_disk_arc_reduction
open Set Metric
section
variable {Y : Type*} [TopologicalSpace Y] {q : Y → E} {ρ : E → ℝ}

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.angleMap, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/Ess/BoundaryAngle.lean:93-96, lib 73afa41051ce.
/-- The boundary of `f`, read in the level surface along the angle. -/
def angleMap (hq : Continuous q) (f : C(Disk, Y))
    (hf : ∀ z : Disk, ‖(z : ℂ)‖ = 1 → ρ (q (f z)) = 0) : C(ℝ, {x : E | ρ x = 0}) :=
  (boundaryMap hq hf).comp boundaryExp

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.angleCls_eq_of_extends, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/Ess/BoundaryAngle.lean:102-121, lib 73afa41051ce.
/-- If the boundary of `f` extends over the disk in the level surface, the class of its angle
reading along a segment depends only on the endpoints of the segment on the circle. -/
theorem angleCls_eq_of_extends (hq : Continuous q) (f : C(Disk, Y))
    (hf : ∀ z : Disk, ‖(z : ℂ)‖ = 1 → ρ (q (f z)) = 0)
    (c : C(Disk, {x : E | ρ x = 0})) (hc : ∀ z : Disk, ‖(z : ℂ)‖ = 1 → (c z : E) = q (f z))
    {a b a' b' : ℝ} (ha : diskExp a = diskExp a') (hb : diskExp b = diskExp b')
    {x y : {x : E | ρ x = 0}} (hx : angleMap hq f hf a = x) (hy : angleMap hq f hf b = y)
    (hx' : angleMap hq f hf a' = x) (hy' : angleMap hq f hf b' = y) :
    angleCls (angleMap hq f hf) a b hx hy = angleCls (angleMap hq f hf) a' b' hx' hy' := by
  have hfc : angleMap hq f hf = c.comp diskExp :=
    ContinuousMap.ext fun θ => Subtype.ext (hc _ (norm_diskExp θ)).symm
  have key : ∀ (F : C(ℝ, {x : E | ρ x = 0})), F = c.comp diskExp →
      ∀ (hx : F a = x) (hy : F b = y) (hx' : F a' = x) (hy' : F b' = y),
      angleCls F a b hx hy = angleCls F a' b' hx' hy' := by
    intro F hF hx hy hx' hy'
    subst hF
    have : ContractibleSpace Disk := Metric.contractibleSpace_closedBall zero_le_one
    exact mk_map_cast_eq_of_simplyConnected c ((realSeg a b).map diskExp.continuous)
      ((realSeg a' b').map diskExp.continuous) ha hb hx hy hx' hy'
  exact key _ hfc hx hy hx' hy'

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.circleToBoundary, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/Ess/BoundaryAngle.lean:123-126, lib 73afa41051ce.
/-- The unit circle `Circle` as the boundary of the parameter disk. -/
def circleToBoundary : C(Circle, Boundary) where
  toFun z := ⟨(z : ℂ), z.2⟩
  continuous_toFun := Continuous.subtype_mk continuous_subtype_val _

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.not_essential_of_angleCls, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/Ess/BoundaryAngle.lean:128-179, lib 73afa41051ce.
/-- If the angle reading of the boundary of `f` along `[0, 2π]` is trivial, `f` is not
essential. -/
theorem not_essential_of_angleCls (hq : Continuous q) (f : C(Disk, Y))
    (hf : ∀ z : Disk, ‖(z : ℂ)‖ = 1 → ρ (q (f z)) = 0) {x : {x : E | ρ x = 0}}
    (hx : angleMap hq f hf 0 = x) (hx' : angleMap hq f hf (2 * Real.pi) = x)
    (h : angleCls (angleMap hq f hf) 0 (2 * Real.pi) hx hx' =
      Path.Homotopic.Quotient.refl x) :
    ¬ Essential q ρ f := by
  rw [essential_iff_not_nullhomotopic hq hf, not_not]
  subst hx
  have hb : boundaryExp 0 = circleToBoundary 1 := by
    apply Subtype.ext
    change Complex.exp (((0 : ℝ) : ℂ) * Complex.I) = ((1 : Circle) : ℂ)
    simp
  let loop : Path (boundaryExp 0) (boundaryExp 0) :=
    ((Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.ArcSurgery.Source.Obl.hs_surface_essential_circle_degree.circleLoop).map
      circleToBoundary.continuous).cast hb hb
  have hloop : ∀ t, loop t = boundaryExp (realSeg 0 (2 * Real.pi) t) := by
    intro t
    apply Subtype.ext
    change ((Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.ArcSurgery.Source.Obl.hs_surface_essential_circle_degree.circleLoop t : Circle) : ℂ) = _
    rw [Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.ArcSurgery.Source.Obl.hs_surface_essential_circle_degree.circleLoop_apply, Circle.coe_exp,
      boundaryExp_coe, realSeg_apply]
    congr 1
    push_cast
    ring
  have hsurj : Function.Surjective loop := by
    intro w
    obtain ⟨t, ht⟩ :=
      Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.ArcSurgery.Source.Obl.hs_surface_essential_circle_degree.circleLoop_surjective ⟨(w : ℂ), w.2⟩
    refine ⟨t, ?_⟩
    apply Subtype.ext
    change ((Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.ArcSurgery.Source.Obl.hs_surface_essential_circle_degree.circleLoop t : Circle) : ℂ) = _
    rw [ht]
  have hfib : ∀ s t : unitInterval, loop s = loop t →
      s = t ∨ s = 0 ∧ t = 1 ∨ s = 1 ∧ t = 0 := by
    intro s t hst
    apply Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.ArcSurgery.Source.Obl.hs_surface_essential_circle_degree.circleLoop_fibres
    apply Circle.ext
    exact congrArg (fun w : Boundary => (w : ℂ)) hst
  refine ⟨_, Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.ArcSurgery.Source.Obl.hs_surface_pi1_endomorphism_map.nullhomotopic_of_parametrizing_loop
    loop hsurj hfib (boundaryMap hq hf) ?_⟩
  have hm : Path.Homotopic.Quotient.mk (loop.map (boundaryMap hq hf).continuous) =
      angleCls (angleMap hq f hf) 0 (2 * Real.pi) rfl hx' := by
    unfold angleCls
    congr 1
    apply Path.ext
    funext t
    change boundaryMap hq hf (loop t) =
      boundaryMap hq hf (boundaryExp (realSeg 0 (2 * Real.pi) t))
    rw [hloop]
  exact congrArg FundamentalGroup.fromPath (hm.trans h)

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.essential_comp_iff, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/Ess/BoundaryAngle.lean:181-194, lib 73afa41051ce.
/-- Essentiality is invariant under boundary-preserving homeomorphisms of the disk. -/
theorem essential_comp_iff (h : Disk ≃ₜ Disk) (hh : ∀ z : Disk, ‖(h z : ℂ)‖ = 1 ↔ ‖(z : ℂ)‖ = 1)
    (f : C(Disk, Y)) :
    Essential q ρ (f.comp (h : C(Disk, Disk))) ↔ Essential q ρ f := by
  unfold Essential
  apply not_congr
  constructor
  · rintro ⟨c, hc⟩
    refine ⟨c.comp (h.symm : C(Disk, Disk)), fun z hz => ?_⟩
    have h1 : ‖((h.symm z : Disk) : ℂ)‖ = 1 := (hh (h.symm z)).mp (by simpa using hz)
    have h2 := hc (h.symm z) h1
    simpa using h2
  · rintro ⟨c, hc⟩
    exact ⟨c.comp (h : C(Disk, Disk)), fun z hz => hc (h z) ((hh z).mpr hz)⟩

end
end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.ArcSurgery.Source.Obl.hs_neat_normal_disk_arc_reduction
end

end
