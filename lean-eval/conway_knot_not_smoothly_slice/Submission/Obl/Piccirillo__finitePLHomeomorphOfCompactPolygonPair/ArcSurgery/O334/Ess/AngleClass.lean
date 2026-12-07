
import Mathlib

noncomputable section

section
namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.ArcSurgery.Source.Obl.hs_neat_normal_disk_arc_reduction
open Set
section

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.realSeg, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/Ess/AngleClass.lean:18-23, lib 73afa41051ce.
/-- The affine path in `ℝ` from `a` to `b`. -/
def realSeg (a b : ℝ) : Path a b where
  toFun t := a + (b - a) * (t : ℝ)
  continuous_toFun := by fun_prop
  source' := by simp
  target' := by simp

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.realSeg_apply, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/Ess/AngleClass.lean:25-26, lib 73afa41051ce.
theorem realSeg_apply (a b : ℝ) (t : unitInterval) :
    realSeg a b t = a + (b - a) * (t : ℝ) := rfl

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.realSeg_mem_uIcc, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/Ess/AngleClass.lean:28-36, lib 73afa41051ce.
theorem realSeg_mem_uIcc (a b : ℝ) (t : unitInterval) : realSeg a b t ∈ uIcc a b := by
  rw [realSeg_apply, mem_uIcc]
  have h0 := t.2.1
  have h1 := t.2.2
  rcases le_total a b with h | h
  · left
    constructor <;> nlinarith
  · right
    constructor <;> nlinarith

end
end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.ArcSurgery.Source.Obl.hs_neat_normal_disk_arc_reduction
end

section
namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.ArcSurgery.Source.Obl.hs_neat_normal_disk_arc_reduction
open Set
section
variable {S : Type*} [TopologicalSpace S]

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.mk_map_cast_eq_of_simplyConnected, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/Ess/AngleClass.lean:40-50, lib 73afa41051ce.
/-- In a simply connected space, the image of a path under a map has a class depending only on
the endpoints (up to renaming them). -/
theorem mk_map_cast_eq_of_simplyConnected {D : Type*} [TopologicalSpace D]
    [SimplyConnectedSpace D] (c : C(D, S)) {u v u' v' : D} (p : Path u v) (p' : Path u' v')
    (hu : u = u') (hv : v = v') {x y : S} (hx : c u = x) (hy : c v = y) (hx' : c u' = x)
    (hy' : c v' = y) :
    Path.Homotopic.Quotient.mk ((p.map c.continuous).cast hx.symm hy.symm) =
      Path.Homotopic.Quotient.mk ((p'.map c.continuous).cast hx'.symm hy'.symm) := by
  subst hu hv
  exact Path.Homotopic.Quotient.eq.mpr
    (((SimplyConnectedSpace.paths_homotopic p p').map c).pathCast _ _)

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.angleCls, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/Ess/AngleClass.lean:52-55, lib 73afa41051ce.
/-- The class of `f` along the segment from `a` to `b`, with endpoints renamed to `x`, `y`. -/
def angleCls (f : C(ℝ, S)) (a b : ℝ) {x y : S} (hx : f a = x) (hy : f b = y) :
    Path.Homotopic.Quotient x y :=
  Path.Homotopic.Quotient.mk (((realSeg a b).map f.continuous).cast hx.symm hy.symm)

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.mk_map_cast_eq_angleCls, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/Ess/AngleClass.lean:57-62, lib 73afa41051ce.
/-- Any real path from `a` to `b` gives the class `angleCls f a b`. -/
theorem mk_map_cast_eq_angleCls (f : C(ℝ, S)) {a b : ℝ} (γ : Path a b) {x y : S}
    (hx : f a = x) (hy : f b = y) :
    Path.Homotopic.Quotient.mk ((γ.map f.continuous).cast hx.symm hy.symm) =
      angleCls f a b hx hy :=
  mk_map_cast_eq_of_simplyConnected f γ (realSeg a b) rfl rfl hx hy hx hy

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.angleCls_trans, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/Ess/AngleClass.lean:64-70, lib 73afa41051ce.
/-- Concatenation. -/
theorem angleCls_trans (f : C(ℝ, S)) (a b c : ℝ) {x y z : S} (hx : f a = x) (hy : f b = y)
    (hz : f c = z) :
    (angleCls f a b hx hy).trans (angleCls f b c hy hz) = angleCls f a c hx hz := by
  rw [← mk_map_cast_eq_angleCls f ((realSeg a b).trans (realSeg b c)) hx hz]
  unfold angleCls
  rw [← Path.Homotopic.Quotient.mk_trans, Path.map_trans, Path.cast_trans]

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.angleCls_symm, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/Ess/AngleClass.lean:72-77, lib 73afa41051ce.
/-- Reversal. -/
theorem angleCls_symm (f : C(ℝ, S)) (a b : ℝ) {x y : S} (hx : f a = x) (hy : f b = y) :
    (angleCls f a b hx hy).symm = angleCls f b a hy hx := by
  rw [← mk_map_cast_eq_angleCls f (realSeg a b).symm hy hx]
  unfold angleCls
  rw [← Path.Homotopic.Quotient.mk_symm, ← Path.map_symm, Path.cast_symm]

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.angleCls_self, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/Ess/AngleClass.lean:79-86, lib 73afa41051ce.
/-- A constant segment is trivial. -/
theorem angleCls_self (f : C(ℝ, S)) (a : ℝ) {x : S} (hx : f a = x) (hx' : f a = x) :
    angleCls f a a hx hx' = Path.Homotopic.Quotient.refl x := by
  rw [← mk_map_cast_eq_angleCls f (Path.refl a) hx hx']
  rw [← Path.Homotopic.Quotient.mk_refl]
  congr 1
  ext t
  simp [hx]

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.angleCls_eq_of_comp, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/Ess/AngleClass.lean:88-109, lib 73afa41051ce.
/-- Reparametrization: if `f₁ ∘ h₁ = f₂ ∘ h₂` on the segment from `a` to `b`, with `h₁`, `h₂`
continuous there, then the classes along the image segments agree. -/
theorem angleCls_eq_of_comp (f₁ f₂ : C(ℝ, S)) (h₁ h₂ : ℝ → ℝ) (a b : ℝ)
    (hc₁ : ContinuousOn h₁ (uIcc a b)) (hc₂ : ContinuousOn h₂ (uIcc a b))
    (heq : ∀ θ ∈ uIcc a b, f₁ (h₁ θ) = f₂ (h₂ θ))
    {a₁ b₁ a₂ b₂ : ℝ} (ha₁ : h₁ a = a₁) (hb₁ : h₁ b = b₁) (ha₂ : h₂ a = a₂) (hb₂ : h₂ b = b₂)
    {x y : S} (hx₁ : f₁ a₁ = x) (hy₁ : f₁ b₁ = y) (hx₂ : f₂ a₂ = x) (hy₂ : f₂ b₂ = y) :
    angleCls f₁ a₁ b₁ hx₁ hy₁ = angleCls f₂ a₂ b₂ hx₂ hy₂ := by
  let γ₁ : Path a₁ b₁ :=
    { toFun := fun t => h₁ (realSeg a b t)
      continuous_toFun := hc₁.comp_continuous (realSeg a b).continuous (realSeg_mem_uIcc a b)
      source' := by simp [ha₁]
      target' := by simp [hb₁] }
  let γ₂ : Path a₂ b₂ :=
    { toFun := fun t => h₂ (realSeg a b t)
      continuous_toFun := hc₂.comp_continuous (realSeg a b).continuous (realSeg_mem_uIcc a b)
      source' := by simp [ha₂]
      target' := by simp [hb₂] }
  rw [← mk_map_cast_eq_angleCls f₁ γ₁ hx₁ hy₁, ← mk_map_cast_eq_angleCls f₂ γ₂ hx₂ hy₂]
  congr 1
  ext t
  exact heq _ (realSeg_mem_uIcc a b t)

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.angleCls_congr, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/Ess/AngleClass.lean:111-116, lib 73afa41051ce.
/-- Two maps agreeing on the segment give the same class. -/
theorem angleCls_congr (f₁ f₂ : C(ℝ, S)) (a b : ℝ) (heq : ∀ θ ∈ uIcc a b, f₁ θ = f₂ θ)
    {x y : S} (hx₁ : f₁ a = x) (hy₁ : f₁ b = y) (hx₂ : f₂ a = x) (hy₂ : f₂ b = y) :
    angleCls f₁ a b hx₁ hy₁ = angleCls f₂ a b hx₂ hy₂ :=
  angleCls_eq_of_comp f₁ f₂ id id a b continuousOn_id continuousOn_id heq rfl rfl rfl rfl
    hx₁ hy₁ hx₂ hy₂

end
end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.ArcSurgery.Source.Obl.hs_neat_normal_disk_arc_reduction
end

end
