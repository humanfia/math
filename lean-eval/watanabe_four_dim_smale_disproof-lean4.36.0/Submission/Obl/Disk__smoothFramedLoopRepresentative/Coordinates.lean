import Submission.Obl.Disk__smoothFramedLoopRepresentative.Approximation
import Submission.Obl.Disk__smoothRepresentative.Displacement

/-!
# Displacement and residual frame coordinates

For a displacement u, the affine reference field is id + s Du(x). The
difference between a framing and this reference field vanishes on both
framing-time faces and on the sphere. On a compact family, sufficiently
small simultaneous changes of the two coordinates preserve admissibility.
-/

namespace Submission.Obl.Disk__smoothFramedLoopRepresentative

noncomputable section

open Set Filter Function Topology
open scoped ContDiff Distributions unitInterval
open Submission.Lib Submission.Lib.TetrahedronIntegral

abbrev FramedLoop := Path (FramedDisk.basepoint 4) (FramedDisk.basepoint 4)

def spatialDeriv : DiskDisplacement →L[ℝ] ContDiffMapSupportedIn E MatrixSpace ⊤ (FixedDisk.ball 4) :=
  ContDiffMapSupportedIn.fderivCLM ℝ ⊤ ⊤

theorem spatialDeriv_apply (u : DiskDisplacement) (x : E) :
    spatialDeriv u x = fderiv ℝ u x :=
  congrFun (ContDiffMapSupportedIn.fderivCLM_apply_of_le ℝ u (k := ⊤) le_top) x

theorem spatialDeriv_zero_outside (u : DiskDisplacement) {r : ℝ}
    (hu : ∀ x, r < ‖x‖ → u x = 0) {x : E} (hx : r < ‖x‖) : spatialDeriv u x = 0 := by
  have he : (u : E → E) =ᶠ[𝓝 x] fun _ ↦ 0 :=
    ((isOpen_lt continuous_const continuous_norm).eventually_mem hx).mono hu
  rw [spatialDeriv_apply, he.fderiv_eq]
  exact (hasFDerivAt_const (𝕜 := ℝ) (0 : E) x).fderiv

def referenceFrame (u : DiskDisplacement) (s : ℝ) (x : E) : MatrixSpace :=
  ContinuousLinearMap.id ℝ E + s • spatialDeriv u x

theorem continuous_referenceFrame {P : Type*} [TopologicalSpace P]
    {u : P → DiskDisplacement} {s : P → ℝ} {x : P → E}
    (hu : Continuous u) (hs : Continuous s) (hx : Continuous x) :
    Continuous fun z ↦ referenceFrame (u z) (s z) (x z) :=
  continuous_const.add (hs.smul (continuous_eval.comp ((spatialDeriv.continuous.comp hu).prodMk hx)))

theorem referenceFrame_top (g : FixedDisk.Space 4) (x : E) :
    referenceFrame g.val 1 x = fderiv ℝ (FixedDisk.eval g) x := by
  rw [referenceFrame, one_smul, spatialDeriv_apply]
  exact ((hasFDerivAt_id x).fun_add
    (g.val.contDiff.differentiable (by simp) x).hasFDerivAt).fderiv.symm

theorem smooth_referenceFrame {g : ℝ → DiskDisplacement}
    (hg : ContDiff ℝ ∞ (fun z : ℝ × E ↦ g z.1 z.2)) :
    ContDiff ℝ ∞ (fun z : Base × E ↦ referenceFrame (g z.1.2) z.1.1 z.2) := by
  simp only [referenceFrame, spatialDeriv_apply]
  apply contDiff_const.add ((contDiff_fst.comp contDiff_fst).smul ?_)
  refine ContDiff.fderiv (m := ∞) (f := fun (z : Base × E) (y : E) ↦ g z.1.2 y) ?_ contDiff_snd (by simp)
  exact hg.comp (((contDiff_snd.comp contDiff_fst).comp contDiff_fst).prodMk contDiff_snd)

def displacement (p : FramedLoop) (t : I) : DiskDisplacement := (p t).val.1.val.val

theorem continuous_displacement (p : FramedLoop) : Continuous (displacement p) :=
  p.continuous.subtype_val.fst.subtype_val.subtype_val

def originalFrame (p : FramedLoop) (z : Parameters) : MatrixSpace := ((p z.1).val.2 z.2).val

theorem continuous_originalFrame (p : FramedLoop) : Continuous (originalFrame p) :=
  (continuous_eval.comp (((p.continuous.comp continuous_fst).subtype_val.snd).prodMk continuous_snd)).subtype_val

def residual (p : FramedLoop) (z : Parameters) : MatrixSpace :=
  originalFrame p z - referenceFrame (displacement p z.1) z.2.1 z.2.2

theorem continuous_residual (p : FramedLoop) : Continuous (residual p) :=
  (continuous_originalFrame p).sub (continuous_referenceFrame ((continuous_displacement p).comp continuous_fst)
    continuous_snd.fst.subtype_val continuous_snd.snd.subtype_val)

theorem residual_bottom (p : FramedLoop) (t : I) (x : DiskPoint) : residual p (t, 0, x) = 0 := by
  apply sub_eq_zero.mpr
  have h := congrArg Subtype.val ((p t).property.1 x)
  simpa only [referenceFrame, Set.Icc.coe_zero, zero_smul ℝ (A := MatrixSpace), add_zero] using
    (show originalFrame p (t, 0, x) = ContinuousLinearMap.id ℝ E from h)

theorem residual_top (p : FramedLoop) (t : I) (x : DiskPoint) : residual p (t, 1, x) = 0 :=
  sub_eq_zero.mpr (((p t).property.2.1 x).trans (referenceFrame_top _ _).symm)

theorem residual_boundary (p : FramedLoop) (z : Parameters) (hx : ‖(z.2.2 : E)‖ = 1) :
    residual p z = 0 := by
  obtain ⟨r, hr, hu⟩ := (p z.1).val.1.property
  have hj := spatialDeriv_zero_outside (displacement p z.1) hu (hx ▸ hr)
  have h := congrArg Subtype.val ((p z.1).property.2.2 z.2.1 z.2.2 hx)
  apply sub_eq_zero.mpr
  rw [referenceFrame, hj, smul_zero (A := MatrixSpace) (z.2.1 : ℝ), add_zero]
  exact h

theorem displacement_at_base (p : FramedLoop) {t : I} (ht : p t = FramedDisk.basepoint 4) :
    displacement p t = 0 := congrArg (fun a : FramedDisk.Space 4 ↦ a.val.1.val.val) ht

theorem residual_at_base (p : FramedLoop) {t : I} (ht : p t = FramedDisk.basepoint 4)
    (z : FrameDomain) : residual p (t, z) = 0 := by
  simp only [residual, originalFrame, ht, referenceFrame, displacement_at_base p ht, map_zero]
  change ContinuousLinearMap.id ℝ E - (ContinuousLinearMap.id ℝ E + (z.1 : ℝ) • (0 : MatrixSpace)) = 0
  rw [smul_zero (A := MatrixSpace) (z.1 : ℝ), add_zero, sub_self]

def diffeoDisplacements : Set DiskDisplacement := range (Subtype.val : FixedDisk.Space 4 → DiskDisplacement)

/-- Choose tolerances independent of time, framing parameter and disk point. -/
theorem uniformTolerance (p : FramedLoop) :
    ∃ W ∈ 𝓝 (0 : DiskDisplacement), Convex ℝ W ∧ ∃ ε > (0 : ℝ),
      (∀ t v, v ∈ W → displacement p t + v ∈ diffeoDisplacements) ∧
      ∀ (z : Parameters) v, v ∈ W → ∀ b : MatrixSpace, ‖b‖ < ε →
        Bijective ⇑(referenceFrame (displacement p z.1 + v) z.2.1 z.2.2 + (residual p z + b) : MatrixSpace) := by
  let P := DiskDisplacement × MatrixSpace
  let Good (q : P) := (∀ t, displacement p t + q.1 ∈ diffeoDisplacements) ∧
    ∀ z : Parameters, Bijective
      ⇑(referenceFrame (displacement p z.1 + q.1) z.2.1 z.2.2 + (residual p z + q.2) : MatrixSpace)
  have hD : IsOpen diffeoDisplacements := Disk__smoothRepresentative.isOpen_diffeomorphismDisplacements
  have hGL : IsOpen {m : MatrixSpace | Bijective m} := by
    simp only [← ContinuousLinearMap.isUnit_iff_bijective]
    exact Units.isOpen
  have hgood : ∀ᶠ q in 𝓝 ((0, 0) : P), Good q := by
    apply Filter.Eventually.and
    · suffices h : ∀ᶠ q in 𝓝 ((0, 0) : P), ∀ t ∈ (univ : Set I),
          displacement p t + q.1 ∈ diffeoDisplacements by simpa only [mem_univ, true_implies] using h
      apply isCompact_univ.eventually_forall_of_forall_eventually
      intro t _
      apply (((continuous_displacement p).comp continuous_snd).add continuous_fst.fst).continuousAt.preimage_mem_nhds
      apply hD.mem_nhds
      change displacement p t + 0 ∈ diffeoDisplacements
      rw [add_zero]
      exact mem_range_self (f := Subtype.val) (p t).val.1.val
    · suffices h : ∀ᶠ q in 𝓝 ((0, 0) : P), ∀ z ∈ (univ : Set Parameters),
          Bijective ⇑(referenceFrame (displacement p z.1 + q.1) z.2.1 z.2.2 + (residual p z + q.2) : MatrixSpace) by
        simpa only [mem_univ, true_implies] using h
      apply isCompact_univ.eventually_forall_of_forall_eventually
      intro z _
      have hc : Continuous (fun y : P × Parameters ↦
          referenceFrame (displacement p y.2.1 + y.1.1) y.2.2.1 y.2.2.2 + (residual p y.2 + y.1.2)) :=
        (continuous_referenceFrame (((continuous_displacement p).comp continuous_snd.fst).add continuous_fst.fst)
          continuous_snd.snd.fst.subtype_val continuous_snd.snd.snd.subtype_val).add
            (((continuous_residual p).comp continuous_snd).add continuous_fst.snd)
      apply hc.continuousAt.preimage_mem_nhds (hGL.mem_nhds ?_)
      change Bijective ⇑(referenceFrame (displacement p z.1 + 0) z.2.1 z.2.2 + (residual p z + 0) : MatrixSpace)
      simpa only [add_zero, residual, add_sub_cancel] using
        (show Bijective (originalFrame p z) from ((p z.1).val.2 z.2).property)
  obtain ⟨V, hV, B, hB, h⟩ := mem_nhds_prod_iff.mp hgood
  obtain ⟨W, ⟨hW, cv⟩, hw⟩ := (LocallyConvexSpace.convex_basis (𝕜 := ℝ) 0).mem_iff.mp hV
  obtain ⟨ε, hε, hεB⟩ := Metric.mem_nhds_iff.mp hB
  exact ⟨W, hW, cv, ε, hε, fun t v hv ↦
    (h (show (v, 0) ∈ V ×ˢ B from ⟨hw hv, mem_of_mem_nhds hB⟩)).1 t,
    fun z v hv b hb ↦ (h (show (v, b) ∈ V ×ˢ B from
      ⟨hw hv, hεB (by simpa only [Metric.mem_ball, dist_zero_right] using hb)⟩)).2 z⟩

end
end Submission.Obl.Disk__smoothFramedLoopRepresentative
