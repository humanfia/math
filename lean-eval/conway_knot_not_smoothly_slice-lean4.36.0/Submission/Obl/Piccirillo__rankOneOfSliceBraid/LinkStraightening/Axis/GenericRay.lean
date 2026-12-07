-- Adapted from this LOT tree, o154/x0408 at f8aa8bb, Submission/Obl/Piccirillo__approximateEdgeTubeRelativeToCaps/GenericRay.lean.
import Submission.Obl.Piccirillo__rankOneOfSliceBraid.LinkStraightening.Axis.RegularLevelChart

namespace Submission.Obl.Piccirillo__rankOneOfSliceBraid.LinkStraightening.Axis

open Set Metric Filter LeanEval.KnotTheory
open scoped Topology
open Submission.Obl.Piccirillo__collarTriangulatedRegion

/-- The real functional vanishing on a line through the origin with a chosen
slope. The imaginary coordinate distinguishes the two half-lines. -/
noncomputable def rayHeight (s : ℝ) : ℂ →ₗ[ℝ] ℝ := Complex.reLm + s • Complex.imLm

private theorem avoid_directions (W : Finset ℂ) :
    ∃ s : ℝ, ∀ z ∈ W, z ≠ 0 → rayHeight s z ≠ 0 := by
  classical
  obtain ⟨s,hs⟩ := (W.image fun z => -z.re/z.im).exists_notMem
  refine ⟨s,fun z hz nz eq => ?_⟩
  change z.re+s*z.im = 0 at eq
  by_cases hi : z.im = 0
  · exact nz (Complex.ext (by simp [hi] at eq; exact eq) hi)
  · apply hs
    have val : s = -z.re/z.im := (eq_div_iff hi).mpr (by linarith)
    rw [val]
    exact Finset.mem_image_of_mem _ hz

private def commonNonzero (G : Finset (R3 →ᵃ[ℝ] ℂ)) (z : ℂ) : Prop :=
  z ≠ 0 ∧ ∃ x : R3, ∀ L ∈ G, L x = z

/-- A generic line through zero in the target of a finite-affine pair has an
ambient PL plane as its inverse image locally at every nonzero value on the
line. Choosing the slope preserves the original zero fiber exactly. -/
theorem generic_ray_plane_charts (q : R3 → ℂ) (cq : Continuous q) (Fq : Formulas q) :
    ∃ s : ℝ, ∀ x : R3, q x ≠ 0 → rayHeight s (q x) = 0 →
      ∃ (G : R3 ≃ₜ R3) (L : R3 →ᵃ[ℝ] ℝ) (v : R3),
        AffineCharts G ∧ G x = x ∧ L x = 0 ∧ L.linear v = 1 ∧
        (rayHeight s ∘ q) ∘ G =ᶠ[𝓝 x] L := by
  classical
  obtain ⟨F,sel⟩ := Fq
  let mark (G : Finset (R3 →ᵃ[ℝ] ℂ)) := if e : ∃ z, commonNonzero G z then e.choose else 0
  obtain ⟨s,slope⟩ := avoid_directions (F.powerset.image mark)
  let φ := rayHeight s
  let f := φ ∘ q
  have cf : Continuous f := φ.continuous_of_finiteDimensional.comp cq
  have Ff : Formulas f := (Formulas.affine φ.toAffineMap).comp ⟨F,sel⟩
  refine ⟨s,fun x nz level => ?_⟩
  let A := F.filter (fun M => M x = q x)
  have hA : A ∈ F.powerset := Finset.mem_powerset.mpr (Finset.filter_subset ..)
  have existsMark : ∃ z, commonNonzero A z := ⟨q x,nz,x,fun M hM => (Finset.mem_filter.mp hM).2⟩
  have picked : commonNonzero A (mark A) := by
    simpa only [mark,dite_eq_left existsMark] using existsMark.choose_spec
  obtain ⟨away,y,common⟩ := picked
  have d : φ (mark A) ≠ 0 := slope _ (Finset.mem_image_of_mem _ hA) away
  let v := (φ (mark A))⁻¹ • (y-x)
  let B := A.image (fun M => φ.toAffineMap.comp M)
  have hv : ∀ L ∈ B, L.linear v = 1 := by
    rintro _ hL
    obtain ⟨M,hM,rfl⟩ := Finset.mem_image.mp hL
    have diff : M.linear (y-x) = mark A-q x := by
      simpa only [vsub_eq_sub,common M hM,(Finset.mem_filter.mp hM).2] using M.linear_apply_vsub y x
    change φ (M.linear ((φ (mark A))⁻¹ • (y-x))) = 1
    rw [map_smul,map_smul,diff,map_sub,show φ (q x)=0 from level,sub_zero,smul_eq_mul,inv_mul_cancel₀ d]
  obtain ⟨r,hr,inside⟩ := active_selections_near q cq F sel x
  have localSel (p : R3) (hp : p ∈ ball x r) : ∃ L ∈ B, f p = L p := by
    obtain ⟨M,hM,ex,ep⟩ := inside p hp
    exact ⟨_,Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hM,ex⟩),congrArg φ ep⟩
  obtain ⟨L,hL,Lx⟩ := localSel x (mem_ball_self hr)
  obtain ⟨G,cG,gx,chart⟩ := affine_chart_of_local_flow f cf Ff x L v hr Lx.symm (hv L hL)
    (common_slope_flow B cf hv localSel)
  exact ⟨G,L,v,cG,gx,Lx.symm.trans level,hv L hL,chart⟩

end Submission.Obl.Piccirillo__rankOneOfSliceBraid.LinkStraightening.Axis
