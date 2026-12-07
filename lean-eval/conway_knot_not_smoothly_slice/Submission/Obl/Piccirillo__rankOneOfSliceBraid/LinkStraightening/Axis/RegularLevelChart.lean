-- Adapted from this LOT tree, o154/x0408 at f8aa8bb, Submission/Obl/Piccirillo__approximateEdgeTubeRelativeToCaps/RegularLevelChart.lean.
import Submission.Obl.Piccirillo__rankOneOfSliceBraid.LinkStraightening.Axis.RegularAffineLevel
import Submission.Obl.Piccirillo__rankOneOfSliceBraid.LinkStraightening.Axis.PlaneOrientation

namespace Submission.Obl.Piccirillo__rankOneOfSliceBraid.LinkStraightening.Axis

open Set Metric Filter LeanEval.KnotTheory
open scoped Topology
open Submission.Obl.Piccirillo__collarTriangulatedRegion

/-- Straighten a scalar level using a direction of unit slope along each
parallel line in a neighborhood. -/
theorem affine_chart_of_local_flow (f : R3 → ℝ) (cf : Continuous f) (Ff : Formulas f)
    (x : R3) (L : R3 →ᵃ[ℝ] ℝ) (v : R3) {r : ℝ} (hr : 0 < r) (Lx : L x = f x)
    (unit : L.linear v = 1)
    (flow : ∀ y ∈ ball x r, ∀ s : ℝ, y+s • v ∈ ball x r → f (y+s • v) = f y+s) :
    ∃ G : R3 ≃ₜ R3, AffineCharts G ∧ G x = x ∧ f ∘ G =ᶠ[𝓝 x] L := by
  let V := (LinearMap.toSpanSingleton ℝ R3 v).toAffineMap
  let proj := AffineMap.id ℝ R3 - V.comp (L-AffineMap.const ℝ R3 (f x))
  have project (y : R3) : proj y = y-(L y-f x) • v := rfl
  have stationary (y : R3) (t : ℝ) : proj (y+t • v) = proj y := by
    rw [project,affine_height_add L v unit,project]; module
  let d (y : R3) := f x-f (proj y)
  have cd : Continuous d := continuous_const.sub (cf.comp proj.continuous_of_finiteDimensional)
  let e (y : R3) := y + d y • v
  let i (y : R3) := y + (-d y) • v
  have cancel (y : R3) (t : ℝ) : d (y+t • v) = d y := congrArg (fun q => f x-f q) (stationary y t)
  let G : R3 ≃ₜ R3 := {
    toFun := e
    invFun := i
    left_inv := fun y => by change y+d y • v+(-d (y+d y • v)) • v = y; rw [cancel]; module
    right_inv := fun y => by change y+(-d y) • v+d (y+(-d y) • v) • v = y; rw [cancel]; module
    continuous_toFun := continuous_id.add (cd.smul continuous_const)
    continuous_invFun := continuous_id.add (cd.neg.smul continuous_const) }
  have Fd : Formulas d := (Formulas.const (f x)).sub (Ff.comp (Formulas.affine proj))
  have Fneg : Formulas (fun y => -d y) := by simpa only [zero_sub] using! (Formulas.const 0).sub Fd
  have cG : AffineCharts G := ⟨Formulas.id.add ((Formulas.affine V).comp Fd),
    Formulas.id.add ((Formulas.affine V).comp Fneg)⟩
  have px : proj x = x := by simp [project,Lx]
  have gx : G x = x := by change x+(f x-f (proj x)) • v = x; simp [px]
  have nearP : ∀ᶠ y in 𝓝 x, proj y ∈ ball x r :=
    proj.continuous_of_finiteDimensional.continuousAt (show ball x r ∈ 𝓝 (proj x) by rw [px]; exact ball_mem_nhds x hr)
  have nearG : ∀ᶠ y in 𝓝 x, G y ∈ ball x r :=
    G.continuous.continuousAt (show ball x r ∈ 𝓝 (G x) by rw [gx]; exact ball_mem_nhds x hr)
  refine ⟨G,cG,gx,?_⟩
  filter_upwards [nearP,nearG] with y py gy
  have point : proj y + (L y-f (proj y)) • v = G y := by
    change proj y + (L y-f (proj y)) • v = y+(f x-f (proj y)) • v
    rw [project y]; module
  change f (G y) = L y
  simpa only [point,add_sub_cancel] using flow _ py (L y-f (proj y)) (point ▸ gy)

/-- A nonexceptional scalar level is locally a plane in ambient PL
coordinates. The chart puts all nearby heights into the same coordinate. -/
theorem regular_affine_level_charts (f : R3 → ℝ) (cf : Continuous f) (Ff : Formulas f) :
    ∃ E : Set ℝ, E.Finite ∧ ∀ x : R3, f x ∉ E →
      ∃ (G : R3 ≃ₜ R3) (L : R3 →ᵃ[ℝ] ℝ) (v : R3),
        AffineCharts G ∧ G x = x ∧ L x = f x ∧ L.linear v = 1 ∧
        f ∘ G =ᶠ[𝓝 x] L := by
  obtain ⟨E,cE,regular⟩ := regular_affine_levels f cf Ff
  refine ⟨E,cE,fun x hx => ?_⟩
  obtain ⟨L,v,r,hr,Lx,unit,flow⟩ := regular x hx
  obtain ⟨G,cG,gx,near⟩ := affine_chart_of_local_flow f cf Ff x L v hr Lx unit flow
  exact ⟨G,L,v,cG,gx,Lx,unit,near⟩

end Submission.Obl.Piccirillo__rankOneOfSliceBraid.LinkStraightening.Axis
