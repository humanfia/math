-- Adapted from this LOT tree, o154/x0408 at f8aa8bb, Submission/Obl/Piccirillo__approximateEdgeTubeRelativeToCaps/RegularAffineLevel.lean.
import Submission.Obl.Piccirillo__collarTriangulatedRegion.Formulas
import Mathlib
import ChallengeDeps

namespace Submission.Obl.Piccirillo__rankOneOfSliceBraid.LinkStraightening.Axis

open Set Metric Filter LeanEval.KnotTheory
open scoped Topology
open Submission.Obl.Piccirillo__collarTriangulatedRegion

private def flatCritical (G : Finset (R3 →ᵃ[ℝ] ℝ)) : Set ℝ :=
  {c | (∃ x, ∀ L ∈ G, L x = c) ∧ ¬ ∃ v : R3, ∀ L ∈ G, L.linear v = 1}

private theorem flatCritical_subsingleton (G : Finset (R3 →ᵃ[ℝ] ℝ)) : (flatCritical G).Subsingleton := by
  rintro c ⟨⟨x,hx⟩,bad⟩ d ⟨⟨y,hy⟩,_⟩
  by_contra ne
  apply bad
  refine ⟨(d-c)⁻¹ • (y-x),fun L hL => ?_⟩
  have diff : L.linear (y-x) = d-c := by simpa only [← hx L hL,← hy L hL,vsub_eq_sub] using L.linear_apply_vsub y x
  rw [map_smul,diff,smul_eq_mul,inv_mul_cancel₀ (sub_ne_zero.mpr (Ne.symm ne))]

/-- Near a point, inactive affine formulas can be discarded simultaneously. -/
theorem active_selections_near {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (q : R3 → Y) (cq : Continuous q) (F : Finset (R3 →ᵃ[ℝ] Y))
    (sel : ∀ y, ∃ L ∈ F, q y = L y) (x : R3) :
    ∃ r > 0, ∀ y ∈ ball x r, ∃ L ∈ F, L x = q x ∧ q y = L y := by
  have good : ∀ᶠ y in 𝓝 x, ∀ L ∈ F, q y = L y → L x = q x := by
    apply (Filter.eventually_all_finset F).2
    intro L _
    by_cases atX : L x = q x
    · exact Eventually.of_forall fun _ _ => atX
    · have e : ∀ᶠ y in 𝓝 x, q y ≠ L y :=
        (isClosed_eq cq L.continuous_of_finiteDimensional).isOpen_compl.mem_nhds (Ne.symm atX)
      exact e.mono fun _ ne eq => (ne eq).elim
  obtain ⟨r,hr,inside⟩ := Metric.mem_nhds_iff.mp good
  refine ⟨r,hr,fun y hy => ?_⟩
  obtain ⟨L,hL,eq⟩ := sel y
  exact ⟨L,hL,inside hy L hL eq,eq⟩

theorem common_slope_flow (G : Finset (R3 →ᵃ[ℝ] ℝ)) {f : R3 → ℝ}
    (cf : Continuous f) {x v : R3} {r : ℝ} (slope : ∀ L ∈ G, L.linear v = 1)
    (sel : ∀ y ∈ ball x r, ∃ L ∈ G, f y = L y) (y : R3) (hy : y ∈ ball x r)
    (s : ℝ) (endPt : y+s • v ∈ ball x r) : f (y+s • v) = f y+s := by
  let p := AffineMap.lineMap (k := ℝ) y (y+s • v)
  have sweep (u : ℝ) : p u = (u*s) • v + y := by simp [p,AffineMap.lineMap_apply_module',mul_smul]
  let d (u : ℝ) := f (p u)-u*s
  have cd : Continuous d := (cf.comp p.continuous_of_finiteDimensional).sub (continuous_id.mul continuous_const)
  have sub : d '' Icc 0 1 ⊆ (fun L : R3 →ᵃ[ℝ] ℝ => L y) '' (G : Set (R3 →ᵃ[ℝ] ℝ)) := by
    rintro _ ⟨u,hu,rfl⟩
    have stay := (convex_ball x r).segment_subset hy endPt (lineMap_mem_segment ℝ y (y+s • v) hu)
    obtain ⟨L,hL,eq⟩ := sel (p u) stay
    refine ⟨L,hL,?_⟩
    have arrow := L.map_vadd y ((u*s) • v)
    change L ((u*s) • v+y) = L.linear ((u*s) • v)+L y at arrow
    rw [map_smul,slope L hL,smul_eq_mul,mul_one] at arrow
    change L y = f (p u)-u*s
    rw [eq,sweep,arrow]
    ring
  have ss := (isPreconnected_Icc.image d cd.continuousOn).isDiscrete_iff_subsingleton.mp
    (((G.finite_toSet.image _).subset sub).isDiscrete)
  have eq := ss (mem_image_of_mem d (right_mem_Icc.mpr (zero_le_one : (0:ℝ) ≤ 1)))
    (mem_image_of_mem d (left_mem_Icc.mpr zero_le_one))
  simpa only [d,p,AffineMap.lineMap_apply_zero,AffineMap.lineMap_apply_one,one_mul,zero_mul,sub_zero,
    sub_eq_iff_eq_add] using eq

/-- Away from finitely many values, a continuous finite-affine scalar map has
a common transverse direction with unit slope on a neighborhood of each point
of the level. -/
theorem regular_affine_levels (f : R3 → ℝ) (cf : Continuous f) (Ff : Formulas f) :
    ∃ E : Set ℝ, E.Finite ∧ ∀ x : R3, f x ∉ E →
      ∃ (L : R3 →ᵃ[ℝ] ℝ) (v : R3) (r : ℝ), 0 < r ∧ L x = f x ∧ L.linear v = 1 ∧
        ∀ y ∈ ball x r, ∀ s : ℝ, y+s • v ∈ ball x r → f (y+s • v) = f y+s := by
  classical
  obtain ⟨F,sel⟩ := Ff
  let E := ⋃ G ∈ F.powerset, flatCritical G
  refine ⟨E,F.powerset.finite_toSet.biUnion (fun G _ => (flatCritical_subsingleton G).finite),fun x reg => ?_⟩
  let G := F.filter (fun L => L x = f x)
  have hG : G ∈ F.powerset := Finset.mem_powerset.mpr (Finset.filter_subset ..)
  have slope : ∃ v : R3, ∀ L ∈ G, L.linear v = 1 := by
    by_contra h
    exact reg (mem_iUnion₂.mpr ⟨G,hG,⟨⟨x,fun L hL => (Finset.mem_filter.mp hL).2⟩,h⟩⟩)
  obtain ⟨v,hv⟩ := slope
  obtain ⟨r,hr,inside⟩ := active_selections_near f cf F sel x
  obtain ⟨L,hL,hx⟩ := sel x
  exact ⟨L,v,r,hr,hx.symm,hv L (Finset.mem_filter.mpr ⟨hL,hx.symm⟩),
    common_slope_flow G cf hv (fun y hy => by
      obtain ⟨M,hM,ex,ey⟩ := inside y hy
      exact ⟨M,Finset.mem_filter.mpr ⟨hM,ex⟩,ey⟩)⟩

end Submission.Obl.Piccirillo__rankOneOfSliceBraid.LinkStraightening.Axis
