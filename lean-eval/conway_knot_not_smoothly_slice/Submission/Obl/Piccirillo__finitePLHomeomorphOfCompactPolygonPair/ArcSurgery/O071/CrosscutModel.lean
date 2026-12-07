
import LeanPool.Schoenflies.Curve
import Mathlib
import Submission.Obl.Piccirillo__matchCollaredSolidTori.TorusCurves.Planar.CrosscutCells
import Submission.Obl.Piccirillo__matchCollaredSolidTori.TorusCurves.Planar.ModelCurve
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.ArcSurgery.O071.ArcPairPlane
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.ArcSurgery.O071.CrosscutRegions
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.ArcSurgery.O071.CrosscutStatic
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.ArcSurgery.O071.DiskBasics
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.ArcSurgery.O071.JordanDisk

noncomputable section


section
namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.ArcSurgery.Source.Obl.hs_surface_graph_isotopy_extension
open Set Metric
open _root_.Schoenflies hiding Plane IsArc IsArcBetween IsLoop IsJordanCurve Piece
open _root_.Submission.Obl.Piccirillo__matchCollaredSolidTori.TorusCurves.Planar.Schoenflies

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_surface_graph_isotopy_extension.exists_jordan_arc_pair, obligation o071, Submission/Obl/hs_surface_graph_isotopy_extension/CrosscutModel.lean:10-26, lib 73afa41051ce.
/-- Parametrize the two boundary arcs between two marked points. -/
theorem exists_jordan_arc_pair {C : Set Plane} (hC : IsJordanCurve C)
    {p q : Plane} (hp : p ∈ C) (hq : q ∈ C) (hpq : p ≠ q) :
    ∃ u v : C(unitInterval, Plane), Function.Injective u ∧ Function.Injective v ∧
      u 0 = p ∧ u 1 = q ∧ v 0 = p ∧ v 1 = q ∧ range u ∪ range v = C ∧
      ∀ r s, u r = v s → r = 0 ∨ r = 1 := by
  obtain ⟨A, B, hA, hB, hAB, hmeet⟩ := hC.two_arcs hp hq hpq
  obtain ⟨u, hui, huR, hu0, hu1⟩ := exists_arc_parameter hA
  obtain ⟨v, hvi, hvR, hv0, hv1⟩ := exists_arc_parameter hB
  refine ⟨u, v, hui, hvi, hu0, hu1, hv0, hv1, by rw [huR, hvR, hAB], ?_⟩
  intro r s hrs
  have h : u r ∈ A ∩ B :=
    ⟨huR ▸ mem_range_self r, hrs.symm ▸ (hvR ▸ mem_range_self s)⟩
  rw [hmeet] at h
  rcases h with h | h
  · exact Or.inl (hui (h.trans hu0.symm))
  · exact Or.inr (hui (h.trans hu1.symm))

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_surface_graph_isotopy_extension.exists_planeHomeomorph_jordan_points, obligation o071, Submission/Obl/hs_surface_graph_isotopy_extension/CrosscutModel.lean:28-52, lib 73afa41051ce.
/-- A plane homeomorphism between two Jordan boundaries may match any two
ordered distinct marked points. -/
theorem exists_planeHomeomorph_jordan_points {C D : Set Plane}
    (hC : IsJordanCurve C) (hD : IsJordanCurve D)
    {p q p' q' : Plane} (hp : p ∈ C) (hq : q ∈ C) (hpq : p ≠ q)
    (hp' : p' ∈ D) (hq' : q' ∈ D) (hpq' : p' ≠ q') :
    ∃ F : Plane ≃ₜ Plane, F '' C = D ∧ F p = p' ∧ F q = q' := by
  obtain ⟨u, v, hui, hvi, hu0, hu1, hv0, hv1, huv, hcross⟩ :=
    exists_jordan_arc_pair hC hp hq hpq
  obtain ⟨u', v', hu'i, hv'i, hu'0, hu'1, hv'0, hv'1, hu'v', hcross'⟩ :=
    exists_jordan_arc_pair hD hp' hq' hpq'
  obtain ⟨F, hFu, hFv⟩ := exists_planeHomeomorph_arcPair u v u' v' hui hvi hu'i hv'i
    (hu0.trans hv0.symm) (hu1.trans hv1.symm)
    (hu'0.trans hv'0.symm) (hu'1.trans hv'1.symm) hcross hcross'
  refine ⟨F, ?_, ?_, ?_⟩
  · rw [← huv, image_union, ← hu'v']
    congr 1
    · rw [← range_comp]
      congr 1
      exact funext hFu
    · rw [← range_comp]
      congr 1
      exact funext hFv
  · rw [← hu0, hFu, hu'0]
  · rw [← hu1, hFu, hu'1]

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_surface_graph_isotopy_extension.jordan_crosscut_equiv, obligation o071, Submission/Obl/hs_surface_graph_isotopy_extension/CrosscutModel.lean:54-95, lib 73afa41051ce.
/-- Any two proper parametrized crosscuts in arbitrary Jordan disks have an
exact equivalence of pairs, including their boundaries. -/
theorem jordan_crosscut_equiv {C D : Set Plane} (hC : IsJordanCurve C) (hD : IsJordanCurve D)
    (p : C(unitInterval, jordanRegion C)) (q : C(unitInterval, jordanRegion D))
    (hp : Function.Injective p) (hq : Function.Injective q)
    (hp0 : (p 0 : Plane) ∈ C) (hp1 : (p 1 : Plane) ∈ C)
    (hq0 : (q 0 : Plane) ∈ D) (hq1 : (q 1 : Plane) ∈ D)
    (hpin : ∀ r, r ≠ 0 → r ≠ 1 → (p r : Plane) ∈ inside C)
    (hqin : ∀ r, r ≠ 0 → r ≠ 1 → (q r : Plane) ∈ inside D) :
    ∃ e : jordanRegion C ≃ₜ jordanRegion D, (∀ r, e (p r) = q r) ∧
      ∀ z, (e z : Plane) ∈ D ↔ (z : Plane) ∈ C := by
  have hp01 : (p 0 : Plane) ≠ (p 1 : Plane) :=
    fun h => zero_ne_one (hp (Subtype.ext h))
  have hq01 : (q 0 : Plane) ≠ (q 1 : Plane) :=
    fun h => zero_ne_one (hq (Subtype.ext h))
  obtain ⟨F, hFC, hF0, hF1⟩ :=
    exists_planeHomeomorph_jordan_points hC hD hp0 hp1 hp01 hq0 hq1 hq01
  have hFr : F '' jordanRegion C = jordanRegion D := by rw [image_jordanRegion, hFC]
  let e₀ : jordanRegion C ≃ₜ jordanRegion D := (F.image _).trans (Homeomorph.setCongr hFr)
  have he₀ (z : jordanRegion C) : (e₀ z : Plane) = F z := rfl
  let p' : C(unitInterval, jordanRegion D) := ⟨fun r => e₀ (p r), e₀.continuous.comp p.continuous⟩
  have hp' (r : unitInterval) : (p' r : Plane) = F (p r) := rfl
  have hp'0 : p' 0 = q 0 := Subtype.ext hF0
  have hp'1 : p' 1 = q 1 := Subtype.ext hF1
  have hp'in (r : unitInterval) (hr0 : r ≠ 0) (hr1 : r ≠ 1) : (p' r : Plane) ∈ inside D := by
    rw [hp', ← hFC, ← image_inside]
    exact ⟨p r, hpin r hr0 hr1, rfl⟩
  obtain ⟨e, heB, hep⟩ := jordan_crosscut_transitive hD p' q
    (e₀.injective.comp hp) hq hp'0.symm hp'1.symm
    (by rw [hp'0]; exact hq0) (by rw [hp'1]; exact hq1) hp'in hqin
  refine ⟨e₀.trans e, hep, fun z => ?_⟩
  have heBiff (y : jordanRegion D) : (e y : Plane) ∈ D ↔ (y : Plane) ∈ D := by
    constructor
    · intro hy
      have hfix := e.injective (heB (e y) hy)
      rwa [hfix] at hy
    · intro hy
      rw [heB y hy]
      exact hy
  change (e (e₀ z) : Plane) ∈ D ↔ (z : Plane) ∈ C
  rw [heBiff, he₀, ← hFC]
  exact F.injective.mem_set_image

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_surface_graph_isotopy_extension.diskDiameter, obligation o071, Submission/Obl/hs_surface_graph_isotopy_extension/CrosscutModel.lean:97-102, lib 73afa41051ce.
/-- The oriented diameter in the direction of a unit vector. -/
def diskDiameter (v : Plane) (hv : ‖v‖ = 1) : C(unitInterval, UnitDisk) := by
  refine ⟨fun r => ⟨(2 * (r : ℝ) - 1) • v, ?_⟩, ?_⟩
  · rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, hv, mul_one]
    exact abs_le.mpr ⟨by linarith [r.2.1], by linarith [r.2.2]⟩
  · exact Continuous.subtype_mk (by fun_prop) _

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_surface_graph_isotopy_extension.diskDiameter_injective, obligation o071, Submission/Obl/hs_surface_graph_isotopy_extension/CrosscutModel.lean:104-111, lib 73afa41051ce.
theorem diskDiameter_injective (v : Plane) (hv : ‖v‖ = 1) :
    Function.Injective (diskDiameter v hv) := by
  have hvne : v ≠ 0 := by intro h; simp [h] at hv
  intro r s hrs
  have h : 2 * (r : ℝ) - 1 = 2 * (s : ℝ) - 1 :=
    smul_left_injective ℝ hvne (congrArg Subtype.val hrs)
  apply Subtype.ext
  linarith

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_surface_graph_isotopy_extension.diskDiameter_norm, obligation o071, Submission/Obl/hs_surface_graph_isotopy_extension/CrosscutModel.lean:113-116, lib 73afa41051ce.
theorem diskDiameter_norm (v : Plane) (hv : ‖v‖ = 1) (r : unitInterval) :
    ‖(diskDiameter v hv r : Plane)‖ = |2 * (r : ℝ) - 1| := by
  change ‖(2 * (r : ℝ) - 1) • v‖ = _
  rw [norm_smul, Real.norm_eq_abs, hv, mul_one]

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_surface_graph_isotopy_extension.exists_disk_crosscut_model, obligation o071, Submission/Obl/hs_surface_graph_isotopy_extension/CrosscutModel.lean:143-178, lib 73afa41051ce.
/-- A Jordan disk together with any proper parametrized crosscut is a standard
disk together with its diameter, with the parametrization matched exactly. -/
theorem exists_disk_crosscut_model {C : Set Plane} (hC : IsJordanCurve C)
    (a : C(unitInterval, jordanRegion C)) (ha : Function.Injective a)
    (ha0 : (a 0 : Plane) ∈ C) (ha1 : (a 1 : Plane) ∈ C)
    (hain : ∀ r, r ≠ 0 → r ≠ 1 → (a r : Plane) ∈ inside C)
    (v : Plane) (hv : ‖v‖ = 1) :
    ∃ d : UnitDisk ≃ₜ jordanRegion C,
      (∀ r, d (diskDiameter v hv r) = a r) ∧
      ∀ z : UnitDisk, (d z : Plane) ∈ C ↔ ‖(z : Plane)‖ = 1 := by
  have hreg : jordanRegion (sphere (0 : Plane) 1) = UnitDisk := by
    rw [jordanRegion, inside_sphere, sphere_union_ball]
  let e : UnitDisk ≃ₜ jordanRegion (sphere (0 : Plane) 1) := Homeomorph.setCongr hreg.symm
  let p : C(unitInterval, jordanRegion (sphere (0 : Plane) 1)) :=
    ⟨fun r => e (diskDiameter v hv r), e.continuous.comp (diskDiameter v hv).continuous⟩
  have hpval (r : unitInterval) : (p r : Plane) = (diskDiameter v hv r : Plane) := rfl
  have hp0 : (p 0 : Plane) ∈ sphere (0 : Plane) 1 := by
    rw [hpval, mem_sphere_zero_iff_norm, diskDiameter_norm]
    norm_num
  have hp1 : (p 1 : Plane) ∈ sphere (0 : Plane) 1 := by
    rw [hpval, mem_sphere_zero_iff_norm, diskDiameter_norm]
    norm_num
  have hpin (r : unitInterval) (hr0 : r ≠ 0) (hr1 : r ≠ 1) :
      (p r : Plane) ∈ inside (sphere (0 : Plane) 1) := by
    rw [inside_sphere, hpval, mem_ball_zero_iff, diskDiameter_norm]
    have h0 : (0 : ℝ) < r := lt_of_le_of_ne r.2.1 (Ne.symm (by
      intro h; exact hr0 (Subtype.ext h)))
    have h1 : (r : ℝ) < 1 := lt_of_le_of_ne r.2.2 (by
      intro h; exact hr1 (Subtype.ext h))
    exact abs_lt.mpr ⟨by linarith, by linarith⟩
  obtain ⟨d, hdp, hdB⟩ := jordan_crosscut_equiv isJordanCurve_sphere hC p a
    (e.injective.comp (diskDiameter_injective v hv)) ha hp0 hp1 ha0 ha1 hpin hain
  refine ⟨e.trans d, hdp, fun z => ?_⟩
  change (d (e z) : Plane) ∈ C ↔ ‖(z : Plane)‖ = 1
  rw [hdB]
  exact mem_sphere_zero_iff_norm

end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.ArcSurgery.Source.Obl.hs_surface_graph_isotopy_extension
end

end
