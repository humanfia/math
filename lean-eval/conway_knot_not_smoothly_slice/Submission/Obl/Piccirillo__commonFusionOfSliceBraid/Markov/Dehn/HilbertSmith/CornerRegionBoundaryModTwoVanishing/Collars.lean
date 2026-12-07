import Mathlib
import Submission.Obl.Piccirillo__commonFusionOfSliceBraid.Markov.Dehn.HilbertSmith.CompressionSurgeryOpenRegion.NormalChart

noncomputable section

section
namespace Submission.Obl.Piccirillo__commonFusionOfSliceBraid.HilbertSmith.hs_corner_region_boundary_mod_two_vanishing
open Set Function Topology
open hs_compression_surgery_open_region

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_corner_region_boundary_mod_two_vanishing.sideChart_of_halfspace_chart, obligation o361, Submission/Obl/hs_corner_region_boundary_mod_two_vanishing/Collars.lean:16-67, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     Adapted from same-tree o306, sessions x0562 and x0653, commit 8b7b434.
--   where it stands there: section | namespace Submission.Obl.hs_corner_region_boundary_mod_two_vanishing | open Set Function Topology | open hs_compression_surgery_open_region
/-- A local half-space chart can be parametrized by a full product, with the
positive time direction pointing into the closed side. -/
theorem sideChart_of_halfspace_chart {Y : Type*} [TopologicalSpace Y]
    {B V : Set Y} (e : OpenPartialHomeomorph Y (ℝ × EuclideanSpace ℝ (Fin 2)))
    {p : Y} (hp : p ∈ e.source) (hz : (e p).1 = 0)
    (hV : ∀ y ∈ e.source, y ∈ V ↔ (e y).1 ≤ 0)
    (hB : ∀ y ∈ e.source, y ∈ B ↔ (e y).1 = 0) :
    ∃ c : SideChart B V, c.map (0, 0) = p := by
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp e.open_target (e p) (e.map_source hp)
  let L : (ℂ × ℝ) ≃ₜ (ℝ × EuclideanSpace ℝ (Fin 2)) :=
    (Homeomorph.prodComm ℂ ℝ).trans
      ((Homeomorph.neg ℝ).prodCongr Complex.orthonormalBasisOneI.repr.toHomeomorph)
  let b := OpenPartialHomeomorph.univBall (e p) r
  have hbs : b.source = univ := OpenPartialHomeomorph.univBall_source _ _
  have hbt : b.target = Metric.ball (e p) r := OpenPartialHomeomorph.univBall_target _ hr
  have hb (z : ℂ × ℝ) : b (L z) ∈ e.target :=
    hball (hbt ▸ b.map_source (hbs.symm ▸ mem_univ _))
  let d := (L.toOpenPartialHomeomorph.trans b).trans e.symm
  have hds : d.source = univ := by
    ext z
    simp only [d, OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source,
      Homeomorph.toOpenPartialHomeomorph_source, hbs, preimage_univ, inter_univ,
      univ_inter, mem_preimage, mem_univ, iff_true]
    exact hb z
  have hd (z : ℂ × ℝ) : e (d z) = b (L z) := e.right_inv (hb z)
  have hdmem (z : ℂ × ℝ) : d z ∈ e.source := e.map_target (hb z)
  have hfirst (z : ℂ × ℝ) : (b (L z)).1 =
      -(r * (Real.sqrt (1 + ‖L z‖ ^ 2))⁻¹) * z.2 := by
    simp only [b, OpenPartialHomeomorph.univBall, dite_eq_left hr]
    change r * ((Real.sqrt (1 + ‖L z‖ ^ 2))⁻¹ * -z.2) + (e p).1 = _
    rw [hz]
    ring
  have hpos (z : ℂ × ℝ) : 0 < r * (Real.sqrt (1 + ‖L z‖ ^ 2))⁻¹ :=
    mul_pos hr (inv_pos.mpr (Real.sqrt_pos.mpr (by positivity)))
  let c : SideChart B V :=
    { map := ⟨d, (d.isOpenEmbedding hds).continuous⟩
      isOpenEmbedding_map := d.isOpenEmbedding hds
      surface_iff := fun z => by
        change d z ∈ B ↔ z.2 = 0
        rw [hB _ (hdmem z), hd z, hfirst z]
        exact mul_eq_zero.trans (by simp [(neg_ne_zero.mpr (hpos z).ne')])
      side_iff := fun z => by
        change d z ∈ V ↔ 0 ≤ z.2
        rw [hV _ (hdmem z), hd z, hfirst z]
        constructor
        · intro h; nlinarith [hpos z]
        · intro h; exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (hpos z).le) h }
  refine ⟨c, ?_⟩
  change e.symm (b (L (0, 0))) = p
  have hL0 : L (0, 0) = 0 := by simp [L]
  rw [hL0, OpenPartialHomeomorph.univBall_apply_zero]
  exact e.left_inv hp

end Submission.Obl.Piccirillo__commonFusionOfSliceBraid.HilbertSmith.hs_corner_region_boundary_mod_two_vanishing
end

section
namespace Submission.Obl.Piccirillo__commonFusionOfSliceBraid.HilbertSmith.hs_corner_region_boundary_mod_two_vanishing
open Set Function Topology
open hs_compression_surgery_open_region

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_corner_region_boundary_mod_two_vanishing.locallyCollared_other_side, obligation o361, Submission/Obl/hs_corner_region_boundary_mod_two_vanishing/Collars.lean:69-93, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     Adapted from same-tree o306, sessions x0562 and x0653, commit 8b7b434.
--   where it stands there: section | namespace Submission.Obl.hs_corner_region_boundary_mod_two_vanishing | open Set Function Topology | open hs_compression_surgery_open_region
/-- The other side has the same local collars with reversed time. -/
theorem locallyCollared_other_side {Y : Type*} [TopologicalSpace Y]
    {B V : Set Y} (h : LocallyCollared B V) : LocallyCollared B (Vᶜ ∪ B) := by
  intro x
  obtain ⟨c, hc⟩ := h x
  let T : (ℂ × ℝ) ≃ₜ (ℂ × ℝ) := (Homeomorph.refl ℂ).prodCongr (Homeomorph.neg ℝ)
  let d : SideChart B (Vᶜ ∪ B) :=
    { map := c.map.comp (T : C(ℂ × ℝ, ℂ × ℝ))
      isOpenEmbedding_map := c.isOpenEmbedding_map.comp T.isOpenEmbedding
      surface_iff := fun z => by
        change c.map (z.1, -z.2) ∈ B ↔ z.2 = 0
        rw [c.surface_iff]
        exact neg_eq_zero
      side_iff := fun z => by
        change (c.map (z.1, -z.2) ∈ Vᶜ ∨ c.map (z.1, -z.2) ∈ B) ↔ 0 ≤ z.2
        rw [mem_compl_iff, c.side_iff, c.surface_iff]
        dsimp only [Prod.snd]
        constructor
        · rintro (hz | hz) <;> linarith
        · intro hz
          by_cases he : z.2 = 0
          · right; simp [he]
          · left; intro hn; apply he; linarith }
  refine ⟨d, ?_⟩
  simpa [d, T] using hc

end Submission.Obl.Piccirillo__commonFusionOfSliceBraid.HilbertSmith.hs_corner_region_boundary_mod_two_vanishing
end

end
