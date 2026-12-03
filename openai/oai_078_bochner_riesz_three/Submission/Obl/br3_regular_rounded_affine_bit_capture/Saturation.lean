import Mathlib
import Submission.Lib.BR3SpatialTrees

namespace Submission.Obl.br3_regular_rounded_affine_bit_capture

open Submission.Lib.BR3SpatialTrees

/-- Union of the cells of `B` that meet the retained subset `G`. -/
noncomputable def saturation {X Y : Type*} [DecidableEq Y]
    (B G : Finset X) (q : X → Y) : Finset X := by
  classical
  exact B.filter (fun x => q x ∈ G.image q)

theorem subset_saturation {X Y : Type*} [DecidableEq Y]
    (B G : Finset X) (q : X → Y) (hG : G ⊆ B) : G ⊆ saturation B G q := by
  classical
  intro x hx
  exact Finset.mem_filter.mpr ⟨hG hx, Finset.mem_image_of_mem _ hx⟩

theorem saturation_subset {X Y : Type*} [DecidableEq Y]
    (B G : Finset X) (q : X → Y) : saturation B G q ⊆ B := by
  classical
  exact Finset.filter_subset _ _

theorem saturation_image {X Y : Type*} [DecidableEq Y]
    (B G : Finset X) (q : X → Y) (hG : G ⊆ B) :
    (saturation B G q).image q = G.image q := by
  classical
  ext z
  constructor
  · intro hz
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hz
    exact (Finset.mem_filter.mp hx).2
  · intro hz
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hz
    exact Finset.mem_image_of_mem q (subset_saturation B G q hG hx)

theorem saturation_cell {X Y : Type*} [DecidableEq Y]
    (B G : Finset X) (q : X → Y) {x : X} (hx : x ∈ saturation B G q) :
    cell (saturation B G q) q x = cell B q x := by
  classical
  ext y
  constructor
  · intro hy
    exact Finset.mem_filter.mpr
      ⟨(saturation_subset B G q) (Finset.mem_filter.mp hy).1, (Finset.mem_filter.mp hy).2⟩
  · intro hy
    obtain ⟨hyB, hyq⟩ := Finset.mem_filter.mp hy
    refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hyB, ?_⟩, hyq⟩
    rw [hyq]
    exact (Finset.mem_filter.mp hx).2

/-- Exact regularity converts the proportion of retained cells into the
proportion of points in their union. -/
theorem saturation_card_mul {X Y : Type*} [DecidableEq Y]
    (B G : Finset X) (q : X → Y) (hG : G ⊆ B) (hreg : UniformOn B q) :
    (saturation B G q).card * (B.image q).card = (G.image q).card * B.card := by
  classical
  by_cases hGne : G.Nonempty
  · obtain ⟨x, hxG⟩ := hGne
    have hxS := subset_saturation B G q hG hxG
    have hregS : UniformOn (saturation B G q) q := by
      intro y hy z hz
      rw [saturation_cell B G q hy, saturation_cell B G q hz]
      exact hreg y (saturation_subset B G q hy) z (saturation_subset B G q hz)
    have hB := uniformOn_card B q hreg (hG hxG)
    have hS := uniformOn_card (saturation B G q) q hregS hxS
    rw [saturation_image B G q hG, saturation_cell B G q hxS] at hS
    rw [← hS, ← hB]
    ring
  · have hGe : G = ∅ := Finset.not_nonempty_iff_eq_empty.mp hGne
    simp [hGe, saturation]

/-- Refining the partition shrinks the union of cells that meet `G`. -/
theorem saturation_subset_of_refines {X Y Z : Type*} [DecidableEq Y] [DecidableEq Z]
    (B G : Finset X) (q : X → Y) (v : X → Z) (hG : G ⊆ B)
    (h : ∀ x ∈ B, ∀ y ∈ B, v x = v y → q x = q y) :
    saturation B G v ⊆ saturation B G q := by
  classical
  intro x hx
  obtain ⟨hxB, hxv⟩ := Finset.mem_filter.mp hx
  obtain ⟨y, hyG, hyv⟩ := Finset.mem_image.mp hxv
  exact Finset.mem_filter.mpr
    ⟨hxB, Finset.mem_image.mpr ⟨y, hyG, h y (hG hyG) x hxB hyv⟩⟩

/-- The cost of retaining only the partition cells that meet `G`. -/
noncomputable def partitionPotential {X Y : Type*} [DecidableEq Y]
    (B G : Finset X) (q : X → Y) : ℝ :=
  Real.logb 2 (B.card : ℝ) - Real.logb 2 ((saturation B G q).card : ℝ)

theorem partitionPotential_nonneg {X Y : Type*} [DecidableEq Y]
    (B G : Finset X) (q : X → Y) (hG : G ⊆ B) (hGne : G.Nonempty) :
    0 ≤ partitionPotential B G q := by
  have hS : 0 < ((saturation B G q).card : ℝ) := by
    exact_mod_cast (hGne.mono (subset_saturation B G q hG)).card_pos
  exact sub_nonneg.mpr (Real.logb_le_logb_of_le (by norm_num) hS
    (by exact_mod_cast Finset.card_le_card (saturation_subset B G q)))

theorem partitionPotential_le_of_mass {X Y : Type*} [DecidableEq Y]
    (B G : Finset X) (q : X → Y) (hB : B.Nonempty) (hG : G ⊆ B)
    {E : ℝ} (hmass : (2 : ℝ)^(-E) * B.card ≤ (G.card : ℝ)) :
    partitionPotential B G q ≤ E := by
  have hBpos : 0 < (B.card : ℝ) := by exact_mod_cast hB.card_pos
  have hpow : 0 < (2 : ℝ)^(-E) := by positivity
  have hSG : (G.card : ℝ) ≤ (saturation B G q).card := by
    exact_mod_cast Finset.card_le_card (subset_saturation B G q hG)
  have hlog := Real.logb_le_logb_of_le (b := 2) (by norm_num)
    (mul_pos hpow hBpos) (hmass.trans hSG)
  rw [Real.logb_mul hpow.ne' hBpos.ne', Real.logb_rpow (by norm_num) (by norm_num)] at hlog
  unfold partitionPotential
  linarith

theorem partitionPotential_mono_of_refines {X Y Z : Type*} [DecidableEq Y] [DecidableEq Z]
    (B G : Finset X) (q : X → Y) (v : X → Z) (hG : G ⊆ B) (hGne : G.Nonempty)
    (h : ∀ x ∈ B, ∀ y ∈ B, v x = v y → q x = q y) :
    partitionPotential B G q ≤ partitionPotential B G v := by
  have hS : 0 < ((saturation B G v).card : ℝ) := by
    exact_mod_cast (hGne.mono (subset_saturation B G v hG)).card_pos
  have hlog := Real.logb_le_logb_of_le (b := 2) (by norm_num) hS
    (show ((saturation B G v).card : ℝ) ≤ (saturation B G q).card by
      exact_mod_cast Finset.card_le_card (saturation_subset_of_refines B G q v hG h))
  unfold partitionPotential
  linarith

/-- Exact regularity splits the full log-count into the hit log-count and a
monotone retention potential. -/
theorem log_count_eq_hit_add_potential {X Y : Type*} [DecidableEq Y]
    (B G : Finset X) (q : X → Y) (hG : G ⊆ B) (hGne : G.Nonempty)
    (hreg : UniformOn B q) :
    Real.logb 2 ((B.image q).card : ℝ) =
      Real.logb 2 ((G.image q).card : ℝ) + partitionPotential B G q := by
  have hSpos : 0 < ((saturation B G q).card : ℝ) := by
    exact_mod_cast (hGne.mono (subset_saturation B G q hG)).card_pos
  have hBpos : 0 < (B.card : ℝ) := by exact_mod_cast (hGne.mono hG).card_pos
  have hNpos : 0 < ((B.image q).card : ℝ) := by
    exact_mod_cast ((hGne.mono hG).image q).card_pos
  have hZpos : 0 < ((G.image q).card : ℝ) := by exact_mod_cast (hGne.image q).card_pos
  have hprod : ((saturation B G q).card : ℝ) * (B.image q).card =
      ((G.image q).card : ℝ) * B.card := by
    exact_mod_cast saturation_card_mul B G q hG hreg
  have hlog := congrArg (Real.logb 2) hprod
  rw [Real.logb_mul hSpos.ne' hNpos.ne', Real.logb_mul hZpos.ne' hBpos.ne'] at hlog
  unfold partitionPotential
  linarith

end Submission.Obl.br3_regular_rounded_affine_bit_capture
