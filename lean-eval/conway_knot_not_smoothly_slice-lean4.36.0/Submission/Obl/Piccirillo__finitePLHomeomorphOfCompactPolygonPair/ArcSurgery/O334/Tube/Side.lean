
import Mathlib
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.ArcSurgery.O334.Basic
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.ArcSurgery.O334.CrosscutCoordinates

noncomputable section


section
section
namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.ArcSurgery.Source.Obl.hs_neat_normal_disk_arc_reduction
open Set Topology Filter
variable {Y : Type*} [TopologicalSpace Y]

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.side_isPreconnected_disk_preimage, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/Tube/Side.lean:27-31, lib 73afa41051ce.
/-- The trace on the disk of a convex subset of `ℂ` is preconnected. -/
theorem side_isPreconnected_disk_preimage {T : Set ℂ} (hT : Convex ℝ T) :
    IsPreconnected ((Subtype.val : Disk → ℂ) ⁻¹' T) := by
  rw [← IsInducing.subtypeVal.isPreconnected_image, Subtype.image_preimage_coe]
  exact ((convex_closedBall (0 : ℂ) 1).inter hT).isPreconnected

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.side_pos_of_pos_of_isPreconnected, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/Tube/Side.lean:33-40, lib 73afa41051ce.
/-- A continuous real function without zeros on a preconnected set has a constant sign. -/
theorem side_pos_of_pos_of_isPreconnected {X : Type*} [TopologicalSpace X] {S : Set X}
    (hS : IsPreconnected S) {h : X → ℝ} (hh : ContinuousOn h S) (hne : ∀ x ∈ S, h x ≠ 0)
    {a b : X} (ha : a ∈ S) (hb : b ∈ S) (hpos : 0 < h a) : 0 < h b := by
  by_contra hcon
  have hb' : h b < 0 := lt_of_le_of_ne (not_lt.mp hcon) (hne b hb)
  obtain ⟨x, hx, hx0⟩ := hS.intermediate_value hb ha hh ⟨hb'.le, hpos.le⟩
  exact hne x hx hx0

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.side_exists_sign_of_halves, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/Tube/Side.lean:42-81, lib 73afa41051ce.
/-- Two pieces on each of which `h` has a constant sign, `h` taking both signs on their union:
up to a global sign, `h` is positive exactly on the first piece. -/
theorem side_exists_sign_of_halves {α : Type*} {S₁ S₂ : Set α} {h : α → ℝ}
    (h₁ : ∀ a ∈ S₁, ∀ b ∈ S₁, 0 < h a → 0 < h b)
    (h₂ : ∀ a ∈ S₂, ∀ b ∈ S₂, 0 < h a → 0 < h b)
    (hne : ∀ w ∈ S₁ ∪ S₂, h w ≠ 0)
    (hpos : ∃ a ∈ S₁ ∪ S₂, 0 < h a) (hneg : ∃ b ∈ S₁ ∪ S₂, h b < 0) :
    ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ ∀ w ∈ S₁ ∪ S₂, (0 < σ * h w ↔ w ∈ S₁) := by
  obtain ⟨a, ha, hapos⟩ := hpos
  obtain ⟨b, hb, hbneg⟩ := hneg
  by_cases haS : a ∈ S₁
  · refine ⟨1, Or.inl rfl, fun w hw => ?_⟩
    rw [one_mul]
    constructor
    · intro hw0
      by_contra hwS
      have hw2 : w ∈ S₂ := hw.resolve_left hwS
      have hb2 : b ∈ S₂ := by
        rcases hb with hb1 | hb2
        · exact absurd (h₁ a haS b hb1 hapos) (not_lt.mpr hbneg.le)
        · exact hb2
      exact absurd (h₂ w hw2 b hb2 hw0) (not_lt.mpr hbneg.le)
    · intro hw1
      exact h₁ a haS w hw1 hapos
  · have ha2 : a ∈ S₂ := ha.resolve_left haS
    refine ⟨-1, Or.inr rfl, fun w hw => ?_⟩
    rw [neg_one_mul, neg_pos]
    constructor
    · intro hw0
      by_contra hwS
      have hw2 : w ∈ S₂ := hw.resolve_left hwS
      exact absurd (h₂ a ha2 w hw2 hapos) (not_lt.mpr hw0.le)
    · intro hw1
      have hb1 : b ∈ S₁ := by
        rcases hb with hb1 | hb2
        · exact hb1
        · exact absurd (h₂ a ha2 b hb2 hapos) (not_lt.mpr hbneg.le)
      rcases lt_or_gt_of_ne (hne w hw) with hlt | hgt
      · exact hlt
      · exact absurd (h₁ w hw1 b hb1 hgt) (not_lt.mpr hbneg.le)

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.side_exists_open_of_isInducing, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/Tube/Side.lean:83-89, lib 73afa41051ce.
/-- An open set of the disk is cut out, on a patch `P`, by an open set of `Y` read through an
inducing map `φ : P → Y`. -/
theorem side_exists_open_of_isInducing {P : Set Disk} {φ : P → Y} (hφ : IsInducing φ)
    {U : Set Disk} (hU : IsOpen U) :
    ∃ W : Set Y, IsOpen W ∧ ∀ (z : Disk) (hz : z ∈ P), (φ ⟨z, hz⟩ ∈ W ↔ z ∈ U) := by
  obtain ⟨W, hW, hWU⟩ := hφ.isOpen_iff.mp (hU.preimage continuous_subtype_val)
  exact ⟨W, hW, fun z hz => Set.ext_iff.mp hWU ⟨z, hz⟩⟩

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.exists_side_normalization, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/Tube/Side.lean:91-154, lib 73afa41051ce.
/-- **Side normalization.** -/
theorem exists_side_normalization {d : C(Disk, Y)} {e : Disk ≃ₜ Disk} {t₀ : unitInterval}
    {P : Set Disk} (hP : IsOpen P) (hP₀ : e (realDiameter t₀) ∈ P)
    (hemb : IsEmbedding (P.domRestrict d)) {f : Y → ℝ} (hf : ContinuousOn (fun z => f (d z)) P)
    (hzero : ∀ z ∈ P, f (d z) = 0 ↔ (e.symm z : ℂ).im = 0)
    (hboth : ∀ W ∈ 𝓝 (d (e (realDiameter t₀))),
      (∃ y ∈ W ∩ d '' P, 0 < f y) ∧ (∃ y ∈ W ∩ d '' P, f y < 0)) :
    ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ ∃ N ∈ 𝓝 (e (realDiameter t₀)), ∀ z ∈ N ∩ P,
      (0 < σ * f (d z) ↔ (e.symm z : ℂ).im < 0) := by
  set c : Disk := realDiameter t₀ with hc_def
  have hQ : IsOpen (e ⁻¹' P) := hP.preimage e.continuous
  obtain ⟨r, hr, hrQ⟩ := Metric.isOpen_iff.mp hQ c hP₀
  set B : Set Disk := Metric.ball c r with hB_def
  set g : Disk → ℝ := fun w => f (d (e w)) with hg_def
  have hg : ContinuousOn g B := hf.comp e.continuous.continuousOn (fun w hw => hrQ hw)
  have hgzero : ∀ w ∈ B, g w = 0 ↔ (w : ℂ).im = 0 := by
    intro w hw
    have := hzero (e w) (hrQ hw)
    rwa [e.symm_apply_apply] at this
  set S₁ : Set Disk :=
    (Subtype.val : Disk → ℂ) ⁻¹' (Metric.ball (c : ℂ) r ∩ {z : ℂ | z.im < 0}) with hS₁_def
  set S₂ : Set Disk :=
    (Subtype.val : Disk → ℂ) ⁻¹' (Metric.ball (c : ℂ) r ∩ {z : ℂ | 0 < z.im}) with hS₂_def
  have hS₁ : IsPreconnected S₁ := side_isPreconnected_disk_preimage
    ((convex_ball _ _).inter (convex_halfSpace_lt Complex.imLm.isLinear 0))
  have hS₂ : IsPreconnected S₂ := side_isPreconnected_disk_preimage
    ((convex_ball _ _).inter (convex_halfSpace_gt Complex.imLm.isLinear 0))
  have hsub₁ : S₁ ⊆ B := fun w hw => hw.1
  have hsub₂ : S₂ ⊆ B := fun w hw => hw.1
  have hne : ∀ w ∈ S₁ ∪ S₂, g w ≠ 0 := by
    rintro w (hw | hw) h0
    · exact hw.2.ne ((hgzero w hw.1).mp h0)
    · exact hw.2.ne' ((hgzero w hw.1).mp h0)
  have h₁ : ∀ a ∈ S₁, ∀ b ∈ S₁, 0 < g a → 0 < g b := fun a ha b hb hpos =>
    side_pos_of_pos_of_isPreconnected hS₁ (hg.mono hsub₁) (fun x hx => hne x (Or.inl hx))
      ha hb hpos
  have h₂ : ∀ a ∈ S₂, ∀ b ∈ S₂, 0 < g a → 0 < g b := fun a ha b hb hpos =>
    side_pos_of_pos_of_isPreconnected hS₂ (hg.mono hsub₂) (fun x hx => hne x (Or.inr hx))
      ha hb hpos
  have hoff : ∀ w ∈ B, g w ≠ 0 → w ∈ S₁ ∪ S₂ := by
    intro w hw hgw
    have him : (w : ℂ).im ≠ 0 := fun h0 => hgw ((hgzero w hw).mpr h0)
    rcases lt_or_gt_of_ne him with hlt | hgt
    · exact Or.inl ⟨hw, hlt⟩
    · exact Or.inr ⟨hw, hgt⟩
  have hBopen : IsOpen (e '' B) := e.isOpenMap _ Metric.isOpen_ball
  obtain ⟨W, hWo, hW⟩ := side_exists_open_of_isInducing hemb.isInducing hBopen
  have hcB : c ∈ B := Metric.mem_ball_self hr
  have hWmem : W ∈ 𝓝 (d (e c)) := hWo.mem_nhds ((hW (e c) hP₀).mpr ⟨c, hcB, rfl⟩)
  obtain ⟨⟨y₁, ⟨hy₁W, z₁, hz₁P, rfl⟩, hy₁pos⟩, ⟨y₂, ⟨hy₂W, z₂, hz₂P, rfl⟩, hy₂neg⟩⟩ :=
    hboth W hWmem
  obtain ⟨w₁, hw₁B, rfl⟩ := (hW z₁ hz₁P).mp hy₁W
  obtain ⟨w₂, hw₂B, rfl⟩ := (hW z₂ hz₂P).mp hy₂W
  obtain ⟨σ, hσ, hσS⟩ := side_exists_sign_of_halves h₁ h₂ hne
    ⟨w₁, hoff w₁ hw₁B hy₁pos.ne', hy₁pos⟩ ⟨w₂, hoff w₂ hw₂B hy₂neg.ne, hy₂neg⟩
  refine ⟨σ, hσ, e '' B, hBopen.mem_nhds ⟨c, hcB, rfl⟩, ?_⟩
  rintro z ⟨⟨w, hwB, rfl⟩, -⟩
  rw [e.symm_apply_apply]
  by_cases him : (w : ℂ).im = 0
  · have hw0 : g w = 0 := (hgzero w hwB).mpr him
    have hw0' : f (d (e w)) = 0 := hw0
    rw [hw0', mul_zero, him]
  · have hw : w ∈ S₁ ∪ S₂ := hoff w hwB (fun h0 => him ((hgzero w hwB).mp h0))
    exact (hσS w hw).trans ⟨fun h => h.2, fun h => ⟨hwB, h⟩⟩

end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.ArcSurgery.Source.Obl.hs_neat_normal_disk_arc_reduction
end
end

end
