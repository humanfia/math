
import Mathlib
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.ArcSurgery.O334.ArcData
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.ArcSurgery.O334.Basic
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.ArcSurgery.O334.Candidates
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.ArcSurgery.O334.Immersion
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.ArcSurgery.O334.RoundModel
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.ArcSurgery.O334.SY.Exchange
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.ArcSurgery.O334.TubeData

noncomputable section

open _root_.Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.SmoothDisk.Source.Obl


section
namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.ArcSurgery.Source.Obl.hs_neat_normal_disk_arc_reduction
open Set Topology
variable {Y : Type*} [TopologicalSpace Y] [T2Space Y]
variable {q : Y → E} {ρ : E → ℝ} {d : C(Disk, Y)} {ad : ArcData d}
section TubeFacts
variable (T : TubeData q ρ d ad)

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.syT_mem_target_iff, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/SY/Seam.lean:27-28, lib 73afa41051ce.
theorem syT_mem_target_iff (z : Disk) : d z ∈ T.τ.target ↔ z ∈ T.Nα ∪ T.Nβ :=
  Set.ext_iff.mp T.preimage_eq z

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.syT_not_mem_Nα, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/SY/Seam.lean:30-32, lib 73afa41051ce.
theorem syT_not_mem_Nα {z : Disk} (hz : 0 ≤ (ad.eβ.symm z : ℂ).im) : z ∉ T.Nα := by
  have h := T.Nα_D₃ _ hz
  rwa [Homeomorph.apply_symm_apply] at h

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.syT_not_mem_Nβ, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/SY/Seam.lean:34-36, lib 73afa41051ce.
theorem syT_not_mem_Nβ {z : Disk} (hz : (ad.eα.symm z : ℂ).im ≤ 0) : z ∉ T.Nβ := by
  have h := T.Nβ_D₁ _ hz
  rwa [Homeomorph.apply_symm_apply] at h

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.syT_symm_apply, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/SY/Seam.lean:38-39, lib 73afa41051ce.
theorem syT_symm_apply {p : ℝ × ℝ × ℝ} (hp : p ∈ tubeBox T.L T.r) : T.τ.symm (T.τ p) = p :=
  T.τ.left_inv (by rw [T.source_eq]; exact hp)

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.syT_mem_target_of_mem, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/SY/Seam.lean:41-43, lib 73afa41051ce.
theorem syT_mem_target_of_mem {p : ℝ × ℝ × ℝ} (hp : p ∈ tubeBox T.L T.r) :
    T.τ p ∈ T.τ.target :=
  T.τ.map_source (by rw [T.source_eq]; exact hp)

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.syT_mem_tubeBox_symm, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/SY/Seam.lean:45-46, lib 73afa41051ce.
theorem syT_mem_tubeBox_symm {y : Y} (hy : y ∈ T.τ.target) : T.τ.symm y ∈ tubeBox T.L T.r := by
  rw [← T.source_eq]; exact T.τ.map_target hy

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.syT_mem_tubeBox_mk, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/SY/Seam.lean:48-52, lib 73afa41051ce.
theorem syT_mem_tubeBox_mk {a : ℝ} {p₀ : ℝ × ℝ} (ha0 : 0 ≤ a) (haL : a ≤ T.L)
    (h1 : |p₀.1| < T.r) (h2 : |p₀.2| < T.r) : (a, p₀) ∈ tubeBox T.L T.r := by
  have hr := T.r_pos
  exact ⟨⟨show -T.r < a by linarith, show a < T.L + T.r by linarith⟩, abs_lt.mp h1,
    abs_lt.mp h2⟩

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.syT_b_nonpos_iff, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/SY/Seam.lean:54-56, lib 73afa41051ce.
theorem syT_b_nonpos_iff {z : Disk} (hz : z ∈ T.Nα) :
    (T.τ.symm (d z)).2.1 ≤ 0 ↔ 0 ≤ (ad.eα.symm z : ℂ).im :=
  not_lt.symm.trans ((not_congr (T.sheet_α z hz).2.1).trans not_lt)

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.syT_b_nonneg_iff, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/SY/Seam.lean:58-69, lib 73afa41051ce.
theorem syT_b_nonneg_iff {z : Disk} (hz : z ∈ T.Nα) :
    0 ≤ (T.τ.symm (d z)).2.1 ↔ (ad.eα.symm z : ℂ).im ≤ 0 := by
  obtain ⟨-, h1, h2⟩ := T.sheet_α z hz
  constructor
  · intro h
    rcases h.lt_or_eq with h | h
    · exact (h1.mp h).le
    · exact (h2.mp h.symm).le
  · intro h
    rcases h.lt_or_eq with h | h
    · exact (h1.mpr h).le
    · exact (h2.mpr h).ge

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.syT_b_neg_iff, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/SY/Seam.lean:71-73, lib 73afa41051ce.
theorem syT_b_neg_iff {z : Disk} (hz : z ∈ T.Nα) :
    (T.τ.symm (d z)).2.1 < 0 ↔ 0 < (ad.eα.symm z : ℂ).im :=
  not_le.symm.trans ((not_congr (syT_b_nonneg_iff T hz)).trans not_le)

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.syT_c_nonpos_iff, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/SY/Seam.lean:75-77, lib 73afa41051ce.
theorem syT_c_nonpos_iff {z : Disk} (hz : z ∈ T.Nβ) :
    (T.τ.symm (d z)).2.2 ≤ 0 ↔ (ad.eβ.symm z : ℂ).im ≤ 0 :=
  not_lt.symm.trans ((not_congr (T.sheet_β z hz).2.1).trans not_lt)

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.syT_c_nonneg_iff, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/SY/Seam.lean:79-90, lib 73afa41051ce.
theorem syT_c_nonneg_iff {z : Disk} (hz : z ∈ T.Nβ) :
    0 ≤ (T.τ.symm (d z)).2.2 ↔ 0 ≤ (ad.eβ.symm z : ℂ).im := by
  obtain ⟨-, h1, h2⟩ := T.sheet_β z hz
  constructor
  · intro h
    rcases h.lt_or_eq with h | h
    · exact (h1.mp h).le
    · exact (h2.mp h.symm).ge
  · intro h
    rcases h.lt_or_eq with h | h
    · exact (h1.mpr h).le
    · exact (h2.mpr h.symm).ge

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.syT_c_neg_iff, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/SY/Seam.lean:92-94, lib 73afa41051ce.
theorem syT_c_neg_iff {z : Disk} (hz : z ∈ T.Nβ) :
    (T.τ.symm (d z)).2.2 < 0 ↔ (ad.eβ.symm z : ℂ).im < 0 :=
  not_le.symm.trans ((not_congr (syT_c_nonneg_iff T hz)).trans not_le)

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.sy_range_α_subset_Nα, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/SY/Seam.lean:96-98, lib 73afa41051ce.
theorem sy_range_α_subset_Nα : range ad.α ⊆ T.Nα := by
  rintro _ ⟨t, rfl⟩
  exact T.α_mem t

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.sy_range_β_subset_Nβ, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/SY/Seam.lean:100-102, lib 73afa41051ce.
theorem sy_range_β_subset_Nβ : range ad.β ⊆ T.Nβ := by
  rintro _ ⟨t, rfl⟩
  exact T.β_mem t

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.sy_e0Y_of_Nα, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/SY/Seam.lean:104-111, lib 73afa41051ce.
/-- On the `α`-sheet off the open side `D₁°`, candidate `Y` is `d` itself. -/
theorem sy_e0Y_of_Nα {z : Disk} (hz : z ∈ T.Nα) (him : 0 ≤ (ad.eα.symm z : ℂ).im) :
    e0Y ad z = d z := by
  rw [sy_e0Y_eq]
  rcases him.lt_or_eq with h | h
  · rw [yExch_of_mem_yD₂ ad ⟨h, not_le.mp (fun h' => syT_not_mem_Nα T h' hz)⟩]
  · obtain ⟨t, rfl⟩ := (sy_mem_range_α_iff ad z).mpr h.symm
    rw [yExch_α, ad.d_αβ]

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.sy_e0Y_of_Nβ, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/SY/Seam.lean:113-120, lib 73afa41051ce.
/-- On the `β`-sheet off the open side `D₃°`, candidate `Y` is `d` itself. -/
theorem sy_e0Y_of_Nβ {z : Disk} (hz : z ∈ T.Nβ) (him : (ad.eβ.symm z : ℂ).im ≤ 0) :
    e0Y ad z = d z := by
  rw [sy_e0Y_eq]
  rcases him.lt_or_eq with h | h
  · rw [yExch_of_mem_yD₂ ad ⟨not_le.mp (fun h' => syT_not_mem_Nβ T h' hz), h⟩]
  · obtain ⟨t, rfl⟩ := (sy_mem_range_β_iff ad z).mpr h
    rw [yExch_β, ad.d_αβ]

end TubeFacts
end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.ArcSurgery.Source.Obl.hs_neat_normal_disk_arc_reduction
end

section
namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.ArcSurgery.Source.Obl.hs_neat_normal_disk_arc_reduction
open Set Topology
variable {Y : Type*} [TopologicalSpace Y] [T2Space Y]
variable {q : Y → E} {ρ : E → ℝ} {d : C(Disk, Y)} {ad : ArcData d}

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.ySeamA, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/SY/Seam.lean:124-125, lib 73afa41051ce.
/-- Parameters near `α` in candidate `Y` (same set as `seamα`). -/
def ySeamA (ad : ArcData d) (T : TubeData q ρ d ad) : Set Disk := yD₁ ad ∪ T.Nα

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.ySeamB, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/SY/Seam.lean:127-128, lib 73afa41051ce.
/-- Parameters near `β` in candidate `Y`. -/
def ySeamB (ad : ArcData d) (T : TubeData q ρ d ad) : Set Disk := yD₃ ad ∪ T.Nβ

end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.ArcSurgery.Source.Obl.hs_neat_normal_disk_arc_reduction
end

section
namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.ArcSurgery.Source.Obl.hs_neat_normal_disk_arc_reduction
open Set Topology
variable {Y : Type*} [TopologicalSpace Y] [T2Space Y]
variable {q : Y → E} {ρ : E → ℝ} {d : C(Disk, Y)} {ad : ArcData d}
section Seam
variable (T : TubeData q ρ d ad)

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.isOpen_ySeamA, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/SY/Seam.lean:134-134, lib 73afa41051ce.
theorem isOpen_ySeamA : IsOpen (ySeamA ad T) := (isOpen_yD₁ ad).union T.isOpen_Nα

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.isOpen_ySeamB, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/SY/Seam.lean:136-136, lib 73afa41051ce.
theorem isOpen_ySeamB : IsOpen (ySeamB ad T) := (isOpen_yD₃ ad).union T.isOpen_Nβ

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.disjoint_ySeam, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/SY/Seam.lean:138-146, lib 73afa41051ce.
theorem disjoint_ySeam : Disjoint (ySeamA ad T) (ySeamB ad T) := by
  rw [Set.disjoint_left]
  rintro z (h₁ | hα) (h₃ | hβ)
  · rw [mem_yD₁] at h₁
    rw [mem_yD₃] at h₃
    exact absurd (sy_eα_symm_im_pos ad h₃.le) (not_lt.mpr h₁.le)
  · exact syT_not_mem_Nβ T ((mem_yD₁ ad z).mp h₁).le hβ
  · exact syT_not_mem_Nα T ((mem_yD₃ ad z).mp h₃).le hα
  · exact Set.disjoint_left.mp T.disjoint_N hα hβ

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.sy_yExch_mem_N, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/SY/Seam.lean:148-151, lib 73afa41051ce.
theorem sy_yExch_mem_N {z : Disk} (hz : e0Y ad z ∈ T.τ.target) :
    yExch ad z ∈ T.Nα ∪ T.Nβ := by
  rw [sy_e0Y_eq, syT_mem_target_iff] at hz
  exact hz

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.sy_mem_seam, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/SY/Seam.lean:153-165, lib 73afa41051ce.
/-- The seam lies in the two open pieces. -/
theorem sy_mem_seam {z : Disk} (hz : e0Y ad z ∈ T.τ.target) :
    z ∈ ySeamA ad T ∪ ySeamB ad T := by
  rcases sy_mem_pieces ad z with h | h | h | h | h
  · exact Or.inl (Or.inl h)
  · exact Or.inl (Or.inr (sy_range_α_subset_Nα T h))
  · have hN := sy_yExch_mem_N T hz
    rw [yExch_of_mem_yD₂ ad h] at hN
    rcases hN with hα | hβ
    · exact Or.inl (Or.inr hα)
    · exact Or.inr (Or.inr hβ)
  · exact Or.inr (Or.inr (sy_range_β_subset_Nβ T h))
  · exact Or.inr (Or.inl h)

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.sy_αβ_target, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/SY/Seam.lean:167-175, lib 73afa41051ce.
/-- The arcs `α` and `β` lie in the seam. -/
theorem sy_αβ_target {z : Disk} (hz : z ∈ range ad.α ∪ range ad.β) :
    e0Y ad z ∈ T.τ.target := by
  rw [sy_e0Y_eq, syT_mem_target_iff]
  rcases hz with ⟨t, rfl⟩ | ⟨t, rfl⟩
  · rw [yExch_α]
    exact Or.inr (T.β_mem t)
  · rw [yExch_β]
    exact Or.inl (T.α_mem t)

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.sy_onCorner_A, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/SY/Seam.lean:177-193, lib 73afa41051ce.
theorem sy_onCorner_A {z : Disk} (hz : z ∈ ySeamA ad T) : OnCorner T (-1) 1 (e0Y ad z) := by
  intro ht
  by_cases h₁ : z ∈ yD₁ ad
  · have hlt := (mem_yD₁ ad z).mp h₁
    have hpos : 0 < (ad.eβ.symm (yExch ad z) : ℂ).im := by
      rw [eβ_symm_yExch_im ad hlt.le]; linarith
    have hβ : yExch ad z ∈ T.Nβ :=
      (sy_yExch_mem_N T ht).resolve_left (syT_not_mem_Nα T hpos.le)
    obtain ⟨hb, hc, -⟩ := T.sheet_β _ hβ
    rw [sy_e0Y_eq]
    exact ⟨Or.inr ⟨hb, by rw [one_mul]; exact (hc.mpr hpos).le⟩, T.height _ (Or.inr hβ)⟩
  · have hα : z ∈ T.Nα := Or.resolve_left hz h₁
    have him : 0 ≤ (ad.eα.symm z : ℂ).im := not_lt.mp (fun h => h₁ ((mem_yD₁ ad z).mpr h))
    rw [sy_e0Y_of_Nα T hα him]
    obtain ⟨hc, -, -⟩ := T.sheet_α _ hα
    exact ⟨Or.inl ⟨hc, by rw [neg_one_mul, neg_nonneg]; exact (syT_b_nonpos_iff T hα).mpr him⟩,
      T.height _ (Or.inl hα)⟩

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.sy_onCorner_B, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/SY/Seam.lean:195-211, lib 73afa41051ce.
theorem sy_onCorner_B {z : Disk} (hz : z ∈ ySeamB ad T) : OnCorner T 1 (-1) (e0Y ad z) := by
  intro ht
  by_cases h₃ : z ∈ yD₃ ad
  · have hlt := (mem_yD₃ ad z).mp h₃
    have hneg : (ad.eα.symm (yExch ad z) : ℂ).im < 0 := by
      rw [eα_symm_yExch_im ad hlt.le]; linarith
    have hα : yExch ad z ∈ T.Nα :=
      (sy_yExch_mem_N T ht).resolve_right (syT_not_mem_Nβ T hneg.le)
    obtain ⟨hc, hb, -⟩ := T.sheet_α _ hα
    rw [sy_e0Y_eq]
    exact ⟨Or.inl ⟨hc, by rw [one_mul]; exact (hb.mpr hneg).le⟩, T.height _ (Or.inl hα)⟩
  · have hβ : z ∈ T.Nβ := Or.resolve_left hz h₃
    have him : (ad.eβ.symm z : ℂ).im ≤ 0 := not_lt.mp (fun h => h₃ ((mem_yD₃ ad z).mpr h))
    rw [sy_e0Y_of_Nβ T hβ him]
    obtain ⟨hb, -, -⟩ := T.sheet_β _ hβ
    exact ⟨Or.inr ⟨hb, by rw [neg_one_mul, neg_nonneg]; exact (syT_c_nonpos_iff T hβ).mpr him⟩,
      T.height _ (Or.inr hβ)⟩

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.sy_seamA_cases, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/SY/Seam.lean:213-235, lib 73afa41051ce.
/-- On the seam near `α`, the image of a parameter is either on the `D₂`-half of the
`α`-sheet (strictly, `b < 0`) or on the `β`-sheet. -/
theorem sy_seamA_cases {z : Disk} (hz : z ∈ ySeamA ad T) (ht : e0Y ad z ∈ T.τ.target) :
    (yExch ad z ∈ T.Nα ∧ (T.τ.symm (d (yExch ad z))).2.1 < 0) ∨ yExch ad z ∈ T.Nβ := by
  rcases sy_yExch_mem_N T ht with hα | hβ
  · refine Or.inl ⟨hα, (syT_b_neg_iff T hα).mpr ?_⟩
    by_cases h₁ : z ∈ yD₁ ad
    · exfalso
      have hlt := (mem_yD₁ ad z).mp h₁
      apply syT_not_mem_Nα T _ hα
      rw [eβ_symm_yExch_im ad hlt.le]
      linarith
    · have hzα : z ∈ T.Nα := Or.resolve_left hz h₁
      have him : 0 ≤ (ad.eα.symm z : ℂ).im :=
        not_lt.mp (fun h => h₁ ((mem_yD₁ ad z).mpr h))
      rcases him.lt_or_eq with h | h
      · rw [yExch_of_mem_yD₂ ad ⟨h, not_le.mp (fun h' => syT_not_mem_Nα T h' hzα)⟩]
        exact h
      · exfalso
        obtain ⟨t, rfl⟩ := (sy_mem_range_α_iff ad z).mpr h.symm
        rw [yExch_α] at hα
        exact Set.disjoint_left.mp T.disjoint_N hα (T.β_mem t)
  · exact Or.inr hβ

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.sy_seamB_cases, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/SY/Seam.lean:237-257, lib 73afa41051ce.
theorem sy_seamB_cases {z : Disk} (hz : z ∈ ySeamB ad T) (ht : e0Y ad z ∈ T.τ.target) :
    (yExch ad z ∈ T.Nβ ∧ (T.τ.symm (d (yExch ad z))).2.2 < 0) ∨ yExch ad z ∈ T.Nα := by
  rcases sy_yExch_mem_N T ht with hα | hβ
  · exact Or.inr hα
  · refine Or.inl ⟨hβ, (syT_c_neg_iff T hβ).mpr ?_⟩
    by_cases h₃ : z ∈ yD₃ ad
    · exfalso
      have hlt := (mem_yD₃ ad z).mp h₃
      apply syT_not_mem_Nβ T _ hβ
      rw [eα_symm_yExch_im ad hlt.le]
      linarith
    · have hzβ : z ∈ T.Nβ := Or.resolve_left hz h₃
      have him : (ad.eβ.symm z : ℂ).im ≤ 0 :=
        not_lt.mp (fun h => h₃ ((mem_yD₃ ad z).mpr h))
      rcases him.lt_or_eq with h | h
      · rw [yExch_of_mem_yD₂ ad ⟨not_le.mp (fun h' => syT_not_mem_Nβ T h' hzβ), h⟩]
        exact h
      · exfalso
        obtain ⟨t, rfl⟩ := (sy_mem_range_β_iff ad z).mpr h
        rw [yExch_β] at hβ
        exact Set.disjoint_left.mp T.disjoint_N (T.α_mem t) hβ

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.sy_e0Y_injOn_A, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/SY/Seam.lean:259-274, lib 73afa41051ce.
theorem sy_e0Y_injOn_A : InjOn (e0Y ad) (ySeamA ad T ∩ e0Y ad ⁻¹' T.τ.target) := by
  rintro z ⟨hzA, hzt⟩ w ⟨hwA, hwt⟩ h
  rw [sy_e0Y_eq, sy_e0Y_eq] at h
  apply yExch_injective ad
  rcases sy_seamA_cases T hzA hzt with ⟨hzα, hzb⟩ | hzβ <;>
    rcases sy_seamA_cases T hwA hwt with ⟨hwα, hwb⟩ | hwβ
  · exact T.injOn_α hzα hwα h
  · exfalso
    have h0 := (T.sheet_β _ hwβ).1
    rw [← h] at h0
    linarith
  · exfalso
    have h0 := (T.sheet_β _ hzβ).1
    rw [h] at h0
    linarith
  · exact T.injOn_β hzβ hwβ h

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.sy_e0Y_injOn_B, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/SY/Seam.lean:276-291, lib 73afa41051ce.
theorem sy_e0Y_injOn_B : InjOn (e0Y ad) (ySeamB ad T ∩ e0Y ad ⁻¹' T.τ.target) := by
  rintro z ⟨hzB, hzt⟩ w ⟨hwB, hwt⟩ h
  rw [sy_e0Y_eq, sy_e0Y_eq] at h
  apply yExch_injective ad
  rcases sy_seamB_cases T hzB hzt with ⟨hzβ, hzc⟩ | hzα <;>
    rcases sy_seamB_cases T hwB hwt with ⟨hwβ, hwc⟩ | hwα
  · exact T.injOn_β hzβ hwβ h
  · exfalso
    have h0 := (T.sheet_α _ hwα).1
    rw [← h] at h0
    linarith
  · exfalso
    have h0 := (T.sheet_α _ hzα).1
    rw [h] at h0
    linarith
  · exact T.injOn_α hzα hwα h

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.sy_fill_A, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/SY/Seam.lean:293-313, lib 73afa41051ce.
/-- Every corner point near `α` is the image of a parameter of `ySeamA`. -/
theorem sy_fill_A {p : ℝ × ℝ × ℝ} (hp : p ∈ tubeBox T.L T.r) (hc : p.2 ∈ corner (-1) 1)
    (ha0 : 0 ≤ p.1) (haL : p.1 ≤ T.L) : ∃ u ∈ ySeamA ad T, e0Y ad u = T.τ p := by
  rcases hc with ⟨hc0, hb⟩ | ⟨hb0, hc⟩
  · obtain ⟨w, hw, hdw⟩ := T.fill_α p hp hc0 ha0 haL
    have hb' : (T.τ.symm (d w)).2.1 ≤ 0 := by
      rw [hdw, syT_symm_apply T hp]; linarith
    refine ⟨w, Or.inr hw, ?_⟩
    rw [sy_e0Y_of_Nα T hw ((syT_b_nonpos_iff T hw).mp hb'), hdw]
  · obtain ⟨w, hw, hdw⟩ := T.fill_β p hp hb0 ha0 haL
    have hc' : 0 ≤ (T.τ.symm (d w)).2.2 := by
      rw [hdw, syT_symm_apply T hp]; linarith
    have him : 0 ≤ (ad.eβ.symm w : ℂ).im := (syT_c_nonneg_iff T hw).mp hc'
    refine ⟨yExch ad w, ?_, by rw [sy_e0Y_eq, yExch_yExch, hdw]⟩
    have h := eα_symm_yExch_im ad him
    rcases him.lt_or_eq with h' | h'
    · refine Or.inl ?_
      show (ad.eα.symm (yExch ad w) : ℂ).im < 0
      rw [h]; linarith
    · refine Or.inr (sy_range_α_subset_Nα T ?_)
      rw [sy_mem_range_α_iff, h, ← h', neg_zero]

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.sy_fill_B, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/SY/Seam.lean:315-335, lib 73afa41051ce.
/-- Every corner point near `β` is the image of a parameter of `ySeamB`. -/
theorem sy_fill_B {p : ℝ × ℝ × ℝ} (hp : p ∈ tubeBox T.L T.r) (hc : p.2 ∈ corner 1 (-1))
    (ha0 : 0 ≤ p.1) (haL : p.1 ≤ T.L) : ∃ u ∈ ySeamB ad T, e0Y ad u = T.τ p := by
  rcases hc with ⟨hc0, hb⟩ | ⟨hb0, hc⟩
  · obtain ⟨w, hw, hdw⟩ := T.fill_α p hp hc0 ha0 haL
    have hb' : 0 ≤ (T.τ.symm (d w)).2.1 := by
      rw [hdw, syT_symm_apply T hp]; linarith
    have him : (ad.eα.symm w : ℂ).im ≤ 0 := (syT_b_nonneg_iff T hw).mp hb'
    refine ⟨yExch ad w, ?_, by rw [sy_e0Y_eq, yExch_yExch, hdw]⟩
    have h := eβ_symm_yExch_im ad him
    rcases him.lt_or_eq with h' | h'
    · refine Or.inl ?_
      show 0 < (ad.eβ.symm (yExch ad w) : ℂ).im
      rw [h]; linarith
    · refine Or.inr (sy_range_β_subset_Nβ T ?_)
      rw [sy_mem_range_β_iff, h, h', neg_zero]
  · obtain ⟨w, hw, hdw⟩ := T.fill_β p hp hb0 ha0 haL
    have hc' : (T.τ.symm (d w)).2.2 ≤ 0 := by
      rw [hdw, syT_symm_apply T hp]; linarith
    refine ⟨w, Or.inr hw, ?_⟩
    rw [sy_e0Y_of_Nβ T hw ((syT_c_nonpos_iff T hw).mp hc'), hdw]

end Seam
end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.ArcSurgery.Source.Obl.hs_neat_normal_disk_arc_reduction
end

section
namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.ArcSurgery.Source.Obl.hs_neat_normal_disk_arc_reduction
open Set Topology
variable {Y : Type*} [TopologicalSpace Y] [T2Space Y]
variable {q : Y → E} {ρ : E → ℝ} {d : C(Disk, Y)} {ad : ArcData d}
section Round
variable (T : TubeData q ρ d ad)

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.yK, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/SY/Seam.lean:345-347, lib 73afa41051ce.
/-- The compact part of the box where rounding may move points. -/
def yK (T : TubeData q ρ d ad) (ε : ℝ) : Set (ℝ × ℝ × ℝ) :=
  Icc 0 T.L ×ˢ (Icc (-(2 * ε)) (2 * ε) ×ˢ Icc (-(2 * ε)) (2 * ε))

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.isCompact_yK, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/SY/Seam.lean:349-350, lib 73afa41051ce.
theorem isCompact_yK (ε : ℝ) : IsCompact (yK T ε) :=
  isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.yK_subset, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/SY/Seam.lean:352-356, lib 73afa41051ce.
theorem yK_subset {ε : ℝ} (hε : 0 < ε) (hεr : 4 * ε < T.r) : yK T ε ⊆ tubeBox T.L T.r := by
  intro p hp
  obtain ⟨⟨ha0, haL⟩, ⟨hb0, hb1⟩, hc0, hc1⟩ := hp
  have hr := T.r_pos
  exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, by linarith, by linarith⟩

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.sy_image_K_subset, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/SY/Seam.lean:358-361, lib 73afa41051ce.
theorem sy_image_K_subset {ε : ℝ} (hε : 0 < ε) (hεr : 4 * ε < T.r) :
    T.τ '' yK T ε ⊆ T.τ.target := by
  rintro _ ⟨p, hp, rfl⟩
  exact syT_mem_target_of_mem T (yK_subset T hε hεr hp)

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.sy_isClosed_image_K, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/SY/Seam.lean:363-366, lib 73afa41051ce.
theorem sy_isClosed_image_K {ε : ℝ} (hε : 0 < ε) (hεr : 4 * ε < T.r) :
    IsClosed (T.τ '' yK T ε) :=
  ((isCompact_yK T ε).image_of_continuousOn
    (T.τ.continuousOn.mono (by rw [T.source_eq]; exact yK_subset T hε hεr))).isClosed

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.sy_tubeRound_of_not_mem, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/SY/Seam.lean:368-371, lib 73afa41051ce.
theorem sy_tubeRound_of_not_mem (ε s₁ s₂ : ℝ) {y : Y} (hy : y ∉ T.τ.target) :
    tubeRound T ε s₁ s₂ y = y := by
  unfold tubeRound
  exact ite_eq_right hy

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.sy_tubeRound_far, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/SY/Seam.lean:373-384, lib 73afa41051ce.
theorem sy_tubeRound_far {ε s₁ s₂ : ℝ} (hε : 0 < ε) (hs₁ : s₁ * s₁ = 1) (hs₂ : s₂ * s₂ = 1)
    {y : Y} (hy : OnCorner T s₁ s₂ y) (hK : y ∉ T.τ '' yK T ε) :
    tubeRound T ε s₁ s₂ y = y := by
  apply tubeRound_eq_self T hε hs₁ hs₂ hy
  intro ht
  obtain ⟨-, ha0, haL⟩ := hy ht
  by_contra hlt
  rw [not_le] at hlt
  apply hK
  refine ⟨T.τ.symm y, ⟨⟨ha0, haL⟩, abs_le.mp ?_, abs_le.mp ?_⟩, T.τ.right_inv ht⟩
  · exact ((le_max_left _ _).trans_lt hlt).le
  · exact ((le_max_right _ _).trans_lt hlt).le

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.sy_roundCorner_sign, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/SY/Seam.lean:386-408, lib 73afa41051ce.
/-- Rounded corner points lie in the closed quadrant of the corner, off its edge. -/
theorem sy_roundCorner_sign {ε s₁ s₂ : ℝ} (hε : 0 < ε) (hs₁ : s₁ * s₁ = 1)
    (hs₂ : s₂ * s₂ = 1) {p : ℝ × ℝ} (hp : p ∈ corner s₁ s₂) :
    0 ≤ s₁ * (roundCorner ε s₁ s₂ p).1 ∧ 0 ≤ s₂ * (roundCorner ε s₁ s₂ p).2 ∧
      0 < s₁ * (roundCorner ε s₁ s₂ p).1 + s₂ * (roundCorner ε s₁ s₂ p).2 := by
  by_cases hfar : 2 * ε ≤ max |p.1| |p.2|
  · rw [roundCorner_eq_self hε hs₁ hs₂ hp hfar]
    rcases hp with ⟨h2, h1⟩ | ⟨h1, h2⟩
    · rw [h2, abs_zero, max_eq_left (abs_nonneg _)] at hfar
      have hp1 : p.1 ≠ 0 := fun h => by rw [h, abs_zero] at hfar; linarith
      have hs : s₁ ≠ 0 := fun h => by rw [h, zero_mul] at hs₁; exact zero_ne_one hs₁
      have hpos : 0 < s₁ * p.1 := lt_of_le_of_ne h1 (Ne.symm (mul_ne_zero hs hp1))
      rw [h2, mul_zero, add_zero]
      exact ⟨h1, le_refl 0, hpos⟩
    · rw [h1, abs_zero, max_eq_right (abs_nonneg _)] at hfar
      have hp2 : p.2 ≠ 0 := fun h => by rw [h, abs_zero] at hfar; linarith
      have hs : s₂ ≠ 0 := fun h => by rw [h, zero_mul] at hs₂; exact zero_ne_one hs₂
      have hpos : 0 < s₂ * p.2 := lt_of_le_of_ne h2 (Ne.symm (mul_ne_zero hs hp2))
      rw [h1, mul_zero, zero_add]
      exact ⟨le_refl 0, h2, hpos⟩
  · rw [not_le] at hfar
    obtain ⟨h1, h2⟩ := roundCorner_quadrant hε hs₁ hs₂ hp hfar
    exact ⟨h1.le, h2.le, add_pos h1 h2⟩

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.sy_target_of_round, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/SY/Seam.lean:410-415, lib 73afa41051ce.
/-- A parameter mapped by the rounding into the tube was mapped into the tube before. -/
theorem sy_target_of_round {ε s₁ s₂ : ℝ} {y : Y}
    (h : tubeRound T ε s₁ s₂ y ∈ T.τ.target) : y ∈ T.τ.target := by
  by_contra hy
  rw [sy_tubeRound_of_not_mem T _ _ _ hy] at h
  exact hy h

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.sy_injOn_round, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/SY/Seam.lean:417-431, lib 73afa41051ce.
/-- Rounding is injective on a seam piece where the unrounded map is. -/
theorem sy_injOn_round {ε s₁ s₂ : ℝ} (hε : 0 < ε) (hεr : 4 * ε < T.r) (hs₁ : s₁ * s₁ = 1)
    (hs₂ : s₂ * s₂ = 1) {f F : Disk → Y} {S : Set Disk}
    (hF : ∀ u ∈ S, F u = tubeRound T ε s₁ s₂ (f u)) (hc : ∀ u ∈ S, OnCorner T s₁ s₂ (f u))
    (hinj : InjOn f (S ∩ f ⁻¹' T.τ.target)) : InjOn F (S ∩ f ⁻¹' T.τ.target) := by
  rintro z ⟨hzS, hzt⟩ w ⟨hwS, hwt⟩ h
  obtain ⟨-, -, -, hz⟩ := tubeRound_of_mem T hε hεr hs₁ hs₂ hzt (hc z hzS)
  obtain ⟨-, -, -, hw⟩ := tubeRound_of_mem T hε hεr hs₁ hs₂ hwt (hc w hwS)
  rw [hF z hzS, hF w hwS] at h
  have h' := congrArg T.τ.symm h
  rw [hz, hw, Prod.mk.injEq] at h'
  have h2 := roundCorner_injOn hε hs₁ hs₂ (hc z hzS hzt).1 (hc w hwS hwt).1 h'.2
  have hsym : T.τ.symm (f z) = T.τ.symm (f w) := Prod.ext h'.1 h2
  apply hinj ⟨hzS, hzt⟩ ⟨hwS, hwt⟩
  rw [← T.τ.right_inv hzt, hsym, T.τ.right_inv hwt]

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.sy_level_tubeRound, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/SY/Seam.lean:433-441, lib 73afa41051ce.
theorem sy_level_tubeRound {ε s₁ s₂ : ℝ} (hε : 0 < ε) (hεr : 4 * ε < T.r)
    (hs₁ : s₁ * s₁ = 1) (hs₂ : s₂ * s₂ = 1) {y : Y} (hc : OnCorner T s₁ s₂ y) :
    ρ (q (tubeRound T ε s₁ s₂ y)) = 0 ↔ ρ (q y) = 0 := by
  by_cases hy : y ∈ T.τ.target
  · obtain ⟨hbox, heq, -, -⟩ := tubeRound_of_mem T hε hεr hs₁ hs₂ hy hc
    have h2 := T.level _ (syT_mem_tubeBox_symm T hy)
    rw [T.τ.right_inv hy] at h2
    rw [heq, T.level _ hbox, h2]
  · rw [sy_tubeRound_of_not_mem T _ _ _ hy]

end Round
end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.ArcSurgery.Source.Obl.hs_neat_normal_disk_arc_reduction
end

section
namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.ArcSurgery.Source.Obl.hs_neat_normal_disk_arc_reduction
open Set Topology
variable {Y : Type*} [TopologicalSpace Y] [T2Space Y]
variable {q : Y → E} {ρ : E → ℝ} {d : C(Disk, Y)} {ad : ArcData d}

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.eYAux, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/SY/Seam.lean:447-451, lib 73afa41051ce.
/-- Candidate `Y`, rounded, as a function (the same function as `eYFun`). -/
noncomputable def eYAux (ad : ArcData d) (T : TubeData q ρ d ad) (ε : ℝ) (z : Disk) : Y := by
  classical
  exact if z ∈ ySeamA ad T then tubeRound T ε (-1) 1 (e0Y ad z)
    else tubeRound T ε 1 (-1) (e0Y ad z)

end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.ArcSurgery.Source.Obl.hs_neat_normal_disk_arc_reduction
end

section
namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.ArcSurgery.Source.Obl.hs_neat_normal_disk_arc_reduction
open Set Topology
variable {Y : Type*} [TopologicalSpace Y] [T2Space Y]
variable {q : Y → E} {ρ : E → ℝ} {d : C(Disk, Y)} {ad : ArcData d}
section EY
variable (T : TubeData q ρ d ad) {ε : ℝ}

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.eYAux_of_A, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/SY/Seam.lean:457-460, lib 73afa41051ce.
theorem eYAux_of_A {z : Disk} (hz : z ∈ ySeamA ad T) :
    eYAux ad T ε z = tubeRound T ε (-1) 1 (e0Y ad z) := by
  unfold eYAux
  exact ite_eq_left hz

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.eYAux_of_not_A, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/SY/Seam.lean:462-465, lib 73afa41051ce.
theorem eYAux_of_not_A {z : Disk} (hz : z ∉ ySeamA ad T) :
    eYAux ad T ε z = tubeRound T ε 1 (-1) (e0Y ad z) := by
  unfold eYAux
  exact ite_eq_right hz

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.eYAux_of_B, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/SY/Seam.lean:467-469, lib 73afa41051ce.
theorem eYAux_of_B {z : Disk} (hz : z ∈ ySeamB ad T) :
    eYAux ad T ε z = tubeRound T ε 1 (-1) (e0Y ad z) :=
  eYAux_of_not_A T (Set.disjoint_right.mp (disjoint_ySeam T) hz)

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.eYAux_of_not_target, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/SY/Seam.lean:471-475, lib 73afa41051ce.
theorem eYAux_of_not_target {z : Disk} (h : e0Y ad z ∉ T.τ.target) :
    eYAux ad T ε z = e0Y ad z := by
  by_cases hA : z ∈ ySeamA ad T
  · rw [eYAux_of_A T hA, sy_tubeRound_of_not_mem T _ _ _ h]
  · rw [eYAux_of_not_A T hA, sy_tubeRound_of_not_mem T _ _ _ h]

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.eYAux_of_not_K, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/SY/Seam.lean:477-487, lib 73afa41051ce.
/-- Off the compact rounding region, the rounded candidate is the unrounded one. -/
theorem eYAux_of_not_K (hε : 0 < ε) {z : Disk} (h : e0Y ad z ∉ T.τ '' yK T ε) :
    eYAux ad T ε z = e0Y ad z := by
  by_cases hA : z ∈ ySeamA ad T
  · rw [eYAux_of_A T hA,
      sy_tubeRound_far T hε (by norm_num) (by norm_num) (sy_onCorner_A T hA) h]
  · by_cases hB : z ∈ ySeamB ad T
    · rw [eYAux_of_not_A T hA,
        sy_tubeRound_far T hε (by norm_num) (by norm_num) (sy_onCorner_B T hB) h]
    · have ht : e0Y ad z ∉ T.τ.target := fun ht => (sy_mem_seam T ht).elim hA hB
      exact eYAux_of_not_target T ht

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.continuous_eYAux, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/SY/Seam.lean:489-507, lib 73afa41051ce.
theorem continuous_eYAux (hε : 0 < ε) (hεr : 4 * ε < T.r) : Continuous (eYAux ad T ε) := by
  rw [continuous_iff_continuousAt]
  intro z
  by_cases hA : z ∈ ySeamA ad T
  · have h := continuousOn_tubeRound T hε hεr (by norm_num) (by norm_num) (isOpen_ySeamA T)
      (e0Y ad).continuous.continuousOn (fun u hu => sy_onCorner_A T hu)
    exact (h.congr (fun u hu => eYAux_of_A T hu)).continuousAt
      ((isOpen_ySeamA T).mem_nhds hA)
  · by_cases hB : z ∈ ySeamB ad T
    · have h := continuousOn_tubeRound T hε hεr (by norm_num) (by norm_num) (isOpen_ySeamB T)
        (e0Y ad).continuous.continuousOn (fun u hu => sy_onCorner_B T hu)
      exact (h.congr (fun u hu => eYAux_of_B T hu)).continuousAt
        ((isOpen_ySeamB T).mem_nhds hB)
    · have ht : e0Y ad z ∉ T.τ.target := fun ht => (sy_mem_seam T ht).elim hA hB
      have hO : IsOpen (e0Y ad ⁻¹' (T.τ '' yK T ε)ᶜ) :=
        (sy_isClosed_image_K T hε hεr).isOpen_compl.preimage (e0Y ad).continuous
      exact ((e0Y ad).continuous.continuousOn.congr
        (fun u hu => eYAux_of_not_K T hε hu)).continuousAt
        (hO.mem_nhds (fun h => ht (sy_image_K_subset T hε hεr h)))

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.eYAux_A_target, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/SY/Seam.lean:509-516, lib 73afa41051ce.
theorem eYAux_A_target (hε : 0 < ε) (hεr : 4 * ε < T.r) {z : Disk} (hz : z ∈ ySeamA ad T)
    (ht : e0Y ad z ∈ T.τ.target) :
    eYAux ad T ε z ∈ T.τ.target ∧ T.τ.symm (eYAux ad T ε z) =
      ((T.τ.symm (e0Y ad z)).1, roundCorner ε (-1) 1 (T.τ.symm (e0Y ad z)).2) := by
  obtain ⟨-, -, h₁, h₂⟩ :=
    tubeRound_of_mem T hε hεr (by norm_num) (by norm_num) ht (sy_onCorner_A T hz)
  rw [eYAux_of_A T hz]
  exact ⟨h₁, h₂⟩

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.eYAux_B_target, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/SY/Seam.lean:518-525, lib 73afa41051ce.
theorem eYAux_B_target (hε : 0 < ε) (hεr : 4 * ε < T.r) {z : Disk} (hz : z ∈ ySeamB ad T)
    (ht : e0Y ad z ∈ T.τ.target) :
    eYAux ad T ε z ∈ T.τ.target ∧ T.τ.symm (eYAux ad T ε z) =
      ((T.τ.symm (e0Y ad z)).1, roundCorner ε 1 (-1) (T.τ.symm (e0Y ad z)).2) := by
  obtain ⟨-, -, h₁, h₂⟩ :=
    tubeRound_of_mem T hε hεr (by norm_num) (by norm_num) ht (sy_onCorner_B T hz)
  rw [eYAux_of_B T hz]
  exact ⟨h₁, h₂⟩

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.eYAux_mem_target_iff, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/SY/Seam.lean:527-537, lib 73afa41051ce.
theorem eYAux_mem_target_iff (hε : 0 < ε) (hεr : 4 * ε < T.r) (z : Disk) :
    eYAux ad T ε z ∈ T.τ.target ↔ e0Y ad z ∈ T.τ.target := by
  constructor
  · intro h
    by_contra ht
    rw [eYAux_of_not_target T ht] at h
    exact ht h
  · intro ht
    rcases sy_mem_seam T ht with hA | hB
    · exact (eYAux_A_target T hε hεr hA ht).1
    · exact (eYAux_B_target T hε hεr hB ht).1

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.eYAux_height, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/SY/Seam.lean:539-548, lib 73afa41051ce.
/-- The rounded `a`-coordinate is the unrounded one. -/
theorem eYAux_height (hε : 0 < ε) (hεr : 4 * ε < T.r) {z : Disk}
    (ht : e0Y ad z ∈ T.τ.target) :
    eYAux ad T ε z ∈ T.τ.target ∧
      (T.τ.symm (eYAux ad T ε z)).1 = (T.τ.symm (e0Y ad z)).1 := by
  rcases sy_mem_seam T ht with hA | hB
  · obtain ⟨h₁, h₂⟩ := eYAux_A_target T hε hεr hA ht
    exact ⟨h₁, by rw [h₂]⟩
  · obtain ⟨h₁, h₂⟩ := eYAux_B_target T hε hεr hB ht
    exact ⟨h₁, by rw [h₂]⟩

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.sy_A_ne_B, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/SY/Seam.lean:550-565, lib 73afa41051ce.
/-- The two rounded seams have disjoint images. -/
theorem sy_A_ne_B (hε : 0 < ε) (hεr : 4 * ε < T.r) {z w : Disk} (hzA : z ∈ ySeamA ad T)
    (hzt : e0Y ad z ∈ T.τ.target) (hwB : w ∈ ySeamB ad T) (hwt : e0Y ad w ∈ T.τ.target) :
    eYAux ad T ε z ≠ eYAux ad T ε w := by
  intro h
  have hz := (eYAux_A_target T hε hεr hzA hzt).2
  have hw := (eYAux_B_target T hε hεr hwB hwt).2
  have h' := congrArg T.τ.symm h
  rw [hz, hw, Prod.mk.injEq] at h'
  obtain ⟨-, h2⟩ := h'
  obtain ⟨-, -, a3⟩ :=
    sy_roundCorner_sign hε (by norm_num) (by norm_num) (sy_onCorner_A T hzA hzt).1
  obtain ⟨-, -, b3⟩ :=
    sy_roundCorner_sign hε (by norm_num) (by norm_num) (sy_onCorner_B T hwB hwt).1
  rw [h2] at a3
  linarith

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.eYAux_injOn_seam, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/SY/Seam.lean:567-577, lib 73afa41051ce.
/-- The rounded candidate is injective on the seam. -/
theorem eYAux_injOn_seam (hε : 0 < ε) (hεr : 4 * ε < T.r) :
    InjOn (eYAux ad T ε) (e0Y ad ⁻¹' T.τ.target) := by
  intro z hz w hw h
  rcases sy_mem_seam T hz with hzA | hzB <;> rcases sy_mem_seam T hw with hwA | hwB
  · exact sy_injOn_round T hε hεr (by norm_num) (by norm_num) (fun u hu => eYAux_of_A T hu)
      (fun u hu => sy_onCorner_A T hu) (sy_e0Y_injOn_A T) ⟨hzA, hz⟩ ⟨hwA, hw⟩ h
  · exact absurd h (sy_A_ne_B T hε hεr hzA hz hwB hw)
  · exact absurd h.symm (sy_A_ne_B T hε hεr hwA hw hzB hz)
  · exact sy_injOn_round T hε hεr (by norm_num) (by norm_num) (fun u hu => eYAux_of_B T hu)
      (fun u hu => sy_onCorner_B T hu) (sy_e0Y_injOn_B T) ⟨hzB, hz⟩ ⟨hwB, hw⟩ h

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.eYAux_double_not_target, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/SY/Seam.lean:579-586, lib 73afa41051ce.
/-- Double points of the rounded candidate lie off the seam. -/
theorem eYAux_double_not_target (hε : 0 < ε) (hεr : 4 * ε < T.r) {z w : Disk} (hzw : z ≠ w)
    (h : eYAux ad T ε z = eYAux ad T ε w) : e0Y ad z ∉ T.τ.target := by
  intro hzt
  have hw : e0Y ad w ∈ T.τ.target := by
    rw [← eYAux_mem_target_iff T hε hεr, ← h, eYAux_mem_target_iff T hε hεr]
    exact hzt
  exact hzw (eYAux_injOn_seam T hε hεr hzt hw h)

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.eYAux_atMostDouble, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/SY/Seam.lean:588-607, lib 73afa41051ce.
theorem eYAux_atMostDouble (hd : AtMostDouble d) (hε : 0 < ε) (hεr : 4 * ε < T.r) :
    AtMostDouble (eYAux ad T ε) := by
  intro z w u hzw hzu
  by_cases hz : e0Y ad z ∈ T.τ.target
  · have hw : e0Y ad w ∈ T.τ.target := by
      rw [← eYAux_mem_target_iff T hε hεr, ← hzw, eYAux_mem_target_iff T hε hεr]
      exact hz
    exact Or.inl (eYAux_injOn_seam T hε hεr hz hw hzw)
  · have hw : e0Y ad w ∉ T.τ.target := by
      rw [← eYAux_mem_target_iff T hε hεr, ← hzw, eYAux_mem_target_iff T hε hεr]
      exact hz
    have hu : e0Y ad u ∉ T.τ.target := by
      rw [← eYAux_mem_target_iff T hε hεr, ← hzu, eYAux_mem_target_iff T hε hεr]
      exact hz
    rw [eYAux_of_not_target T hz, eYAux_of_not_target T hw, sy_e0Y_eq, sy_e0Y_eq] at hzw
    rw [eYAux_of_not_target T hz, eYAux_of_not_target T hu, sy_e0Y_eq, sy_e0Y_eq] at hzu
    rcases hd _ _ _ hzw hzu with h | h | h
    · exact Or.inl (yExch_injective ad h)
    · exact Or.inr (Or.inl (yExch_injective ad h))
    · exact Or.inr (Or.inr (yExch_injective ad h))

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.sy_e0Y_level, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/SY/Seam.lean:609-611, lib 73afa41051ce.
theorem sy_e0Y_level (ad : ArcData d) (hd₂ : ∀ z : Disk, ρ (q (d z)) = 0 ↔ ‖(z : ℂ)‖ = 1)
    (z : Disk) : ρ (q (e0Y ad z)) = 0 ↔ ‖(z : ℂ)‖ = 1 := by
  rw [sy_e0Y_eq, hd₂, norm_yExch]

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.eYAux_level, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/SY/Seam.lean:613-623, lib 73afa41051ce.
theorem eYAux_level (hd₂ : ∀ z : Disk, ρ (q (d z)) = 0 ↔ ‖(z : ℂ)‖ = 1) (hε : 0 < ε)
    (hεr : 4 * ε < T.r) (z : Disk) : ρ (q (eYAux ad T ε z)) = 0 ↔ ‖(z : ℂ)‖ = 1 := by
  rw [← sy_e0Y_level ad hd₂ z]
  by_cases hA : z ∈ ySeamA ad T
  · rw [eYAux_of_A T hA]
    exact sy_level_tubeRound T hε hεr (by norm_num) (by norm_num) (sy_onCorner_A T hA)
  · by_cases hB : z ∈ ySeamB ad T
    · rw [eYAux_of_B T hB]
      exact sy_level_tubeRound T hε hεr (by norm_num) (by norm_num) (sy_onCorner_B T hB)
    · have ht : e0Y ad z ∉ T.τ.target := fun ht => (sy_mem_seam T ht).elim hA hB
      rw [eYAux_of_not_target T ht]

end EY
end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.ArcSurgery.Source.Obl.hs_neat_normal_disk_arc_reduction
end

end
