import Mathlib
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.CircleSurgery.O333.Basic
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.CircleSurgery.O333.Tube

noncomputable section

section
namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.CircleSurgery
open Set Topology Filter
open scoped ContDiff
section GtubeCharts
variable {Y : Type*} [TopologicalSpace Y] {q : Y → E}

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_circle_reduction.GtubeChart, obligation o333, Submission/Obl/hs_neat_normal_disk_circle_reduction/GlobalTube.lean:40-60, lib 73afa41051ce.
/-- A normal-crossing chart with a bump function: the patch `O`, on which `q` is the open
partial homeomorphism `h` onto `ψ.source`, the smooth coordinates `ψ`, and a smooth bump `b ≥ 0`
with compact support in `ψ.source`. -/
structure GtubeChart (q : Y → E) where
  /-- The patch in `Y`. -/
  O : Set Y
  /-- The normal-crossing coordinates on `q '' O`. -/
  ψ : OpenPartialHomeomorph E (ℂ × ℝ)
  /-- `q` on the patch, as an open partial homeomorphism. -/
  h : OpenPartialHomeomorph Y E
  /-- The bump function. -/
  b : E → ℝ
  h_source : h.source = O
  h_target : h.target = ψ.source
  h_apply : ∀ x, h x = q x
  ψ_smooth : ContDiffOn ℝ ∞ ψ ψ.source
  ψ_symm_smooth : ContDiffOn ℝ ∞ ψ.symm ψ.target
  b_smooth : ContDiff ℝ ∞ b
  b_nonneg : ∀ ξ, 0 ≤ b ξ
  b_tsupport : tsupport b ⊆ ψ.source
  b_compact : HasCompactSupport b

end GtubeCharts
end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.CircleSurgery
end

section
namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.CircleSurgery
open Set Topology Filter
open scoped ContDiff
section GtubeCharts
variable {Y : Type*} [TopologicalSpace Y] {q : Y → E}
namespace GtubeChart
variable (c : GtubeChart q)

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_circle_reduction.GtubeChart.isOpen_O, obligation o333, Submission/Obl/hs_neat_normal_disk_circle_reduction/GlobalTube.lean:66-66, lib 73afa41051ce.
theorem isOpen_O : IsOpen c.O := c.h_source ▸ c.h.open_source

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_circle_reduction.GtubeChart.q_mem, obligation o333, Submission/Obl/hs_neat_normal_disk_circle_reduction/GlobalTube.lean:68-70, lib 73afa41051ce.
theorem q_mem {x : Y} (hx : x ∈ c.O) : q x ∈ c.ψ.source := by
  rw [← c.h_target, ← c.h_apply]
  exact c.h.map_source (by rw [c.h_source]; exact hx)

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_circle_reduction.GtubeChart.symm_q, obligation o333, Submission/Obl/hs_neat_normal_disk_circle_reduction/GlobalTube.lean:72-74, lib 73afa41051ce.
theorem symm_q {x : Y} (hx : x ∈ c.O) : c.h.symm (q x) = x := by
  rw [← c.h_apply]
  exact c.h.left_inv (by rw [c.h_source]; exact hx)

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_circle_reduction.GtubeChart.symm_mem, obligation o333, Submission/Obl/hs_neat_normal_disk_circle_reduction/GlobalTube.lean:76-78, lib 73afa41051ce.
theorem symm_mem {ξ : E} (hξ : ξ ∈ c.ψ.source) : c.h.symm ξ ∈ c.O := by
  rw [← c.h_source]
  exact c.h.map_target (by rw [c.h_target]; exact hξ)

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_circle_reduction.GtubeChart.q_symm, obligation o333, Submission/Obl/hs_neat_normal_disk_circle_reduction/GlobalTube.lean:80-82, lib 73afa41051ce.
theorem q_symm {ξ : E} (hξ : ξ ∈ c.ψ.source) : q (c.h.symm ξ) = ξ := by
  rw [← c.h_apply]
  exact c.h.right_inv (by rw [c.h_target]; exact hξ)

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_circle_reduction.GtubeChart.psi_q_symm, obligation o333, Submission/Obl/hs_neat_normal_disk_circle_reduction/GlobalTube.lean:84-91, lib 73afa41051ce.
/-- The point of the patch with coordinates `z`. -/
theorem psi_q_symm {z : ℂ × ℝ} (hz : z ∈ c.ψ.target) :
    c.h.symm (c.ψ.symm z) ∈ c.O ∧ q (c.h.symm (c.ψ.symm z)) = c.ψ.symm z ∧
      c.ψ (q (c.h.symm (c.ψ.symm z))) = z := by
  have h1 : c.ψ.symm z ∈ c.ψ.source := c.ψ.map_target hz
  refine ⟨c.symm_mem h1, c.q_symm h1, ?_⟩
  rw [c.q_symm h1]
  exact c.ψ.right_inv hz

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_circle_reduction.GtubeChart.continuousOn_psi_q, obligation o333, Submission/Obl/hs_neat_normal_disk_circle_reduction/GlobalTube.lean:93-95, lib 73afa41051ce.
theorem continuousOn_psi_q (hq : Continuous q) :
    ContinuousOn (fun x => c.ψ (q x)) c.O :=
  c.ψ.continuousOn.comp hq.continuousOn fun _ hx => c.q_mem hx

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_circle_reduction.GtubeChart.continuousOn_symm_symm, obligation o333, Submission/Obl/hs_neat_normal_disk_circle_reduction/GlobalTube.lean:97-100, lib 73afa41051ce.
theorem continuousOn_symm_symm :
    ContinuousOn (fun z => c.h.symm (c.ψ.symm z)) c.ψ.target :=
  c.h.continuousOn_symm.comp c.ψ.continuousOn_symm fun z hz => by
    rw [c.h_target]; exact c.ψ.map_target hz

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_circle_reduction.GtubeChart.isCompact_K, obligation o333, Submission/Obl/hs_neat_normal_disk_circle_reduction/GlobalTube.lean:102-114, lib 73afa41051ce.
/-- The part of the patch where the bump does not vanish identically. -/
theorem isCompact_K : IsCompact (c.O ∩ q ⁻¹' tsupport c.b) := by
  have hK : c.O ∩ q ⁻¹' tsupport c.b = c.h.symm '' tsupport c.b := by
    ext x
    constructor
    · rintro ⟨hxO, hxb⟩
      exact ⟨q x, hxb, c.symm_q hxO⟩
    · rintro ⟨ξ, hξ, rfl⟩
      have hξs : ξ ∈ c.ψ.source := c.b_tsupport hξ
      exact ⟨c.symm_mem hξs, by rw [mem_preimage, c.q_symm hξs]; exact hξ⟩
  rw [hK]
  exact c.b_compact.image_of_continuousOn
    (c.h.continuousOn_symm.mono fun ξ hξ => by rw [c.h_target]; exact c.b_tsupport hξ)

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_circle_reduction.GtubeChart.isClosed_K, obligation o333, Submission/Obl/hs_neat_normal_disk_circle_reduction/GlobalTube.lean:116-117, lib 73afa41051ce.
theorem isClosed_K [T2Space Y] : IsClosed (c.O ∩ q ⁻¹' tsupport c.b) :=
  c.isCompact_K.isClosed

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_circle_reduction.GtubeChart.F, obligation o333, Submission/Obl/hs_neat_normal_disk_circle_reduction/GlobalTube.lean:119-120, lib 73afa41051ce.
/-- The local function `b · κ ∘ ψ` on `E`. -/
noncomputable def F (κ : ℂ × ℝ →L[ℝ] ℝ) (ξ : E) : ℝ := c.b ξ * κ (c.ψ ξ)

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_circle_reduction.GtubeChart.contDiff_F, obligation o333, Submission/Obl/hs_neat_normal_disk_circle_reduction/GlobalTube.lean:122-132, lib 73afa41051ce.
theorem contDiff_F (κ : ℂ × ℝ →L[ℝ] ℝ) : ContDiff ℝ ∞ (c.F κ) := by
  rw [contDiff_iff_contDiffAt]
  intro ξ
  by_cases hξ : ξ ∈ c.ψ.source
  · exact c.b_smooth.contDiffAt.mul
      (κ.contDiff.contDiffAt.comp ξ (c.ψ_smooth.contDiffAt (c.ψ.open_source.mem_nhds hξ)))
  · have hb : c.b =ᶠ[𝓝 ξ] 0 :=
      notMem_tsupport_iff_eventuallyEq.1 fun h => hξ (c.b_tsupport h)
    refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [hb] with ξ' hξ'
    simp [F, hξ']

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_circle_reduction.GtubeChart.term, obligation o333, Submission/Obl/hs_neat_normal_disk_circle_reduction/GlobalTube.lean:134-135, lib 73afa41051ce.
/-- The glued term on `Y`: `b(q x) κ(ψ(q x))` on the patch, `0` outside. -/
noncomputable def term (κ : ℂ × ℝ →L[ℝ] ℝ) : Y → ℝ := c.O.indicator (fun y => c.F κ (q y))

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_circle_reduction.GtubeChart.term_comp_eventuallyEq_of_mem, obligation o333, Submission/Obl/hs_neat_normal_disk_circle_reduction/GlobalTube.lean:137-144, lib 73afa41051ce.
theorem term_comp_eventuallyEq_of_mem (κ : ℂ × ℝ →L[ℝ] ℝ) {e : OpenPartialHomeomorph Y E}
    (he : ∀ x ∈ e.source, e x = q x) {ξ : E} (hξ : ξ ∈ e.target) (hO : e.symm ξ ∈ c.O) :
    (c.term κ) ∘ e.symm =ᶠ[𝓝 ξ] c.F κ := by
  have h1 : ∀ᶠ ξ' in 𝓝 ξ, e.symm ξ' ∈ c.O :=
    (e.continuousAt_symm hξ).preimage_mem_nhds (c.isOpen_O.mem_nhds hO)
  filter_upwards [h1, e.open_target.mem_nhds hξ] with ξ' h1' h2'
  simp only [Function.comp_apply, term, indicator_of_mem h1']
  rw [← he _ (e.map_target h2'), e.right_inv h2']

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_circle_reduction.GtubeChart.term_comp_eventuallyEq_of_notMem, obligation o333, Submission/Obl/hs_neat_normal_disk_circle_reduction/GlobalTube.lean:146-157, lib 73afa41051ce.
theorem term_comp_eventuallyEq_of_notMem [T2Space Y] (κ : ℂ × ℝ →L[ℝ] ℝ)
    {e : OpenPartialHomeomorph Y E} {ξ : E} (hξ : ξ ∈ e.target) (hO : e.symm ξ ∉ c.O) :
    (c.term κ) ∘ e.symm =ᶠ[𝓝 ξ] 0 := by
  have hK : e.symm ξ ∉ c.O ∩ q ⁻¹' tsupport c.b := fun h => hO h.1
  have h1 : ∀ᶠ ξ' in 𝓝 ξ, e.symm ξ' ∉ c.O ∩ q ⁻¹' tsupport c.b :=
    (e.continuousAt_symm hξ).preimage_mem_nhds (c.isClosed_K.isOpen_compl.mem_nhds hK)
  filter_upwards [h1] with ξ' h1'
  simp only [Function.comp_apply, term, Pi.zero_apply]
  by_cases h2 : e.symm ξ' ∈ c.O
  · rw [indicator_of_mem h2, F, image_eq_zero_of_notMem_tsupport (fun h => h1' ⟨h2, h⟩),
      zero_mul]
  · exact indicator_of_notMem h2 _

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_circle_reduction.GtubeChart.contDiffOn_term_comp, obligation o333, Submission/Obl/hs_neat_normal_disk_circle_reduction/GlobalTube.lean:159-166, lib 73afa41051ce.
theorem contDiffOn_term_comp [T2Space Y] (κ : ℂ × ℝ →L[ℝ] ℝ) {e : OpenPartialHomeomorph Y E}
    (he : ∀ x ∈ e.source, e x = q x) : ContDiffOn ℝ ∞ ((c.term κ) ∘ e.symm) e.target := by
  intro ξ hξ
  apply ContDiffAt.contDiffWithinAt
  by_cases hO : e.symm ξ ∈ c.O
  · exact (c.contDiff_F κ).contDiffAt.congr_of_eventuallyEq
      (c.term_comp_eventuallyEq_of_mem κ he hξ hO)
  · exact contDiffAt_const.congr_of_eventuallyEq (c.term_comp_eventuallyEq_of_notMem κ hξ hO)

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_circle_reduction.GtubeChart.term_apply_of_mem, obligation o333, Submission/Obl/hs_neat_normal_disk_circle_reduction/GlobalTube.lean:168-170, lib 73afa41051ce.
theorem term_apply_of_mem (κ : ℂ × ℝ →L[ℝ] ℝ) {x : Y} (hO : x ∈ c.O) :
    c.term κ x = c.b (q x) * κ (c.ψ (q x)) := by
  simp only [term, indicator_of_mem hO, F]

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_circle_reduction.GtubeChart.term_apply_of_notMem, obligation o333, Submission/Obl/hs_neat_normal_disk_circle_reduction/GlobalTube.lean:172-173, lib 73afa41051ce.
theorem term_apply_of_notMem (κ : ℂ × ℝ →L[ℝ] ℝ) {x : Y} (hO : x ∉ c.O) : c.term κ x = 0 :=
  indicator_of_notMem hO _

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_circle_reduction.GtubeChart.Spec, obligation o333, Submission/Obl/hs_neat_normal_disk_circle_reduction/GlobalTube.lean:175-178, lib 73afa41051ce.
/-- The chart describes `S = {κ = 0}`, `S' = {κ' = 0}` and `P = {κ' = 0, κ > 0}`. -/
def Spec (κ κ' : ℂ × ℝ →L[ℝ] ℝ) (S S' P : Set Y) : Prop :=
  ∀ x ∈ c.O, (x ∈ S ↔ κ (c.ψ (q x)) = 0) ∧ (x ∈ S' ↔ κ' (c.ψ (q x)) = 0) ∧
    (x ∈ P ↔ κ' (c.ψ (q x)) = 0 ∧ 0 < κ (c.ψ (q x)))

end GtubeChart
end GtubeCharts
end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.CircleSurgery
end

section
namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.CircleSurgery
open Set Topology Filter
open scoped ContDiff
section GtubeCharts
variable {Y : Type*} [TopologicalSpace Y] {q : Y → E}
namespace GtubeChart
variable (c : GtubeChart q)
variable {c}
variable {κ κ' : ℂ × ℝ →L[ℝ] ℝ} {S S' P : Set Y}

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_circle_reduction.GtubeChart.term_eq_zero, obligation o333, Submission/Obl/hs_neat_normal_disk_circle_reduction/GlobalTube.lean:183-186, lib 73afa41051ce.
theorem term_eq_zero (hc : c.Spec κ κ' S S' P) {x : Y} (hx : x ∈ S) : c.term κ x = 0 := by
  by_cases hO : x ∈ c.O
  · rw [c.term_apply_of_mem κ hO, (hc x hO).1.1 hx, mul_zero]
  · exact c.term_apply_of_notMem κ hO

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_circle_reduction.GtubeChart.term_nonneg, obligation o333, Submission/Obl/hs_neat_normal_disk_circle_reduction/GlobalTube.lean:188-192, lib 73afa41051ce.
theorem term_nonneg (hc : c.Spec κ κ' S S' P) {x : Y} (hx : x ∈ P) : 0 ≤ c.term κ x := by
  by_cases hO : x ∈ c.O
  · rw [c.term_apply_of_mem κ hO]
    exact mul_nonneg (c.b_nonneg _) ((hc x hO).2.2.1 hx).2.le
  · rw [c.term_apply_of_notMem κ hO]

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_circle_reduction.GtubeChart.term_nonpos, obligation o333, Submission/Obl/hs_neat_normal_disk_circle_reduction/GlobalTube.lean:194-204, lib 73afa41051ce.
theorem term_nonpos (hc : c.Spec κ κ' S S' P) {x : Y} (hx : x ∈ S') (hxP : x ∉ P) :
    c.term κ x ≤ 0 := by
  by_cases hO : x ∈ c.O
  · rw [c.term_apply_of_mem κ hO]
    have h1 := (hc x hO).2.1.1 hx
    have h2 : κ (c.ψ (q x)) ≤ 0 := by
      by_contra h
      exact hxP ((hc x hO).2.2.2 ⟨h1, lt_of_not_ge h⟩)
    have h3 := c.b_nonneg (q x)
    nlinarith
  · rw [c.term_apply_of_notMem κ hO]

end GtubeChart
end GtubeCharts
end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.CircleSurgery
end

section
namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.CircleSurgery
open Set Topology Filter
open scoped ContDiff
section GtubeCharts
variable {Y : Type*} [TopologicalSpace Y] {q : Y → E}

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_circle_reduction.gtubeFun, obligation o333, Submission/Obl/hs_neat_normal_disk_circle_reduction/GlobalTube.lean:208-211, lib 73afa41051ce.
/-- The glued function `∑ᵢ (bᵢ ∘ q) · κ(ψᵢ ∘ q)`, each term extended by `0` off its patch. -/
noncomputable def gtubeFun {ι : Type*} (c : ι → GtubeChart q) (t : Finset ι)
    (κ : ℂ × ℝ →L[ℝ] ℝ) (x : Y) : ℝ :=
  ∑ i ∈ t, (c i).term κ x

end GtubeCharts
end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.CircleSurgery
end

section
namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.CircleSurgery
open Set Topology Filter
open scoped ContDiff
section GtubeCharts
variable {Y : Type*} [TopologicalSpace Y] {q : Y → E}
section Glued
variable {ι : Type*} {c : ι → GtubeChart q} {t : Finset ι}
variable {κ κ' : ℂ × ℝ →L[ℝ] ℝ} {S S' P : Set Y}

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_circle_reduction.gtubeFun_eq_zero, obligation o333, Submission/Obl/hs_neat_normal_disk_circle_reduction/GlobalTube.lean:218-220, lib 73afa41051ce.
theorem gtubeFun_eq_zero (hc : ∀ i ∈ t, (c i).Spec κ κ' S S' P) {x : Y} (hx : x ∈ S) :
    gtubeFun c t κ x = 0 :=
  Finset.sum_eq_zero fun i hi => GtubeChart.term_eq_zero (hc i hi) hx

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_circle_reduction.gtubeFun_pos_iff, obligation o333, Submission/Obl/hs_neat_normal_disk_circle_reduction/GlobalTube.lean:222-234, lib 73afa41051ce.
theorem gtubeFun_pos_iff (hc : ∀ i ∈ t, (c i).Spec κ κ' S S' P) {x : Y} (hx : x ∈ S')
    (hact : ∃ i ∈ t, x ∈ (c i).O ∧ 0 < (c i).b (q x)) : 0 < gtubeFun c t κ x ↔ x ∈ P := by
  constructor
  · intro hpos
    by_contra hP
    have : gtubeFun c t κ x ≤ 0 :=
      Finset.sum_nonpos fun i hi => GtubeChart.term_nonpos (hc i hi) hx hP
    linarith
  · intro hP
    obtain ⟨i₀, hi₀, hO, hb⟩ := hact
    refine Finset.sum_pos' (fun i hi => GtubeChart.term_nonneg (hc i hi) hP) ⟨i₀, hi₀, ?_⟩
    rw [(c i₀).term_apply_of_mem κ hO]
    exact mul_pos hb ((hc i₀ hi₀ x hO).2.2.1 hP).2

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_circle_reduction.gtubeFun_ne_zero, obligation o333, Submission/Obl/hs_neat_normal_disk_circle_reduction/GlobalTube.lean:236-273, lib 73afa41051ce.
theorem gtubeFun_ne_zero (hc : ∀ i ∈ t, (c i).Spec κ κ' S S' P) {x : Y} (hx : x ∉ S)
    (hact : ∃ i ∈ t, x ∈ (c i).O ∧ 0 < (c i).b (q x))
    (hcons : ∀ i ∈ t, ∀ j ∈ t, x ∈ (c i).O → 0 < (c i).b (q x) → x ∈ (c j).O →
      0 < (c j).b (q x) → 0 < κ ((c i).ψ (q x)) → 0 < κ ((c j).ψ (q x))) :
    gtubeFun c t κ x ≠ 0 := by
  obtain ⟨i₀, hi₀, hO₀, hb₀⟩ := hact
  have hne : κ ((c i₀).ψ (q x)) ≠ 0 := fun h => hx ((hc i₀ hi₀ x hO₀).1.2 h)
  rcases lt_or_gt_of_ne hne with hneg | hpos
  · have h1 : 0 < ∑ i ∈ t, -((c i).term κ x) := by
      refine Finset.sum_pos' (fun i hi => ?_) ⟨i₀, hi₀, ?_⟩
      · by_cases hO : x ∈ (c i).O
        · rw [(c i).term_apply_of_mem κ hO]
          rcases ((c i).b_nonneg (q x)).lt_or_eq with hb | hb
          · have : κ ((c i).ψ (q x)) ≤ 0 := by
              by_contra h
              have := hcons i hi i₀ hi₀ hO hb hO₀ hb₀ (lt_of_not_ge h)
              linarith
            nlinarith
          · rw [← hb]; simp
        · rw [(c i).term_apply_of_notMem κ hO]; simp
      · rw [(c i₀).term_apply_of_mem κ hO₀]
        nlinarith
    rw [Finset.sum_neg_distrib] at h1
    have : gtubeFun c t κ x < 0 := by
      unfold gtubeFun
      linarith
    exact this.ne
  · have : 0 < gtubeFun c t κ x := by
      refine Finset.sum_pos' (fun i hi => ?_) ⟨i₀, hi₀, ?_⟩
      · by_cases hO : x ∈ (c i).O
        · rw [(c i).term_apply_of_mem κ hO]
          rcases ((c i).b_nonneg (q x)).lt_or_eq with hb | hb
          · exact (mul_pos hb (hcons i₀ hi₀ i hi hO₀ hb₀ hO hb hpos)).le
          · rw [← hb]; simp
        · rw [(c i).term_apply_of_notMem κ hO]
      · rw [(c i₀).term_apply_of_mem κ hO₀]
        exact mul_pos hb₀ hpos
    exact this.ne'

end Glued
end GtubeCharts
end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.CircleSurgery
end

section
namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.CircleSurgery
open Set Topology Filter
open scoped ContDiff
section GtubeCharts
variable {Y : Type*} [TopologicalSpace Y] {q : Y → E}
section Consistency
variable {κ κ' : ℂ × ℝ →L[ℝ] ℝ} {S S' P : Set Y}

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_circle_reduction.gtube_eventually_pos_imp_pos, obligation o333, Submission/Obl/hs_neat_normal_disk_circle_reduction/GlobalTube.lean:281-340, lib 73afa41051ce.
/-- Near a point of `S ∩ S'` common to two charts, the coordinates `κ` of the two charts have the
same sign: the half-ball `{κ > 0}` of the first chart is connected, the `κ` of the second chart
does not vanish on it, and is positive on its part in `P`. -/
theorem gtube_eventually_pos_imp_pos (hq : Continuous q) {c₁ c₂ : GtubeChart q}
    (hc₁ : c₁.Spec κ κ' S S' P) (hc₂ : c₂.Spec κ κ' S S' P) {d : ℂ × ℝ} (hd : κ d = 1)
    (hd' : κ' d = 0) (hdn : ‖d‖ ≤ 1) {p : Y} (hp₁ : p ∈ c₁.O) (hp₂ : p ∈ c₂.O) (hpS : p ∈ S)
    (hpS' : p ∈ S') :
    ∀ᶠ x in 𝓝 p, 0 < κ (c₁.ψ (q x)) → 0 < κ (c₂.ψ (q x)) := by
  set z₀ := c₁.ψ (q p) with hz₀_def
  have hz₀t : z₀ ∈ c₁.ψ.target := c₁.ψ.map_source (c₁.q_mem hp₁)
  have hκz₀ : κ z₀ = 0 := ((hc₁ p hp₁).1).1 hpS
  have hκ'z₀ : κ' z₀ = 0 := ((hc₁ p hp₁).2.1).1 hpS'
  set Φ : ℂ × ℝ → Y := fun z => c₁.h.symm (c₁.ψ.symm z)
  have hΦx : ∀ x ∈ c₁.O, Φ (c₁.ψ (q x)) = x := fun x hx => by
    simp only [Φ]
    rw [c₁.ψ.left_inv (c₁.q_mem hx), c₁.symm_q hx]
  have hΩ : IsOpen (c₁.ψ.target ∩ Φ ⁻¹' c₂.O) :=
    c₁.continuousOn_symm_symm.isOpen_inter_preimage c₁.ψ.open_target c₂.isOpen_O
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hΩ z₀
    ⟨hz₀t, by simp only [mem_preimage, hz₀_def, hΦx p hp₁]; exact hp₂⟩
  have hN : c₁.O ∩ (fun x => c₁.ψ (q x)) ⁻¹' Metric.ball z₀ r ∈ 𝓝 p :=
    ((c₁.continuousOn_psi_q hq).isOpen_inter_preimage c₁.isOpen_O Metric.isOpen_ball).mem_nhds
      ⟨hp₁, by change c₁.ψ (q p) ∈ Metric.ball z₀ r; rw [← hz₀_def]; exact Metric.mem_ball_self hr⟩
  filter_upwards [hN] with x ⟨hxO, hxB⟩ hxpos
  set H := Metric.ball z₀ r ∩ {z | 0 < κ z}
  have hHconv : Convex ℝ H :=
    (convex_ball z₀ r).inter (convex_halfSpace_gt κ.toLinearMap.isLinear 0)
  have hHt : ∀ z ∈ H, z ∈ c₁.ψ.target ∧ Φ z ∈ c₂.O := fun z hz => hball hz.1
  have hcont : ContinuousOn (fun z => κ (c₂.ψ (q (Φ z)))) H :=
    κ.continuous.comp_continuousOn ((c₂.continuousOn_psi_q hq).comp
      (c₁.continuousOn_symm_symm.mono fun z hz => (hHt z hz).1) fun z hz => (hHt z hz).2)
  have hne : ∀ z ∈ H, κ (c₂.ψ (q (Φ z))) ≠ 0 := by
    intro z hz h0
    obtain ⟨hzO, -, hzψ⟩ := c₁.psi_q_symm (hHt z hz).1
    have h1 : Φ z ∈ S := ((hc₂ (Φ z) (hHt z hz).2).1).2 h0
    have h2 := ((hc₁ (Φ z) hzO).1).1 h1
    rw [hzψ] at h2
    exact (ne_of_gt hz.2) h2
  set z₁ := z₀ + (r / 2) • d
  have hκz₁ : κ z₁ = r / 2 := by simp [z₁, hκz₀, hd]
  have hκ'z₁ : κ' z₁ = 0 := by simp [z₁, hκ'z₀, hd']
  have hz₁ : z₁ ∈ H := by
    refine ⟨?_, ?_⟩
    · rw [Metric.mem_ball, dist_eq_norm]
      simp only [z₁, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos (half_pos hr)]
      nlinarith [norm_nonneg d]
    · show 0 < κ z₁
      rw [hκz₁]
      exact half_pos hr
  have hpos₁ : 0 < κ (c₂.ψ (q (Φ z₁))) := by
    obtain ⟨hzO, -, hzψ⟩ := c₁.psi_q_symm (hHt z₁ hz₁).1
    have h1 : Φ z₁ ∈ P := ((hc₁ (Φ z₁) hzO).2.2).2 ⟨by rw [hzψ]; exact hκ'z₁,
      by rw [hzψ, hκz₁]; exact half_pos hr⟩
    exact (((hc₂ (Φ z₁) (hHt z₁ hz₁).2).2.2).1 h1).2
  have hxH : c₁.ψ (q x) ∈ H := ⟨hxB, hxpos⟩
  by_contra hle
  rw [not_lt] at hle
  obtain ⟨w, hwH, hw0⟩ := hHconv.isPreconnected.intermediate_value hxH hz₁ hcont
    ⟨by simp only [hΦx x hxO]; exact hle, hpos₁.le⟩
  exact hne w hwH hw0

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_circle_reduction.gtube_eventually_cons, obligation o333, Submission/Obl/hs_neat_normal_disk_circle_reduction/GlobalTube.lean:342-364, lib 73afa41051ce.
/-- The sign consistency of all the charts of a finite family, near a point of `S ∩ S'`. -/
theorem gtube_eventually_cons [T2Space Y] (hq : Continuous q) {ι : Type*}
    {c : ι → GtubeChart q} {t : Finset ι} (hc : ∀ i ∈ t, (c i).Spec κ κ' S S' P)
    {d : ℂ × ℝ} (hd : κ d = 1) (hd' : κ' d = 0) (hdn : ‖d‖ ≤ 1) {p : Y} (hpS : p ∈ S)
    (hpS' : p ∈ S') :
    ∀ᶠ x in 𝓝 p, ∀ i ∈ t, ∀ j ∈ t, x ∈ (c i).O → 0 < (c i).b (q x) → x ∈ (c j).O →
      0 < (c j).b (q x) → 0 < κ ((c i).ψ (q x)) → 0 < κ ((c j).ψ (q x)) := by
  rw [eventually_all_finset]
  intro i hi
  rw [eventually_all_finset]
  intro j hj
  by_cases hpi : p ∈ (c i).O
  · by_cases hpj : p ∈ (c j).O
    · filter_upwards [gtube_eventually_pos_imp_pos hq (hc i hi) (hc j hj) hd hd' hdn hpi hpj hpS
        hpS'] with x hx _ _ _ _ hpos using hx hpos
    · have : ∀ᶠ x in 𝓝 p, x ∉ (c j).O ∩ q ⁻¹' tsupport (c j).b :=
        (c j).isClosed_K.isOpen_compl.mem_nhds fun h => hpj h.1
      filter_upwards [this] with x hx _ _ hxj hbj _
      exact absurd ⟨hxj, subset_tsupport _ hbj.ne'⟩ hx
  · have : ∀ᶠ x in 𝓝 p, x ∉ (c i).O ∩ q ⁻¹' tsupport (c i).b :=
      (c i).isClosed_K.isOpen_compl.mem_nhds fun h => hpi h.1
    filter_upwards [this] with x hx hxi hbi _ _ _
    exact absurd ⟨hxi, subset_tsupport _ hbi.ne'⟩ hx

end Consistency
end GtubeCharts
end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.CircleSurgery
end

section
namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.CircleSurgery
open Set Topology Filter
open scoped ContDiff
section GtubeCharts
variable {Y : Type*} [TopologicalSpace Y] {q : Y → E}
section Derivative

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_circle_reduction.gtube_deriv_nonneg, obligation o333, Submission/Obl/hs_neat_normal_disk_circle_reduction/GlobalTube.lean:370-376, lib 73afa41051ce.
/-- A function vanishing at `0` and nonnegative to the right has a nonnegative derivative. -/
theorem gtube_deriv_nonneg {g : ℝ → ℝ} {g' : ℝ} (hg : HasDerivAt g g' 0) (h0 : g 0 = 0)
    (hpos : ∀ᶠ s in 𝓝[>] (0 : ℝ), 0 ≤ g s) : 0 ≤ g' := by
  apply ge_of_tendsto hg.tendsto_slope_zero_right
  filter_upwards [hpos, self_mem_nhdsWithin] with s hs hs'
  simp only [zero_add, h0, sub_zero, smul_eq_mul]
  exact mul_nonneg (inv_nonneg.2 (le_of_lt hs')) hs

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_circle_reduction.gtube_eventually_line_mem, obligation o333, Submission/Obl/hs_neat_normal_disk_circle_reduction/GlobalTube.lean:378-382, lib 73afa41051ce.
theorem gtube_eventually_line_mem {U : Set (ℂ × ℝ)} (hU : IsOpen U) {z₀ : ℂ × ℝ} (hz₀ : z₀ ∈ U)
    (δ : ℂ × ℝ) : ∀ᶠ s : ℝ in 𝓝 0, z₀ + s • δ ∈ U := by
  have hc : Continuous (fun s : ℝ => z₀ + s • δ) :=
    continuous_const.add (continuous_id.smul continuous_const)
  exact hc.continuousAt.preimage_mem_nhds (hU.mem_nhds (by simpa using hz₀))

end Derivative
end GtubeCharts
end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.CircleSurgery
end

section
namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.CircleSurgery
open Set Topology Filter
open scoped ContDiff
section GtubeCharts
variable {Y : Type*} [TopologicalSpace Y] {q : Y → E}
section Derivative
variable {c₀ : GtubeChart q}

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_circle_reduction.GtubeChart.hasDerivAt_symm_line, obligation o333, Submission/Obl/hs_neat_normal_disk_circle_reduction/GlobalTube.lean:386-394, lib 73afa41051ce.
theorem GtubeChart.hasDerivAt_symm_line (c₀ : GtubeChart q) {z₀ : ℂ × ℝ}
    (hz₀ : z₀ ∈ c₀.ψ.target) (δ : ℂ × ℝ) :
    HasDerivAt (fun s : ℝ => c₀.ψ.symm (z₀ + s • δ)) (fderiv ℝ c₀.ψ.symm z₀ δ) 0 := by
  have hψ : HasFDerivAt c₀.ψ.symm (fderiv ℝ c₀.ψ.symm z₀) z₀ :=
    ((c₀.ψ_symm_smooth.contDiffAt (c₀.ψ.open_target.mem_nhds hz₀)).differentiableAt
      (by simp)).hasFDerivAt
  have hline : HasDerivAt (fun s : ℝ => z₀ + s • δ) δ 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const δ).const_add z₀
  exact hψ.comp_hasDerivAt_of_eq 0 hline (by simp)

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_circle_reduction.GtubeChart.hasDerivAt_line_comp, obligation o333, Submission/Obl/hs_neat_normal_disk_circle_reduction/GlobalTube.lean:396-402, lib 73afa41051ce.
theorem GtubeChart.hasDerivAt_line_comp (c₀ : GtubeChart q) {f : Y → ℝ} {p : Y}
    (hp : p ∈ c₀.O) (hf : DifferentiableAt ℝ (f ∘ c₀.h.symm) (q p)) (δ : ℂ × ℝ) :
    HasDerivAt (fun s : ℝ => f (c₀.h.symm (c₀.ψ.symm (c₀.ψ (q p) + s • δ))))
      (fderiv ℝ (f ∘ c₀.h.symm) (q p) (fderiv ℝ c₀.ψ.symm (c₀.ψ (q p)) δ)) 0 := by
  have hz₀ : c₀.ψ (q p) ∈ c₀.ψ.target := c₀.ψ.map_source (c₀.q_mem hp)
  exact hf.hasFDerivAt.comp_hasDerivAt_of_eq 0 (c₀.hasDerivAt_symm_line hz₀ δ)
    (by simp [c₀.ψ.left_inv (c₀.q_mem hp)])

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_circle_reduction.contDiffOn_gtubeFun_comp, obligation o333, Submission/Obl/hs_neat_normal_disk_circle_reduction/GlobalTube.lean:404-409, lib 73afa41051ce.
theorem contDiffOn_gtubeFun_comp [T2Space Y] {ι : Type*} (c : ι → GtubeChart q) (t : Finset ι)
    (κ : ℂ × ℝ →L[ℝ] ℝ) {e : OpenPartialHomeomorph Y E} (he : ∀ x ∈ e.source, e x = q x) :
    ContDiffOn ℝ ∞ (gtubeFun c t κ ∘ e.symm) e.target := by
  have : gtubeFun c t κ ∘ e.symm = fun ξ => ∑ i ∈ t, ((c i).term κ ∘ e.symm) ξ := rfl
  rw [this]
  exact ContDiffOn.sum fun i _ => (c i).contDiffOn_term_comp κ he

end Derivative
end GtubeCharts
end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.CircleSurgery
end

section
namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.CircleSurgery
open Set Topology Filter
open scoped ContDiff
section GtubeCharts
variable {Y : Type*} [TopologicalSpace Y] {q : Y → E}
section Derivative
variable {c₀ : GtubeChart q}
variable {κ κ' : ℂ × ℝ →L[ℝ] ℝ} {S S' P : Set Y}

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_circle_reduction.gtube_fderiv_pos_and_zero, obligation o333, Submission/Obl/hs_neat_normal_disk_circle_reduction/GlobalTube.lean:413-492, lib 73afa41051ce.
/-- At a point of `S ∩ S'` where the bump of the chart `c i₀` is positive, the differential of the
glued function, read in the chart `(c i₀).h`, is positive in the direction `d` normal to `S`
along `S'` (every term is nonnegative there, the `i₀`-th positive) and vanishes in the direction
`d'` along `S`. -/
theorem gtube_fderiv_pos_and_zero [T2Space Y] {ι : Type*} {c : ι → GtubeChart q} {t : Finset ι}
    (hc : ∀ i ∈ t, (c i).Spec κ κ' S S' P) {d d' : ℂ × ℝ} (hd : κ d = 1) (hd' : κ' d = 0)
    (hdd : κ d' = 0) {i₀ : ι} (hi₀ : i₀ ∈ t) {p : Y} (hpO : p ∈ (c i₀).O)
    (hpb : 0 < (c i₀).b (q p)) (hpS : p ∈ S) (hpS' : p ∈ S') :
    0 < fderiv ℝ (gtubeFun c t κ ∘ (c i₀).h.symm) (q p)
        (fderiv ℝ (c i₀).ψ.symm ((c i₀).ψ (q p)) d) ∧
      fderiv ℝ (gtubeFun c t κ ∘ (c i₀).h.symm) (q p)
        (fderiv ℝ (c i₀).ψ.symm ((c i₀).ψ (q p)) d') = 0 := by
  set c₀ := c i₀ with hc₀_def
  set z₀ := c₀.ψ (q p) with hz₀_def
  have hz₀ : z₀ ∈ c₀.ψ.target := c₀.ψ.map_source (c₀.q_mem hpO)
  have hκz₀ : κ z₀ = 0 := ((hc i₀ hi₀ p hpO).1).1 hpS
  have hκ'z₀ : κ' z₀ = 0 := ((hc i₀ hi₀ p hpO).2.1).1 hpS'
  have hqp : q p ∈ c₀.h.target := by rw [c₀.h_target]; exact c₀.q_mem hpO
  have he : ∀ x ∈ c₀.h.source, c₀.h x = q x := fun x _ => c₀.h_apply x
  have hdiff_term : ∀ i ∈ t, DifferentiableAt ℝ ((c i).term κ ∘ c₀.h.symm) (q p) := fun i _ =>
    (((c i).contDiffOn_term_comp κ he).contDiffAt (c₀.h.open_target.mem_nhds hqp)).differentiableAt
      (by simp)
  have hdiff : DifferentiableAt ℝ (gtubeFun c t κ ∘ c₀.h.symm) (q p) :=
    ((contDiffOn_gtubeFun_comp c t κ he).contDiffAt
      (c₀.h.open_target.mem_nhds hqp)).differentiableAt (by simp)
  have hΦp : c₀.h.symm (c₀.ψ.symm z₀) = p := by
    rw [hz₀_def, c₀.ψ.left_inv (c₀.q_mem hpO), c₀.symm_q hpO]
  constructor
  · -- the direction `d`
    have hderiv := c₀.hasDerivAt_line_comp hpO hdiff d
    have hterm : ∀ i ∈ t,
        HasDerivAt (fun s : ℝ => (c i).term κ (c₀.h.symm (c₀.ψ.symm (z₀ + s • d))))
          (fderiv ℝ ((c i).term κ ∘ c₀.h.symm) (q p) (fderiv ℝ c₀.ψ.symm z₀ d)) 0 :=
      fun i hi => c₀.hasDerivAt_line_comp hpO (hdiff_term i hi) d
    have hsum := HasDerivAt.fun_sum hterm
    have heq := hderiv.unique hsum
    rw [heq]
    refine Finset.sum_pos' (fun i hi => ?_) ⟨i₀, hi₀, ?_⟩
    · -- every term is nonnegative
      apply gtube_deriv_nonneg (hterm i hi)
      · simp only [zero_smul, add_zero, hΦp]
        exact GtubeChart.term_eq_zero (hc i hi) hpS
      · have hev := gtube_eventually_line_mem c₀.ψ.open_target hz₀ d
        filter_upwards [nhdsWithin_le_nhds hev, self_mem_nhdsWithin] with s hs hs'
        obtain ⟨hO, -, hψ⟩ := c₀.psi_q_symm hs
        apply GtubeChart.term_nonneg (hc i hi)
        refine ((hc i₀ hi₀ _ hO).2.2).2 ⟨?_, ?_⟩
        · rw [hψ]; simp [hκ'z₀, hd']
        · rw [hψ]; simp only [map_add, map_smul, hκz₀, hd, smul_eq_mul, mul_one, zero_add]
          exact hs'
    · -- the `i₀`-th term is positive
      have hB : HasDerivAt (fun s : ℝ => c₀.b (c₀.ψ.symm (z₀ + s • d)))
          (fderiv ℝ c₀.b (c₀.ψ.symm z₀) (fderiv ℝ c₀.ψ.symm z₀ d)) 0 :=
        (c₀.b_smooth.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt_of_eq 0
          (c₀.hasDerivAt_symm_line hz₀ d) (by simp)
      have hprod := hB.fun_mul (hasDerivAt_id (0 : ℝ))
      have hev := gtube_eventually_line_mem c₀.ψ.open_target hz₀ d
      have hcongr : (fun s : ℝ => (c i₀).term κ (c₀.h.symm (c₀.ψ.symm (z₀ + s • d)))) =ᶠ[𝓝 0]
          (fun s : ℝ => c₀.b (c₀.ψ.symm (z₀ + s • d)) * id s) := by
        filter_upwards [hev] with s hs
        obtain ⟨hO, hq', hψ⟩ := c₀.psi_q_symm hs
        rw [(c i₀).term_apply_of_mem κ hO, ← hc₀_def, hψ, hq']
        simp [hκz₀, hd]
      have h2 := (hterm i₀ hi₀).unique (hprod.congr_of_eventuallyEq hcongr)
      rw [h2]
      simp only [id, mul_zero, zero_add, mul_one, zero_smul, add_zero]
      rw [hz₀_def, c₀.ψ.left_inv (c₀.q_mem hpO)]
      exact hpb
  · -- the direction `d'`
    have hderiv := c₀.hasDerivAt_line_comp hpO hdiff d'
    have hev := gtube_eventually_line_mem c₀.ψ.open_target hz₀ d'
    have h0 : (fun s : ℝ => gtubeFun c t κ (c₀.h.symm (c₀.ψ.symm (z₀ + s • d')))) =ᶠ[𝓝 0]
        fun _ => (0 : ℝ) := by
      filter_upwards [hev] with s hs
      obtain ⟨hO, -, hψ⟩ := c₀.psi_q_symm hs
      apply gtubeFun_eq_zero hc
      refine ((hc i₀ hi₀ _ hO).1).2 ?_
      rw [hψ]
      simp [hκz₀, hdd]
    exact hderiv.unique ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq h0)

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_circle_reduction.gtube_linearIndependent_of_det, obligation o333, Submission/Obl/hs_neat_normal_disk_circle_reduction/GlobalTube.lean:494-511, lib 73afa41051ce.
/-- Two covectors with a nonzero `2 × 2` minor are linearly independent. -/
theorem gtube_linearIndependent_of_det {a b : E →L[ℝ] ℝ} {w₁ w₂ : E}
    (h : a w₁ * b w₂ - a w₂ * b w₁ ≠ 0) : LinearIndependent ℝ ![a, b] := by
  rw [LinearIndependent.pair_iff]
  intro s t hst
  have h1 : s * a w₁ + t * b w₁ = 0 := by
    have := congrArg (fun f : E →L[ℝ] ℝ => f w₁) hst
    simpa using this
  have h2 : s * a w₂ + t * b w₂ = 0 := by
    have := congrArg (fun f : E →L[ℝ] ℝ => f w₂) hst
    simpa using this
  constructor
  · have : s * (a w₁ * b w₂ - a w₂ * b w₁) = 0 := by
      linear_combination (b w₂) * h1 - (b w₁) * h2
    exact (mul_eq_zero.1 this).resolve_right h
  · have : t * (a w₁ * b w₂ - a w₂ * b w₁) = 0 := by
      linear_combination (a w₁) * h2 - (a w₂) * h1
    exact (mul_eq_zero.1 this).resolve_right h

end Derivative
end GtubeCharts
end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.CircleSurgery
end

section
namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.CircleSurgery
open Set Topology Filter
open scoped ContDiff

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_circle_reduction.exists_global_tube, obligation o333, Submission/Obl/hs_neat_normal_disk_circle_reduction/GlobalTube.lean:517-664, lib 73afa41051ce.
theorem exists_global_tube {Y : Type*} [TopologicalSpace Y] [T2Space Y] {q : Y → E}
    (hq : IsLocalHomeomorph q) {Γ : Set Y} (hΓ : IsCompact Γ)
    {Sa Sb Sa' Sb' : Set Y}
    (hloc : ∀ p ∈ Γ, ∃ (O : Set Y) (ψ : OpenPartialHomeomorph E (ℂ × ℝ)),
      IsOpen O ∧ p ∈ O ∧ InjOn q O ∧ q '' O = ψ.source ∧
      ContDiffOn ℝ ∞ ψ ψ.source ∧ ContDiffOn ℝ ∞ ψ.symm ψ.target ∧
      ∀ x ∈ O, (x ∈ Sa ↔ (ψ (q x)).2 = 0) ∧ (x ∈ Sb ↔ (ψ (q x)).1.im = 0) ∧
        (x ∈ Sa' ↔ (ψ (q x)).2 = 0 ∧ 0 < (ψ (q x)).1.im) ∧
        (x ∈ Sb' ↔ (ψ (q x)).1.im = 0 ∧ 0 < (ψ (q x)).2))
    (hΓab : Γ ⊆ Sa ∩ Sb) :
    ∃ (W : Set Y) (u v : Y → ℝ), TubeFunctions q W u v ∧ Γ ⊆ W ∧
      ∀ x ∈ W, (u x = 0 ↔ x ∈ Sa) ∧ (v x = 0 ↔ x ∈ Sb) ∧
        (x ∈ Sa → (0 < v x ↔ x ∈ Sa')) ∧ (x ∈ Sb → (0 < u x ↔ x ∈ Sb')) := by
  classical
  have hqc : Continuous q := hq.continuous
  -- a chart with a bump function at every point of `Γ`
  have hchart : ∀ p : Γ, ∃ c : GtubeChart q, (p : Y) ∈ c.O ∧ 0 < c.b (q p) ∧
      ∀ x ∈ c.O, (x ∈ Sa ↔ (c.ψ (q x)).2 = 0) ∧ (x ∈ Sb ↔ (c.ψ (q x)).1.im = 0) ∧
        (x ∈ Sa' ↔ (c.ψ (q x)).2 = 0 ∧ 0 < (c.ψ (q x)).1.im) ∧
        (x ∈ Sb' ↔ (c.ψ (q x)).1.im = 0 ∧ 0 < (c.ψ (q x)).2) := by
    rintro ⟨p, hp⟩
    obtain ⟨O, ψ, hO, hpO, hinj, himg, hψ, hψs, hspec⟩ := hloc p hp
    have : Nonempty Y := ⟨p⟩
    have hqp : q p ∈ ψ.source := himg ▸ mem_image_of_mem q hpO
    obtain ⟨b, hbt, hbc, hbs, hbr, hb1⟩ :=
      exists_contDiff_tsupport_subset (n := ⊤) (ψ.open_source.mem_nhds hqp)
    have hb : 0 < b (q p) := by rw [hb1]; exact one_pos
    exact ⟨⟨O, ψ, OpenPartialHomeomorph.ofContinuousOpen (hinj.toPartialEquiv q O)
      hqc.continuousOn hq.isOpenMap hO, b, rfl, himg, fun _ => rfl, hψ, hψs, hbs,
      fun ξ => (hbr (mem_range_self ξ)).1, hbt, hbc⟩, hpO, hb, hspec⟩
  choose c hcp hcb hcspec using hchart
  -- finitely many of them cover `Γ` by the sets where their bumps are positive
  obtain ⟨t, ht⟩ := hΓ.elim_finite_subcover
    (fun p : Γ => (c p).O ∩ q ⁻¹' {ξ | 0 < (c p).b ξ})
    (fun p => (c p).isOpen_O.inter
      ((isOpen_lt continuous_const (c p).b_smooth.continuous).preimage hqc))
    (fun p hp => mem_iUnion.2 ⟨⟨p, hp⟩, hcp _, hcb _⟩)
  have hact : ∀ x ∈ ⋃ i ∈ t, (c i).O ∩ q ⁻¹' {ξ | 0 < (c i).b ξ},
      ∃ i ∈ t, x ∈ (c i).O ∧ 0 < (c i).b (q x) := by
    intro x hx
    simp only [mem_iUnion, mem_inter_iff, mem_preimage] at hx
    obtain ⟨i, hi, hxO, hxb⟩ := hx
    exact ⟨i, hi, hxO, hxb⟩
  -- the two coordinates
  set κu : ℂ × ℝ →L[ℝ] ℝ := ContinuousLinearMap.snd ℝ ℂ ℝ
  set κv : ℂ × ℝ →L[ℝ] ℝ := Complex.imCLM.comp (ContinuousLinearMap.fst ℝ ℂ ℝ)
  have hκu : ∀ z : ℂ × ℝ, κu z = z.2 := fun z => rfl
  have hκv : ∀ z : ℂ × ℝ, κv z = z.1.im := fun z => rfl
  have hspecu : ∀ i ∈ t, (c i).Spec κu κv Sa Sb Sb' := fun i _ x hx => by
    simp only [hκu, hκv]
    exact ⟨(hcspec i x hx).1, (hcspec i x hx).2.1, (hcspec i x hx).2.2.2⟩
  have hspecv : ∀ i ∈ t, (c i).Spec κv κu Sb Sa Sa' := fun i _ x hx => by
    simp only [hκu, hκv]
    exact ⟨(hcspec i x hx).2.1, (hcspec i x hx).1, (hcspec i x hx).2.2.1⟩
  set dt : ℂ × ℝ := ((0 : ℂ), (1 : ℝ))
  set dim : ℂ × ℝ := (Complex.I, (0 : ℝ))
  have hdt_u : κu dt = 1 := by rw [hκu]
  have hdt_v : κv dt = 0 := by rw [hκv]; simp [dt]
  have hdim_u : κu dim = 0 := by rw [hκu]
  have hdim_v : κv dim = 1 := by rw [hκv]; simp [dim]
  have hdt_n : ‖dt‖ ≤ 1 := by simp [dt, Prod.norm_def]
  have hdim_n : ‖dim‖ ≤ 1 := by simp [dim, Prod.norm_def]
  set u := gtubeFun c t κu
  set v := gtubeFun c t κv
  -- the union of the open sets on which `u, v` are tube functions
  set W₁ := {y : Y | ∃ N : Set Y, y ∈ N ∧ TubeFunctions q N u v}
  have hW₁ : TubeFunctions q W₁ u v := by
    refine ⟨?_, fun y ⟨N, hyN, hN⟩ => ?_⟩
    · rw [isOpen_iff_forall_mem_open]
      rintro y ⟨N, hyN, hN⟩
      exact ⟨N, fun y' hy' => ⟨N, hy', hN⟩, hN.1, hyN⟩
    · obtain ⟨e, hye, hsub, heq, hu, hv, hli⟩ := hN.2 y hyN
      exact ⟨e, hye, fun y' hy' => ⟨N, hsub hy', hN⟩, heq, hu, hv, hli⟩
  -- it contains `Γ`: the differentials are independent along `Γ`
  have hΓW₁ : Γ ⊆ W₁ := by
    intro p hp
    obtain ⟨i₀, hi₀, hpO, hpb⟩ := hact p (ht hp)
    have hpa := (hΓab hp).1
    have hpb' := (hΓab hp).2
    set c₀ := c i₀
    set e₀ := c₀.h with he₀_def
    have he₀ : ∀ x ∈ e₀.source, e₀ x = q x := fun x _ => c₀.h_apply x
    have hqp : q p ∈ e₀.target := by rw [he₀_def, c₀.h_target]; exact c₀.q_mem hpO
    set L := fderiv ℝ c₀.ψ.symm (c₀.ψ (q p))
    obtain ⟨hu1, hu2⟩ :=
      gtube_fderiv_pos_and_zero hspecu hdt_u hdt_v hdim_u hi₀ hpO hpb hpa hpb'
    obtain ⟨hv1, hv2⟩ :=
      gtube_fderiv_pos_and_zero hspecv hdim_v hdim_u hdt_v hi₀ hpO hpb hpb' hpa
    have hcu := contDiffOn_gtubeFun_comp c t κu he₀
    have hcv := contDiffOn_gtubeFun_comp c t κv he₀
    have hfu := hcu.continuousOn_fderiv_of_isOpen e₀.open_target (by simp)
    have hfv := hcv.continuousOn_fderiv_of_isOpen e₀.open_target (by simp)
    have hDc : ContinuousOn (fun ξ => fderiv ℝ (u ∘ e₀.symm) ξ (L dt) *
        fderiv ℝ (v ∘ e₀.symm) ξ (L dim) -
        fderiv ℝ (u ∘ e₀.symm) ξ (L dim) * fderiv ℝ (v ∘ e₀.symm) ξ (L dt)) e₀.target :=
      ((hfu.clm_apply continuousOn_const).mul (hfv.clm_apply continuousOn_const)).sub
        ((hfu.clm_apply continuousOn_const).mul (hfv.clm_apply continuousOn_const))
    set U := e₀.target ∩ (fun ξ => fderiv ℝ (u ∘ e₀.symm) ξ (L dt) *
        fderiv ℝ (v ∘ e₀.symm) ξ (L dim) -
        fderiv ℝ (u ∘ e₀.symm) ξ (L dim) * fderiv ℝ (v ∘ e₀.symm) ξ (L dt)) ⁻¹' Ioi 0
    have hU : IsOpen U := hDc.isOpen_inter_preimage e₀.open_target isOpen_Ioi
    have hpU : q p ∈ U := by
      refine ⟨hqp, ?_⟩
      simp only [mem_preimage, mem_Ioi]
      rw [hu2, hv2, zero_mul, sub_zero]
      exact mul_pos hu1 hv1
    set N := e₀.source ∩ e₀ ⁻¹' U
    have hN : IsOpen N := e₀.isOpen_inter_preimage hU
    have hpN : p ∈ N := ⟨by rw [he₀_def, c₀.h_source]; exact hpO, by
      simp only [mem_preimage, he₀_def, c₀.h_apply]; exact hpU⟩
    refine ⟨N, hpN, hN, fun y hy => ?_⟩
    refine ⟨e₀.restrOpen N hN, ⟨hy.1, hy⟩, fun x hx => hx.2, fun x hx => he₀ x hx.1,
      hcu.mono fun ξ hξ => hξ.1, hcv.mono fun ξ hξ => hξ.1, fun ξ hξ => ?_⟩
    have hξt : ξ ∈ e₀.target := hξ.1
    have hξN : e₀.symm ξ ∈ N := hξ.2
    have hξU : ξ ∈ U := by
      have := hξN.2
      rwa [mem_preimage, e₀.right_inv hξt] at this
    have hdet : fderiv ℝ (u ∘ e₀.symm) ξ (L dt) * fderiv ℝ (v ∘ e₀.symm) ξ (L dim) -
        fderiv ℝ (u ∘ e₀.symm) ξ (L dim) * fderiv ℝ (v ∘ e₀.symm) ξ (L dt) ≠ 0 :=
      ne_of_gt hξU.2
    exact gtube_linearIndependent_of_det hdet
  -- the signs of the local coordinates agree near `Γ`
  set Cons := {x : Y | (∀ i ∈ t, ∀ j ∈ t, x ∈ (c i).O → 0 < (c i).b (q x) → x ∈ (c j).O →
      0 < (c j).b (q x) → 0 < κu ((c i).ψ (q x)) → 0 < κu ((c j).ψ (q x))) ∧
    (∀ i ∈ t, ∀ j ∈ t, x ∈ (c i).O → 0 < (c i).b (q x) → x ∈ (c j).O →
      0 < (c j).b (q x) → 0 < κv ((c i).ψ (q x)) → 0 < κv ((c j).ψ (q x)))}
  have hΓCons : Γ ⊆ interior Cons := by
    intro p hp
    rw [mem_interior_iff_mem_nhds]
    exact (gtube_eventually_cons hqc hspecu hdt_u hdt_v hdt_n (hΓab hp).1 (hΓab hp).2).and
      (gtube_eventually_cons hqc hspecv hdim_v hdim_u hdim_n (hΓab hp).2 (hΓab hp).1)
  have hW₃ : IsOpen (⋃ i ∈ t, (c i).O ∩ q ⁻¹' {ξ | 0 < (c i).b ξ}) :=
    isOpen_biUnion fun i _ => (c i).isOpen_O.inter
      ((isOpen_lt continuous_const (c i).b_smooth.continuous).preimage hqc)
  refine ⟨W₁ ∩ interior Cons ∩ ⋃ i ∈ t, (c i).O ∩ q ⁻¹' {ξ | 0 < (c i).b ξ}, u, v,
    hW₁.mono ((hW₁.1.inter isOpen_interior).inter hW₃) fun x hx => hx.1.1,
    fun p hp => ⟨⟨hΓW₁ hp, hΓCons hp⟩, ht hp⟩, ?_⟩
  rintro x ⟨⟨-, hxC⟩, hx3⟩
  have hxC' := interior_subset hxC
  have hxa := hact x hx3
  refine ⟨⟨fun h => ?_, fun h => gtubeFun_eq_zero hspecu h⟩,
    ⟨fun h => ?_, fun h => gtubeFun_eq_zero hspecv h⟩,
    fun h => gtubeFun_pos_iff hspecv h hxa, fun h => gtubeFun_pos_iff hspecu h hxa⟩
  · by_contra hx
    exact gtubeFun_ne_zero hspecu hx hxa hxC'.1 h
  · by_contra hx
    exact gtubeFun_ne_zero hspecv hx hxa hxC'.2 h

end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.CircleSurgery
end
end
