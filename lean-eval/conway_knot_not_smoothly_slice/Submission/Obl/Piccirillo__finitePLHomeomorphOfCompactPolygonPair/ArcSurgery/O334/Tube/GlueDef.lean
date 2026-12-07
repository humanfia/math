
import Mathlib
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.ArcSurgery.O334.ArcData
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.ArcSurgery.O334.Basic
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.ArcSurgery.O334.Immersion
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.ArcSurgery.O334.Tube.Arc
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.ArcSurgery.O334.Tube.Calculus
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.ArcSurgery.O334.Tube.Chain
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.ArcSurgery.O334.Tube.Chart

noncomputable section

open _root_.Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.SmoothDisk.Source.Obl


section
section
namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.ArcSurgery.Source.Obl.hs_neat_normal_disk_arc_reduction
open Set Topology Filter
open scoped ContDiff Classical
variable {Y : Type*} [TopologicalSpace Y] [T2Space Y]
variable {q : Y → E} {ρ : E → ℝ} {d : C(Disk, Y)} {ad : ArcData d} {Gα Gβ : Set Disk}
section ArcCoordinate
variable {C : TubeChart q ρ d ad Gα Gβ}

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.glueDef_side_between, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/Tube/GlueDef.lean:33-38, lib 73afa41051ce.
private theorem glueDef_side_between {k : ChartKind} {w x z u : ℝ} (hx : k.side w x)
    (hz : k.side w z) (hxu : x ≤ u) (huz : u ≤ z) : k.side w u := by
  cases k with
  | interior => trivial
  | start => exact le_trans (show w ≤ x from hx) hxu
  | finish => exact le_trans huz (show z ≤ w from hz)

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.glueDef_q_mem_source, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/Tube/GlueDef.lean:40-42, lib 73afa41051ce.
private theorem glueDef_q_mem_source {y : Y} (hy : y ∈ C.O) : q y ∈ C.Φ.source := by
  rw [C.source_eq]
  exact mem_image_of_mem q hy

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.glueDef_coord_eq, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/Tube/GlueDef.lean:44-46, lib 73afa41051ce.
private theorem glueDef_coord_eq (hG : ArcNbhds ad Gα Gβ) {t : unitInterval}
    (h : ad.γ t ∈ C.O) : C.Φ (q (ad.γ t)) = ((C.Φ (q (ad.γ t))).1, 0, 0) :=
  Prod.ext rfl (TubeChart.coord_γ hG h)

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.glueDef_exists_γ_coord, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/Tube/GlueDef.lean:48-60, lib 73afa41051ce.
private theorem glueDef_exists_γ_coord (hG : ArcNbhds ad Gα Gβ) {u : ℝ}
    (hu : ((u, 0, 0) : ℝ × ℝ × ℝ) ∈ C.Φ.target) (hside : C.kind.side C.w u) :
    ∃ t, ad.γ t ∈ C.O ∧ (C.Φ (q (ad.γ t))).1 = u := by
  have hx : C.Φ.symm (u, 0, 0) ∈ q '' C.O := by
    rw [← C.source_eq]
    exact C.Φ.map_target hu
  obtain ⟨y, hy, hqy⟩ := hx
  have hΦ : C.Φ (q y) = (u, 0, 0) := by
    rw [hqy]
    exact C.Φ.right_inv hu
  obtain ⟨t, rfl⟩ := TubeChart.exists_γ_of_axis hG hy (by rw [hΦ]) (by rw [hΦ])
    (by rw [hΦ]; exact hside)
  exact ⟨t, hy, by rw [hΦ]⟩

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.glueDef_target_nhds, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/Tube/GlueDef.lean:62-73, lib 73afa41051ce.
private theorem glueDef_target_nhds (hG : ArcNbhds ad Gα Gβ) {s : unitInterval}
    (hs : ad.γ s ∈ C.O) :
    ∃ δ > 0, ∀ u : ℝ, dist u (C.Φ (q (ad.γ s))).1 < δ →
      ((u, 0, 0) : ℝ × ℝ × ℝ) ∈ C.Φ.target := by
  have hmem : (((C.Φ (q (ad.γ s))).1, 0, 0) : ℝ × ℝ × ℝ) ∈ C.Φ.target := by
    rw [← glueDef_coord_eq hG hs]
    exact C.coord_mem_target hs
  have hcont : Continuous fun u : ℝ => ((u, 0, 0) : ℝ × ℝ × ℝ) :=
    continuous_id.prodMk continuous_const
  obtain ⟨δ, hδ, h⟩ :=
    Metric.eventually_nhds_iff.1 (hcont.continuousAt.eventually (C.Φ.open_target.mem_nhds hmem))
  exact ⟨δ, hδ, fun u hu => h hu⟩

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.glueDef_exists_up, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/Tube/GlueDef.lean:75-83, lib 73afa41051ce.
private theorem glueDef_exists_up {a₀ b c δ : ℝ} (hb : a₀ < b) (hc : a₀ < c) (hδ : 0 < δ) :
    ∃ u, a₀ < u ∧ u < b ∧ dist u a₀ < δ ∧ u ≤ c := by
  have h1 : a₀ < min (min ((a₀ + b) / 2) (a₀ + δ / 2)) c :=
    lt_min (lt_min (by linarith) (by linarith)) hc
  have h2 := (min_le_left (min ((a₀ + b) / 2) (a₀ + δ / 2)) c).trans (min_le_left _ _)
  have h3 := (min_le_left (min ((a₀ + b) / 2) (a₀ + δ / 2)) c).trans (min_le_right _ _)
  refine ⟨min (min ((a₀ + b) / 2) (a₀ + δ / 2)) c, h1, by linarith, ?_, min_le_right _ _⟩
  rw [Real.dist_eq, abs_of_pos (sub_pos.2 h1)]
  linarith

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.glueDef_exists_down, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/Tube/GlueDef.lean:85-93, lib 73afa41051ce.
private theorem glueDef_exists_down {a₀ b c δ : ℝ} (hb : b < a₀) (hc : c < a₀) (hδ : 0 < δ) :
    ∃ u, u < a₀ ∧ b < u ∧ dist u a₀ < δ ∧ c ≤ u := by
  have h1 : max (max ((a₀ + b) / 2) (a₀ - δ / 2)) c < a₀ :=
    max_lt (max_lt (by linarith) (by linarith)) hc
  have h2 := (le_max_left ((a₀ + b) / 2) (a₀ - δ / 2)).trans (le_max_left _ c)
  have h3 := (le_max_right ((a₀ + b) / 2) (a₀ - δ / 2)).trans (le_max_left _ c)
  refine ⟨max (max ((a₀ + b) / 2) (a₀ - δ / 2)) c, h1, by linarith, ?_, le_max_right _ _⟩
  rw [Real.dist_eq, abs_of_neg (sub_neg.2 h1)]
  linarith

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.glueDef_eventually_lt_of_fill, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/Tube/GlueDef.lean:95-107, lib 73afa41051ce.
private theorem glueDef_eventually_lt_of_fill {S : Set unitInterval} {a : unitInterval → ℝ}
    {s : unitInterval} (hS : S ∈ 𝓝 s) (hmono : StrictMonoOn a S) {b : ℝ}
    (hfill : ∀ t₁ ∈ S, s < t₁ → ∃ t₂ ∈ S, s < t₂ ∧ a t₂ < b) (hb : a s < b) :
    ∀ᶠ t in 𝓝 s, a t < b := by
  by_cases hex : ∃ t₁ ∈ S, s < t₁
  · obtain ⟨t₁, ht₁, hst₁⟩ := hex
    obtain ⟨t₂, ht₂, hst₂, hb₂⟩ := hfill t₁ ht₁ hst₁
    filter_upwards [hS, Iio_mem_nhds hst₂] with t ht htt₂
    exact (hmono ht ht₂ htt₂).trans hb₂
  · push Not at hex
    have hs : s ∈ S := mem_of_mem_nhds hS
    filter_upwards [hS] with t ht
    exact lt_of_le_of_lt ((hmono.le_iff_le ht hs).2 (hex t ht)) hb

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.glueDef_eventually_gt_of_fill, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/Tube/GlueDef.lean:109-121, lib 73afa41051ce.
private theorem glueDef_eventually_gt_of_fill {S : Set unitInterval} {a : unitInterval → ℝ}
    {s : unitInterval} (hS : S ∈ 𝓝 s) (hmono : StrictMonoOn a S) {b : ℝ}
    (hfill : ∀ t₁ ∈ S, t₁ < s → ∃ t₂ ∈ S, t₂ < s ∧ b < a t₂) (hb : b < a s) :
    ∀ᶠ t in 𝓝 s, b < a t := by
  by_cases hex : ∃ t₁ ∈ S, t₁ < s
  · obtain ⟨t₁, ht₁, hst₁⟩ := hex
    obtain ⟨t₂, ht₂, hst₂, hb₂⟩ := hfill t₁ ht₁ hst₁
    filter_upwards [hS, Ioi_mem_nhds hst₂] with t ht htt₂
    exact hb₂.trans (hmono ht₂ ht htt₂)
  · push Not at hex
    have hs : s ∈ S := mem_of_mem_nhds hS
    filter_upwards [hS] with t ht
    exact lt_of_lt_of_le hb ((hmono.le_iff_le hs ht).2 (hex t ht))

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.glueDef_tendsto_coord, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/Tube/GlueDef.lean:123-160, lib 73afa41051ce.
/-- The `a`-coordinate of a tube chart is continuous along the arc. -/
private theorem glueDef_tendsto_coord (hG : ArcNbhds ad Gα Gβ) {s : unitInterval}
    (hs : ad.γ s ∈ C.O) :
    Tendsto (fun t => (C.Φ (q (ad.γ t))).1) (𝓝 s) (𝓝 (C.Φ (q (ad.γ s))).1) := by
  have hS : {t | ad.γ t ∈ C.O} ∈ 𝓝 s := (C.isOpen_O.preimage ad.continuous_γ).mem_nhds hs
  have hmono : StrictMonoOn (fun t => (C.Φ (q (ad.γ t))).1) {t | ad.γ t ∈ C.O} :=
    fun t₁ h₁ t₂ h₂ h => C.mono t₁ t₂ h₁ h₂ h
  obtain ⟨δ, hδ, hball⟩ := glueDef_target_nhds hG hs
  rw [tendsto_order]
  constructor
  · intro b hb
    refine glueDef_eventually_gt_of_fill hS hmono ?_ hb
    intro t₁ ht₁ hts
    have h₁ : (C.Φ (q (ad.γ t₁))).1 < (C.Φ (q (ad.γ s))).1 := C.mono t₁ s ht₁ hs hts
    obtain ⟨u, hu1, hu2, hu3, hu4⟩ := glueDef_exists_down hb h₁ hδ
    have hside : C.kind.side C.w u :=
      glueDef_side_between (TubeChart.side_γ hG ht₁) (TubeChart.side_γ hG hs) hu4 hu1.le
    obtain ⟨t₂, ht₂, ht₂u⟩ := glueDef_exists_γ_coord hG (hball u hu3) hside
    refine ⟨t₂, ht₂, ?_, ?_⟩
    · have h : (C.Φ (q (ad.γ t₂))).1 < (C.Φ (q (ad.γ s))).1 := by rw [ht₂u]; exact hu1
      exact (hmono.lt_iff_lt ht₂ hs).1 h
    · show b < (C.Φ (q (ad.γ t₂))).1
      rw [ht₂u]
      exact hu2
  · intro b hb
    refine glueDef_eventually_lt_of_fill hS hmono ?_ hb
    intro t₁ ht₁ hst
    have h₁ : (C.Φ (q (ad.γ s))).1 < (C.Φ (q (ad.γ t₁))).1 := C.mono s t₁ hs ht₁ hst
    obtain ⟨u, hu1, hu2, hu3, hu4⟩ := glueDef_exists_up hb h₁ hδ
    have hside : C.kind.side C.w u :=
      glueDef_side_between (TubeChart.side_γ hG hs) (TubeChart.side_γ hG ht₁) hu1.le hu4
    obtain ⟨t₂, ht₂, ht₂u⟩ := glueDef_exists_γ_coord hG (hball u hu3) hside
    refine ⟨t₂, ht₂, ?_, ?_⟩
    · have h : (C.Φ (q (ad.γ s))).1 < (C.Φ (q (ad.γ t₂))).1 := by rw [ht₂u]; exact hu1
      exact (hmono.lt_iff_lt hs ht₂).1 h
    · show (C.Φ (q (ad.γ t₂))).1 < b
      rw [ht₂u]
      exact hu2

end ArcCoordinate
end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.ArcSurgery.Source.Obl.hs_neat_normal_disk_arc_reduction
end
end

section
section
namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.ArcSurgery.Source.Obl.hs_neat_normal_disk_arc_reduction
open Set Topology Filter
open scoped ContDiff Classical
variable {Y : Type*} [TopologicalSpace Y] [T2Space Y]
variable {q : Y → E} {ρ : E → ℝ} {d : C(Disk, Y)} {ad : ArcData d} {Gα Gβ : Set Disk}
namespace ChainData
variable (c : ChainData q ρ d ad Gα Gβ)

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.ChainData.chartMap, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/Tube/GlueDef.lean:168-169, lib 73afa41051ce.
/-- The reparametrized chart map of `D k`, on `E`. -/
def chartMap (k : ℕ) (x : E) : ℝ × ℝ × ℝ := (c.G k ((c.D k).Φ x).1, ((c.D k).Φ x).2)

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.ChainData.F, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/Tube/GlueDef.lean:171-174, lib 73afa41051ce.
/-- The glued tube function. -/
def F (y : Y) : ℝ × ℝ × ℝ :=
  (∑ k ∈ Finset.range (c.n + 1), c.ψ k y)⁻¹ •
    ∑ k ∈ Finset.range (c.n + 1), c.ψ k y • c.chartMap k (q y)

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.ChainData.L, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/Tube/GlueDef.lean:176-177, lib 73afa41051ce.
/-- The length of the tube. -/
def L : ℝ := c.G c.n (c.D c.n).w

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.ChainData.active, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/Tube/GlueDef.lean:179-181, lib 73afa41051ce.
/-- The charts of the chain through `γ s`. -/
def active (s : unitInterval) : Finset ℕ :=
  (Finset.range (c.n + 1)).filter fun k => ad.γ s ∈ (c.D k).O

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.ChainData.mem_active, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/Tube/GlueDef.lean:183-186, lib 73afa41051ce.
theorem mem_active {k : ℕ} {s : unitInterval} :
    k ∈ c.active s ↔ k ≤ c.n ∧ ad.γ s ∈ (c.D k).O := by
  unfold active
  rw [Finset.mem_filter, Finset.mem_range, Nat.lt_add_one_iff]

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.ChainData.glueDef_mem_O_of_pos, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/Tube/GlueDef.lean:188-192, lib 73afa41051ce.
/-- A positive bump forces the point into the chart. -/
private theorem glueDef_mem_O_of_pos {k : ℕ} {y : Y} (h : 0 < c.ψ k y) : y ∈ (c.D k).O := by
  by_contra hy
  rw [c.ψ_zero k y fun hK => hy (c.K_sub k hK)] at h
  exact lt_irrefl _ h

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.ChainData.ψ_nonneg, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/Tube/GlueDef.lean:194-198, lib 73afa41051ce.
theorem ψ_nonneg (k : ℕ) (y : Y) : 0 ≤ c.ψ k y := by
  by_cases hy : y ∈ (c.D k).O
  · rw [c.ψ_eq k y hy]
    exact c.χ_nonneg k _
  · rw [c.ψ_zero k y fun hK => hy (c.K_sub k hK)]

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.ChainData.continuous_ψ, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/Tube/GlueDef.lean:200-212, lib 73afa41051ce.
theorem continuous_ψ (hq : Continuous q) (k : ℕ) : Continuous (c.ψ k) := by
  rw [continuous_iff_continuousAt]
  intro y
  by_cases hy : y ∈ (c.D k).O
  · have h : (fun y => c.χ k (q y)) =ᶠ[𝓝 y] c.ψ k := by
      filter_upwards [(c.D k).isOpen_O.mem_nhds hy] with x hx
      exact (c.ψ_eq k x hx).symm
    exact ((c.χ_smooth k).continuous.comp hq).continuousAt.congr h
  · have hyK : y ∉ c.K k := fun hK => hy (c.K_sub k hK)
    have h : (fun _ => (0 : ℝ)) =ᶠ[𝓝 y] c.ψ k := by
      filter_upwards [(c.K_compact k).isClosed.isOpen_compl.mem_nhds hyK] with x hx
      exact (c.ψ_zero k x hx).symm
    exact continuousAt_const.congr h

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.ChainData.eventually_ψ_eq_zero, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/Tube/GlueDef.lean:214-218, lib 73afa41051ce.
theorem eventually_ψ_eq_zero (k : ℕ) {s : unitInterval} (h : ad.γ s ∉ (c.D k).O) :
    ∀ᶠ y in 𝓝 (ad.γ s), c.ψ k y = 0 := by
  filter_upwards [(c.K_compact k).isClosed.isOpen_compl.mem_nhds
    (fun hK => h (c.K_sub k hK))] with y hy
  exact c.ψ_zero k y hy

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.ChainData.active_zero, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/Tube/GlueDef.lean:220-228, lib 73afa41051ce.
theorem active_zero : c.active 0 = {0} := by
  ext k
  rw [c.mem_active, Finset.mem_singleton]
  constructor
  · rintro ⟨hk, hmem⟩
    by_contra hne
    exact c.start_only k hk hne hmem
  · rintro rfl
    exact ⟨Nat.zero_le _, c.start_mem⟩

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.ChainData.active_one, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/Tube/GlueDef.lean:230-238, lib 73afa41051ce.
theorem active_one : c.active 1 = {c.n} := by
  ext k
  rw [c.mem_active, Finset.mem_singleton]
  constructor
  · rintro ⟨hk, hmem⟩
    by_contra hne
    exact c.finish_only k hk hne hmem
  · rintro rfl
    exact ⟨le_rfl, c.finish_mem⟩

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.ChainData.exists_pos, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/Tube/GlueDef.lean:240-242, lib 73afa41051ce.
theorem exists_pos (s : unitInterval) : ∃ k ∈ c.active s, 0 < c.ψ k (ad.γ s) := by
  obtain ⟨k, hk, hpos⟩ := c.cover s
  exact ⟨k, c.mem_active.2 ⟨hk, c.glueDef_mem_O_of_pos hpos⟩, hpos⟩

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.ChainData.eventually_F_eq, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/Tube/GlueDef.lean:244-281, lib 73afa41051ce.
/-- Near `γ s`, the glued function is the weighted average of the active chart maps. -/
theorem eventually_F_eq (hq : Continuous q) (s : unitInterval) :
    ∀ᶠ y in 𝓝 (ad.γ s), (∀ k ∈ c.active s, y ∈ (c.D k).O) ∧
      0 < ∑ k ∈ c.active s, c.χ k (q y) ∧
      c.F y = (∑ k ∈ c.active s, c.χ k (q y))⁻¹ •
        ∑ k ∈ c.active s, c.χ k (q y) • c.chartMap k (q y) := by
  have h1 : ∀ᶠ y in 𝓝 (ad.γ s), ∀ k ∈ c.active s, y ∈ (c.D k).O :=
    (eventually_all_finset _).2 fun k hk => (c.D k).isOpen_O.mem_nhds (c.mem_active.1 hk).2
  have h2 : ∀ᶠ y in 𝓝 (ad.γ s), ∀ k ∈ Finset.range (c.n + 1), k ∉ c.active s →
      c.ψ k y = 0 := by
    refine (eventually_all_finset _).2 fun k hk => ?_
    by_cases hka : k ∈ c.active s
    · exact Eventually.of_forall fun y h => absurd hka h
    · have hO : ad.γ s ∉ (c.D k).O := fun hO =>
        hka (c.mem_active.2 ⟨Nat.lt_add_one_iff.1 (Finset.mem_range.1 hk), hO⟩)
      filter_upwards [c.eventually_ψ_eq_zero k hO] with y hy _ using hy
  have h3 : ∀ᶠ y in 𝓝 (ad.γ s), 0 < ∑ k ∈ c.active s, c.ψ k y := by
    obtain ⟨k₀, hk₀, hpos⟩ := c.exists_pos s
    have hcont : Continuous fun y => ∑ k ∈ c.active s, c.ψ k y :=
      continuous_finsetSum _ fun k _ => c.continuous_ψ hq k
    have h0 : 0 < ∑ k ∈ c.active s, c.ψ k (ad.γ s) :=
      lt_of_lt_of_le hpos (Finset.single_le_sum (fun k _ => c.ψ_nonneg k _) hk₀)
    exact hcont.continuousAt.eventually (lt_mem_nhds h0)
  filter_upwards [h1, h2, h3] with y hy1 hy2 hy3
  have hψχ : ∀ k ∈ c.active s, c.ψ k y = c.χ k (q y) := fun k hk => c.ψ_eq k y (hy1 k hk)
  have hsub : c.active s ⊆ Finset.range (c.n + 1) := Finset.filter_subset _ _
  have hsum0 : ∑ k ∈ c.active s, c.ψ k y = ∑ k ∈ c.active s, c.χ k (q y) :=
    Finset.sum_congr rfl hψχ
  have hsum1 : ∑ k ∈ Finset.range (c.n + 1), c.ψ k y = ∑ k ∈ c.active s, c.χ k (q y) := by
    rw [← Finset.sum_subset hsub fun k hk hka => hy2 k hk hka]
    exact hsum0
  have hsum2 : ∑ k ∈ Finset.range (c.n + 1), c.ψ k y • c.chartMap k (q y) =
      ∑ k ∈ c.active s, c.χ k (q y) • c.chartMap k (q y) := by
    rw [← Finset.sum_subset hsub fun k hk hka => by rw [hy2 k hk hka, zero_smul]]
    exact Finset.sum_congr rfl fun k hk => by rw [hψχ k hk]
  refine ⟨hy1, hsum0 ▸ hy3, ?_⟩
  unfold F
  rw [hsum1, hsum2]

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.ChainData.F_γ, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/Tube/GlueDef.lean:283-303, lib 73afa41051ce.
/-- On the arc, the glued function is the common value of the active reparametrized
charts. -/
theorem F_γ (hG : ArcNbhds ad Gα Gβ) (s : unitInterval) {k : ℕ} (hk : k ≤ c.n)
    (hpos : 0 < c.ψ k (ad.γ s)) :
    c.F (ad.γ s) = (c.G k ((c.D k).Φ (q (ad.γ s))).1, 0, 0) := by
  have hterm : ∀ j ∈ Finset.range (c.n + 1), c.ψ j (ad.γ s) • c.chartMap j (q (ad.γ s)) =
      c.ψ j (ad.γ s) • ((c.G k ((c.D k).Φ (q (ad.γ s))).1, 0, 0) : ℝ × ℝ × ℝ) := by
    intro j hj
    rcases (c.ψ_nonneg j (ad.γ s)).eq_or_lt with h0 | hj'
    · rw [← h0, zero_smul, zero_smul]
    · have hjn : j ≤ c.n := Nat.lt_add_one_iff.1 (Finset.mem_range.1 hj)
      have hO : ad.γ s ∈ (c.D j).O := c.glueDef_mem_O_of_pos hj'
      have h2 := TubeChart.coord_γ hG hO
      have hag := c.agree j hjn k hk s hj' hpos
      congr 1
      exact Prod.ext hag h2
  have hW : 0 < ∑ j ∈ Finset.range (c.n + 1), c.ψ j (ad.γ s) :=
    lt_of_lt_of_le hpos (Finset.single_le_sum (fun j _ => c.ψ_nonneg j _)
      (Finset.mem_range.2 (Nat.lt_add_one_iff.2 hk)))
  unfold F
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_smul, inv_smul_smul₀ hW.ne']

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.ChainData.continuousAt_F, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/Tube/GlueDef.lean:305-325, lib 73afa41051ce.
theorem continuousAt_F (hq : Continuous q) (s : unitInterval) :
    ContinuousAt c.F (ad.γ s) := by
  have h := c.eventually_F_eq hq s
  have hW : 0 < ∑ k ∈ c.active s, c.χ k (q (ad.γ s)) := h.self_of_nhds.2.1
  have hχ : ∀ k, Continuous fun y => c.χ k (q y) := fun k => (c.χ_smooth k).continuous.comp hq
  have hcm : ∀ k ∈ c.active s,
      ContinuousAt (fun y => c.χ k (q y) • c.chartMap k (q y)) (ad.γ s) := by
    intro k hk
    have hc := (c.D k).continuousAt_coord hq (c.mem_active.1 hk).2
    have h2 : ContinuousAt (fun y => c.chartMap k (q y)) (ad.γ s) :=
      ((c.G_smooth k).continuous.continuousAt.comp hc.fst).prodMk hc.snd
    exact (hχ k).continuousAt.smul h2
  have hg : ContinuousAt (fun y => (∑ k ∈ c.active s, c.χ k (q y))⁻¹ •
      ∑ k ∈ c.active s, c.χ k (q y) • c.chartMap k (q y)) (ad.γ s) := by
    have ha : ContinuousAt (fun y => (∑ k ∈ c.active s, c.χ k (q y))⁻¹) (ad.γ s) :=
      ((continuous_finsetSum _ fun k _ => hχ k).continuousAt).inv₀ hW.ne'
    have hb : ContinuousAt
        (fun y => ∑ k ∈ c.active s, c.χ k (q y) • c.chartMap k (q y)) (ad.γ s) :=
      tendsto_finsetSum _ hcm
    exact ha.smul hb
  exact hg.congr (h.mono fun y hy => hy.2.2.symm)

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.ChainData.glueDef_eventually_ψ_γ_pos, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/Tube/GlueDef.lean:327-355, lib 73afa41051ce.
/-- Along the arc, a positive bump stays positive nearby. -/
private theorem glueDef_eventually_ψ_γ_pos (hG : ArcNbhds ad Gα Gβ) {k : ℕ}
    {s : unitInterval} (hpos : 0 < c.ψ k (ad.γ s)) : ∀ᶠ t in 𝓝 s, 0 < c.ψ k (ad.γ t) := by
  have hs : ad.γ s ∈ (c.D k).O := c.glueDef_mem_O_of_pos hpos
  have hmem : (((c.D k).Φ (q (ad.γ s))).1, (0 : ℝ), (0 : ℝ)) ∈ (c.D k).Φ.target := by
    rw [← glueDef_coord_eq hG hs]
    exact (c.D k).coord_mem_target hs
  have hval : 0 < c.χ k ((c.D k).Φ.symm (((c.D k).Φ (q (ad.γ s))).1, 0, 0)) := by
    rw [← glueDef_coord_eq hG hs, (c.D k).Φ.left_inv (glueDef_q_mem_source hs),
      ← c.ψ_eq k _ hs]
    exact hpos
  have hemb : Continuous fun u : ℝ => ((u, 0, 0) : ℝ × ℝ × ℝ) :=
    continuous_id.prodMk continuous_const
  have hsymm : ContinuousAt (fun u : ℝ => (c.D k).Φ.symm (u, 0, 0))
      (((c.D k).Φ (q (ad.γ s))).1) :=
    ContinuousAt.comp (f := fun u : ℝ => ((u, 0, 0) : ℝ × ℝ × ℝ))
      ((c.D k).Φ.continuousAt_symm hmem) hemb.continuousAt
  have hcont : ContinuousAt (fun u : ℝ => c.χ k ((c.D k).Φ.symm (u, 0, 0)))
      (((c.D k).Φ (q (ad.γ s))).1) :=
    (c.χ_smooth k).continuous.continuousAt.comp hsymm
  have hS : {t | ad.γ t ∈ (c.D k).O} ∈ 𝓝 s :=
    ((c.D k).isOpen_O.preimage ad.continuous_γ).mem_nhds hs
  filter_upwards [hS, (glueDef_tendsto_coord hG hs).eventually
    (hcont.eventually (lt_mem_nhds hval))] with t ht hχ
  have ht' : ad.γ t ∈ (c.D k).O := ht
  have hχ' : 0 < c.χ k ((c.D k).Φ.symm (((c.D k).Φ (q (ad.γ t))).1, 0, 0)) := hχ
  rw [← glueDef_coord_eq hG ht', (c.D k).Φ.left_inv (glueDef_q_mem_source ht')] at hχ'
  rw [c.ψ_eq k _ ht']
  exact hχ'

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.ChainData.γ_mono, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/Tube/GlueDef.lean:357-369, lib 73afa41051ce.
theorem γ_mono (hG : ArcNbhds ad Gα Gβ) : StrictMono fun s => (c.F (ad.γ s)).1 := by
  apply strictMono_of_locally_strictMonoOn
  intro s
  obtain ⟨k, hk, hpos⟩ := c.exists_pos s
  have hkn : k ≤ c.n := (c.mem_active.1 hk).1
  refine ⟨{t | 0 < c.ψ k (ad.γ t)}, c.glueDef_eventually_ψ_γ_pos hG hpos, ?_⟩
  intro t₁ ht₁ t₂ ht₂ h12
  have e₁ := c.F_γ hG t₁ hkn ht₁
  have e₂ := c.F_γ hG t₂ hkn ht₂
  show (c.F (ad.γ t₁)).1 < (c.F (ad.γ t₂)).1
  rw [e₁, e₂]
  exact strictMono_of_deriv_pos (c.G_deriv_pos k)
    ((c.D k).mono t₁ t₂ (c.glueDef_mem_O_of_pos ht₁) (c.glueDef_mem_O_of_pos ht₂) h12)

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.ChainData.F_γ_zero, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/Tube/GlueDef.lean:371-378, lib 73afa41051ce.
theorem F_γ_zero (hd : GoodImmersion q ρ d) (hG : ArcNbhds ad Gα Gβ) :
    (c.F (ad.γ 0)).1 = 0 := by
  obtain ⟨k, hk, hpos⟩ := c.exists_pos 0
  rw [c.active_zero, Finset.mem_singleton] at hk
  subst hk
  rw [c.F_γ hG 0 (Nat.zero_le _) hpos]
  show c.G 0 ((c.D 0).Φ (q (ad.γ 0))).1 = 0
  rw [(TubeChart.kind_of_γ_zero hd hG c.start_mem).2, c.G_start]

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.ChainData.F_γ_one, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/Tube/GlueDef.lean:380-387, lib 73afa41051ce.
theorem F_γ_one (hd : GoodImmersion q ρ d) (hG : ArcNbhds ad Gα Gβ) :
    (c.F (ad.γ 1)).1 = c.L := by
  obtain ⟨k, hk, hpos⟩ := c.exists_pos 1
  rw [c.active_one, Finset.mem_singleton] at hk
  subst hk
  rw [c.F_γ hG 1 le_rfl hpos]
  show c.G c.n ((c.D c.n).Φ (q (ad.γ 1))).1 = c.G c.n (c.D c.n).w
  rw [(TubeChart.kind_of_γ_one hd hG c.finish_mem).2]

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.ChainData.L_pos, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/Tube/GlueDef.lean:389-394, lib 73afa41051ce.
theorem L_pos (hd : GoodImmersion q ρ d) (hG : ArcNbhds ad Gα Gβ) : 0 < c.L := by
  have h01 : (0 : unitInterval) < 1 := by
    rw [← Subtype.coe_lt_coe]
    exact zero_lt_one
  have h : (c.F (ad.γ 0)).1 < (c.F (ad.γ 1)).1 := c.γ_mono hG h01
  rwa [c.F_γ_zero hd hG, c.F_γ_one hd hG] at h

end ChainData
end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.ArcSurgery.Source.Obl.hs_neat_normal_disk_arc_reduction
end
end

section
section
namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.ArcSurgery.Source.Obl.hs_neat_normal_disk_arc_reduction
open Set Topology Filter
open scoped ContDiff Classical
variable {Y : Type*} [TopologicalSpace Y] [T2Space Y]
variable {q : Y → E} {ρ : E → ℝ} {d : C(Disk, Y)} {ad : ArcData d} {Gα Gβ : Set Disk}

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.SmoothChartOn, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/Tube/GlueDef.lean:398-401, lib 73afa41051ce.
/-- A smooth chart condition for a map `F : Y → ℝ × ℝ × ℝ` on an open set `O`. -/
def SmoothChartOn (q : Y → E) (F : Y → ℝ × ℝ × ℝ) (O : Set Y) : Prop :=
  InjOn q O ∧ ∃ θ : OpenPartialHomeomorph E (ℝ × ℝ × ℝ), θ.source = q '' O ∧
    (∀ x ∈ O, θ (q x) = F x) ∧ ContDiffOn ℝ ∞ θ θ.source ∧ ContDiffOn ℝ ∞ θ.symm θ.target

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.SmoothChartOn.mono, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/Tube/GlueDef.lean:403-414, lib 73afa41051ce.
/-- The smooth chart condition passes to open subsets. -/
theorem SmoothChartOn.mono (hq : IsLocalHomeomorph q) {F : Y → ℝ × ℝ × ℝ} {O O' : Set Y}
    (h : SmoothChartOn q F O) (hO' : IsOpen O') (hsub : O' ⊆ O) : SmoothChartOn q F O' := by
  obtain ⟨hinj, θ, hsrc, hθ, hs, hs'⟩ := h
  have hopen : IsOpen (q '' O') := hq.isOpenMap O' hO'
  refine ⟨hinj.mono hsub, θ.restrOpen (q '' O') hopen, ?_, fun x hx => hθ x (hsub hx), ?_, ?_⟩
  · rw [OpenPartialHomeomorph.restrOpen_source, hsrc]
    exact inter_eq_right.2 (image_mono hsub)
  · rw [OpenPartialHomeomorph.coe_restrOpen]
    exact hs.mono fun x hx => hx.1
  · rw [OpenPartialHomeomorph.coe_restrOpen_symm]
    exact hs'.mono fun x hx => hx.1

end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.ArcSurgery.Source.Obl.hs_neat_normal_disk_arc_reduction
end
end

end
