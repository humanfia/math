import Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource.CoarseCellLocalization
import Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource.WindowCardinality

/-!
The original-window band count on one ACTUAL coarse cell, with its entire
physical region manufactured from actual touching packet witnesses. No
unproved region-volume, support-extension or fiber-occupancy premise remains.
-/

namespace Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource

open MeasureTheory Set
open scoped ENNReal BigOperators

noncomputable section

theorem actual_original_coarse_cell_window_cardinality {d : ProblemData} {S η : ℝ}
    (hd : d.Valid S η) (k : ℕ) (w : Fin (d.W k))
    {m Mp Dp : ℕ} {p : OriginalPath (d.W k)} {κ₁ δ₀ σ : ℝ} {s : ℕ → ℝ}
    (hp : p.Valid 0 (d.N k) d.L (d.ω k) (d.ν k) (d.E k) (d.B k) d.f
      κ₁ m s δ₀ Mp Dp σ)
    (parent : Fin p.C) (j : ℕ) (D : ℕ) (hD : 1 ≤ D)
    (hclock : (D : ℝ) * ((2 : ℝ) ^ p.T j)⁻¹ = originalClockLength p parent)
    (code : Fin 3 → ℤ) {K : ℝ} (hK : 0 ≤ K)
    {r : ℝ} (hr : 0 ≤ r) (hrL : r ≤ d.L) (τ : ℝ)
    (ρ : Measure Incidence)
    (hρ : ρ ≤ ENNReal.ofReal (d.ω k w) • d.incidenceMeasure k w)
    (Q : Finset (Fin p.C)) (events : Fin p.C → Set Incidence)
    (hlevel : ∀ b ∈ Q, p.lev b = j) (hworld : ∀ b ∈ Q, p.world b = w)
    (hevents : ∀ b ∈ Q, MeasurableSet (events b))
    (hsub : ∀ b ∈ Q, events b ⊆ p.counted b)
    (hanchors : ∀ b ∈ Q, ∃ z ∈ p.packet b, z.1 ∈ p.assigned parent ∧
      ‖planarVelocity z.1‖ ≤ K ∧ ∀ i : Fin 3,
        ⌊(D : ℝ) * (originalPlankFrame p parent).obsBase (basePoint z) i⌋ = code i)
    {θ : ℝ} (hθ : 0 < θ) (hω : 0 < d.ω k w)
    (hfloor : ∀ b ∈ Q, ENNReal.ofReal θ *
      originalReference p (d.ω k) (d.ν k) b ≤ ρ (events b))
    (center : Base → ℝ) (hcenter : Measurable center)
    (hwindow : ∀ b ∈ Q, ∀ z ∈ events b,
      |d.B k w * point z.1 z.2 3 - center (basePoint z)| ≤ delta (d.N k) r)
    (hprofile : ∀ᵐ z ∂ρ.restrict (⋃ b ∈ Q, events b),
      d.g k w r (observation (d.B k w) (delta (d.N k) r) z) ≤
        ENNReal.ofReal (d.N k ^ (-d.f r + τ))) :
    (Q.card : ℝ) ≤
      (3 * p.κ ^ 2 * originalCoarseCellVolumeFactor (d.N k) δ₀ d.L p.κ K / θ) *
        d.N k ^ (d.f (p.r j) - d.f r + τ + 2 * δ₀ * d.L) := by
  have hN : 1 ≤ d.N k := (by norm_num : (1 : ℝ) ≤ 2).trans (hd.1 k)
  have hN0 : 0 < d.N k := zero_lt_one.trans_le hN
  let F := originalPlankFrame p parent
  let A := originalCoarseCellRadius (d.N k) δ₀ d.L p.κ K
  let region := F.obsBase ⁻¹' nativeCellBox D code A
  have hregion : MeasurableSet region :=
    (nativeCellBox_measurable D code A).preimage F.measurable_obsBase
  have hvolume := original_parent_coarse_region_volume hp hN parent D hD hclock code hK
  have hC : 0 ≤ originalCoarseCellVolumeFactor (d.N k) δ₀ d.L p.κ K := by
    dsimp [originalCoarseCellVolumeFactor, originalCoarseCellRadius]
    positivity
  apply actual_original_window_cardinality hd k w hp j hr hrL τ ρ hρ Q events
    hlevel hworld hevents hsub hθ hC hω hfloor center hcenter region hregion hvolume
  have hU : MeasurableSet (⋃ b ∈ Q, events b) :=
    MeasurableSet.biUnion Q.countable_toSet hevents
  filter_upwards [ae_restrict_mem hU, hprofile] with z hz hprof
  obtain ⟨b, hb, hz⟩ := mem_iUnion₂.mp hz
  obtain ⟨anchor, hanchor, hparent, hvel, hcode⟩ := hanchors b hb
  have hclock' : (D : ℝ) * originalClockLength p b = originalClockLength p parent := by
    simpa only [originalClockLength, hlevel b hb] using hclock
  have hzp := hp.counted_support b z (hsub b hb hz)
  have hreg : basePoint z ∈ region := original_packet_in_parent_coarse_cell hp hN
    parent b D hD hclock' code anchor hanchor hparent hvel hcode z ⟨hzp.2.1, hzp.2.2.1⟩
  exact ⟨hreg, hwindow b hb z hz, hprof⟩

end
end Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource
