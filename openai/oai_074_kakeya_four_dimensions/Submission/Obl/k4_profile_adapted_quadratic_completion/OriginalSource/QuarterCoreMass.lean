/- Adapted from this LOT tree, o289, branch x1048, commit d19f4f04.
Source: Submission/Obl/k4_profile_adapted_potential_completion/Quadratic/QuarterCoreMass.lean.
Concrete original-law construction; earlier same-tree provenance retained below. -/
/- Adapted from this LOT tree, o283, branch x1015, commit 2dc55c9aa24de2b53dd248fb781998584b975e84.
   Source: Submission/Obl/k4_quadratic_original_reference_completion/QuarterCoreMass.lean.
   Concrete original-law construction; no completion end theorem is used. -/
import Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource.PreparedNativeEntry
import Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource.QuarterCoreRows

/-! Quarter-core density and volume from the unchanged original packet reference. -/

namespace Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource

open MeasureTheory Set
open scoped ENNReal

noncomputable section

def quarterPacketBaseFactor (Nk loss τ κ r : ℝ) : ENNReal :=
  unitPacketBaseFactor Nk loss τ κ * ENNReal.ofReal ((4*r)^3)

section Actual

variable {d : ProblemData} {S η : ℝ} (hd : d.Valid S η) {k : ℕ}
    {m Mp Dp : ℕ} {p : OriginalPath (d.W k)} {κ₁ δ₀ σp : ℝ} {s : ℕ → ℝ}
    (hp : p.Valid 0 (d.N k) d.L (d.ω k) (d.ν k) (d.E k) (d.B k) d.f κ₁ m s δ₀ Mp Dp σp)
    {a : AtlasData p} {Ξ : ℝ} {Mf Df qd : ℕ} {α e : ℝ}
    {H : Fin (d.W k) → Set Incidence}
    (ha : a.Valid (d.N k) d.L (d.ω k) (d.ν k) (d.E k) (d.B k) m s Ξ Mf Df qd α e H)
    {τ loss : ℝ} {U : Finset ℝ}

include hd hp ha in
/-- The actual unit-base cap also holds in Euclidean coordinates. -/
theorem PreparedDensitySource.unitBasePoint_cap (hloss : 0 < loss)
    (q : PreparedDensitySource d k p a H m α S τ
      (Submission.Obl.k4_uncapped_native_capping.UWE.coarseDepthGrid d.L loss) U)
    (b : OriginalPair (a := a) (Nk := d.N k) (L := d.L) (α := α))
    (hrL : p.r (p.lev b.1) ≤ d.L) :
    (q.packetLaw b.2 b.1).map
      (unitBasePoint p b.1 (hp.chart b.1).1 (zero_lt_one.trans_le hp.one_le_slack)) ≤
      (unitPacketBaseFactor (d.N k) loss τ p.κ *
        originalReference p (d.ω k) (d.ν k) b.1) • volume := by
  have hh := q.unit_packet_cap hd hp ha hloss b hrL
  have hmap := Measure.map_mono hh (PiLp.volume_preserving_toLp (Fin 3)).measurable
  rw [Measure.map_smul _ (PiLp.volume_preserving_toLp (Fin 3)).measurable.aemeasurable,
    (PiLp.volume_preserving_toLp (Fin 3)).map_eq] at hmap
  rw [Measure.map_map (PiLp.volume_preserving_toLp (Fin 3)).measurable
    ((originalUnitBaseEncoding p b.1 (hp.chart b.1).1 _).measurable.comp
      Submission.Obl.k4_clean_cover_graph_atlas.measurable_obsBase)] at hmap
  exact hmap

include hd hp ha in
/-- Every retained submeasure, in particular a prepared native entry,
inherits the exact cap after the core zoom. -/
theorem PreparedDensitySource.quarter_packet_cap (hloss : 0 < loss)
    (q : PreparedDensitySource d k p a H m α S τ
      (Submission.Obl.k4_uncapped_native_capping.UWE.coarseDepthGrid d.L loss) U)
    (b : OriginalPair (a := a) (Nk := d.N k) (L := d.L) (α := α))
    (hrL : p.r (p.lev b.1) ≤ d.L) (μ : Measure Incidence)
    (hμ : μ ≤ q.packetLaw b.2 b.1) (c : Base) {r : ℝ} (hr : 0 < r) :
    μ.map (quarterNativePoint p b.1 (hp.chart b.1).1
      (zero_lt_one.trans_le hp.one_le_slack) c r) ≤
      (quarterPacketBaseFactor (d.N k) loss τ p.κ r *
        originalReference p (d.ω k) (d.ν k) b.1) • volume := by
  have hunit := (Measure.map_mono hμ
    (measurable_unitBasePoint p b.1 (hp.chart b.1).1
      (zero_lt_one.trans_le hp.one_le_slack))).trans (q.unitBasePoint_cap hd hp ha hloss b hrL)
  have hh := nativeCoreCoordinates_cap c hr _ _ hunit
  rw [Measure.map_map (measurable_nativeCoreCoordinates c r)
    (measurable_unitBasePoint p b.1 (hp.chart b.1).1 _)] at hh
  change μ.map (nativeCoreCoordinates c r ∘ unitBasePoint p b.1 (hp.chart b.1).1
    (zero_lt_one.trans_le hp.one_le_slack)) ≤ _
  simpa only [quarterPacketBaseFactor,
    mul_assoc,mul_comm,mul_left_comm] using hh

include hd hp ha in
/-- A genuine entry floor and its inherited cap force a common base set
to have positive quarter-core volume. The SAME full reference cancels. -/
theorem PreparedDensitySource.quarter_packet_volume_floor (hloss : 0 < loss)
    (q : PreparedDensitySource d k p a H m α S τ
      (Submission.Obl.k4_uncapped_native_capping.UWE.coarseDepthGrid d.L loss) U)
    (b : OriginalPair (a := a) (Nk := d.N k) (L := d.L) (α := α))
    (hrL : p.r (p.lev b.1) ≤ d.L) (hb : q.packetLaw b.2 b.1 univ ≠ 0)
    (μ : Measure Incidence) (hμ : μ ≤ q.packetLaw b.2 b.1)
    (c : Base) {r : ℝ} (hr : 0 < r) (θ : ENNReal)
    (hfloor : θ * originalReference p (d.ω k) (d.ν k) b.1 ≤ μ univ)
    (V : Set Base) (hV : MeasurableSet V)
    (hsupp : ∀ᵐ z ∂μ, quarterNativePoint p b.1 (hp.chart b.1).1
      (zero_lt_one.trans_le hp.one_le_slack) c r z ∈ V) :
    θ ≤ quarterPacketBaseFactor (d.N k) loss τ p.κ r * volume V := by
  let Z := quarterNativePoint p b.1 (hp.chart b.1).1
    (zero_lt_one.trans_le hp.one_le_slack) c r
  have hZ : Measurable Z := measurable_quarterNativePoint p b.1 (hp.chart b.1).1 _ c r
  have hmass : μ.map Z V = μ univ := by
    rw [Measure.map_apply hZ hV]
    apply measure_congr
    filter_upwards [hsupp] with z hz
    exact propext (iff_true_intro hz)
  have hcap := q.quarter_packet_cap hd hp ha hloss b hrL μ hμ c hr
  have hRef0 : originalReference p (d.ω k) (d.ν k) b.1 ≠ 0 :=
    ne_of_gt ((pos_iff_ne_zero.mpr hb).trans_le (q.packetLaw_mass_le_reference hp b))
  obtain ⟨M,D,hdata⟩ := hd.2.2.2.2.2.2.2.2.1
  have hRefTop := originalReference_ne_top (p := p) (ω := d.ω k)
    (fun w => ((hdata k).2.2.2.1 w).1) b.1
  have hh := hfloor.trans (hmass.symm.le.trans (hcap V))
  simp only [Measure.smul_apply,smul_eq_mul] at hh
  apply (ENNReal.mul_le_mul_iff_left hRef0 hRefTop).mp
  simpa only [mul_assoc,mul_comm,mul_left_comm] using hh

end Actual

end

end Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource
