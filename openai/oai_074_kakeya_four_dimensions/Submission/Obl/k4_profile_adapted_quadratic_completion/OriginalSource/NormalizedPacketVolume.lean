/- Adapted from this LOT tree, o289, branch x1048, commit d19f4f04.
Source: Submission/Obl/k4_profile_adapted_potential_completion/Quadratic/NormalizedPacketVolume.lean.
Concrete original-law construction; earlier same-tree provenance retained below. -/
/- Adapted from this LOT tree, o283, branch x1015, commit 2dc55c9aa24de2b53dd248fb781998584b975e84.
   Source: Submission/Obl/k4_quadratic_original_reference_completion/NormalizedPacketVolume.lean.
   Concrete original-law construction; no completion end theorem is used. -/
import Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource.PreparedPacketBaseCap
import Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource.FixedPacketDepths
import Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource.ReferenceGeometry
import Submission.Obl.k4_clean_cover_graph_atlas.NormalizedProjection
import Submission.Obl.k4_uncapped_native_capping.UWE.DepthGrid

/-! Original normalized pair caps and a common-set volume floor. -/

namespace Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource

open MeasureTheory Set
open Submission.Obl.k4_clean_cover_graph_atlas
open scoped ENNReal

noncomputable section

def originalBaseEncoding {W : ℕ} (p : OriginalPath W) (b : Fin p.C)
    (hQ : (p.frame b).det ≠ 0) : Base ≃ᵐ Base :=
  (Submission.Obl.k4_dyadic_crop_affine_laws.Framework.chartBaseEquiv
    ((p.bin b : ℝ) / (2 : ℝ) ^ p.T (p.lev b))
    (((2 : ℝ) ^ p.T (p.lev b))⁻¹) (p.center b) (p.velocity b) (p.frame b)
    (by positivity) hQ).symm

def packetBaseFactor (Nk loss τ κ : ℝ) : ENNReal :=
  ENNReal.ofReal (Nk ^ (loss + τ)) *
    ENNReal.ofReal (16 * (1 + κ ^ 2)) * ENNReal.ofReal κ

private theorem smul_measure_mono {Ω : Type*} [MeasurableSpace Ω]
    {c d : ENNReal} (h : c ≤ d) (μ : Measure Ω) : c • μ ≤ d • μ := by
  apply Measure.le_iff.mpr
  intro V hV
  simpa only [Measure.smul_apply,smul_eq_mul] using mul_le_mul' h (le_rfl : μ V ≤ μ V)

section Native

variable {d : ProblemData} {S η : ℝ} (hd : d.Valid S η) {k : ℕ}
    {m Mp Dp : ℕ} {p : OriginalPath (d.W k)} {κ₁ δ₀ σp : ℝ} {s : ℕ → ℝ}
    (hp : p.Valid 0 (d.N k) d.L (d.ω k) (d.ν k) (d.E k) (d.B k) d.f κ₁ m s δ₀ Mp Dp σp)
    {a : AtlasData p} {Ξ : ℝ} {Mf Df qd : ℕ} {α e : ℝ}
    {H : Fin (d.W k) → Set Incidence}
    (ha : a.Valid (d.N k) d.L (d.ω k) (d.ν k) (d.E k) (d.B k) m s Ξ Mf Df qd α e H)
    {τ : ℝ} {R U : Finset ℝ}

include hd hp ha in
/-- The exact native base cap is charged to the SAME full reference as
the prepared pair floor. The Jacobian and profile offset have canceled. -/
theorem PreparedDensitySource.normalized_packet_cap_at
    (q : PreparedDensitySource d k p a H m α S τ R U)
    (b : OriginalPair (a := a) (Nk := d.N k) (L := d.L) (α := α))
    (hrL : p.r (p.lev b.1) ≤ d.L)
    {r₀ loss : ℝ} (hr₀ : 0 ≤ r₀) (hrb : r₀ ≤ p.r (p.lev b.1))
    (hgap : p.r (p.lev b.1) - r₀ ≤ loss) (hrR : r₀ ∈ insert d.L R) :
    (q.packetLaw b.2 b.1).map
      (originalBaseEncoding p b.1 (hp.chart b.1).1 ∘ basePoint) ≤
      (packetBaseFactor (d.N k) loss τ p.κ *
        originalReference p (d.ω k) (d.ν k) b.1) • volume := by
  have hcap := q.packetLaw_base_cap hd hp ha b hr₀ (hrb.trans hrL) hrb hrR
  have hcompare := profile_density_depth_comparison hd k hr₀ hrb hrL hgap τ
  have hN0 : 0 < d.N k := by linarith only [hd.1 k]
  let G := ENNReal.ofReal (d.ω k (p.world b.1))
  let F := ENNReal.ofReal (d.N k ^ (-d.f (p.r (p.lev b.1))))
  let J := ENNReal.ofReal (((2 : ℝ) ^ p.T (p.lev b.1))⁻¹ * |(p.frame b.1).det|)
  let K := ENNReal.ofReal (16 * (1 + p.κ ^ 2))
  let Loss := ENNReal.ofReal (d.N k ^ (loss + τ))
  rw [ENNReal.ofReal_mul (Real.rpow_nonneg hN0.le _)] at hcompare
  have hcap' : (q.packetLaw b.2 b.1).map basePoint ≤ (G * (Loss * F) * K) • volume := by
    apply hcap.trans
    apply smul_measure_mono
    apply mul_le_mul' ?_ le_rfl
    apply mul_le_mul' le_rfl
    exact hcompare
  have hnorm := normalized_base_law_le _ _ hcap'
    ((p.bin b.1 : ℝ) / (2 : ℝ) ^ p.T (p.lev b.1))
    (((2 : ℝ) ^ p.T (p.lev b.1))⁻¹) (p.center b.1) (p.velocity b.1) (p.frame b.1)
    (by positivity) (hp.chart b.1).1
  change ((q.packetLaw b.2 b.1).map basePoint).map
    (originalBaseEncoding p b.1 (hp.chart b.1).1) ≤ ((G * (Loss * F) * K) * J) • volume at hnorm
  have hbase : Measurable basePoint := measurable_obsBase
  rw [Measure.map_map (originalBaseEncoding p b.1 (hp.chart b.1).1).measurable hbase] at hnorm
  apply hnorm.trans
  apply smul_measure_mono
  change (G * (Loss * F) * K) * J ≤
    (Loss * K * ENNReal.ofReal p.κ) * originalReference p (d.ω k) (d.ν k) b.1
  calc
    _ = (Loss * K) * (G * F * J) := by ac_rfl
    _ ≤ (Loss * K) * (ENNReal.ofReal p.κ * originalReference p (d.ω k) (d.ν k) b.1) :=
      mul_le_mul' le_rfl (original_reference_geometric_budget hp hN0 b.1)
    _ = _ := by ac_rfl

include hd hp ha in
/-- A nonzero prepared original pair forces positive normalized volume
for EVERY measurable common base set that supports it. The full original
reference cancels, rather than being replaced by a conditional prior. -/
theorem PreparedDensitySource.normalized_packet_volume_floor_at
    (q : PreparedDensitySource d k p a H m α S τ R U)
    (b : OriginalPair (a := a) (Nk := d.N k) (L := d.L) (α := α))
    (hrL : p.r (p.lev b.1) ≤ d.L)
    {r₀ loss : ℝ} (hr₀ : 0 ≤ r₀) (hrb : r₀ ≤ p.r (p.lev b.1))
    (hgap : p.r (p.lev b.1) - r₀ ≤ loss) (hrR : r₀ ∈ insert d.L R)
    (hb : q.packetLaw b.2 b.1 univ ≠ 0) (V : Set Base) (hV : MeasurableSet V)
    (hsupp : ∀ᵐ z ∂q.packetLaw b.2 b.1,
      originalBaseEncoding p b.1 (hp.chart b.1).1 (basePoint z) ∈ V) :
    densityFloorCutoff (d.N k) p.κ α m ≤
      packetBaseFactor (d.N k) loss τ p.κ * volume V := by
  have hcap := q.normalized_packet_cap_at hd hp ha b hrL hr₀ hrb hgap hrR
  let Z := originalBaseEncoding p b.1 (hp.chart b.1).1 ∘ basePoint
  have hZ : Measurable Z :=
    (originalBaseEncoding p b.1 (hp.chart b.1).1).measurable.comp measurable_obsBase
  have hmass : (q.packetLaw b.2 b.1).map Z V = q.packetLaw b.2 b.1 univ := by
    rw [Measure.map_apply hZ hV]
    apply measure_congr
    filter_upwards [hsupp] with z hz
    exact propext (iff_true_intro hz)
  have hRef0 : originalReference p (d.ω k) (d.ν k) b.1 ≠ 0 :=
    ne_of_gt ((pos_iff_ne_zero.mpr hb).trans_le (q.packetLaw_mass_le_reference hp b))
  obtain ⟨M,D,hdata⟩ := hd.2.2.2.2.2.2.2.2.1
  have hRefTop := originalReference_ne_top (p := p) (ω := d.ω k)
    (fun w => ((hdata k).2.2.2.1 w).1) b.1
  have hh := ((q.packetLaw_floors hp b).resolve_left hb).trans
    (hmass.symm.le.trans (hcap V))
  simp only [Measure.smul_apply,smul_eq_mul] at hh
  apply (ENNReal.mul_le_mul_iff_left hRef0 hRefTop).mp
  simpa only [mul_assoc,mul_comm,mul_left_comm] using hh

include hd hp ha in
/-- A fixed arbitrarily fine mesh supplies the comparison depth for EVERY
actual original packet. Its loss is independent of the path error delta0. -/
theorem PreparedDensitySource.normalized_packet_cap {loss : ℝ} (hloss : 0 < loss)
    (q : PreparedDensitySource d k p a H m α S τ
      (Submission.Obl.k4_uncapped_native_capping.UWE.coarseDepthGrid d.L loss) U)
    (b : OriginalPair (a := a) (Nk := d.N k) (L := d.L) (α := α))
    (hrL : p.r (p.lev b.1) ≤ d.L) :
    (q.packetLaw b.2 b.1).map
      (originalBaseEncoding p b.1 (hp.chart b.1).1 ∘ basePoint) ≤
      (packetBaseFactor (d.N k) loss τ p.κ *
        originalReference p (d.ω k) (d.ν k) b.1) • volume := by
  obtain ⟨r₀,hrR,hrb,hgap⟩ :=
    Submission.Obl.k4_uncapped_native_capping.UWE.exists_coarseDepthGrid hloss
      (hp.level_bounds _ (hp.label_level b.1)).2.1.le hrL
  have hr₀ := (Submission.Obl.k4_uncapped_native_capping.UWE.coarseDepthGrid_bounds
    hd.2.2.2.1.le hloss hrR).1
  exact q.normalized_packet_cap_at hd hp ha b hrL hr₀ hrb hgap.le
    (Finset.mem_insert_of_mem hrR)

include hd hp ha in
theorem PreparedDensitySource.normalized_packet_volume_floor {loss : ℝ} (hloss : 0 < loss)
    (q : PreparedDensitySource d k p a H m α S τ
      (Submission.Obl.k4_uncapped_native_capping.UWE.coarseDepthGrid d.L loss) U)
    (b : OriginalPair (a := a) (Nk := d.N k) (L := d.L) (α := α))
    (hrL : p.r (p.lev b.1) ≤ d.L)
    (hb : q.packetLaw b.2 b.1 univ ≠ 0) (V : Set Base) (hV : MeasurableSet V)
    (hsupp : ∀ᵐ z ∂q.packetLaw b.2 b.1,
      originalBaseEncoding p b.1 (hp.chart b.1).1 (basePoint z) ∈ V) :
    densityFloorCutoff (d.N k) p.κ α m ≤
      packetBaseFactor (d.N k) loss τ p.κ * volume V := by
  obtain ⟨r₀,hrR,hrb,hgap⟩ :=
    Submission.Obl.k4_uncapped_native_capping.UWE.exists_coarseDepthGrid hloss
      (hp.level_bounds _ (hp.label_level b.1)).2.1.le hrL
  have hr₀ := (Submission.Obl.k4_uncapped_native_capping.UWE.coarseDepthGrid_bounds
    hd.2.2.2.1.le hloss hrR).1
  exact q.normalized_packet_volume_floor_at hd hp ha b hrL hr₀ hrb hgap.le
    (Finset.mem_insert_of_mem hrR) hb V hV hsupp

end Native

end

end Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource
