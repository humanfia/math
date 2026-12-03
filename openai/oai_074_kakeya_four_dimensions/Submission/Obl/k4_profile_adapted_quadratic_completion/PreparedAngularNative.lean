import Submission.Obl.k4_profile_adapted_quadratic_completion.PreparedAngularBase
import Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource.NormalizedPacketVolume

/-! Angular-bin caps in the original packet's actual clock and frame.
Both the base-volume ceiling and its angular gain are charged against
the same full original reference as the prepared packet floor. -/

namespace Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource

open MeasureTheory Set
open Submission.Obl.k4_clean_cover_graph_atlas
open scoped ENNReal

noncomputable section

section Prepared

variable {d : ProblemData} {S eta : ℝ} (hd : d.Valid S eta) {k : ℕ}
    {m Mp Dp : ℕ} {p : OriginalPath (d.W k)} {kappa delta0 sigma : ℝ}
    {s : ℕ → ℝ}
    (hp : p.Valid 0 (d.N k) d.L (d.ω k) (d.ν k) (d.E k) (d.B k)
      d.f kappa m s delta0 Mp Dp sigma)
    {a : AtlasData p} {gain : ℝ} {Mf Df degree : ℕ} {alpha e : ℝ}
    {H : Fin (d.W k) → Set Incidence}
    (ha : a.Valid (d.N k) d.L (d.ω k) (d.ν k) (d.E k) (d.B k)
      m s gain Mf Df degree alpha e H)
    {tau : ℝ} {R U : Finset ℝ}

include hd hp ha in
/-- The original velocity bin has its genuine angular gain in the
actual native base, with the SAME full reference as the source floor. -/
theorem PreparedDensitySource.normalized_velocity_bin_cap_at
    (q : PreparedDensitySource d k p a H m alpha S tau R U)
    (b : OriginalPair (a := a) (Nk := d.N k) (L := d.L) (α := alpha))
    {u r0 loss : ℝ} (hu : 0 < u) (hueta : u ≤ eta * d.L) (huU : u ∈ U)
    (hrL : p.r (p.lev b.1) ≤ d.L) (hr0 : 0 ≤ r0)
    (hrb : r0 ≤ p.r (p.lev b.1)) (hgap : p.r (p.lev b.1) - r0 ≤ loss)
    (hrR : r0 ∈ insert d.L R) (i : Fin 2 → ℤ) :
    ((q.packetLaw b.2 b.1).restrict
        (angularBin (delta (d.N k) u) ⁻¹' {i})).map
          (originalBaseEncoding p b.1 (hp.chart b.1).1 ∘ basePoint) ≤
      ((ENNReal.ofReal (d.N k ^ (-S * u + 2 * tau)) *
        packetBaseFactor (d.N k) loss tau p.κ) *
          originalReference p (d.ω k) (d.ν k) b.1) • volume := by
  have hcap := q.packetLaw_velocity_bin_base_cap hd hp ha b hu hueta huU
    hr0 (hrb.trans hrL) hrb hrR i
  have hcompare := profile_density_depth_comparison hd k hr0 hrb hrL hgap tau
  have hN : 0 < d.N k := by linarith only [hd.1 k]
  let ag := ENNReal.ofReal (d.N k ^ (-S * u + 2 * tau))
  let G := ENNReal.ofReal (d.ω k (p.world b.1))
  let F0 := ENNReal.ofReal (d.N k ^ (-d.f r0 + tau))
  let F := ENNReal.ofReal (d.N k ^ (-d.f (p.r (p.lev b.1))))
  let Loss := ENNReal.ofReal (d.N k ^ (loss + tau))
  let K := ENNReal.ofReal (16 * (1 + p.κ ^ 2))
  let J := ENNReal.ofReal (((2 : ℝ) ^ p.T (p.lev b.1))⁻¹ * |(p.frame b.1).det|)
  have hcomp : F0 ≤ Loss * F := by
    simpa only [ENNReal.ofReal_mul (Real.rpow_nonneg hN.le _)] using hcompare
  have hnorm := normalized_base_law_le _ _ hcap
    ((p.bin b.1 : ℝ) / (2 : ℝ) ^ p.T (p.lev b.1))
    (((2 : ℝ) ^ p.T (p.lev b.1))⁻¹) (p.center b.1) (p.velocity b.1) (p.frame b.1)
    (by positivity) (hp.chart b.1).1
  change (((q.packetLaw b.2 b.1).restrict
      (angularBin (delta (d.N k) u) ⁻¹' {i})).map basePoint).map
        (originalBaseEncoding p b.1 (hp.chart b.1).1) ≤
      (ag * (G * F0 * K) * J) • volume at hnorm
  rw [Measure.map_map (originalBaseEncoding p b.1 (hp.chart b.1).1).measurable
    measurable_obsBase] at hnorm
  apply hnorm.trans
  apply Measure.le_iff.mpr
  intro V hV
  simp only [Measure.smul_apply, smul_eq_mul]
  apply mul_le_mul' ?_ le_rfl
  change ag * (G * F0 * K) * J ≤
    ((ag * (Loss * K * ENNReal.ofReal p.κ)) *
      originalReference p (d.ω k) (d.ν k) b.1)
  calc
    _ ≤ ag * (G * (Loss * F) * K) * J :=
      mul_le_mul' (mul_le_mul' le_rfl (mul_le_mul' (mul_le_mul' le_rfl hcomp) le_rfl)) le_rfl
    _ = (ag * (Loss * K)) * (G * F * J) := by ac_rfl
    _ ≤ (ag * (Loss * K)) * (ENNReal.ofReal p.κ *
        originalReference p (d.ω k) (d.ν k) b.1) :=
      mul_le_mul' le_rfl (original_reference_geometric_budget hp hN b.1)
    _ = _ := by ac_rfl

include hd hp ha in
/-- A fixed density grid supplies the comparison depth for every
original packet, while every prepared original angular scale retains
its gain and full original-reference factor. -/
theorem PreparedDensitySource.normalized_velocity_bin_cap {loss : ℝ} (hloss : 0 < loss)
    (q : PreparedDensitySource d k p a H m alpha S tau
      (Submission.Obl.k4_uncapped_native_capping.UWE.coarseDepthGrid d.L loss) U)
    (b : OriginalPair (a := a) (Nk := d.N k) (L := d.L) (α := alpha))
    {u : ℝ} (hu : 0 < u) (hueta : u ≤ eta * d.L) (huU : u ∈ U)
    (hrL : p.r (p.lev b.1) ≤ d.L) (i : Fin 2 → ℤ) :
    ((q.packetLaw b.2 b.1).restrict
        (angularBin (delta (d.N k) u) ⁻¹' {i})).map
          (originalBaseEncoding p b.1 (hp.chart b.1).1 ∘ basePoint) ≤
      ((ENNReal.ofReal (d.N k ^ (-S * u + 2 * tau)) *
        packetBaseFactor (d.N k) loss tau p.κ) *
          originalReference p (d.ω k) (d.ν k) b.1) • volume := by
  obtain ⟨r0, hrR, hrb, hgap⟩ :=
    Submission.Obl.k4_uncapped_native_capping.UWE.exists_coarseDepthGrid hloss
      (hp.level_bounds _ (hp.label_level b.1)).2.1.le hrL
  have hr0 := (Submission.Obl.k4_uncapped_native_capping.UWE.coarseDepthGrid_bounds
    hd.2.2.2.1.le hloss hrR).1
  exact q.normalized_velocity_bin_cap_at hd hp ha b hu hueta huU hrL hr0 hrb hgap.le
    (Finset.mem_insert_of_mem hrR) i

end Prepared

end
end Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource
