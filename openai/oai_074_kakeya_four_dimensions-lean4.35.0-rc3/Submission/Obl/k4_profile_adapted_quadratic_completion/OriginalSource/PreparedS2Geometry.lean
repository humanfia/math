import Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource.S2GeometryNumerics
import Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource.PreclassSafeRadius

/-! The actual prepared law and one envelope supply all S2 core geometry. -/
namespace Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource
open MeasureTheory Set
open Submission.Obl.k4_paired_sheet_discrepancy_matching.Pairing
open scoped ENNReal
set_option autoImplicit false
noncomputable section

theorem PreparedDensitySource.S2_geometry_from_envelope {d : ProblemData} {S η : ℝ}
    (hd : d.Valid S η) {k m Mp Dp : ℕ} {p : OriginalPath (d.W k)}
    {κ₁ δ₀ σp : ℝ} {s : ℕ → ℝ}
    (hp : p.Valid 0 (d.N k) d.L (d.ω k) (d.ν k) (d.E k) (d.B k) d.f κ₁ m s δ₀ Mp Dp σp)
    {a : AtlasData p} {Ξ α e : ℝ} {Mf Df : ℕ}
    {H : Fin (d.W k) → Set Incidence}
    (ha : a.Valid (d.N k) d.L (d.ω k) (d.ν k) (d.E k) (d.B k) m s Ξ Mf Df 2 α e H)
    {τ loss ρ : ℝ} {U : Finset ℝ} (hloss : 0 < loss)
    (q : PreparedDensitySource d k p a H m α S τ
      (Submission.Obl.k4_uncapped_native_capping.UWE.coarseDepthGrid d.L loss) U)
    (sc : NarrowClassScales p a (d.N k) d.L ρ Ξ α e loss κ₁ m s)
    {lam : ℝ} (hΞ : 0 ≤ Ξ)
    (hH : max 1936 preclassSafeRadiusConstant ≤ d.N k^lam)
    (hmH : 64 * (m : ℝ) ≤ d.N k^lam)
    (hκH : p.κ ≤ d.N k^lam) (hαH : d.N k^α ≤ d.N k^lam)
    (hlossH : d.N k^loss ≤ d.N k^lam) (hτH : d.N k^τ ≤ d.N k^lam)
    (hgap : 7*lam ≤ 4*Ξ*d.L) (J : ℕ) :
    let Henv := d.N k^lam
    let r := (Henv^100)⁻¹
    let t := preclassRefineMesh Henv J
    (∀ b : OriginalPair (a := a) (Nk := d.N k) (L := d.L) (α := α),
      p.lev b.1 = sc.level → q.packetLaw b.2 b.1 univ ≠ 0 →
      originalLowCurvature p (d.N k) (d.B k) b.1 →
      ∀ z ∈ p.counted b.1, gridLabel r (unitBasePoint p b.1 (hp.chart b.1).1
        (zero_lt_one.trans_le hp.one_le_slack) z) ∈
          nativeSafeCoreMenu (unitNativeTest p b.1 (d.B k (p.world b.1)) (p.test b.1)) r) ∧
    16 * (d.N k^α)^2 * p.κ^4 * delta (d.N k) (p.r sc.level) ≤
      delta (d.N k) (p.r a.level) ∧
    2 * classWindowConstant (d.N k) α (packetCoreNear p.κ)
      (packetCoreError p.κ (d.N k) α (narrowClassCeiling (d.N k) α)) ≤ d.N k^(12*lam) ∧
    quarterPacketBaseFactor (d.N k) loss τ p.κ r * ENNReal.ofReal (Henv^312)⁻¹ <
      ENNReal.ofReal (Henv^310)⁻¹ ∧
    (Henv^312)^J * (2*d.N k^α) * (2*t) ≤ 1/(4*d.N k^α) := by
  dsimp only
  have hN1 : 1 ≤ d.N k := (by norm_num : (1 : ℝ) ≤ 2).trans (hd.1 k)
  have hN : 0 < d.N k := zero_lt_one.trans_le hN1
  have hH1936 : 1936 ≤ d.N k^lam := (le_max_left _ _).trans hH
  have hH729 : 729 ≤ d.N k^lam := by linarith only [hH1936]
  have hκ : 0 ≤ p.κ := zero_le_one.trans hp.one_le_slack
  have hL : 0 ≤ d.L := hd.2.2.2.1.le
  have hrjL : p.r sc.level ≤ d.L := by
    have hgain := mul_nonneg (hΞ.trans sc.gain_lower) hL
    have hh := sc.class_upper
    have heq := sc.class_depth
    linarith only [hgain,hh,heq]
  refine ⟨?_,sc.hidden_gap hN1 hH1936 hκ hκH hαH hgap,
    class_window_power_budget hN hH1936 hκ hκH hαH,
    preclass_parent_norming_floor hN hp.one_le_slack hH729 hκH hlossH hτH,
    preclass_norming_mesh hN hH729 hαH J⟩
  intro b hlev hpos hlow
  exact q.actual_safe_cores_from_envelope hd hp ha hloss
    ((le_max_right _ _).trans hH) (by have hh := sc.level_valid; omega)
    hmH hκH hαH hlossH hτH b (by simpa only [hlev] using hrjL) hpos hlow

end
end Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource
