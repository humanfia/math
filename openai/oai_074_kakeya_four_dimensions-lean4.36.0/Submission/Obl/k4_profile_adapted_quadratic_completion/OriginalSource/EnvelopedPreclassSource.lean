import Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource.FixedPreclassSource
import Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource.PreclassNumerics
import Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource.PreclassSafeRadius

/-! Construct the fixed preclass source at the chosen small-power scales. -/
namespace Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource
open MeasureTheory Set
open Submission.Obl.k4_paired_sheet_discrepancy_matching.Pairing
open scoped ENNReal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000

section Actual
variable {d : ProblemData} {S η : ℝ} (hd : d.Valid S η)
    {k m Mp Dp : ℕ} {p : OriginalPath (d.W k)} {κ₁ δ₀ σp : ℝ} {s : ℕ → ℝ}
    (hp : p.Valid 0 (d.N k) d.L (d.ω k) (d.ν k) (d.E k) (d.B k) d.f κ₁ m s δ₀ Mp Dp σp)
    {a : AtlasData p} {Ξ : ℝ} {Mf Df : ℕ} {α e : ℝ}
    {H : Fin (d.W k) → Set Incidence}
    (ha : a.Valid (d.N k) d.L (d.ω k) (d.ν k) (d.E k) (d.B k) m s Ξ Mf Df 2 α e H)
    {τ loss : ℝ} {U : Finset ℝ}
include hd hp ha in
set_option maxRecDepth 4096 in
/-- The three cuts keep a definite small power of the original mass. All
source floors and the admitted safe cores belong to this very fixed source. -/
theorem PreparedDensitySource.exists_enveloped_preclass_source (hloss : 0 < loss)
    (q : PreparedDensitySource d k p a H m α S τ
      (Submission.Obl.k4_uncapped_native_capping.UWE.coarseDepthGrid d.L loss) U)
    (j : ℕ) (hrjL : p.r j ≤ d.L) {D J : ℕ} (hD : 578 ≤ D) (hjet : JetBound D J)
    {Henv : ℝ} (hH : 1936 ≤ Henv) (hHsafe : preclassSafeRadiusConstant ≤ Henv)
    (hm : 0 < m) (hmH : 64 * (m : ℝ) ≤ Henv)
    (hκH : p.κ ≤ Henv) (hαH : d.N k ^ α ≤ Henv)
    (hlossH : d.N k ^ loss ≤ Henv) (hτH : d.N k ^ τ ≤ Henv) :
    let r := (Henv ^ 100)⁻¹
    let t := preclassRefineMesh Henv J
    let hr : 0 < r := inv_pos.mpr (pow_pos (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1936) hH) 100)
    let ht : 0 < t := (preclass_mesh_bounds (by linarith) J).1
    ∃ src : FixedPreclassSource hp ha q hr ht (ENNReal.ofReal (Henv ^ 310)⁻¹)
        ((Henv ^ preclassMarkedPower J)⁻¹) (Henv ^ preclassMarkedPower J) J j,
      ENNReal.ofReal (Henv ^ 4)⁻¹ ≤ src.final univ ∧
      (∀ b : OriginalPair (a := a) (Nk := d.N k) (L := d.L) (α := α),
        p.lev b.1 = j → q.packetLaw b.2 b.1 univ ≠ 0 →
        originalLowCurvature p (d.N k) (d.B k) b.1 → ∀ z ∈ p.counted b.1,
          gridLabel r (unitBasePoint p b.1 (hp.chart b.1).1
            (zero_lt_one.trans_le hp.one_le_slack) z) ∈
            nativeSafeCoreMenu (unitNativeTest p b.1 (d.B k (p.world b.1)) (p.test b.1)) r) := by
  dsimp only
  have hH729 : 729 ≤ Henv := by linarith
  have hH0 : 0 < Henv := by linarith
  have hN : 0 < d.N k := by linarith [hd.1 k]
  have hκ : 0 < p.κ := zero_lt_one.trans_le hp.one_le_slack
  have hr : 0 < (Henv ^ 100)⁻¹ := by positivity
  have ht := (preclass_mesh_bounds hH729 J).1
  have hA := (preclass_mesh_bounds hH729 J).2.2.2
  obtain ⟨src,hcut⟩ := q.exists_fixed_preclass_source hd hp ha hloss j hrjL hr ht hD hjet hA
    (ENNReal.ofReal (Henv ^ 310)⁻¹) ((Henv ^ preclassMarkedPower J)⁻¹)
  have hbefore : ENNReal.ofReal (Henv ^ 3)⁻¹ ≤ q.law univ :=
    (ENNReal.ofReal_le_ofReal (preclass_source_mass_floor hN hκ hH729 hκH hαH)).trans q.mass
  have hl := preclass_loss_envelope hN hp.one_le_slack hH729 hmH hκH hαH hlossH hτH J
  refine ⟨src,preclass_retained_mass hH729 hbefore hl hcut,?_⟩
  intro b hb hpos hlow z hz
  exact q.actual_safe_cores_from_envelope hd hp ha hloss hHsafe hm hmH hκH hαH hlossH hτH
    b (by simpa only [hb] using hrjL) hpos hlow z hz
end Actual
end
end Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource
