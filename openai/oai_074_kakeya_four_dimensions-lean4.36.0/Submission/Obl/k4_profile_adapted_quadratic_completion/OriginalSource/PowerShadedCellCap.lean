import Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource.ActualShadedCellCap
import Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource.S2ClassBudgets
import Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource.S2GeometryNumerics
import Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource.S2Envelope

/-! The actual unweighted shaded class has the final genuine power saving. -/
namespace Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource
open MeasureTheory Set Metric
open Submission.Obl.k4_paired_sheet_discrepancy_matching.Pairing
open Submission.Obl.k4_uncapped_native_capping.UWE (coarseDepthGrid)
open Submission.Obl.k4_initial_horizon_bound (actualBaseCell)
open Submission.Obl.k4_profile_adapted_quadratic_completion.Narrow
  (shadedClassSection nativePlankStart nativePlankSpeed)
open scoped ENNReal
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section

theorem power_shaded_cell_coefficient_pos {W : ℕ} (p : OriginalPath W) (b : Fin p.C)
    {N : ℝ} (hN : 0 < N) (fclass gain : ℝ) :
    0 < (originalClockLength p b)^2 * N^(-fclass-gain/4) :=
  mul_pos (pow_pos (originalClockLength_pos p b) 2) (Real.rpow_pos_of_pos hN _)

set_option maxRecDepth 16384 in
theorem FixedPreclassSource.power_shaded_class_cell_cap {d : ProblemData} {S η : ℝ}
    (hd : d.Valid S η) {k m Mp Dp : ℕ} {p : OriginalPath (d.W k)}
    {κ₁ δ₀ σp : ℝ} {s : ℕ → ℝ}
    (hp : p.Valid 0 (d.N k) d.L (d.ω k) (d.ν k) (d.E k) (d.B k) d.f κ₁ m s δ₀ Mp Dp σp)
    {a : AtlasData p} {Ξ α e ρgain d₁ τ lam loss : ℝ} {Mf Df : ℕ}
    {H : Fin (d.W k) → Set Incidence}
    (ha : a.Valid (d.N k) d.L (d.ω k) (d.ν k) (d.E k) (d.B k) m s Ξ Mf Df 2 α e H)
    (hlight : a.multiLevelLight (d.N k) d.L ρgain Ξ d₁ τ α e (d.ν k) H)
    (hd₁ : 0 ≤ d₁) (hd₁1 : d₁ < 1) (hρ : 0 ≤ ρgain) (hρ1 : ρgain ≤ 1)
    (hΞ : 0 ≤ Ξ) (hα : 0 ≤ α) (hlam : 0 ≤ lam) (hτ : 0 ≤ τ)
    (hlinear : ∀ r, 0 ≤ r → r ≤ d.L → |d.f r-d.f 0-d₁*r| ≤ δ₀*d.L)
    (hloss : 0 < loss) (hlossLam : loss ≤ lam) (hτLam : τ ≤ lam)
    (sc : NarrowClassScales p a (d.N k) d.L ρgain Ξ α e loss κ₁ m s)
    {U : Finset ℝ}
    (q : PreparedDensitySource d k p a H m α S τ (coarseDepthGrid d.L loss) U)
    {Djet J : ℕ} (hDjet : 578 ≤ Djet) (hjet : JetBound Djet J)
    (hH : 1936 ≤ d.N k^lam) (hκH : p.κ ≤ d.N k^lam)
    (hKwH : d.K k ≤ d.N k^lam) (hαH : d.N k^α ≤ d.N k^lam)
    (hconst : preclassAmplitudeConstant d₁ ≤ d.N k^lam)
    (hδ : 0 ≤ δ₀*d.L)
    (hδgain : δ₀*d.L ≤ ((1-d₁)*(ρgain*Ξ*d.L))/1000)
    (hcost : (preclassS2Cost J : ℝ)*lam ≤ ((1-d₁)*(ρgain*Ξ*d.L))/1000)
    (hgap : 7*lam ≤ 4*Ξ*d.L) (hbase : 12*lam ≤ ρgain*Ξ*d.L)
    {hr : 0 < ((d.N k^lam)^100)⁻¹}
    {ht : 0 < preclassRefineMesh (d.N k^lam) J}
    (src : FixedPreclassSource hp ha q hr ht (ENNReal.ofReal ((d.N k^lam)^310)⁻¹)
      (((d.N k^lam)^preclassMarkedPower J)⁻¹) ((d.N k^lam)^preclassMarkedPower J) J sc.level)
    (hsafe : ∀ b : OriginalPair (a := a) (Nk := d.N k) (L := d.L) (α := α),
      p.lev b.1 = sc.level → q.packetLaw b.2 b.1 univ ≠ 0 →
      originalLowCurvature p (d.N k) (d.B k) b.1 →
      ∀ z ∈ p.counted b.1, gridLabel (((d.N k^lam)^100)⁻¹)
        (unitBasePoint p b.1 (hp.chart b.1).1 (zero_lt_one.trans_le hp.one_le_slack) z) ∈
          nativeSafeCoreMenu (unitNativeTest p b.1 (d.B k (p.world b.1)) (p.test b.1))
            (((d.N k^lam)^100)⁻¹))
    (hHm : ∀ w, MeasurableSet (H w))
    (hHsub : ∀ w, H w ⊆ {z | ∃ b : Fin p.C,
      p.lev b = m-1 ∧ p.world b = w ∧ z ∈ p.counted b})
    (hcomparison : (2 : ℝ)^p.T a.level *
      d.N k^(a.gain*d.L+|p.nw a.level|+4*α) ≤ (2 : ℝ)^p.T sc.level) :
    ∀ (flat : ℝ) (E : Set ((Fin a.n × Trajectory) × ℝ)), MeasurableSet E →
      (∀ z ∈ E, z.1.2 ∈ a.assigned z.1.1) →
      ENNReal.ofReal flat • ((a.trajectoryReference (d.ω k) (d.ν k)).prod volume).restrict E ≤
        src.final.map a.clockEncoding →
      ∀ v : Fin a.n, 0 < d.ω k (p.world (a.original v)) →
      ∀ (code : ℤ) (Sl : Set Trajectory) (cell : ℕ × (Fin 2 → ℤ)),
      (((ENNReal.ofReal flat • d.ν k (p.world (a.original v))).restrict Sl).prod volume).real
        (shadedClassSection a (narrowClassWidth (d.N k) α sc.depth) E (v,code) ∩
          actualBaseCell sc.mesh (nativePlankStart (originalPlankFrame p (a.original v)))
            (nativePlankSpeed (originalPlankFrame p (a.original v))) ⁻¹' {cell}) ≤
        (originalClockLength p (a.original v))^2 *
          d.N k^(-d.f sc.depth-((1-d₁)*(ρgain*Ξ*d.L))/4) / (sc.mesh : ℝ)^3 := by
  classical
  have hN1 : 1 ≤ d.N k := (by norm_num : (1 : ℝ) ≤ 2).trans (hd.1 k)
  have hN : 0 < d.N k := zero_lt_one.trans_le hN1
  have hL : 0 < d.L := hd.2.2.2.1
  have hκ : 0 ≤ p.κ := zero_le_one.trans hp.one_le_slack
  have hKw : 0 ≤ d.K k := zero_le_one.trans (hd.2.2.1.1 k)
  have hH729 : 729 ≤ d.N k^lam := by linarith only [hH]
  let gain := (1-d₁)*(ρgain*Ξ*d.L)
  have hgain0 : 0 ≤ gain := by dsimp [gain]; positivity
  have hLossH : d.N k^loss ≤ d.N k^lam := Real.rpow_le_rpow_of_exponent_le hN1 hlossLam
  have hTauH : d.N k^τ ≤ d.N k^lam := Real.rpow_le_rpow_of_exponent_le hN1 hτLam
  have hag0 : 0 ≤ sc.gain := hΞ.trans sc.gain_lower
  have hrjL : p.r sc.level ≤ d.L := by
    have hg := mul_nonneg hag0 hL.le
    have hc := sc.class_depth
    have hu := sc.class_upper
    linarith only [hg,hc,hu]
  obtain ⟨hw,hw1,hU,hULight,hdepth,hrc0,hrcL,hprecision,_⟩ :=
    sc.S2_class_budgets (hd.1 k) hL hΞ hρ1 hα hlam hτ hH hαH hbase
  obtain ⟨_,_,ht1,hrt,hθ,hAcrit,hbase0,_,hround⟩ :=
    preclass_basic_S2_inputs hN hlam hH hbase J
  have hAnorm := (preclass_mesh_bounds hH729 J).2.2.1
  have hparent := preclass_parent_norming_floor hN hp.one_le_slack hH729 hκH hLossH hTauH
  have hnorm := preclass_norming_mesh hN hH729 hαH J
  have hhidden := sc.hidden_gap hN1 hH hκ hκH hαH hgap
  have hwindow := class_window_power_budget hN hH hκ hκH hαH
  have hfactor := preclass_s2_envelope p (N := d.N k) (δ₀ := δ₀) (L := d.L)
    (Kworld := d.K k) (K := d.K k) (α := α) (d₁ := d₁) (prep := τ) (pad := lam)
    (loss := loss) (gain := gain) (fclass := d.f sc.depth) J hN1 hlam hH hp.one_le_slack hκH
    hKw hKwH hKw hKwH hαH hδ hd₁1 hconst hlam hloss.le hτLam le_rfl hlossLam
  have hpower : d.N k^(-d.f sc.depth+16*δ₀*d.L+(preclassS2Cost J : ℝ)*lam-gain/2) ≤
      d.N k^(-d.f sc.depth-gain/4) := by
    apply Real.rpow_le_rpow_of_exponent_le hN1
    have hb := preclass_s2_gain_budget hδgain hcost hgain0
    linarith only [hb]
  intro flat E hE hassigned hshade v hω code Sl cell
  have hclock : (sc.mesh : ℝ)*((2 : ℝ)^p.T sc.level)⁻¹ =
      originalClockLength p (a.original v) := by
    rw [sc.mesh_clock]
    unfold originalClockLength
    rw [(ha.2.2.2.2.2.2.2.2.1 v).1]
  have haCap := src.shaded_class_cell_cap hd hp ha hlight hd₁ hd₁1 hτ hlinear
    v sc.level sc.level_valid sc.atlas_before hrjL code sc.gain_lower hag0 sc.gain_upper sc.room
    hw hw1 hdepth hrc0 hrcL hU hULight hprecision hloss hlam hround sc.mesh sc.mesh_pos hclock
    (θ := ((d.N k^lam)^preclassMarkedPower J)⁻¹)
    (Acrit := (d.N k^lam)^preclassMarkedPower J)
    hθ hω q hr ht hrt hα ht1 hAnorm hparent hjet hDjet hnorm hhidden hsafe hAcrit
    (12*lam) hbase0 hbase hwindow flat E hE hassigned hshade Sl hHm hHsub hcomparison cell
  simp only [sc.class_depth] at haCap
  let series : ℝ :=
    (sameAmplitudeCellCountConstant p (d.N k) δ₀ d.L (d.K k) (d.K k)
        (((d.N k^lam)^preclassMarkedPower J)⁻¹) *
      classBandMassConstant p (narrowClassCeiling (d.N k) α) (2*p.κ)
        (packetCoreError p.κ (d.N k) α (narrowClassCeiling (d.N k) α))
        ((2*((d.N k^lam)^preclassMarkedPower J)^J)*d.N k^(12*lam)) (1/(2*p.κ)) *
      d.N k^(τ+4*δ₀*d.L+d₁*(lam+loss)-gain/2)) /
        (1-(2 : ℝ)^(-((1-d₁)/2)))
  have hscalar : d.N k^(-d.f sc.depth+(τ+d₁*loss+4*δ₀*d.L)) *
      (2*(Fintype.card (RefinedMark (((d.N k^lam)^100)⁻¹)
        (preclassRefineMesh (d.N k^lam) J)) : ℝ)*series) ≤
      d.N k^(-d.f sc.depth-gain/4) := by
    have hexp : -d.f sc.depth+(τ+d₁*loss+4*δ₀*d.L) =
        -d.f sc.depth+τ+d₁*loss+4*δ₀*d.L := by ring
    rw [hexp]
    convert hfactor.trans hpower using 1 <;> ring
  apply haCap.trans
  apply div_le_div_of_nonneg_right ?_ (by positivity : 0 ≤ (sc.mesh : ℝ)^3)
  have hs := mul_le_mul_of_nonneg_left hscalar (sq_nonneg (originalClockLength p (a.original v)))
  convert hs using 1 <;> ring

end
end Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource
