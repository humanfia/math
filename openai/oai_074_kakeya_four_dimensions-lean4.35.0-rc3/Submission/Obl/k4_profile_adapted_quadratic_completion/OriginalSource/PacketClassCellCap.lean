import Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource.AllAmplitudeClassCell
import Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource.UnifiedPacketGraph

/-! Actual class-cell supplier from a fixed original refined-core catalog.
The curvature split, class band, graph hidden derivatives, positive source
anchor, whole-reference window, amplitude buckets and final mass cap are
manufactured internally. -/

namespace Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource
open MeasureTheory Set Metric MvPolynomial
open scoped ENNReal
open Submission.Obl.k4_paired_sheet_discrepancy_matching.Pairing
open Submission.Obl.k4_uncapped_native_capping.UWE (coarseDepthGrid)
open Submission.Lib.K4ScalarCoreTools.Finalization (interceptCenter)
set_option autoImplicit false
noncomputable section

theorem actual_packet_class_cell_cap {d : ProblemData} {S η : ℝ}
    (hd : d.Valid S η) {k m Mp Dp : ℕ} {p : OriginalPath (d.W k)}
    {κ₁ δ₀ σp : ℝ} {s : ℕ → ℝ}
    (hp : p.Valid 0 (d.N k) d.L (d.ω k) (d.ν k) (d.E k) (d.B k) d.f
      κ₁ m s δ₀ Mp Dp σp)
    {a : AtlasData p} {Ξ α e ρgain d₁ τ : ℝ} {Mf Df : ℕ}
    {H : Fin (d.W k) → Set Incidence}
    (ha : a.Valid (d.N k) d.L (d.ω k) (d.ν k) (d.E k) (d.B k) m s Ξ Mf Df 2 α e H)
    (hlight : a.multiLevelLight (d.N k) d.L ρgain Ξ d₁ τ α e (d.ν k) H)
    (hd₁ : 0 ≤ d₁) (hd₁1 : d₁ < 1) (hτ : 0 ≤ τ)
    (hlinear : ∀ r, 0 ≤ r → r ≤ d.L → |d.f r - d.f 0 - d₁ * r| ≤ δ₀ * d.L)
    (v : Fin a.n) (j : ℕ) (hj : j < m) (hdeep : a.level ≤ j) (hrjL : p.r j ≤ d.L)
    {ag width Uclass loss pad : ℝ} (classCode : ℤ)
    (hgain : Ξ ≤ ag) (hag0 : 0 ≤ ag) (hag : ag ≤ 1 / 8) (hroom : p.r j + 2 * ag * d.L ≤ d.L)
    (hwidth : 0 < width) (hwidth1 : width ≤ 1)
    (hdepth : p.r a.level ≤ p.r j + ag * d.L)
    (hrclass : 0 ≤ p.r j + ag * d.L) (hrclassL : p.r j + ag * d.L ≤ d.L)
    (hUclass : d.N k ^ α ≤ Uclass) (hUlight : Uclass ≤ d.N k ^ (ρgain * Ξ * d.L + τ))
    (hprecision : d.N k ^ α * delta (d.N k) (p.r a.level + e *
      (Real.log ((2 : ℝ) ^ p.T a.level) / Real.log (d.N k))) + width / 2 ≤
        Uclass * delta (d.N k) (p.r j + ag * d.L))
    (hloss : 0 < loss) (hpad : 0 ≤ pad) (hround : 2 ≤ d.N k ^ pad)
    (D : ℕ) (hD : 1 ≤ D)
    (hclock : (D : ℝ) * ((2 : ℝ) ^ p.T j)⁻¹ = originalClockLength p (a.original v))
    (cellCode : Fin 3 → ℤ) {K θ : ℝ} (hK : 0 ≤ K) (hθ : 0 < θ)
    (hω : 0 < d.ω k (p.world (a.original v)))
    (old current : Measure Incidence)
    (hold : old ≤ ENNReal.ofReal (d.ω k (p.world (a.original v))) •
      d.incidenceMeasure k (p.world (a.original v)))
    (hcurrent : current ≤ old)
    (hclass : ∀ᵐ z ∂current, z ∈ a.counted v ∧ a.interceptCode v width z.1 = classCode)
    (hH : ∀ᵐ z ∂current, z ∈ H (p.world (a.original v)))
    (hcell : ∀ᵐ z ∂current, z ∈ originalCoarseCellEvent p (a.original v) D cellCode K)
    (hpure : ∀ r ∈ coarseDepthGrid d.L loss, ∀ᵐ z ∂old,
      d.g k (p.world (a.original v)) r
        (observation (d.B k (p.world (a.original v))) (delta (d.N k) r) z) ≤
          ENNReal.ofReal (d.N k ^ (-d.f r + τ)))
    (Q : Finset (Fin p.C)) (parts : Fin p.C → Set Incidence)
    (hparts : ∀ b ∈ Q, MeasurableSet (parts b))
    (hpartsSub : ∀ b ∈ Q, parts b ⊆ p.counted b)
    (hcover : ∀ᵐ z ∂current, ∃ b ∈ Q, z ∈ parts b)
    (hlevel : ∀ b ∈ Q, p.lev b = j)
    (hworld : ∀ b ∈ Q, p.world b = p.world (a.original v))
    (events : Fin p.C → Set Incidence)
    (hevents : ∀ b ∈ Q, MeasurableSet (events b))
    (hsub : ∀ b ∈ Q, events b ⊆ p.counted b)
    (hfloor : ∀ b ∈ Q, current (parts b) ≠ 0 →
      ENNReal.ofReal θ * originalReference p (d.ω k) (d.ν k) b ≤ old (events b))
    (center : Fin p.C → Base) (radius sign : Fin p.C → ℝ)
    (hradius : ∀ b ∈ Q, 0 < radius b ∧ radius b ≤ 1)
    (hsign : ∀ b ∈ Q, sign b ^ 2 = 1)
    (hsafe : ∀ b ∈ Q, DiscPosOn (packetCoreGraph p b (d.N k) (d.B k (p.world b)))
      (center b) (2 * radius b))
    (gradient : ∀ b : {b : Fin p.C // b ∈ Q}, SignalGradientData
      (coreSheetSignal (packetCoreGraph p b.1 (d.N k) (d.B k (p.world b.1)))
        (unitNativeTest p b.1 1 (a.rulingResidual v)) (center b.1) (radius b.1) (sign b.1)))
    (positive : Bool)
    (hclassFloor : ∀ b ∈ Q, ∀ x ∈ closedBall (0 : Base) 1,
      d.B k (p.world b) / (4 * d.N k ^ α) ≤
        |coreSheetSignal (packetCoreGraph p b (d.N k) (d.B k (p.world b)))
          (unitNativeTest p b 1 (pderiv (3 : Fin 4) (a.rulingResidual v)))
          (center b) (radius b) (sign b) x|)
    (hclassSign : ∀ b ∈ Q, ∀ x ∈ closedBall (0 : Base) 1,
      decide (0 ≤ coreSheetSignal (packetCoreGraph p b (d.N k) (d.B k (p.world b)))
        (unitNativeTest p b 1 (pderiv (3 : Fin 4) (a.rulingResidual v)))
        (center b) (radius b) (sign b) x) = positive)
    (hOldCore : ∀ b ∈ Q, ∀ z ∈ events b, quarterNativePoint p b (hp.chart b).1
      (zero_lt_one.trans_le hp.one_le_slack) (center b) (radius b) z ∈ closedBall (0 : Base) 1)
    (hOldBranch : ∀ b ∈ Q, ∀ z ∈ events b,
      packetCoreSign p b (d.N k) (d.B k (p.world b)) z = sign b)
    (A base : ℝ) (hA : 0 < A) (hbase : 0 ≤ base) (hbaseSmall : base ≤ ρgain * Ξ * d.L)
    (hwindowBudget : 2 * classWindowConstant (d.N k) α (packetCoreNear p.κ)
      (packetCoreError p.κ (d.N k) α Uclass) ≤ d.N k ^ base)
    (hgap : packetCoreNear p.κ * delta (d.N k) (p.r j) ≤ delta (d.N k) (p.r a.level))
    (hsource : ∀ b (hb : b ∈ Q), current (parts b) ≠ 0 → ∀ᵐ z ∂current.restrict (parts b),
      quarterNativePoint p b (hp.chart b).1 (zero_lt_one.trans_le hp.one_le_slack)
        (center b) (radius b) z ∈ closedBall (0 : Base) 1 ∧
      packetCoreSign p b (d.N k) (d.B k (p.world b)) z = sign b ∧
      (gradient ⟨b, hb⟩).amplitude / A ≤
        |signalPartial (coreSheetSignal (packetCoreGraph p b (d.N k) (d.B k (p.world b)))
          (unitNativeTest p b 1 (a.rulingResidual v)) (center b) (radius b) (sign b))
            (gradient ⟨b, hb⟩).coordinate
            (quarterNativePoint p b (hp.chart b).1 (zero_lt_one.trans_le hp.one_le_slack)
              (center b) (radius b) z)|) :
    current univ ≤
      classCubeScale (d.ω k (p.world (a.original v))) (((2 : ℝ) ^ p.T j)⁻¹) (d.N k)
        (d.f (p.r j + ag * d.L)) (τ + d₁ * loss + 4 * δ₀ * d.L) *
      ENNReal.ofReal
        ((sameAmplitudeCellCountConstant p (d.N k) δ₀ d.L (d.K k) K θ *
          classBandMassConstant p Uclass (2 * p.κ) (packetCoreError p.κ (d.N k) α Uclass)
            (A * d.N k ^ base) (1 / (2 * p.κ)) *
            d.N k ^ (τ + 4 * δ₀ * d.L + d₁ * (pad + loss) -
              (1 - d₁) * (ρgain * Ξ * d.L) / 2)) /
                (1 - (2 : ℝ) ^ (-((1 - d₁) / 2)))) := by
  classical
  have hN : 1 ≤ d.N k := (by norm_num : (1 : ℝ) ≤ 2).trans (hd.1 k)
  have hN0 : 0 < d.N k := zero_lt_one.trans_le hN
  have hκ : 0 < p.κ := zero_lt_one.trans_le hp.one_le_slack
  have hUclass0 : 0 < Uclass := (Real.rpow_pos_of_pos hN0 α).trans_le hUclass
  have hδ : 0 < delta (d.N k) (p.r j) := Submission.Lib.K4XInterface.gδ_pos _ _
  obtain ⟨Mν, Dν, hdata⟩ := hd.2.2.2.2.2.2.2.2.1
  have hB (b : Fin p.C) : 0 < d.B k (p.world b) := ((hdata k).2.2.2.1 _).2.1
  let core : OriginalCoreCatalog p := {
    graph := fun b => packetCoreGraph p b (d.N k) (d.B k (p.world b))
    center := center
    radius := radius
    sign := sign
    coordinate := fun b => if hb : b ∈ Q then (gradient ⟨b, hb⟩).coordinate else 0 }
  let amplitude := fun b => if hb : b ∈ Q then (gradient ⟨b, hb⟩).amplitude else 0
  let E₀ := packetCoreError p.κ (d.N k) α Uclass
  let Cwindow := classWindowConstant (d.N k) α (packetCoreNear p.κ) E₀
  let window := classWindowCenter (d.B k (p.world (a.original v))) (a.rulingResidual v)
    (interceptCenter width classCode) positive
  have hE : 0 ≤ E₀ := by dsimp [E₀, packetCoreError]; positivity
  have hη : 0 ≤ packetCoreNear p.κ := by unfold packetCoreNear; positivity
  have hfitOld : d.N k ^ α * delta (d.N k) (p.r a.level + e *
      (Real.log ((2 : ℝ) ^ p.T a.level) / Real.log (d.N k))) + width / 2 ≤
        Uclass * delta (d.N k) (p.r j) := by
    apply hprecision.trans
    apply mul_le_mul_of_nonneg_left ?_ hUclass0.le
    exact Submission.Obl.k4_clean_cover_graph_atlas.delta_antitone hN
      (by nlinarith [mul_nonneg hag0 hd.2.2.2.1.le])
  have regular (b : Fin p.C) (hb : b ∈ Q) (hpos : current (parts b) ≠ 0) :
      ∀ᵐ z ∂current.restrict (parts b),
        quarterNativePoint p b (hp.chart b).1 (zero_lt_one.trans_le hp.one_le_slack)
          (core.center b) (core.radius b) z ∈ regularCoreBand (core.graph b)
            (unitNativeTest p b 1 (a.rulingResidual v)) (core.center b) (core.radius b)
              (core.sign b) (core.coordinate b) (interceptCenter width classCode)
              (E₀ * delta (d.N k) (p.r (p.lev b))) (1 / (2 * p.κ)) (2 * p.κ) (amplitude b / A) := by
    filter_upwards [ae_restrict_of_ae hclass, ae_restrict_mem (hparts b hb), hsource b hb hpos]
      with z hzclass hzparts hzsource
    have hh := actual_packet_class_core_band hp ha hN0 v b (hworld b hb).symm (hB b) z
      hzclass.1 (hpartsSub b hb hzparts) (center b) (hradius b hb).1 classCode hwidth hzclass.2
      hzsource.2.1 (by simpa only [hlevel b hb] using hgap)
      (by simpa only [hlevel b hb] using hfitOld) (gradient ⟨b, hb⟩).coordinate hzsource.1 hzsource.2.2
    simpa only [core, amplitude, dif_pos hb] using hh
  have whole_window (b : Fin p.C) (hb : b ∈ Q) (hpos : current (parts b) ≠ 0) :
      ∀ z ∈ events b,
        |d.B k (p.world (a.original v)) * point z.1 z.2 3 - window (basePoint z)| ≤
          Cwindow * delta (d.N k) (p.r j) * max 1 (amplitude b / delta (d.N k) (p.r j)) := by
    have hreg := regular b hb hpos
    simp only [core, amplitude, dif_pos hb, hlevel b hb] at hreg
    have hh := actual_class_window_from_positive_part p b (hp.chart b).1 hκ
      (packetCoreGraph p b (d.N k) (d.B k (p.world b))) (a.rulingResidual v)
      (packetCoreGraph_degree hp b _) (ha.rulingResidual_degree v) hN0 α (hB b) hδ
      (center b) (hradius b hb).1 (hsign b hb) (hsafe b hb) (gradient ⟨b, hb⟩) positive
      (hclassFloor b hb) (hclassSign b hb) current (parts b) (hparts b hb) hpos
      (interceptCenter width classCode) E₀ (1 / (2 * p.κ)) (2 * p.κ)
      ((gradient ⟨b, hb⟩).amplitude / A) (packetCoreNear p.κ) hE hη hreg (events b)
      (hOldCore b hb) (fun z hz => by
        have hn := original_reference_near_packet_core hp b (hB b) (center b) (hradius b hb).1
          z (hsub b hb hz) (hOldBranch b hb z hz)
        simpa only [hlevel b hb] using hn)
    simpa only [hworld b hb, window, Cwindow, amplitude, dif_pos hb] using hh
  exact actual_all_amplitude_class_cell_cap hd hp ha hlight hd₁ hd₁1 hτ hlinear v j hj hdeep hrjL
    classCode hgain hag hroom hwidth hwidth1 hdepth hrclass hrclassL hUclass hUlight hprecision
    hloss hpad hround D hD hclock cellCode hK hθ hω old current hold hcurrent hclass hH hcell hpure
    Q parts hparts hpartsSub hcover hlevel hworld events hevents hsub hfloor amplitude Cwindow base
    (classWindowConstant_nonneg hN0 α hη hE) hbase hbaseSmall hwindowBudget window
    (measurable_classWindowCenter _ _ _ _) whole_window core
    (fun b _ _ => packetCoreGraph_degree hp b _)
    (fun b hb _ => hradius b hb) (fun b hb _ => hsign b hb) (fun b hb _ => hsafe b hb)
    E₀ (1 / (2 * p.κ)) (2 * p.κ) A hE (by positivity) (by positivity) hA regular

end
end Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource
