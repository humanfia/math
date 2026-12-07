import Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource.FixedPreclassSparsity
import Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource.ShadedSourceMeasure
import Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource.ShadedCellNumerics

/-! The actual unweighted shaded class has a native T1 cell cap, preserving the original clock square. -/
namespace Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource
open MeasureTheory Set Metric
open Submission.Obl.k4_paired_sheet_discrepancy_matching.Pairing
open Submission.Obl.k4_uncapped_native_capping.UWE (coarseDepthGrid)
open Submission.Obl.k4_initial_horizon_bound (actualBaseCell)
open Submission.Obl.k4_profile_adapted_quadratic_completion.Narrow
  (shadedClassSection nativePlankStart nativePlankSpeed)
open scoped ENNReal
set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section

theorem FixedPreclassSource.shaded_class_cell_cap {d : ProblemData} {S η : ℝ}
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
    (v : Fin a.n) (j : ℕ) (hj : j < m) (hdeep : a.level < j) (hrjL : p.r j ≤ d.L)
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
    {θ : ℝ} (hθ : 0 < θ)
    (hω : 0 < d.ω k (p.world (a.original v)))
    {U : Finset ℝ}
    (q : PreparedDensitySource d k p a H m α S τ (coarseDepthGrid d.L loss) U)
    {r t : ℝ} (hr : 0 < r) (ht : 0 < t) (hrt : r * t ≤ 1)
    {θparent : ENNReal} {Acrit : ℝ} {J : ℕ}
    (src : FixedPreclassSource hp ha q hr ht θparent θ Acrit J j)
    (hα : 0 ≤ α) (ht1 : t ≤ 1 / 4) {Anorm : ℝ} (hAnorm : 2 ≤ Anorm)
    (hAnormθ : quarterPacketBaseFactor (d.N k) loss τ p.κ r * ENNReal.ofReal Anorm⁻¹ < θparent)
    {Djet : ℕ} (hjet : JetBound Djet J) (hDjet : 578 ≤ Djet)
    (htnorm : Anorm ^ J * (2 * d.N k ^ α) * (2 * t) ≤ 1 / (4 * d.N k ^ α))
    (hgap : 16 * (d.N k ^ α)^2 * p.κ^4 * delta (d.N k) (p.r j) ≤
      delta (d.N k) (p.r a.level))
    (hsafe : ∀ b : OriginalPair (a := a) (Nk := d.N k) (L := d.L) (α := α),
      p.lev b.1 = j → q.packetLaw b.2 b.1 univ ≠ 0 →
      originalLowCurvature p (d.N k) (d.B k) b.1 →
      ∀ z ∈ p.counted b.1, gridLabel r (unitBasePoint p b.1 (hp.chart b.1).1
        (zero_lt_one.trans_le hp.one_le_slack) z) ∈
          nativeSafeCoreMenu (unitNativeTest p b.1 (d.B k (p.world b.1)) (p.test b.1)) r)
    (hAcrit : 0 < Acrit)
    (base : ℝ) (hbase : 0 ≤ base) (hbaseSmall : base ≤ ρgain * Ξ * d.L)
    (hwindowBudget : 2 * classWindowConstant (d.N k) α (packetCoreNear p.κ)
      (packetCoreError p.κ (d.N k) α Uclass) ≤ d.N k ^ base)
    (flat : ℝ) (E : Set ((Fin a.n × Trajectory) × ℝ)) (hE : MeasurableSet E)
    (hassigned : ∀ z ∈ E, z.1.2 ∈ a.assigned z.1.1)
    (hshade : ENNReal.ofReal flat • ((a.trajectoryReference (d.ω k) (d.ν k)).prod volume).restrict E ≤
      src.final.map a.clockEncoding)
    (Sl : Set Trajectory)
    (hHm : ∀ w, MeasurableSet (H w))
    (hHsub : ∀ w, H w ⊆ {z | ∃ b : Fin p.C,
      p.lev b = m - 1 ∧ p.world b = w ∧ z ∈ p.counted b})
    (hcomparison : (2 : ℝ)^p.T a.level *
      d.N k ^ (a.gain * d.L + |p.nw a.level| + 4 * α) ≤ (2 : ℝ)^p.T j) :
    let series : ℝ := ((sameAmplitudeCellCountConstant p (d.N k) δ₀ d.L (d.K k) (d.K k) θ *
      classBandMassConstant p Uclass (2 * p.κ) (packetCoreError p.κ (d.N k) α Uclass)
        ((2 * Acrit ^ J) * d.N k ^ base) (1 / (2 * p.κ)) *
        d.N k ^ (τ + 4 * δ₀ * d.L + d₁ * (pad + loss) -
          (1 - d₁) * (ρgain * Ξ * d.L) / 2)) /
            (1 - (2 : ℝ) ^ (-((1 - d₁) / 2))))
    ∀ cell : ℕ × (Fin 2 → ℤ),
      ((((ENNReal.ofReal flat • d.ν k (p.world (a.original v))).restrict Sl).prod volume).real
        (shadedClassSection a width E (v,classCode) ∩
          actualBaseCell D (nativePlankStart (originalPlankFrame p (a.original v)))
            (nativePlankSpeed (originalPlankFrame p (a.original v))) ⁻¹' {cell})) ≤
      (originalClockLength p (a.original v))^2 *
        d.N k^(-d.f (p.r j + ag*d.L) + (τ + d₁*loss + 4*δ₀*d.L)) *
          (2 * (Fintype.card (RefinedMark r t) : ℝ) * series) / (D : ℝ)^3 := by
  classical
  dsimp only
  intro cell
  let series : ℝ := ((sameAmplitudeCellCountConstant p (d.N k) δ₀ d.L (d.K k) (d.K k) θ *
      classBandMassConstant p Uclass (2 * p.κ) (packetCoreError p.κ (d.N k) α Uclass)
        ((2 * Acrit ^ J) * d.N k ^ base) (1 / (2 * p.κ)) *
        d.N k ^ (τ + 4 * δ₀ * d.L + d₁ * (pad + loss) -
          (1 - d₁) * (ρgain * Ξ * d.L) / 2)) /
            (1 - (2 : ℝ) ^ (-((1 - d₁) / 2))))
  let C : ℝ := 2 * (Fintype.card (RefinedMark r t) : ℝ) * series
  let μ := ENNReal.ofReal flat • d.ν k (p.world (a.original v))
  let F := originalPlankFrame p (a.original v)
  let A := shadedPhysicalCell a width E (v,classCode) D cell
  let current := (sourceSlice src.final v).restrict A
  have hA : MeasurableSet A := measurableSet_shadedPhysicalCell a width hE (v,classCode) D cell
  have hcurrent : current ≤ sourceSlice src.final v := Measure.restrict_le_self
  have hsupport := ae_mono hcurrent (src.slice_supported hp ha v)
  have hvel := ae_mono hcurrent (src.slice_velocity_bound hd hp ha v)
  have hAmem : ∀ᵐ z ∂current, z ∈ A := ae_restrict_mem hA
  have hclass : ∀ᵐ z ∂current, z ∈ a.counted v ∧ a.interceptCode v width z.1 = classCode := by
    filter_upwards [hsupport,hAmem] with z hs hz
    exact ⟨hs.1,hz.2.2⟩
  have hcell : ∀ᵐ z ∂current,
      z ∈ originalCoarseCellEvent p (a.original v) D (integerPhysicalCell cell) (d.K k) := by
    filter_upwards [hsupport,hvel,hAmem] with z hs hv hz
    have hzold := (ha.2.2.2.2.2.2.2.2.1 v).2.2.2.1 hs.1
    exact ⟨(hp.counted_support _ z hzold).2.1,hv,
      shadedPhysicalCell_native_code ha (v,classCode) D cell z hz hs.1⟩
  have hK : 0 ≤ d.K k := zero_le_one.trans (hd.2.2.1.1 k)
  have hcap := src.class_cell_cap hd hp ha hlight hd₁ hd₁1 hτ hlinear v j hj hdeep hrjL
    classCode hgain hag0 hag hroom hwidth hwidth1 hdepth hrclass hrclassL hUclass hUlight hprecision
    hloss hpad hround D hD hclock (integerPhysicalCell cell) hK hθ q hr ht hrt
    hα ht1 hAnorm hAnormθ hjet hDjet htnorm hgap hsafe hAcrit base hbase hbaseSmall hwindowBudget
    current hcurrent hclass hcell hHm hHsub hcomparison
  have hN : 0 < d.N k := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 2) (hd.1 k)
  have hseries : 0 ≤ series := actual_cell_series_nonneg p hN
    (zero_le_one.trans hp.one_le_slack) hK hθ hd₁1
  have hC : 0 ≤ C := by dsimp [C]; positivity
  obtain ⟨Mν,Dν,hdata⟩ := hd.2.2.2.2.2.2.2.2.1
  letI : ∀ w, IsProbabilityMeasure (d.ν k w) := fun w => ((hdata k).2.2.2.1 w).1
  have hbill := shadedNativeCell_le_source_slice ha width flat hE hassigned
    src.final hshade (v,classCode) D cell
  have hsub : ((μ.restrict Sl).prod volume)
      (shadedClassSection a width E (v,classCode) ∩
        actualBaseCell D (nativePlankStart F) (nativePlankSpeed F) ⁻¹' {cell}) ≤
      (μ.prod volume) (shadedClassSection a width E (v,classCode) ∩
        actualBaseCell D (nativePlankStart F) (nativePlankSpeed F) ⁻¹' {cell}) :=
    Measure.prod_mono Measure.restrict_le_self le_rfl _
  have hmark : ENNReal.ofReal (2 * (Fintype.card (RefinedMark r t) : ℝ)) =
      2 * (Fintype.card (RefinedMark r t) : ENNReal) := by
    rw [ENNReal.ofReal_mul (by norm_num),ENNReal.ofReal_natCast]
    norm_num
  have heq : (2 * (Fintype.card (RefinedMark r t) : ENNReal)) *
      (classCubeScale (d.ω k (p.world (a.original v))) (((2 : ℝ)^p.T j)⁻¹) (d.N k)
        (d.f (p.r j+ag*d.L)) (τ+d₁*loss+4*δ₀*d.L) * ENNReal.ofReal series) =
      ENNReal.ofReal (d.ω k (p.world (a.original v))) *
        ENNReal.ofReal ((((2 : ℝ)^p.T j)⁻¹)^3 *
          (d.N k^(-d.f (p.r j+ag*d.L)+(τ+d₁*loss+4*δ₀*d.L)) * C)) := by
    rw [ENNReal.ofReal_mul (by positivity : 0 ≤ (((2 : ℝ)^p.T j)⁻¹)^3),
      ENNReal.ofReal_mul (Real.rpow_pos_of_pos hN _).le]
    dsimp only [C]
    rw [ENNReal.ofReal_mul (by positivity : 0 ≤ 2 * (Fintype.card (RefinedMark r t) : ℝ)),hmark]
    unfold classCubeScale
    ring
  have hbill' : (ENNReal.ofReal (d.ω k (p.world (a.original v))) *
      ENNReal.ofReal (originalClockLength p (a.original v))) *
      (μ.prod volume) (shadedClassSection a width E (v,classCode) ∩
        actualBaseCell D (nativePlankStart F) (nativePlankSpeed F) ⁻¹' {cell}) ≤ current univ := by
    simpa only [current,A,Measure.restrict_apply_univ] using hbill
  have hw := (mul_le_mul' le_rfl hsub).trans (hbill'.trans hcap)
  rw [heq] at hw
  have hr := weighted_clock_cube_real_bound hω (originalClockLength_pos p (a.original v))
    (by omega : 0 < D) (mul_nonneg (Real.rpow_pos_of_pos hN _).le hC) hclock hw
  change (((μ.restrict Sl).prod volume)
    (shadedClassSection a width E (v,classCode) ∩
      actualBaseCell D (nativePlankStart F) (nativePlankSpeed F) ⁻¹' {cell})).toReal ≤ _
  convert hr using 1 <;> ring

end
end Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource
