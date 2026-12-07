import Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource.FixedPreclassCellCap

/-! Actual cell sparsity for a fixed preclass law, with no geometric catalog oracle. -/
namespace Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource
open MeasureTheory Set Metric
open Submission.Obl.k4_paired_sheet_discrepancy_matching.Pairing
open Submission.Obl.k4_uncapped_native_capping.UWE (coarseDepthGrid)
open scoped ENNReal
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section

theorem FixedPreclassSource.class_cell_cap {d : ProblemData} {S η : ℝ}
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
    (cellCode : Fin 3 → ℤ) {K θ : ℝ} (hK : 0 ≤ K) (hθ : 0 < θ)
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
    (current : Measure Incidence) (hcurrent : current ≤ sourceSlice src.final v)
    (hclass : ∀ᵐ z ∂current, z ∈ a.counted v ∧ a.interceptCode v width z.1 = classCode)
    (hcell : ∀ᵐ z ∂current, z ∈ originalCoarseCellEvent p (a.original v) D cellCode K)
    (hHm : ∀ w, MeasurableSet (H w))
    (hHsub : ∀ w, H w ⊆ {z | ∃ b : Fin p.C,
      p.lev b = m - 1 ∧ p.world b = w ∧ z ∈ p.counted b})
    (hcomparison : (2 : ℝ)^p.T a.level *
      d.N k ^ (a.gain * d.L + |p.nw a.level| + 4 * α) ≤ (2 : ℝ)^p.T j) :
    current univ ≤ (2 * (Fintype.card (RefinedMark r t) : ENNReal)) * (
      classCubeScale (d.ω k (p.world (a.original v))) (((2 : ℝ) ^ p.T j)⁻¹) (d.N k)
        (d.f (p.r j + ag * d.L)) (τ + d₁ * loss + 4 * δ₀ * d.L) *
      ENNReal.ofReal
        ((sameAmplitudeCellCountConstant p (d.N k) δ₀ d.L (d.K k) K θ *
          classBandMassConstant p Uclass (2 * p.κ) (packetCoreError p.κ (d.N k) α Uclass)
            ((2 * Acrit ^ J) * d.N k ^ base) (1 / (2 * p.κ)) *
            d.N k ^ (τ + 4 * δ₀ * d.L + d₁ * (pad + loss) -
              (1 - d₁) * (ρgain * Ξ * d.L) / 2)) /
                (1 - (2 : ℝ) ^ (-((1 - d₁) / 2))))) := by
  classical
  by_cases hzero : current univ = 0
  · rw [hzero]
    exact bot_le
  have hω : 0 < d.ω k (p.world (a.original v)) := by
    by_contra hnot
    have hz : ENNReal.ofReal (d.ω k (p.world (a.original v))) = 0 :=
      ENNReal.ofReal_eq_zero.mpr (le_of_not_gt hnot)
    have hdom := ha.sourceSlice_domination src.final
      ((src.final_le.trans src.parent_le).trans q.dominated) v
    rw [hz,zero_smul] at hdom
    exact hzero (le_antisymm ((hcurrent.trans hdom) univ) bot_le)
  let bound : ENNReal :=
      classCubeScale (d.ω k (p.world (a.original v))) (((2 : ℝ) ^ p.T j)⁻¹) (d.N k)
        (d.f (p.r j + ag * d.L)) (τ + d₁ * loss + 4 * δ₀ * d.L) *
      ENNReal.ofReal
        ((sameAmplitudeCellCountConstant p (d.N k) δ₀ d.L (d.K k) K θ *
          classBandMassConstant p Uclass (2 * p.κ) (packetCoreError p.κ (d.N k) α Uclass)
            ((2 * Acrit ^ J) * d.N k ^ base) (1 / (2 * p.κ)) *
            d.N k ^ (τ + 4 * δ₀ * d.L + d₁ * (pad + loss) -
              (1 - d₁) * (ρgain * Ξ * d.L) / 2)) /
                (1 - (2 : ℝ) ^ (-((1 - d₁) / 2))))
  have hmark (i : RefinedMark r t) (positive : Bool) :
      (current.restrict (preclassMarkRegion hp ha src v j i positive)) univ ≤ bound := by
    exact src.marked_class_cell_cap hd hp ha hlight hd₁ hd₁1 hτ hlinear v j hj hdeep.le hrjL
      classCode hgain hag0 hag hroom hwidth hwidth1 hdepth hrclass hrclassL hUclass hUlight hprecision
      hloss hpad hround D hD hclock cellCode hK hθ hω q hr ht hrt
      hα ht1 hAnorm hAnormθ hjet hDjet htnorm hgap hsafe hAcrit base hbase hbaseSmall hwindowBudget
      i positive (current.restrict (preclassMarkRegion hp ha src v j i positive))
      (Measure.restrict_le_self.trans hcurrent) (ae_restrict_of_ae hclass)
      (ae_restrict_of_ae hcell) (ae_restrict_mem (measurableSet_preclassMarkRegion hp ha src v j i positive))
  have hcover := src.mark_regions_cover hp ha hHm hHsub hj hdeep hcomparison v current hcurrent
  calc
    current univ = current (⋃ i : RefinedMark r t, ⋃ positive : Bool,
        preclassMarkRegion hp ha src v j i positive) := by
      apply measure_congr
      filter_upwards [hcover] with z hz
      exact propext (iff_true_intro (by simpa only [mem_iUnion] using hz)).symm
    _ ≤ ∑ i : RefinedMark r t, current (⋃ positive : Bool,
        preclassMarkRegion hp ha src v j i positive) := measure_iUnion_fintype_le _ _
    _ ≤ ∑ i : RefinedMark r t, ∑ positive : Bool,
        current (preclassMarkRegion hp ha src v j i positive) := by
      apply Finset.sum_le_sum
      intro i _
      exact measure_iUnion_fintype_le _ _
    _ ≤ ∑ i : RefinedMark r t, ∑ positive : Bool, bound := by
      apply Finset.sum_le_sum
      intro i _
      apply Finset.sum_le_sum
      intro positive _
      simpa only [Measure.restrict_apply_univ] using hmark i positive
    _ = _ := by
      simp only [Finset.sum_const,Finset.card_univ,Fintype.card_bool,nsmul_eq_mul]
      change _ = (2 * (Fintype.card (RefinedMark r t) : ENNReal)) * bound
      ring

end
end Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource
