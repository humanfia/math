import Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource.FixedPreclassGeometry
import Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource.PacketClassCellCap

/-! Actual cell sparsity for a fixed preclass law, with no geometric catalog oracle. -/
namespace Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource
open MeasureTheory Set Metric
open Submission.Obl.k4_paired_sheet_discrepancy_matching.Pairing
open Submission.Obl.k4_uncapped_native_capping.UWE (coarseDepthGrid)
open scoped ENNReal
set_option autoImplicit false
set_option maxHeartbeats 300000
noncomputable section

theorem FixedPreclassSource.marked_class_cell_cap {d : ProblemData} {S η : ℝ}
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
    (i : RefinedMark r t) (positive : Bool)
    (current : Measure Incidence) (hcurrent : current ≤ sourceSlice src.final v)
    (hclass : ∀ᵐ z ∂current, z ∈ a.counted v ∧ a.interceptCode v width z.1 = classCode)
    (hcell : ∀ᵐ z ∂current, z ∈ originalCoarseCellEvent p (a.original v) D cellCode K)
    (hregion : ∀ᵐ z ∂current, z ∈ preclassMarkRegion hp ha src v j i positive) :
    current univ ≤
      classCubeScale (d.ω k (p.world (a.original v))) (((2 : ℝ) ^ p.T j)⁻¹) (d.N k)
        (d.f (p.r j + ag * d.L)) (τ + d₁ * loss + 4 * δ₀ * d.L) *
      ENNReal.ofReal
        ((sameAmplitudeCellCountConstant p (d.N k) δ₀ d.L (d.K k) K θ *
          classBandMassConstant p Uclass (2 * p.κ) (packetCoreError p.κ (d.N k) α Uclass)
            ((2 * Acrit ^ J) * d.N k ^ base) (1 / (2 * p.κ)) *
            d.N k ^ (τ + 4 * δ₀ * d.L + d₁ * (pad + loss) -
              (1 - d₁) * (ρgain * Ξ * d.L) / 2)) /
                (1 - (2 : ℝ) ^ (-((1 - d₁) / 2)))) := by
  classical
  let Q := preclassPacketMenu hp ha src v j i positive
  let parts := preclassPacketEvent hp i
  have hmem (b : Fin p.C) (hb : b ∈ Q) := mem_preclassPacketMenu hp ha src hb
  have hwhole (b : Fin p.C) (hb : b ∈ Q) :=
    src.menu_packet_core hd hp ha hloss hα ht1 hAnorm hAnormθ hjet hDjet htnorm hrjL
      hgap hsafe hb
  let gradient := fun b : {b : Fin p.C // b ∈ Q} =>
    actualPreclassGradient p a (d.N k) (d.B k) b.1 v
      (hp.chart b.1).2.2.2.2.1 (ha.rulingResidual_degree v) hr ht i (hwhole b.1 b.2).1
  have hcover : ∀ᵐ z ∂current, ∃ b ∈ Q, z ∈ parts b := by
    filter_upwards [hregion] with z hz
    change z ∈ ⋃ b ∈ Q, parts b at hz
    obtain ⟨b,hb,hzb⟩ := mem_iUnion₂.mp hz
    exact ⟨b,hb,hzb⟩
  have hold := ha.sourceSlice_domination src.final
    ((src.final_le.trans src.parent_le).trans q.dominated) v
  have hH : ∀ᵐ z ∂current, z ∈ H (p.world (a.original v)) := by
    filter_upwards [ae_mono hcurrent (src.slice_supported hp ha v)] with z hz
    exact hz.2
  have hfloor (b : Fin p.C) (hb : b ∈ Q) (hpos : current (parts b) ≠ 0) :
      ENNReal.ofReal θ * originalReference p (d.ω k) (d.ν k) b ≤
        sourceSlice src.final v (parts b) := by
    let bv : OriginalPair (a := a) (Nk := d.N k) (L := d.L) (α := α) :=
      ⟨b,⟨v,(hmem b hb).2.1⟩⟩
    rcases src.refined_slice_floor hp ha bv i with hz | hf
    · exact (hpos (le_antisymm ((hcurrent _).trans_eq hz) bot_le)).elim
    · exact hf
  have hgap' : packetCoreNear p.κ * delta (d.N k) (p.r j) ≤
      delta (d.N k) (p.r a.level) := by
    apply le_trans (b := 16 * (d.N k ^ α)^2 * p.κ^4 * delta (d.N k) (p.r j)) ?_ hgap
    have hN : 1 ≤ d.N k := (by norm_num : (1 : ℝ) ≤ 2).trans (hd.1 k)
    have hpow : 1 ≤ (d.N k ^ α)^2 := one_le_pow₀ (Real.one_le_rpow hN hα)
    have hh : (8 : ℝ) ≤ 16 * (d.N k ^ α)^2 := by nlinarith only [hpow]
    have hδ : 0 ≤ delta (d.N k) (p.r j) := (Submission.Lib.K4XInterface.gδ_pos _ _).le
    simpa only [packetCoreNear, mul_assoc] using
      mul_le_mul_of_nonneg_right hh (mul_nonneg (pow_nonneg (zero_le_one.trans hp.one_le_slack) 4) hδ)
  apply actual_packet_class_cell_cap hd hp ha hlight hd₁ hd₁1 hτ hlinear v j hj hdeep hrjL
    classCode hgain hag0 hag hroom hwidth hwidth1 hdepth hrclass hrclassL hUclass hUlight hprecision
    hloss hpad hround D hD hclock cellCode hK hθ hω (sourceSlice src.final v) current hold hcurrent
    hclass hH hcell (src.slice_pure hp ha v) Q parts
    (fun b _ => measurableSet_preclassPacketEvent hp i b) (fun _ _ => inter_subset_left)
    hcover (fun b hb => (hmem b hb).1) (fun b hb => src.menu_world hp ha hb)
    parts (fun b _ => measurableSet_preclassPacketEvent hp i b) (fun _ _ => inter_subset_left)
    hfloor (fun _ => refinedCoreCenter r t i) (fun _ => r * t)
    (fun b => preclassCoreSign p (d.N k) (d.B k) b r t i)
    (fun _ _ => ⟨mul_pos hr ht,hrt⟩)
    (fun b _ => originalGraphSign_sq p _ _ b i.1.2) (fun b hb => (hwhole b hb).1)
    gradient positive
    (fun b hb x hx => by
      exact ((hwhole b hb).2 x hx).1)
    (fun b hb x hx => by
      exact ((hwhole b hb).2 x hx).2)
    (fun b hb z hz => preclassPacketEvent_core hp (hr := hr) (ht := ht) i b
      ⟨v,(hmem b hb).2.1⟩ z hz)
    (fun b _ z hz => preclassPacketEvent_branch hp i b z hz)
    (2 * Acrit ^ J) base (by positivity) hbase hbaseSmall hwindowBudget hgap'
  intro b hb hpos
  exact src.menu_source_good hp ha hb (hwhole b hb).1 current hcurrent

end
end Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource
