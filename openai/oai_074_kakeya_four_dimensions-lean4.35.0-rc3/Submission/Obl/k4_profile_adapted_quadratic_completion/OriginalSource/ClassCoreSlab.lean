import Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource.ClassQuarterCap
import Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource.CoreBandVolume

/-! The literal regular sheet band and its mass under the actual finer CLASS
law. All base volumes and coordinate Jacobians are supplied internally. -/

namespace Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource

open MeasureTheory Set Metric MvPolynomial
open scoped ENNReal
open Submission.Obl.k4_paired_sheet_discrepancy_matching.Pairing
open Submission.Obl.k4_physical_parent_potential_candidates.FubiniJets

noncomputable section

def regularCoreBand (Q R : Poly) (c : Base) (r σ : ℝ) (i : Fin 3)
    (offset ε m U γ : ℝ) : Set Base :=
  {x | x ∈ closedBall (0 : Base) 1 ∧
    |coreSheetSignal Q R c r σ x - offset| ≤ ε ∧
    γ ≤ |signalPartial (coreSheetSignal Q R c r σ) i x| ∧
    m ≤ |coreSheetSignal Q (pderiv (3 : Fin 4) Q) c r σ x| ∧
    |coreSheetSignal Q (pderiv (3 : Fin 4) Q) c r σ x| ≤ U}

theorem measurableSet_regularCoreBand (Q R : Poly)
    (hQ : Q.totalDegree ≤ 2) (hR : R.totalDegree ≤ 2)
    (c : Base) {r σ : ℝ} (hr : 0 < r) (hσ : σ ^ 2 = 1)
    (hpos : DiscPosOn Q c (2 * r)) (i : Fin 3) (offset ε m U γ : ℝ) :
    MeasurableSet (regularCoreBand Q R c r σ i offset ε m U γ) := by
  have hext := coreSheetSignal_first_extensions Q hQ c hr hσ hpos R hR 1 one_ne_zero
  have hf : AlgebraicExtension 578 (coreSheetSignal Q R c r σ) := by
    simpa only [div_one] using hext.1
  have hi : AlgebraicExtension 578 (signalPartial (coreSheetSignal Q R c r σ) i) := by
    change AlgebraicExtension 578 (fun x => iteratedFDeriv ℝ 1
      (coreSheetSignal Q R c r σ) x (fun _ => basis i))
    simpa only [div_one] using hext.2 (basis i)
  have hQw : (pderiv (3 : Fin 4) Q).totalDegree ≤ 2 :=
    (Submission.Obl.k4_quadratic_slope_volume.totalDegree_pderiv_le Q _).trans (by omega)
  have hh : AlgebraicExtension 578 (coreSheetSignal Q (pderiv (3 : Fin 4) Q) c r σ) := by
    simpa only [div_one] using
      (coreSheetSignal_first_extensions Q hQ c hr hσ hpos _ hQw 1 one_ne_zero).1
  have cont {f : Base → ℝ} (h : AlgebraicExtension 578 f) :
      ContinuousOn f (closedBall (0 : Base) 1) := by
    have hex : Submission.Obl.k4_physical_parent_potential_candidates.Analytic.HasRealExtension
      578 f := h
    exact hex.contDiffOn.continuousOn.mono
      (closedBall_subset_ball (by norm_num : (1 : ℝ) < 4))
  have hband := ((cont hf).sub (continuousOn_const (c := offset))).abs.preimage_isClosed_of_isClosed
    isClosed_closedBall (isClosed_Iic : IsClosed (Iic ε))
  have hpart := (cont hi).abs.preimage_isClosed_of_isClosed
    isClosed_closedBall (isClosed_Ici : IsClosed (Ici γ))
  have hlo := (cont hh).abs.preimage_isClosed_of_isClosed
    isClosed_closedBall (isClosed_Ici : IsClosed (Ici m))
  have hhi := (cont hh).abs.preimage_isClosed_of_isClosed
    isClosed_closedBall (isClosed_Iic : IsClosed (Iic U))
  convert (((hband.inter hpart).inter hlo).inter hhi).measurableSet using 1
  ext x
  simp only [regularCoreBand, mem_setOf_eq, mem_inter_iff, mem_Iic, mem_Ici]
  tauto

/-- Any actual incidence law in the retained regular core has slab mass
controlled by its physical base ceiling and the exact original Jacobian. -/
theorem original_regular_core_band_mass {W : ℕ} (p : OriginalPath W) (b : Fin p.C)
    (hframe : (p.frame b).det ≠ 0) (hκ : 0 < p.κ)
    (μ : Measure Incidence) (C : ENNReal) (hcap : μ.map basePoint ≤ C • volume)
    (Q R : Poly) (hQ : Q.totalDegree ≤ 2) (hR : R.totalDegree ≤ 2)
    (c : Base) {r σ : ℝ} (hr : 0 < r) (hσ : σ ^ 2 = 1)
    (hpos : DiscPosOn Q c (2 * r)) (i : Fin 3)
    (offset ε m U γ : ℝ) (hε : 0 ≤ ε) (hm : 0 ≤ m) (hU : 0 ≤ U) (hγ : 0 ≤ γ)
    (hsupport : ∀ᵐ z ∂μ, quarterNativePoint p b hframe hκ c r z ∈
      regularCoreBand Q R c r σ i offset ε m U γ) :
    ENNReal.ofReal (m * γ) * μ univ ≤
      (C * quarterPhysicalJacobian p b r) *
        (ENNReal.ofReal U * ((Narrow.spatialBandMultiplicity 2 : ENNReal) *
          ENNReal.ofReal (2 * ε)) * 16) := by
  let V := regularCoreBand Q R c r σ i offset ε m U γ
  have hV := measurableSet_regularCoreBand Q R hQ hR c hr hσ hpos i offset ε m U γ
  have hmass := original_mass_le_quarter_volume p b hframe hκ μ C hcap c hr V hV hsupport
  have hvol := core_graph_band_volume Q R hQ hR c hr hσ hpos i V hV
    (fun _ hx => hx.1) offset ε m U γ hε hm hU hγ
    (fun _ hx => hx.2.1) (fun _ hx => hx.2.2.1)
    (fun _ hx => hx.2.2.2.1) (fun _ hx => hx.2.2.2.2)
  calc
    _ ≤ ENNReal.ofReal (m * γ) * ((C * quarterPhysicalJacobian p b r) * volume V) :=
      mul_le_mul' le_rfl hmass
    _ = (C * quarterPhysicalJacobian p b r) * (ENNReal.ofReal (m * γ) * volume V) := by ring
    _ ≤ _ := mul_le_mul' le_rfl hvol

/-- The dimensionless slab constant; the actual partial cutoff is
`delta_j * N^gamma / A`, and the actual signal error is `E * delta_j`. -/
def regularCoreSlabConstant (κ U E A m : ℝ) : ℝ :=
  16384 * κ ^ 3 * U * (Narrow.spatialBandMultiplicity 2 : ℝ) * E * A / m

section Original

variable {W n Mp Dp : ℕ} {p : OriginalPath W} {N L κ₁ δ₀ σp : ℝ}
    {ω : Fin W → ℝ} {ν : Fin W → Measure Trajectory}
    {E : Fin W → Set Incidence} {B : Fin W → ℝ} {f : ℝ → ℝ} {s : ℕ → ℝ}
    (hp : p.Valid 0 N L ω ν E B f κ₁ n s δ₀ Mp Dp σp)

include hp in
/-- A true regular core gives inverse-amplitude mass gain in the physical
clock cube. Its base ceiling is arbitrary, so it can be the finer CLASS cap. -/
theorem original_regular_core_band_power_cap (hN : 1 ≤ N) (b : Fin p.C)
    (μ : Measure Incidence) (C : ENNReal) (hcap : μ.map basePoint ≤ C • volume)
    (Q R : Poly) (hQ : Q.totalDegree ≤ 2) (hR : R.totalDegree ≤ 2)
    (c : Base) {r σ : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) (hσ : σ ^ 2 = 1)
    (hpos : DiscPosOn Q c (2 * r)) (i : Fin 3)
    (offset E₀ mhidden Uhidden A γ : ℝ) (hE : 0 ≤ E₀) (hm : 0 < mhidden)
    (hU : 0 ≤ Uhidden) (hA : 0 < A)
    (hsupport : ∀ᵐ z ∂μ, quarterNativePoint p b (hp.chart b).1
      (zero_lt_one.trans_le hp.one_le_slack) c r z ∈
        regularCoreBand Q R c r σ i offset (E₀ * delta N (p.r (p.lev b))) mhidden Uhidden
          (delta N (p.r (p.lev b)) * N ^ γ / A)) :
    μ univ ≤ (C * ENNReal.ofReal ((originalClockLength p b) ^ 3)) *
      ENNReal.ofReal (regularCoreSlabConstant p.κ Uhidden E₀ A mhidden * N ^ (2 * δ₀ * L - γ)) := by
  have hN0 : 0 < N := zero_lt_one.trans_le hN
  have hκ : 0 < p.κ := zero_lt_one.trans_le hp.one_le_slack
  have hq : 0 < originalClockLength p b := originalClockLength_pos p b
  have hδ : 0 < delta N (p.r (p.lev b)) := Submission.Lib.K4XInterface.gδ_pos _ _
  have hg : 0 < delta N (p.r (p.lev b)) * N ^ γ / A := by positivity
  have hden : 0 < mhidden * (delta N (p.r (p.lev b)) * N ^ γ / A) := mul_pos hm hg
  have hmass := original_regular_core_band_mass p b (hp.chart b).1
    (zero_lt_one.trans_le hp.one_le_slack) μ C hcap Q R hQ hR c hr hσ hpos i
    offset (E₀ * delta N (p.r (p.lev b))) mhidden Uhidden
    (delta N (p.r (p.lev b)) * N ^ γ / A) (by positivity) hm.le hU hg.le hsupport
  have hJ := quarterPhysicalJacobian_le hp hN b hr.le hr1
  have hbound : ENNReal.ofReal (mhidden * (delta N (p.r (p.lev b)) * N ^ γ / A)) * μ univ ≤
      C * ENNReal.ofReal ((512 * p.κ ^ 3 * N ^ (2 * δ₀ * L) * (originalClockLength p b) ^ 3) *
        (Uhidden * ((Narrow.spatialBandMultiplicity 2 : ℝ) *
          (2 * (E₀ * delta N (p.r (p.lev b))))) * 16)) := by
    apply hmass.trans
    apply (mul_le_mul' (mul_le_mul' le_rfl hJ) le_rfl).trans_eq
    simp only [ENNReal.ofReal_mul (by positivity : 0 ≤ Uhidden),
      ENNReal.ofReal_mul (by positivity : 0 ≤ (Narrow.spatialBandMultiplicity 2 : ℝ)),
      ENNReal.ofReal_mul (by positivity : 0 ≤ 512 * p.κ ^ 3 * N ^ (2 * δ₀ * L) *
        (originalClockLength p b) ^ 3),
      ENNReal.ofReal_mul (by positivity : 0 ≤ Uhidden * ((Narrow.spatialBandMultiplicity 2 : ℝ) *
        (2 * (E₀ * delta N (p.r (p.lev b)))))), ENNReal.ofReal_natCast, ENNReal.ofReal_ofNat]
    ring
  have hdiv : μ univ ≤ (C * ENNReal.ofReal
      ((512 * p.κ ^ 3 * N ^ (2 * δ₀ * L) * (originalClockLength p b) ^ 3) *
        (Uhidden * ((Narrow.spatialBandMultiplicity 2 : ℝ) *
          (2 * (E₀ * delta N (p.r (p.lev b))))) * 16))) /
        ENNReal.ofReal (mhidden * (delta N (p.r (p.lev b)) * N ^ γ / A)) :=
    (ENNReal.le_div_iff_mul_le
    (Or.inl (ne_of_gt (ENNReal.ofReal_pos.mpr hden)))
    (Or.inl ENNReal.ofReal_ne_top)).2 (by simpa only [mul_comm] using hbound)
  apply hdiv.trans_eq
  rw [mul_div_assoc, ← ENNReal.ofReal_div_of_pos hden]
  conv_rhs => rw [mul_assoc, ← ENNReal.ofReal_mul (by positivity : 0 ≤ (originalClockLength p b) ^ 3)]
  congr 2
  rw [regularCoreSlabConstant, Real.rpow_sub hN0]
  field_simp
  <;> ring

end Original

section ActualClass

variable {d : ProblemData} {S η : ℝ} (hd : d.Valid S η) {k m Mp Dp : ℕ}
    {p : OriginalPath (d.W k)} {κ₁ δ₀ σp : ℝ} {s : ℕ → ℝ}
    (hp : p.Valid 0 (d.N k) d.L (d.ω k) (d.ν k) (d.E k) (d.B k) d.f κ₁ m s δ₀ Mp Dp σp)
    {a : AtlasData p} {gain α e : ℝ} {Mf Df : ℕ}
    {H : Fin (d.W k) → Set Incidence}
    (ha : a.Valid (d.N k) d.L (d.ω k) (d.ν k) (d.E k) (d.B k) m s gain Mf Df 2 α e H)

include hd hp ha in
/-- The finer actual CLASS query, original physical core, and true sheet
volume estimate compose without substituting an older packet density. -/
theorem AtlasData.Valid.geometric_class_core_band_mass
    (v : Fin a.n) {width : ℝ} (hw : 0 < width) (code : ℤ)
    {rclass Uclass loss d₁ : ℝ} (hrclass : 0 ≤ rclass) (hrclassL : rclass ≤ d.L)
    (hloss : 0 < loss) (hd₁ : 0 ≤ d₁) (hUclass : d.N k ^ α ≤ Uclass)
    (hlinear : ∀ t, 0 ≤ t → t ≤ d.L → |d.f t - d.f 0 - d₁ * t| ≤ δ₀ * d.L)
    (hprecision : d.N k ^ α * delta (d.N k) (p.r a.level + e *
      (Real.log ((2 : ℝ) ^ p.T a.level) / Real.log (d.N k))) + width / 2 ≤
        Uclass * delta (d.N k) rclass)
    (τ : ℝ) (μ : Measure Incidence)
    (hμ : μ ≤ ENNReal.ofReal (d.ω k (p.world (a.original v))) •
      d.incidenceMeasure k (p.world (a.original v)))
    (hclass : ∀ᵐ z ∂μ, z ∈ a.counted v ∧ a.interceptCode v width z.1 = code)
    (hpure : ∀ t ∈ Submission.Obl.k4_uncapped_native_capping.UWE.coarseDepthGrid d.L loss,
      ∀ᵐ z ∂μ, d.g k (p.world (a.original v)) t
        (observation (d.B k (p.world (a.original v))) (delta (d.N k) t) z) ≤
          ENNReal.ofReal (d.N k ^ (-d.f t + τ)))
    (b : Fin p.C) (Q R : Poly) (hQ : Q.totalDegree ≤ 2) (hR : R.totalDegree ≤ 2)
    (c : Base) {r σ : ℝ} (hr : 0 < r) (hσ : σ ^ 2 = 1)
    (hpos : DiscPosOn Q c (2 * r)) (i : Fin 3)
    (offset ε mhidden Uhidden γ : ℝ) (hε : 0 ≤ ε) (hm : 0 ≤ mhidden)
    (hU : 0 ≤ Uhidden) (hγ : 0 ≤ γ)
    (hsupport : ∀ᵐ z ∂μ, quarterNativePoint p b (hp.chart b).1
      (zero_lt_one.trans_le hp.one_le_slack) c r z ∈
        regularCoreBand Q R c r σ i offset ε mhidden Uhidden γ) :
    ENNReal.ofReal (mhidden * γ) * μ univ ≤
      ((((ENNReal.ofReal (d.ω k (p.world (a.original v))) *
        ENNReal.ofReal (d.N k ^ (-d.f rclass + τ + d₁ * loss + 2 * δ₀ * d.L))) *
          ENNReal.ofReal (16 * (1 + Uclass ^ 2))) * quarterPhysicalJacobian p b r) *
            (ENNReal.ofReal Uhidden * ((Narrow.spatialBandMultiplicity 2 : ENNReal) *
              ENNReal.ofReal (2 * ε)) * 16)) := by
  exact original_regular_core_band_mass p b (hp.chart b).1
    (zero_lt_one.trans_le hp.one_le_slack) μ _
    (ha.geometric_class_grid_base_cap hd v hw code hrclass hrclassL hloss hd₁ hUclass
      hlinear hprecision τ μ hμ hclass hpure)
    Q R hQ hR c hr hσ hpos i offset ε mhidden Uhidden γ hε hm hU hγ hsupport

end ActualClass

end
end Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource
