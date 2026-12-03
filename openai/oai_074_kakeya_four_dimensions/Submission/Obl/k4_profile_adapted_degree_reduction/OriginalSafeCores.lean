import Submission.Obl.k4_profile_adapted_degree_reduction.OriginalCoreDensity
import Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource.NativeSafeCores

/-! Safe original quadratic cores from actual original prior floors and
fixed density cuts. There is no prepared-source or atlas-degree premise. -/

namespace Submission.Obl.k4_profile_adapted_degree_reduction.OriginalSafeCores

open MeasureTheory Set Metric MvPolynomial
open scoped ENNReal
open Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource
open Submission.Obl.k4_profile_adapted_degree_reduction.OriginalCoreDensity
open Submission.Obl.k4_paired_sheet_discrepancy_matching.Pairing

noncomputable section
set_option autoImplicit false

/-- The quarter-core cap at radius 1/4 is exactly the unit-base cap. -/
theorem unit_reference_cap {d : ProblemData} {S η : ℝ} (hd : d.Valid S η)
    {k m Mp Dp : ℕ} {p : OriginalPath (d.W k)} {κ₁ δ₀ σ : ℝ} {s : ℕ → ℝ}
    (hp : p.Valid 0 (d.N k) d.L (d.ω k) (d.ν k) (d.E k) (d.B k) d.f κ₁ m s δ₀ Mp Dp σ)
    (b : Fin p.C) (hrL : p.r (p.lev b) ≤ d.L) (μ : Measure Incidence)
    (hμ : μ ≤ ENNReal.ofReal (d.ω k (p.world b)) • d.incidenceMeasure k (p.world b))
    (hsupp : ∀ᵐ z ∂μ, z ∈ p.counted b) {loss τ : ℝ} (hloss : 0 < loss)
    (hpure : ∀ t ∈ Submission.Obl.k4_uncapped_native_capping.UWE.coarseDepthGrid d.L loss,
      ∀ᵐ z ∂μ, d.g k (p.world b) t
        (observation (d.B k (p.world b)) (delta (d.N k) t) z) ≤
          ENNReal.ofReal (d.N k ^ (-d.f t+τ))) :
    μ.map (originalUnitBaseEncoding p b (hp.chart b).1
      (zero_lt_one.trans_le hp.one_le_slack) ∘ basePoint) ≤
        (unitPacketBaseFactor (d.N k) loss τ p.κ*originalReference p (d.ω k) (d.ν k) b) • volume := by
  have hc := quarter_reference_cap hd hp b hrL μ hμ hsupp hloss hpure 0
    (r := (1/4 : ℝ)) (by norm_num)
  have hc' : μ.map (unitBasePoint p b (hp.chart b).1 (zero_lt_one.trans_le hp.one_le_slack)) ≤
      (unitPacketBaseFactor (d.N k) loss τ p.κ*originalReference p (d.ω k) (d.ν k) b) • volume := by
    have heq : quarterNativePoint p b (hp.chart b).1 (zero_lt_one.trans_le hp.one_le_slack)
        0 (1/4 : ℝ) = unitBasePoint p b (hp.chart b).1 (zero_lt_one.trans_le hp.one_le_slack) := by
      funext z
      simp only [quarterNativePoint,nativeCoreCoordinates,show (4 : ℝ)*(1/4)=1 by norm_num,
        inv_one,one_smul,sub_zero]
    rw [heq] at hc
    simpa only [quarterPacketBaseFactor,show (4 : ℝ)*(1/4)=1 by norm_num,
      one_pow,ENNReal.ofReal_one,mul_one] using hc
  have hh := Measure.map_mono hc' (PiLp.volume_preserving_ofLp (Fin 3)).measurable
  rw [Measure.map_smul _ (PiLp.volume_preserving_ofLp (Fin 3)).measurable.aemeasurable,
    (PiLp.volume_preserving_ofLp (Fin 3)).map_eq] at hh
  rw [Measure.map_map (PiLp.volume_preserving_ofLp (Fin 3)).measurable
    (measurable_unitBasePoint p b (hp.chart b).1 _)] at hh
  exact hh

/-- The discriminant's coefficient bound is manufactured from an actual
full-reference floor, using only the accepted base Remez theorem. -/
theorem exists_discriminant_coefficient_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ {d : ProblemData} {S η : ℝ} (hd : d.Valid S η)
      {k m Mp Dp : ℕ} {p : OriginalPath (d.W k)} {κ₁ δ₀ σ : ℝ} {s : ℕ → ℝ}
      (hp : p.Valid 0 (d.N k) d.L (d.ω k) (d.ν k) (d.E k) (d.B k) d.f κ₁ m s δ₀ Mp Dp σ)
      (b : Fin p.C), p.r (p.lev b) ≤ d.L →
      ∀ (μ : Measure Incidence),
      μ ≤ ENNReal.ofReal (d.ω k (p.world b)) • d.incidenceMeasure k (p.world b) →
      (∀ᵐ z ∂μ, z ∈ p.counted b) → ∀ loss τ : ℝ, 0 < loss →
      (∀ t ∈ Submission.Obl.k4_uncapped_native_capping.UWE.coarseDepthGrid d.L loss,
        ∀ᵐ z ∂μ, d.g k (p.world b) t
          (observation (d.B k (p.world b)) (delta (d.N k) t) z) ≤
            ENNReal.ofReal (d.N k ^ (-d.f t+τ))) →
      ∀ θ : ENNReal, θ*originalReference p (d.ω k) (d.ν k) b ≤ μ univ →
      originalReference p (d.ω k) (d.ν k) b ≠ 0 →
      ∀ v : ℝ, 0 < v → v ≤ 1 →
      ENNReal.ofReal v*unitPacketBaseFactor (d.N k) loss τ p.κ ≤ θ →
      ∀ n, |(unitNativeDiscriminant p b (d.B k (p.world b))).coeff n| ≤
        C*(96/v)^6*(3*p.κ^2) := by
  obtain ⟨C,hC,hremez⟩ := Submission.Lib.K4PolynomialRemezThree.exists_coefficient_bound_from_base_mass 2
  refine ⟨C,hC,?_⟩
  intro d S η hd k m Mp Dp p κ₁ δ₀ σ s hp b hrL μ hμ hsupp loss τ hloss hpure θ hfloor href v hv hv1 hbudget n
  let P := unitNativeDiscriminant p b (d.B k (p.world b))
  let V : Set (Fin 3 → ℝ) := Icc (0 : Fin 3 → ℝ) 1 ∩ {x | |eval x P| ≤ 3*p.κ^2}
  have hV : MeasurableSet V := isClosed_Icc.measurableSet.inter
    (measurableSet_le P.continuous_eval.measurable.abs measurable_const)
  obtain ⟨Mν,Dν,hdata⟩ := hd.2.2.2.2.2.2.2.2.1
  have hB : 0 < d.B k (p.world b) := ((hdata k).2.2.2.1 _).2.1
  have hs : ∀ᵐ z ∂μ, originalUnitBaseEncoding p b (hp.chart b).1
      (zero_lt_one.trans_le hp.one_le_slack) (basePoint z) ∈ V := by
    filter_upwards [hsupp] with z hz
    refine ⟨original_counted_unit_base_mem hp b z hz,?_⟩
    change |eval (originalUnitBaseEncoding p b (hp.chart b).1
      (zero_lt_one.trans_le hp.one_le_slack) (basePoint z)) P| ≤ 3*p.κ^2
    rw [show P=unitNativeDiscriminant p b (d.B k (p.world b)) from rfl,
      eval_unitNativeDiscriminant p b (hp.chart b).1
        (zero_lt_one.trans_le hp.one_le_slack) (d.B k (p.world b)) z]
    have hc := hp.counted_support b z hz
    exact original_native_discriminant_bound hp b hB z.1 hc.2.1 z.2 hc.2.2.1
  have hcap := unit_reference_cap hd hp b hrL μ hμ hsupp hloss hpure
  have hm : μ.map (originalUnitBaseEncoding p b (hp.chart b).1
      (zero_lt_one.trans_le hp.one_le_slack) ∘ basePoint) V = μ univ := by
    rw [Measure.map_apply ((originalUnitBaseEncoding p b (hp.chart b).1 _).measurable.comp
      Submission.Obl.k4_clean_cover_graph_atlas.measurable_obsBase) hV]
    apply measure_congr
    filter_upwards [hs] with z hz
    exact propext (iff_true_intro hz)
  let Factor := unitPacketBaseFactor (d.N k) loss τ p.κ*originalReference p (d.ω k) (d.ν k) b
  have hF0 : Factor ≠ 0 := by
    dsimp [Factor,unitPacketBaseFactor,packetBaseFactor]
    have hN0 : 0 < d.N k := by linarith only [hd.1 k]
    have hκ : 0 < p.κ := zero_lt_one.trans_le hp.one_le_slack
    exact mul_ne_zero (by positivity) href
  have hFtop : Factor ≠ ⊤ := by
    dsimp [Factor,unitPacketBaseFactor,packetBaseFactor]
    apply ENNReal.mul_ne_top
    · finiteness
    · exact originalReference_ne_top (fun w => ((hdata k).2.2.2.1 w).1) b
  have hvol : ENNReal.ofReal v ≤ volume V := by
    apply (ENNReal.mul_le_mul_iff_left hF0 hFtop).mp
    calc
      ENNReal.ofReal v*Factor = (ENNReal.ofReal v*unitPacketBaseFactor (d.N k) loss τ p.κ)*
          originalReference p (d.ω k) (d.ν k) b := by dsimp [Factor]; ring
      _ ≤ θ*originalReference p (d.ω k) (d.ν k) b := mul_le_mul' hbudget le_rfl
      _ ≤ μ univ := hfloor
      _ = μ.map (originalUnitBaseEncoding p b (hp.chart b).1
          (zero_lt_one.trans_le hp.one_le_slack) ∘ basePoint) V := hm.symm
      _ ≤ Factor*volume V := by simpa only [Measure.smul_apply,smul_eq_mul] using hcap V
      _ = volume V*Factor := mul_comm _ _
  have hP := unitNativeDiscriminant_degree p b (hp.chart b).2.2.2.2.1 (d.B k (p.world b))
  have hh := hremez P hP V v (3*p.κ^2) hv hv1 (by positivity) inter_subset_left hvol
    (fun _ hx => hx.2) n
  norm_num only [Nat.cast_ofNat,mul_add,mul_one,Nat.mul_succ,Nat.mul_zero] at hh
  exact hh

/-- Fixed universal constants turn genuine original floors into a stable
finite grid of original root cores, with no polynomial coefficient oracle. -/
theorem exists_original_safe_core_constants :
    ∃ Ccoef Ccore : ℝ, 0 < Ccoef ∧ 0 < Ccore ∧
      ∀ {d : ProblemData} {S η : ℝ} (hd : d.Valid S η)
      {k m Mp Dp : ℕ} {p : OriginalPath (d.W k)} {κ₁ δ₀ σ : ℝ} {s : ℕ → ℝ}
      (hp : p.Valid 0 (d.N k) d.L (d.ω k) (d.ν k) (d.E k) (d.B k) d.f κ₁ m s δ₀ Mp Dp σ)
      (b : Fin p.C), p.r (p.lev b) ≤ d.L →
      ∀ (μ : Measure Incidence),
      μ ≤ ENNReal.ofReal (d.ω k (p.world b)) • d.incidenceMeasure k (p.world b) →
      (∀ᵐ z ∂μ, z ∈ p.counted b) → ∀ loss τ : ℝ, 0 < loss →
      (∀ t ∈ Submission.Obl.k4_uncapped_native_capping.UWE.coarseDepthGrid d.L loss,
        ∀ᵐ z ∂μ, d.g k (p.world b) t
          (observation (d.B k (p.world b)) (delta (d.N k) t) z) ≤
            ENNReal.ofReal (d.N k ^ (-d.f t+τ))) →
      ∀ θ : ENNReal, θ*originalReference p (d.ω k) (d.ν k) b ≤ μ univ →
      originalReference p (d.ω k) (d.ν k) b ≠ 0 →
      ∀ v r : ℝ, 0 < v → v ≤ 1 →
      ENNReal.ofReal v*unitPacketBaseFactor (d.N k) loss τ p.κ ≤ θ →
      0 < r → r ≤ 1/32 →
      18*Ccore*(Ccoef*(96/v)^6*(3*p.κ^2))*r < 1/(2*p.κ^2) →
      |Submission.Obl.k4_quadratic_atlas_normalization.curvature (p.test b) 3| ≤
        d.B k (p.world b)^2/(8*p.κ^3*delta (d.N k) (p.r (p.lev b))) →
      ∀ z ∈ p.counted b, gridLabel r (unitBasePoint p b (hp.chart b).1
        (zero_lt_one.trans_le hp.one_le_slack) z) ∈
          nativeSafeCoreMenu (unitNativeTest p b (d.B k (p.world b)) (p.test b)) r := by
  obtain ⟨Ccoef,hCcoef,hcoeff⟩ := exists_discriminant_coefficient_bound
  obtain ⟨Ccore,hCcore,hcore⟩ := exists_actual_native_core_constant
  refine ⟨Ccoef,Ccore,hCcoef,hCcore,?_⟩
  intro d S η hd k m Mp Dp p κ₁ δ₀ σ s hp b hrL μ hμ hsupp loss τ hloss hpure θ hfloor href
    v r hv hv1 hbudget hr hr1 hsmall hcurv z hz
  have hc := hcoeff hd hp b hrL μ hμ hsupp loss τ hloss hpure θ hfloor href v hv hv1 hbudget
  obtain ⟨Mν,Dν,hdata⟩ := hd.2.2.2.2.2.2.2.2.1
  exact hcore hp b ((hdata k).2.2.2.1 _).2.1 hcurv (Ccoef*(96/v)^6*(3*p.κ^2)) r
    (by positivity) hr hr1 hc hsmall z hz

end
end Submission.Obl.k4_profile_adapted_degree_reduction.OriginalSafeCores
