import Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource.ClassQuarterCap

/-! Original-reference quarter-core caps for arbitrary submeasures of the
original world law. This allows critical cuts before selecting a class or a
prepared tagged source. -/

namespace Submission.Obl.k4_profile_adapted_degree_reduction.OriginalCoreDensity

open MeasureTheory Set Metric
open scoped ENNReal
open Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource

noncomputable section
set_option autoImplicit false

theorem quarter_reference_cap_at {d : ProblemData} {S η : ℝ} (hd : d.Valid S η)
    {k m Mp Dp : ℕ} {p : OriginalPath (d.W k)} {κ₁ δ₀ σ : ℝ} {s : ℕ → ℝ}
    (hp : p.Valid 0 (d.N k) d.L (d.ω k) (d.ν k) (d.E k) (d.B k) d.f
      κ₁ m s δ₀ Mp Dp σ)
    (b : Fin p.C) (hrL : p.r (p.lev b) ≤ d.L)
    (μ : Measure Incidence)
    (hμ : μ ≤ ENNReal.ofReal (d.ω k (p.world b)) • d.incidenceMeasure k (p.world b))
    (hsupp : ∀ᵐ z ∂μ, z ∈ p.counted b)
    {r₀ loss τ : ℝ} (hr₀ : 0 ≤ r₀) (hrb : r₀ ≤ p.r (p.lev b))
    (hgap : p.r (p.lev b)-r₀ ≤ loss)
    (hgood : ∀ᵐ z ∂μ, d.g k (p.world b) r₀
      (observation (d.B k (p.world b)) (delta (d.N k) r₀) z) ≤
        ENNReal.ofReal (d.N k ^ (-d.f r₀+τ)))
    (c : Base) {r : ℝ} (hr : 0 < r) :
    μ.map (quarterNativePoint p b (hp.chart b).1 (zero_lt_one.trans_le hp.one_le_slack) c r) ≤
      (quarterPacketBaseFactor (d.N k) loss τ p.κ r*
        originalReference p (d.ω k) (d.ν k) b) • volume := by
  have hN0 : 0 < d.N k := by linarith only [hd.1 k]
  have hκ : 0 < p.κ := zero_lt_one.trans_le hp.one_le_slack
  have hc := original_packet_base_cap hd hp b _ μ hμ hsupp hr₀ (hrb.trans hrL) hrb hgood
  have hq := original_quarter_base_cap p b (hp.chart b).1 hκ μ _ hc c hr
  have hcompare := profile_density_depth_comparison hd k hr₀ hrb hrL hgap τ
  rw [ENNReal.ofReal_mul (Real.rpow_nonneg hN0.le _)] at hcompare
  let G := ENNReal.ofReal (d.ω k (p.world b))
  let F := ENNReal.ofReal (d.N k ^ (-d.f (p.r (p.lev b))))
  let J := ENNReal.ofReal (originalClockLength p b*|(p.frame b).det|)
  let K := ENNReal.ofReal (16*(1+p.κ^2))
  let Loss := ENNReal.ofReal (d.N k ^ (loss+τ))
  let Unit := ENNReal.ofReal ((2*p.κ)^3)
  let Core := ENNReal.ofReal ((4*r)^3)
  have hgeo : G*F*J ≤ ENNReal.ofReal p.κ*originalReference p (d.ω k) (d.ν k) b :=
    original_reference_geometric_budget hp hN0 b
  have hscalar : (G*ENNReal.ofReal (d.N k ^ (-d.f r₀+τ))*K)*quarterPhysicalJacobian p b r ≤
      quarterPacketBaseFactor (d.N k) loss τ p.κ r*originalReference p (d.ω k) (d.ν k) b := by
    calc
      _ ≤ (G*(Loss*F)*K)*quarterPhysicalJacobian p b r :=
        mul_le_mul' (mul_le_mul' (mul_le_mul' le_rfl hcompare) le_rfl) le_rfl
      _ = (Loss*K*Unit*Core)*(G*F*J) := by dsimp [quarterPhysicalJacobian,Unit,Core,J]; ring
      _ ≤ (Loss*K*Unit*Core)*(ENNReal.ofReal p.κ*originalReference p (d.ω k) (d.ν k) b) :=
        mul_le_mul' le_rfl hgeo
      _ = _ := by dsimp [quarterPacketBaseFactor,unitPacketBaseFactor,packetBaseFactor,Loss,K,Unit,Core]; ring
  apply Measure.le_iff.mpr
  intro V hV
  have hh := hq V
  simp only [Measure.smul_apply,smul_eq_mul] at hh ⊢
  exact hh.trans (mul_le_mul' hscalar le_rfl)

/-- One fixed grid suffices for all original packet depths. -/
theorem quarter_reference_cap {d : ProblemData} {S η : ℝ} (hd : d.Valid S η)
    {k m Mp Dp : ℕ} {p : OriginalPath (d.W k)} {κ₁ δ₀ σ : ℝ} {s : ℕ → ℝ}
    (hp : p.Valid 0 (d.N k) d.L (d.ω k) (d.ν k) (d.E k) (d.B k) d.f
      κ₁ m s δ₀ Mp Dp σ)
    (b : Fin p.C) (hrL : p.r (p.lev b) ≤ d.L)
    (μ : Measure Incidence)
    (hμ : μ ≤ ENNReal.ofReal (d.ω k (p.world b)) • d.incidenceMeasure k (p.world b))
    (hsupp : ∀ᵐ z ∂μ, z ∈ p.counted b) {loss τ : ℝ} (hloss : 0 < loss)
    (hpure : ∀ t ∈ Submission.Obl.k4_uncapped_native_capping.UWE.coarseDepthGrid d.L loss,
      ∀ᵐ z ∂μ, d.g k (p.world b) t
        (observation (d.B k (p.world b)) (delta (d.N k) t) z) ≤
          ENNReal.ofReal (d.N k ^ (-d.f t+τ)))
    (c : Base) {r : ℝ} (hr : 0 < r) :
    μ.map (quarterNativePoint p b (hp.chart b).1 (zero_lt_one.trans_le hp.one_le_slack) c r) ≤
      (quarterPacketBaseFactor (d.N k) loss τ p.κ r*
        originalReference p (d.ω k) (d.ν k) b) • volume := by
  obtain ⟨r₀,hrR,hrb,hgap⟩ :=
    Submission.Obl.k4_uncapped_native_capping.UWE.exists_coarseDepthGrid hloss
      (hp.level_bounds _ (hp.label_level b)).2.1.le hrL
  have hr₀ := (Submission.Obl.k4_uncapped_native_capping.UWE.coarseDepthGrid_bounds
    hd.2.2.2.1.le hloss hrR).1
  exact quarter_reference_cap_at hd hp b hrL μ hμ hsupp hr₀ hrb hgap.le (hpure r₀ hrR) c hr

end
end Submission.Obl.k4_profile_adapted_degree_reduction.OriginalCoreDensity
