import Submission.Obl.k4_wide_velocity_lists_scalar_preparation.Model

namespace Submission.Obl.k4_wide_velocity_lists_scalar_preparation

open MeasureTheory Set Filter

noncomputable section

namespace Data

variable {α : Type} [MeasurableSpace α] (cfg : Data α)

/-- A Scalar input retaining the original parent, the original reference
factor, and the full-time trajectory identities. The amplitude is one. -/
structure ReadyFrame (k : ℕ) (r v m C₀ S₀ U₀ height η : ℝ) where
  parent : Fin (cfg.n k r)
  t₀ : ℝ
  q : ℝ
  z₀ : ℝ
  zv : ℝ
  background : MvPolynomial (Fin 3) ℝ
  prior : Measure α
  law : Measure (α × ℝ)
  coeff : α → Fin 5 → ℝ
  good : Set α
  good_measurable : MeasurableSet good
  good_subset : good ⊆ cfg.B k r parent
  good_ae : ∀ᵐ p ∂law, p.1 ∈ good
  admissible : ScalarAdmissible (cfg.N k) η cfg.d (r + v) m C₀ S₀ U₀
    (cfg.N k ^ (cfg.d * r)) prior coeff law
  mass_lower : ENNReal.ofReal (cfg.N k ^ (-η)) ≤ law univ
  q_pos : 0 < q
  q_eq : q = ((2 : ℝ) ^ cfg.T k r)⁻¹
  time_eq : Submission.Obl.k4_critical_conditional_row_preparation.Data.I
    (cfg.T k r) (cfg.j k r parent) = Icc t₀ (t₀ + q)
  background_degree : background.totalDegree ≤ 2
  background_bound : (∑ e ∈ background.support, |background.coeff e|) ≤ cfg.N k ^ height
  frame_bound : 1 + |q⁻¹| * (2 + |t₀| + |z₀| + |zv|) ≤ cfg.N k ^ height
  scalarY_eq : ∀ l ∈ good, ∀ u,
    scalarY (coeff l) u = (cfg.x k l (t₀ + q * u) 1 - z₀ - zv * (t₀ + q * u)) / q
  scalarX_eq : ∀ l ∈ good, ∀ u,
    scalarX (coeff l) u = cfg.x k l (t₀ + q * u) 3 -
      MvPolynomial.eval (cfg.x k l (t₀ + q * u) ∘ Fin.castSucc) background
  original_domination :
    (ENNReal.ofReal q * cfg.ν k (cfg.A k r parent)) •
      law.map (fun p => (p.1, t₀ + q * p.2)) ≤ cfg.ρ k

def ScalarReadiness : Prop :=
  ∃ r v m C₀ S₀ U₀ height : ℝ,
    0 < r ∧ 0 < v ∧ r + v ≤ cfg.U ∧ r + v < m ∧
    0 < C₀ ∧ 0 < S₀ ∧ 0 < U₀ ∧ U₀ < m ∧ 1 ≤ height ∧
    ∀ η : ℝ, 0 < η → ∀ᶠ k in atTop, Nonempty (cfg.ReadyFrame k r v m C₀ S₀ U₀ height η)

end Data

end

end Submission.Obl.k4_wide_velocity_lists_scalar_preparation
