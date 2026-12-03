import Submission.Obl.k4_balanced_native_packet_transport.Definitions
import Submission.Obl.k4_balanced_native_packet_transport.PacketData

namespace Submission.Obl.k4_balanced_native_packet_transport

open MeasureTheory Set
open Submission.Obl.k4_finite_width_output_exclusion
noncomputable section

/-- The native derivative bounds are inherited by the unchanged original
incidence law before imposing any packet or density mask.

The prior-to-incidence lifting also appears in this LOT tree, o120/x0649,
`NativeAngularProblem.lean`, commit 99e461c8faeab846d12253887b2a587a38b5aa0e. -/
theorem prob_native_data
    {N K : ℕ → ℝ} {L d S η : ℝ} {W : ℕ → ℕ}
    {ω : (k : ℕ) → Fin (W k) → ℝ}
    {ν : (k : ℕ) → Fin (W k) → Measure Traj}
    {E : (k : ℕ) → Fin (W k) → Set Inc}
    {P : (k : ℕ) → Fin (W k) → MvPolynomial (Fin 4) ℝ}
    {B : (k : ℕ) → Fin (W k) → ℝ} {f : ℝ → ℝ}
    {g : (k : ℕ) → Fin (W k) → ℝ → Obs → ENNReal}
    {G : (k : ℕ) → Fin (W k) → ℝ → (Obs × (Fin 2 → ℤ)) → ENNReal}
    (hp : prob N K L d S η W ω ν E P B f g G) (k : ℕ) (w : Fin (W k)) :
    (P k w).totalDegree ≤ 2 ∧ MeasurableSet (E k w) ∧
      ∀ᵐ z ∂((ν k w).prod volume).restrict (E k w),
        z.2 ∈ Icc (0 : ℝ) 1 ∧ ‖y z.1 z.2‖ ≤ K k ∧
        |MvPolynomial.eval (x z.1 z.2) (MvPolynomial.pderiv (3 : Fin 4) (P k w))| ≤ K k * B k w ∧
        |MvPolynomial.eval (x z.1 z.2)
          (MvPolynomial.pderiv (3 : Fin 4) (MvPolynomial.pderiv (3 : Fin 4) (P k w)))| ≤
            K k * (B k w) ^ 2 ∧
        B k w / K k ≤
          |MvPolynomial.eval (x z.1 z.2) (MvPolynomial.pderiv (3 : Fin 4) (P k w))| := by
  obtain ⟨M, D, hdata⟩ := hp.2.2.2.2.2.2.2.2.1
  obtain ⟨hν, hB, hBu, hBi, hP, hPc, hνfmt, hE, hEI, hEb, hEf, hprior, hfloor⟩ :=
    (hdata k).2.2.2.1 w
  refine ⟨hP, hE, ?_⟩
  have hlift := ae_restrict_of_ae (s := E k w)
    ((Measure.quasiMeasurePreserving_fst (μ := ν k w) (ν := (volume : Measure ℝ))).ae hprior)
  filter_upwards [ae_restrict_mem hE, hlift, hfloor] with z hz hline hfl
  have ht := (hEI hz).2
  obtain ⟨hy, _, hd, hdd⟩ := hline z.2 ht
  exact ⟨ht, by linarith [norm_nonneg (v z.1)], hd, hdd, hfl⟩

namespace PacketData

theorem Geometry.submeasure_le_original
    {W : ℕ} {p : PacketData W} {N K : ℝ} {ω : Fin W → ℝ}
    {ν : Fin W → Measure Traj} {E : Fin W → Set Inc}
    {P : Fin W → MvPolynomial (Fin 4) ℝ} {B : Fin W → ℝ}
    {M D : ℕ} {loss h : ℝ} (hp : p.Geometry N K ω ν E P B M D loss h)
    (a : Fin p.C) (ρ : Measure Inc)
    (hρ : ρ ≤ ((ν (p.γ a)).prod volume).restrict (p.F a)) :
    ρ ≤ ((ν (p.γ a)).prod volume).restrict (E (p.γ a)) := by
  apply hρ.trans (Measure.restrict_mono _ le_rfl)
  intro z hz
  exact ((hp.charts a).2.2.2.2.2.2.2.2.2.2.1 z hz).1

theorem Geometry.ae_native_frame
    {W : ℕ} {p : PacketData W} {N K : ℝ} {ω : Fin W → ℝ}
    {ν : Fin W → Measure Traj} {E : Fin W → Set Inc}
    {P : Fin W → MvPolynomial (Fin 4) ℝ} {B : Fin W → ℝ}
    {M D : ℕ} {loss h : ℝ} (hp : p.Geometry N K ω ν E P B M D loss h)
    (a : Fin p.C) (ρ : Measure Inc)
    (hρ : ρ ≤ ((ν (p.γ a)).prod volume).restrict (p.F a)) :
    ∀ᵐ z ∂ρ, ‖Matrix.toEuclideanLin (p.Q a)⁻¹ (y z.1 z.2 - p.c a - z.2 • p.u a)‖ ≤
      N ^ loss := by
  obtain ⟨_, _, _, _, _, _, _, hF, _, hline, hselected, _⟩ := hp.charts a
  apply ae_mono hρ
  filter_upwards [ae_restrict_mem hF] with z hz
  have hs := hselected z hz
  exact ((hline z.1 hs.2.1).2.2 z.2 hs.2.2.1).1

end PacketData

end
end Submission.Obl.k4_balanced_native_packet_transport
