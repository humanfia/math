import Submission.Obl.br3_forced_root_gap_rate_improvement.PreparedMass
import Submission.Obl.br3_forced_root_gap_rate_improvement.MassEntropy

namespace Submission.Obl.br3_forced_root_gap_rate_improvement

open scoped BigOperators
open Submission.Lib.BR3PacketPreparation
open Submission.Lib.BR3PacketFinite.Information

namespace PacketSystem

theorem binary_strip_factor {S : PacketSystem} {B : ClassBounds} (hS : S.InClass B)
    (b : ℕ) :
    (2 : ℝ) ^ (b + 1) * (S.ρ0 / S.ρt) =
      2 * S.ε ^ (S.t / 2 - (b : ℝ) * (Real.log 2 / S.ℓ)) := by
  have hratio : 0 < S.ρ0 / S.ρt := div_pos
    (Submission.Obl.br3_packet_preliminary_rate.PacketSystem.rho0_pos hS)
    (Submission.Obl.br3_packet_preliminary_rate.PacketSystem.rhot_pos hS)
  have hratiolog : Real.log (S.ρ0 / S.ρt) = -(S.t * S.ℓ / 2) := by
    simpa only [pow_one, Nat.cast_one, one_mul] using
      Submission.Obl.br3_packet_preliminary_rate.PacketSystem.rho0_div_rhot_pow hS 1
  have he_log : Real.log S.ε = -S.ℓ := by
    simp only [Submission.Obl.br3_packet_preliminary_rate.PacketSystem.ℓ,
      one_div, Real.log_inv, neg_neg]
  have hℓ : S.ℓ ≠ 0 := (logPrecision_pos hS).ne'
  apply Real.log_injOn_pos (mul_pos (pow_pos (by norm_num) _) hratio)
    (mul_pos (by norm_num) (Real.rpow_pos_of_pos hS.1 _))
  rw [Real.log_mul (pow_pos (by norm_num : (0 : ℝ) < 2) _).ne' hratio.ne',
    Real.log_pow, hratiolog,
    Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) (Real.rpow_pos_of_pos hS.1 _).ne',
    Real.log_rpow hS.1, he_log]
  push_cast
  field_simp
  <;> ring

/-- The actual varying-query candidate integrals satisfy the two entropy
bounds used in a prepared strip cut. The normalized bin credit is the actual
second numerical subdivision tag. All current physical-site probabilities
are admitted after the uniform constant has been chosen. -/
theorem exists_query_prepared_candidate_entropy_bounds (hH : MovingCoherence)
    (B : ClassBounds) (hB : B.Valid) (R₁ : ℝ) (hR₁ : 0 ≤ R₁) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ S : PacketSystem, S.InClass B →
      ∀ (P : Type) [DecidableEq P] (coarse : Fin S.n → P)
        (frames : P → E2 →ₗᵢ[ℝ] E2) (F : Finset (Fin S.n)) (a b : ℕ),
      let fine := fun i => ⌊(frames (coarse i) (S.V i)) 1 / S.ρ0⌋
      let prepared := FiberSubdivision.subclass 2 F coarse fine a b
      ∀ (Queries : Type) [Fintype Queries] [DecidableEq Queries]
        [MeasurableSpace Queries] [MeasurableSingletonClass Queries] (query : Fin S.m → Queries)
        (selected : Queries → P) (cand : Queries → Finset (Fin S.n))
        (patch : Queries → E2) (box : Queries → ℤ) (mass : ℝ), 0 ≤ mass →
      (∀ i ∈ F, ‖S.co i‖ ^ 2 ≤ mass) →
      (∀ q, cand q ⊆ prepared.filter (fun i => coarse i = selected q)) →
      (∀ O, S.box (S.c O) = box (query O) ∧ ‖S.W O - patch (query O)‖ ≤ R₁ * S.ρt) →
      (∀ q i, i ∈ cand q → ‖S.V i - patch q‖ ≤ R₁ * S.ρt) →
      let tm := fun O => ‖S.pairing O (S.superpos (cand (query O)) S.co)‖ ^ 2
      ∀ law : Fin S.m → ℝ, (∀ O, 0 ≤ law O) → (∑ O, law O) = 1 →
      (∀ O, 0 < law O → 0 < tm O) →
      let B₁ := ∑ O, law O * Real.log ((cand (query O)).card : ℝ)
      let M := ∑ O, law O * Real.log (tm O)
      let credit := (b : ℝ) * (Real.log 2 / S.ℓ)
      conditional (tableMeasure law) id query + M ≤ B₁ + Real.log mass + Real.log C ∧
        M ≤ B₁ + Real.log mass + (credit - S.t / 2) * S.ℓ + Real.log C := by
  obtain ⟨C₀, hC₀, hphysical⟩ := exists_query_prepared_candidate_mass_bounds hH B hB R₁ hR₁
  let C := 2 * C₀
  have hC : 1 ≤ C := by dsimp only [C]; linarith
  refine ⟨C, hC, ?_⟩
  intro S hS P _ coarse frames F a b
  dsimp only
  intro Queries _ _ _ _ query selected cand patch box mass hmass hco hsubset hsites hsources
    law hlaw hprob hpositive
  have hmasspos : 0 < mass := by
    obtain ⟨O, hO, hpos⟩ := (Finset.sum_pos_iff_of_nonneg (fun O _ => hlaw O)).mp
      (show (0 : ℝ) < ∑ O, law O by rw [hprob]; norm_num)
    by_contra hnot
    have hz : mass = 0 := le_antisymm (not_lt.mp hnot) hmass
    have hphys := hphysical S hS P coarse frames F a b Queries query selected cand patch box
      mass hmass hco hsubset hsites hsources
    have hp := hphys.2 O
    rw [hz, mul_zero] at hp
    exact (not_le_of_gt (hpositive O hpos)) hp
  have hphys := hphysical S hS P coarse frames F a b Queries query selected cand patch box
    mass hmass hco hsubset hsites hsources
  let tm := fun O => ‖S.pairing O (S.superpos (cand (query O)) S.co)‖ ^ 2
  have htotal (q : Queries) :
      (∑ O ∈ Finset.univ.filter (fun O => query O = q), tm O) ≤
        C * S.ε ^ (-(0 : ℝ)) * ((cand q).card : ℝ) * mass := by
    have h := hphys.1 q
    simp only [neg_zero, Real.rpow_zero, mul_one]
    dsimp only [C]
    nlinarith [mul_nonneg (Nat.cast_nonneg (cand q).card) hmass]
  have hpoint (O : Fin S.m) (_ : 0 < law O) : tm O ≤
      C * S.ε ^ (S.t / 2 - (b : ℝ) * (Real.log 2 / S.ℓ) - 2 * 0 - 2 * 0) *
        ((cand (query O)).card : ℝ) * mass := by
    have h := hphys.2 O
    have hfactor := binary_strip_factor hS b
    calc
      _ ≤ C₀ * (2 : ℝ) ^ (b + 1) * (S.ρ0 / S.ρt) * ((cand (query O)).card : ℝ) * mass := h
      _ = _ := by
        simp only [mul_zero, sub_zero]
        dsimp only [C]
        rw [show C₀ * (2 : ℝ) ^ (b + 1) * (S.ρ0 / S.ρt) =
          C₀ * ((2 : ℝ) ^ (b + 1) * (S.ρ0 / S.ρt)) by ring, hfactor]
        ring
  have hlogs := MassEntropy.coherent_depth_log_bounds law tm query (fun q => (cand q).card)
    hlaw hprob (fun O => sq_nonneg _) hpositive
    (by linarith : 0 < C) hS.1 hmasspos htotal hpoint
  simpa only [mul_zero, zero_mul, add_zero, sub_zero, tm,
    Submission.Obl.br3_packet_preliminary_rate.PacketSystem.ℓ] using hlogs

/-- The constant-time-box specialization preserves the previous interface. -/
theorem exists_prepared_candidate_entropy_bounds (hH : MovingCoherence)
    (B : ClassBounds) (hB : B.Valid) (R₁ : ℝ) (hR₁ : 0 ≤ R₁) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ S : PacketSystem, S.InClass B →
      ∀ (P : Type) [DecidableEq P] (coarse : Fin S.n → P)
        (frames : P → E2 →ₗᵢ[ℝ] E2) (F : Finset (Fin S.n)) (a b : ℕ),
      let fine := fun i => ⌊(frames (coarse i) (S.V i)) 1 / S.ρ0⌋
      let prepared := FiberSubdivision.subclass 2 F coarse fine a b
      ∀ (Queries : Type) [Fintype Queries] [DecidableEq Queries]
        [MeasurableSpace Queries] [MeasurableSingletonClass Queries] (query : Fin S.m → Queries)
        (selected : Queries → P) (cand : Queries → Finset (Fin S.n))
        (patch : Queries → E2) (box : ℤ) (mass : ℝ), 0 ≤ mass →
      (∀ i ∈ F, ‖S.co i‖ ^ 2 ≤ mass) →
      (∀ q, cand q ⊆ prepared.filter (fun i => coarse i = selected q)) →
      (∀ O, S.box (S.c O) = box ∧ ‖S.W O - patch (query O)‖ ≤ R₁ * S.ρt) →
      (∀ q i, i ∈ cand q → ‖S.V i - patch q‖ ≤ R₁ * S.ρt) →
      let tm := fun O => ‖S.pairing O (S.superpos (cand (query O)) S.co)‖ ^ 2
      ∀ law : Fin S.m → ℝ, (∀ O, 0 ≤ law O) → (∑ O, law O) = 1 →
      (∀ O, 0 < law O → 0 < tm O) →
      let B₁ := ∑ O, law O * Real.log ((cand (query O)).card : ℝ)
      let M := ∑ O, law O * Real.log (tm O)
      let credit := (b : ℝ) * (Real.log 2 / S.ℓ)
      conditional (tableMeasure law) id query + M ≤ B₁ + Real.log mass + Real.log C ∧
        M ≤ B₁ + Real.log mass + (credit - S.t / 2) * S.ℓ + Real.log C := by
  obtain ⟨C, hC, hbound⟩ := exists_query_prepared_candidate_entropy_bounds hH B hB R₁ hR₁
  refine ⟨C, hC, ?_⟩
  intro S hS P _ coarse frames F a b
  dsimp only
  intro Queries _ _ _ _ query selected cand patch box mass hmass hco hsubset hsites hsources
  exact hbound S hS P coarse frames F a b Queries query selected cand patch (fun _ => box)
    mass hmass hco hsubset hsites hsources

end PacketSystem

end Submission.Obl.br3_forced_root_gap_rate_improvement
