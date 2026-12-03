import Submission.Obl.br3_finite_cap_regularization
import Submission.Obl.br3_transport_of_cap_bounds
import Submission.Obl.br3_positive_transport_of_projection.Basic

open Finset
open Submission.Obl.br3_positive_transport_of_projection

namespace Submission

theorem br3_positive_transport_of_projection :
    (∀ d s α : ℝ, 0 < d → d ≤ 2 → 0 < s → s ≤ 1 → 0 < α → ∃ η ρ₁ : ℝ, 0 < η ∧ 0 < ρ₁ ∧ ∀ ρ : ℝ, 0 < ρ → ρ < ρ₁ → ∀ (X : Finset (EuclideanSpace ℝ (Fin 2))) (μ : EuclideanSpace ℝ (Fin 2) → ℝ) (B : Finset ℕ) (ν a : ℕ → ℝ) (G : Finset (EuclideanSpace ℝ (Fin 2) × ℕ)) (M : ℕ), (∀ x ∈ X, 0 ≤ μ x ∧ |x 0| ≤ 1 ∧ |x 1| ≤ 1) → ∑ x ∈ X, μ x = 1 → (∀ b ∈ B, 0 ≤ ν b ∧ |a b| ≤ 1) → ∑ b ∈ B, ν b = 1 → (∀ (z : EuclideanSpace ℝ (Fin 2)) (r : ℝ), ρ ≤ r → r ≤ 1 → ∑ x ∈ X.filter (fun x => dist x z ≤ r), μ x ≤ ρ ^ (-η) * r ^ d) → (∀ t r : ℝ, ρ ≤ r → r ≤ 1 → ∑ b ∈ B.filter (fun b => |a b - t| ≤ r), ν b ≤ ρ ^ (-η) * r ^ s) → ρ ^ η ≤ ∑ p ∈ G.filter (fun p => p.1 ∈ X ∧ p.2 ∈ B), μ p.1 * ν p.2 → (∀ b ∈ B, ∃ S : Finset ℝ, S.card ≤ M ∧ ∀ x ∈ X, (x, b) ∈ G → ∃ c ∈ S, |x 1 - a b * x 0 - c| ≤ ρ) → ρ ^ (-(min 1 (min d ((d + s) / 2))) + α) ≤ (M : ℝ)) → ∀ γ κ K τ D : ℝ, 0 < γ → γ < 1 → 0 < κ → 0 < τ → τ ≤ K → 1 ≤ D → ∃ e₀ : ℝ, 0 < e₀ ∧ ∀ e : ℝ, 0 < e → e < min e₀ 1 → ∀ t L : ℝ, τ ≤ t → t ≤ L → L ≤ K → ∀ n m : ℕ, ∀ (p : Fin n → Fin m → ℝ) (μ : Fin n → ℝ) (ν : Fin m → ℝ) (V A : Fin n → ℂ) (b a c : Fin m → ℝ) (r z w : Fin m → ℂ) (h : ℝ), (∀ i j, 0 ≤ p i j) → (∑ i, ∑ j, p i j) = 1 → (∀ i, μ i = ∑ j, p i j) → (∀ j, ν j = ∑ i, p i j) → (∀ i, ‖V i‖ ≤ D ∧ ‖A i‖ ≤ D) → (∀ j, 0 ≤ b j ∧ b j ≤ a j ∧ a j + t ≤ L ∧ c j ∈ Set.Icc (0 : ℝ) 1 ∧ ‖r j‖ = 1) → (∀ j k, c j ≠ c k → e ^ t ≤ |c j - c k|) → (∀ i j, 0 < p i j → |((V i - z j) * r j).re| ≤ e ^ b j ∧ |((V i - z j) * r j).im| ≤ e ^ a j ∧ |((A i + c j • V i - w j) * r j).re| ≤ e ^ (b j + t) ∧ |((A i + c j • V i - w j) * r j).im| ≤ e ^ (a j + t)) → (∀ k : ℕ, ∀ (q : Fin n → Fin k → ℝ) (b a : Fin k → ℝ) (r z w : Fin k → ℂ), (∀ i j, 0 ≤ q i j) → (∀ i, ∑ j, q i j = μ i) → (∀ j, 0 ≤ b j ∧ b j ≤ a j ∧ a j ≤ L ∧ ‖r j‖ = 1) → (∀ i j, 0 < q i j → |((V i - z j) * r j).re| ≤ e ^ b j ∧ |((V i - z j) * r j).im| ≤ e ^ a j ∧ |((A i - w j) * r j).re| ≤ e ^ b j ∧ |((A i - w j) * r j).im| ≤ e ^ a j) → (∑ i, ∑ j, q i j * ((1 + γ) * b j + (1 - γ) * a j - Real.log (q i j / (μ i * ∑ l, q l j)) / Real.log (1 / e))) ≤ h) → (∑ j, ν j * ((1 + γ) * b j + (1 - γ) * a j)) - (∑ i, ∑ j, p i j * (Real.log (p i j / (μ i * ν j)) + 2 * Real.log ((∑ k, if c k = c j then p i k else 0) / μ i))) / Real.log (1 / e) ≤ h + γ * t + κ := by
  classical
  intro hproj γ κ K τ D hγ hγ1 hκ hτ hτK hD
  have hK : 0 ≤ K := hτ.le.trans hτK
  have hhalf : 0 < κ / 2 := by positivity
  obtain ⟨N, hN, z₀, w₀, hcover⟩ := exists_zero_cover D (by linarith)
  obtain ⟨eᵣ, heᵣ, regularize⟩ :=
    br3_finite_cap_regularization (κ / 2) (2 * K) hhalf (by positivity) N hN
  obtain ⟨eₜ, heₜ, transport⟩ :=
    br3_transport_of_cap_bounds hproj γ (κ / 2) K τ D hγ hγ1 hhalf hτ hτK hD
  refine ⟨min eᵣ eₜ, lt_min heᵣ heₜ, ?_⟩
  intro e he hee t L hτt htL hLK n m p μ ν V A b a c r z w h
    hp hp1 hμ hν hVA hshape hsep hcompat hroot
  have heeᵣ : e < min eᵣ 1 :=
    lt_min ((lt_min_iff.mp (lt_min_iff.mp hee).1).1) (lt_min_iff.mp hee).2
  have heeₜ : e < min eₜ 1 :=
    lt_min ((lt_min_iff.mp (lt_min_iff.mp hee).1).2) (lt_min_iff.mp hee).2
  have hL : 0 ≤ L := hτ.le.trans (hτt.trans htL)
  let R := capRelation e γ L V A
  let ω : Fin m → ℝ := fun j => (1 + γ) * b j + (1 - γ) * a j
  let F : (Fin n → Fin m → ℝ) → ℝ := score e ω c
  obtain ⟨k, π, q, H, hπ, hπ1, hq, hq1, hdecomp, hcap, hlevel, hsplit⟩ :=
    regularize e he heeᵣ n m p μ ω c h R F hp hp1 hμ
      (by
        intro S v hS
        exact capRelation_weight hγ hγ1 hLK hS)
      (by
        intro S T v hTS hS
        exact capRelation_downward hTS hS)
      (by
        let d : Fin N → Finset (Fin n) := fun j => univ.filter (fun i =>
          |(V i - z₀ j).re| ≤ 1 ∧ |(V i - z₀ j).im| ≤ 1 ∧
          |(A i - w₀ j).re| ≤ 1 ∧ |(A i - w₀ j).im| ≤ 1)
        refine ⟨d, ?_, ?_⟩
        · intro j
          refine ⟨0, 0, 1, z₀ j, w₀ j, le_rfl, le_rfl, hL, ?_, ?_, ?_⟩
          · simp
          · simp
          · intro i hi
            simpa only [mul_one, Real.rpow_zero] using (mem_filter.mp hi).2
        · intro i
          obtain ⟨j, hj⟩ := hcover (V i) (A i) (hVA i).1 (hVA i).2
          exact ⟨j, mem_filter.mpr ⟨mem_univ i, hj⟩⟩)
      (by
        intro k q v hq hqrow hqcap
        change ∀ j, capRelation e γ L V A
          (univ.filter (fun i => 0 < q i j)) (v j) at hqcap
        unfold capRelation at hqcap
        choose B AA R' Z W hb hba ha hr hv hmem using hqcap
        have htest := hroot k q B AA R' Z W hq hqrow
          (fun j => ⟨hb j, hba j, ha j, hr j⟩)
          (fun i j hij => hmem j i (mem_filter.mpr ⟨mem_univ i, hij⟩))
        simpa only [hv] using htest)
      (fun _ => rfl)
  have hcomponent (l : Fin k) : F (q l) ≤ H l + γ * t + κ / 2 := by
    have hsupport (i : Fin n) (j : Fin m) (hij : 0 < q l i j) :
        0 < p i j := by
      rw [hdecomp i j]
      apply (mul_pos (hπ l) hij).trans_le
      exact single_le_sum (fun l' _ => mul_nonneg (hπ l').le (hq l' i j))
        (mem_univ l)
    have ht := transport e he heeₜ t L hτt htL hLK n m
      (q l) (fun i => ∑ j, q l i j) (fun j => ∑ i, q l i j)
      V A b a c r z w (H l) (hq l) (hq1 l) (fun _ => rfl) (fun _ => rfl)
      hVA hshape hsep (fun i j hij => hcompat i j (hsupport i j hij))
      (by
        intro B AA R' Z W hb hba ha hr
        apply hcap l
        exact ⟨B, AA, R', Z, W, hb, hba, ha, hr, rfl,
          fun i hi => (mem_filter.mp hi).2⟩)
    exact ht
  have havg : (∑ l, π l * F (q l)) ≤ (∑ l, π l * H l) + γ * t + κ / 2 := by
    calc
      (∑ l, π l * F (q l)) ≤ ∑ l, π l * (H l + γ * t + κ / 2) :=
        sum_le_sum (fun l _ => mul_le_mul_of_nonneg_left (hcomponent l) (hπ l).le)
      _ = (∑ l, π l * H l) + γ * t + κ / 2 := by
        simp only [mul_add, sum_add_distrib, ← sum_mul, hπ1, one_mul]
  have hfinal : F p ≤ h + γ * t + κ := by linarith [hsplit.trans havg]
  simpa only [F, score, ω, ← hμ, ← hν] using hfinal

end Submission
