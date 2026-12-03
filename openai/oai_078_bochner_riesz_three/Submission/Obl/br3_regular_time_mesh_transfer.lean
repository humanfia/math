import Mathlib
import ChallengeDeps
import Submission.Obl.br3_regular_time_mesh_transfer.Transfer
import Submission.Obl.br3_regular_time_mesh_transfer.Parameters
import Submission.Obl.br3_regular_time_mesh_transfer.MeshTrim
set_option linter.unusedVariables false

/-!
# `Submission.br3_regular_time_mesh_transfer`

Prove the theorem at the end of this file and keep its statement exactly as
it is. Put helper declarations in `namespace Submission.Obl.br3_regular_time_mesh_transfer`, where others can
reuse them, or make them `private`. Only this file and `Submission/Obl/br3_regular_time_mesh_transfer/`
belong to this obligation.
-/

theorem Submission.br3_regular_time_mesh_transfer : ∀ γ : ℝ, 0 < γ → γ < 1 → ∀ Q : ℝ → ℝ → ℝ → Prop, (∀ β E η : ℝ, Q β E η ↔ ∀ κ : ℝ, 0 < κ → ∃ ρ₀ : ℝ, 0 < ρ₀ ∧ ∀ ρ : ℝ, 0 < ρ → ρ < min ρ₀ 1 → ∀ a : ℝ, 0 ≤ a → a ≤ E → ∀ n m : ℕ, ∀ (p : Fin n → Fin m → ℝ) (μ : Fin n → ℝ) (ν : Fin m → ℝ) (V A₀ : Fin n → ℂ) (c : Fin m → ℝ) (r z w : Fin m → ℂ) (h : ℝ), (∀ i j, 0 ≤ p i j) → (∑ i, ∑ j, p i j) = 1 → (∀ i, μ i = ∑ j, p i j) → (∀ j, ν j = ∑ i, p i j) → (∀ i, ‖V i‖ ≤ 2 ∧ ‖A₀ i‖ ≤ 2) → (∀ j, c j ∈ Set.Icc (0 : ℝ) 1 ∧ ‖r j‖ = 1) → (∀ j k, c j ≠ c k → ρ ≤ |c j - c k|) → (∀ i j, 0 < p i j → |((V i - z j) * r j).re| ≤ 1 ∧ |((V i - z j) * r j).im| ≤ ρ ^ a ∧ |((A₀ i + c j • V i - w j) * r j).re| ≤ ρ ∧ |((A₀ i + c j • V i - w j) * r j).im| ≤ ρ ^ (a + 1)) → (∀ B A : ℝ, ∀ R Z W : ℂ, 0 ≤ B → B ≤ A → A ≤ 1 + a → ‖R‖ = 1 → ∑ i ∈ Finset.univ.filter (fun i => |((V i - Z) * R).re| ≤ ρ ^ B ∧ |((V i - Z) * R).im| ≤ ρ ^ A ∧ |((A₀ i - W) * R).re| ≤ ρ ^ B ∧ |((A₀ i - W) * R).im| ≤ ρ ^ A), μ i ≤ ρ ^ ((1 + γ) * B + (1 - γ) * A - h)) → (η < 0 ∨ ∃ s : ℝ, 0 ≤ s ∧ s ≤ 1 ∧ ∀ u : ℝ, 0 ≤ u → u ≤ 1 → ∀ i : Fin n, (((Finset.univ.filter (fun j => 0 < p i j)).image (fun j => ⌊c j / ρ ^ u⌋)).card : ℝ) ≤ ρ ^ (-s * u - η) ∧ ∀ j : Fin m, (∑ k, if (⌊c k / ρ ^ u⌋ : ℤ) = ⌊c j / ρ ^ u⌋ then p i k else 0) ≤ ρ ^ (s * u - η) * μ i) → (1 - γ) * a - (∑ i, ∑ j, p i j * (Real.log (p i j / (μ i * ν j)) + 2 * Real.log ((∑ k, if c k = c j then p i k else 0) / μ i))) / Real.log (1 / ρ) ≤ h + β + κ) → ∀ b η κ : ℝ, 0 < η → 0 < κ → Q b 0 η → ∃ N : ℕ, 0 < N ∧ ∃ ε ρ₀ : ℝ, 0 < ε ∧ 0 < ρ₀ ∧ ∀ ρ : ℝ, 0 < ρ → ρ < min ρ₀ 1 → ∀ (n m : ℕ) (p : Fin n → Fin m → ℝ) (μ : Fin n → ℝ) (ν : Fin m → ℝ) (V A₀ : Fin n → ℂ) (c : Fin m → ℝ) (r z w : Fin m → ℂ) (h : ℝ), (∀ i j, 0 ≤ p i j) → (∑ i, ∑ j, p i j) = 1 → (∀ i, μ i = ∑ j, p i j) → (∀ j, ν j = ∑ i, p i j) → (∀ i, ‖V i‖ ≤ 2 ∧ ‖A₀ i‖ ≤ 2) → (∀ j, c j ∈ Set.Icc (0 : ℝ) 1 ∧ ‖r j‖ = 1) → (∀ j k, c j ≠ c k → ρ ≤ |c j - c k|) → (∀ i j, 0 < p i j → |((V i - z j) * r j).re| ≤ 1 ∧ |((V i - z j) * r j).im| ≤ 1 ∧ |((A₀ i + c j • V i - w j) * r j).re| ≤ ρ ∧ |((A₀ i + c j • V i - w j) * r j).im| ≤ ρ) → (∀ B A : ℝ, ∀ R Z W : ℂ, 0 ≤ B → B ≤ A → A ≤ 1 → ‖R‖ = 1 → ∑ i ∈ Finset.univ.filter (fun i => |((V i - Z) * R).re| ≤ ρ ^ B ∧ |((V i - Z) * R).im| ≤ ρ ^ A ∧ |((A₀ i - W) * R).re| ≤ ρ ^ B ∧ |((A₀ i - W) * R).im| ≤ ρ ^ A), μ i ≤ ρ ^ ((1 + γ) * B + (1 - γ) * A - h)) → (∃ s : ℝ, 0 ≤ s ∧ s ≤ 1 ∧ 1 - ε ≤ ∑ i, ∑ j, if (∀ k : Fin (N + 1), ρ ^ (s * (((k : ℕ) : ℝ) / (N : ℝ)) + ε) * μ i ≤ (∑ l, if (⌊c l / ρ ^ (((k : ℕ) : ℝ) / (N : ℝ))⌋ : ℤ) = ⌊c j / ρ ^ (((k : ℕ) : ℝ) / (N : ℝ))⌋ then p i l else 0) ∧ (∑ l, if (⌊c l / ρ ^ (((k : ℕ) : ℝ) / (N : ℝ))⌋ : ℤ) = ⌊c j / ρ ^ (((k : ℕ) : ℝ) / (N : ℝ))⌋ then p i l else 0) ≤ ρ ^ (s * (((k : ℕ) : ℝ) / (N : ℝ)) - ε) * μ i) then p i j else 0) → -(∑ i, ∑ j, p i j * (Real.log (p i j / (μ i * ν j)) + 2 * Real.log ((∑ k, if c k = c j then p i k else 0) / μ i))) / Real.log (1 / ρ) ≤ h + b + κ := by
  classical
  intro γ hγ hγ1 Q hQ b η κ hη hκ hb
  obtain ⟨δ, ρS, hδ, hρS, Hstable⟩ :=
    Submission.Obl.br3_regular_time_mesh_transfer.exists_event_stability b κ hκ
  obtain ⟨ρQ, hρQ, HQ⟩ := (hQ b 0 η).mp hb (κ / 2) (by positivity)
  obtain ⟨N, hN, hNinv⟩ := Real.exists_nat_pos_inv_lt (show (0 : ℝ) < η / 4 by positivity)
  let ε : ℝ := min (1 / 8) (min (δ / 4) (η / 4))
  have hε : 0 < ε := lt_min (by norm_num) (lt_min (by positivity) (by positivity))
  have hε8 : ε ≤ 1 / 8 := min_le_left _ _
  have hεδ : ε ≤ δ / 4 := (min_le_right _ _).trans (min_le_left _ _)
  have hεη : ε ≤ η / 4 := (min_le_right _ _).trans (min_le_right _ _)
  let ζ : ℝ := η / 4
  have hζ : 0 < ζ := by dsimp [ζ]; positivity
  obtain ⟨ρT, hρT, HT⟩ :=
    Submission.Obl.br3_regular_time_mesh_transfer.exists_rpow_threshold hζ
      (show (0 : ℝ) < min (1 / 8) (δ / 4) by exact lt_min (by norm_num) (by positivity))
  refine ⟨N, hN, ε, min ρQ (min ρS ρT), hε,
    lt_min hρQ (lt_min hρS hρT), ?_⟩
  intro ρ hρ hρ₀ n m p μ ν V A₀ c r z w h hp hprob hrow hcol hnorm
    htime hsep hcompat hcap hmesh
  have hρ1 : ρ < 1 := hρ₀.trans_le (min_le_right _ _)
  have hρsmall : ρ < min ρQ (min ρS ρT) := hρ₀.trans_le (min_le_left _ _)
  have hρQ' : ρ < min ρQ 1 := lt_min (hρsmall.trans_le (min_le_left _ _)) hρ1
  have hρS' : ρ < min ρS 1 := lt_min
    (hρsmall.trans_le ((min_le_right _ _).trans (min_le_left _ _))) hρ1
  have hρT' : ρ < ρT :=
    hρsmall.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have hpow := HT ρ hρ hρT'
  have hpow8 : ρ ^ ζ ≤ 1 / 8 := hpow.trans (min_le_left _ _)
  have hpowδ : ρ ^ ζ ≤ δ / 4 := hpow.trans (min_le_right _ _)
  have hconst : 2 ≤ ρ ^ (-ζ) := by
    rw [Real.rpow_neg hρ.le, ← one_div]
    apply (le_div_iff₀ (Real.rpow_pos_of_pos hρ ζ)).mpr
    linarith
  have hbudget : ε + ζ + 1 / (N : ℝ) + ζ ≤ η := by
    dsimp only [ζ]
    rw [one_div]
    linarith
  obtain ⟨s, hs, hs1, hmesh⟩ := hmesh
  obtain ⟨E, hmass, hreg⟩ :=
    Submission.Obl.br3_regular_time_mesh_transfer.mesh_trim hN hρ hρ1 hζ.le
      hconst hbudget hs hs1 p μ c hp hprob hrow hmesh
  have hE : 0 < Submission.Obl.br3_regular_time_mesh_transfer.eventMass p E := by linarith
  have hEδ : 1 - δ ≤ Submission.Obl.br3_regular_time_mesh_transfer.eventMass p E := by
    linarith
  let F : Submission.Lib.BR3RateModel.FiniteCapData γ ρ 0 :=
    { n := n, m := m, p := p, μ := μ, ν := ν, V := V, A₀ := A₀,
      c := c, r := r, z := z, w := w, h := h,
      nonneg := hp, prob := hprob, row := hrow, col := hcol, norm := hnorm,
      time := htime, sep := hsep,
      compat := by simpa only [Real.rpow_zero, zero_add, Real.rpow_one] using hcompat,
      cap := by simpa only [Submission.Lib.BR3RateModel.CapMassBound, add_zero] using hcap }
  let q : Fin n → Fin m → ℝ := fun i j => if E i j then p i j else 0
  have hq : ∀ i j, 0 ≤ q i j := by
    intro i j
    dsimp only [q]
    split_ifs <;> simp [hp i j]
  have hqp : ∀ i j, q i j ≤ p i j := by
    intro i j
    dsimp only [q]
    split_ifs <;> simp [hp i j]
  have hqmass : 0 < ∑ i, ∑ j, q i j := hE
  let G := Submission.Obl.br3_regular_time_mesh_transfer.restrictData F q hρ hρ1 hq hqp hqmass
  have hGp : G.p = Submission.Obl.br3_regular_time_mesh_transfer.eventRestr p E := rfl
  have hGμ : G.μ = fun i => ∑ j, Submission.Obl.br3_regular_time_mesh_transfer.eventRestr p E i j := by
    funext i
    rw [G.row, hGp]
    rfl
  have hregular : Submission.Obl.br3_regular_time_mesh_transfer.RegularClause ρ η G.p G.μ G.c := by
    rw [hGp, hGμ]
    exact hreg hE
  have hgoodQ := HQ ρ hρ hρQ' 0 le_rfl le_rfl G.n G.m G.p G.μ G.ν
    G.V G.A₀ G.c G.r G.z G.w G.h G.nonneg G.prob G.row G.col G.norm G.time
    G.sep G.compat G.cap (Or.inr hregular)
  have hgood : Submission.Obl.br3_regular_time_mesh_transfer.score c (Real.log (1 / ρ))
      (Submission.Obl.br3_regular_time_mesh_transfer.eventRestr p E) ≤
      h + Real.log (1 / Submission.Obl.br3_regular_time_mesh_transfer.eventMass p E) /
        Real.log (1 / ρ) + b + κ / 2 := by
    have hscore := Submission.Obl.br3_regular_time_mesh_transfer.score_eq_data G
    have hGb : G.h = h + Real.log (1 / Submission.Obl.br3_regular_time_mesh_transfer.eventMass p E) /
        Real.log (1 / ρ) := rfl
    change (1 - γ) * 0 - Submission.Lib.BR3RateModel.logTransport G.p G.μ G.ν G.c /
      Real.log (1 / ρ) ≤ G.h + b + κ / 2 at hgoodQ
    have hexcess : G.excess ≤ b + κ / 2 := by
      dsimp only [Submission.Lib.BR3RateModel.FiniteCapData.excess]
      linarith
    rw [hGp] at hscore
    change Submission.Obl.br3_regular_time_mesh_transfer.score c (Real.log (1 / ρ))
      (Submission.Obl.br3_regular_time_mesh_transfer.eventRestr p E) = G.h + G.excess at hscore
    rw [hscore, hGb]
    linarith
  have H := Hstable ρ hρ hρS' γ F E hEδ hgood
  change Submission.Obl.br3_regular_time_mesh_transfer.score c (Real.log (1 / ρ)) p ≤ h + b + κ at H
  unfold Submission.Obl.br3_regular_time_mesh_transfer.score at H
  simpa only [← hrow, ← hcol] using H
