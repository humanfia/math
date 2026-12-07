import Mathlib
import ChallengeDeps
import Submission.Obl.br3_isotropic_three_slope_strip.Finite
import Submission.Obl.br3_weighted_projection_of_ren_wang.RWApply
set_option linter.unusedVariables false

/-!
# `Submission.br3_isotropic_three_slope_strip`

Prove the theorem at the end of this file and keep its statement exactly as
it is. Put helper declarations in `namespace Submission.Obl.br3_isotropic_three_slope_strip`, where others can
reuse them, or make them `private`. Only this file and `Submission/Obl/br3_isotropic_three_slope_strip/`
belong to this obligation.
-/

theorem Submission.br3_isotropic_three_slope_strip : (∃ C : ℝ, 0 < C ∧ ∀ d : ℕ, (d = 1 ∨ d = 2) → ∀ v : Fin (d + 1) → Fin d → ℝ, (∀ j k, |v j k| ≤ 2) → ∀ D : ℝ, 0 < D → D ≤ |Matrix.det (fun i j : Fin (d + 1) => Fin.cases (1 : ℝ) (fun k => v j k) i)| → ∀ E : Finset (Fin (d + 1) → ℤ), (E.card : ℝ) ^ d ≤ C / D ^ 6 * ∏ j : Fin (d + 1), ((E.image (fun x => fun k : Fin d => ⌊(x k.succ : ℝ) - v j k * (x 0 : ℝ)⌋)).card : ℝ)) → ∀ σ θ e : ℝ, 0 < σ → σ ≤ 1 → 0 < θ → θ < σ / 100 → 0 < e → e < σ / 1000 → ∃ ρ₀ : ℝ, 0 < ρ₀ ∧ ∀ ρ : ℝ, 0 < ρ → ρ < min ρ₀ 1 → ∀ s p : ℝ, 0 ≤ s → s ≤ 1 → 0 ≤ p → p ≤ 3 → p + σ ≤ 3 * s → ∀ n m : ℕ, ∀ (x : Fin n → Fin 3 → ℤ) (v : Fin m → Fin 2 → ℝ) (q : Fin n → Fin m → ℝ) (μ : Fin n → ℝ) (ν : Fin m → ℝ), Function.Injective x → (∀ j k, |v j k| ≤ 2) → (∀ i j, 0 ≤ q i j) → (∑ i, ∑ j, q i j) = 1 → (∀ i, μ i = ∑ j, q i j) → (∀ j, ν j = ∑ i, q i j) → (∀ i, μ i ≤ ρ ^ (p - e)) → (∀ i j, q i j ≤ ρ ^ (-e) * μ i * ν j) → (∀ j, (((Finset.univ.filter (fun i => 0 < q i j)).image (fun i => fun k : Fin 2 => ⌊(x i k.succ : ℝ) - v j k * (x i 0 : ℝ)⌋)).card : ℝ) ≤ ρ ^ (-p + s - 3 * e)) → ∃ (N : Fin 2 → ℝ) (b : ℝ), (∑ k, (N k) ^ 2) = 1 ∧ ρ ^ (5 * e) ≤ ∑ j ∈ Finset.univ.filter (fun j => |(∑ k, N k * v j k) - b| ≤ 8 * ρ ^ θ), ν j := by
  classical
  intro hgrid σ θ e hσ hσ1 hθ hθσ he heσ
  obtain ⟨C, hC, hgrid⟩ := hgrid
  have hg2 : Submission.Obl.br3_isotropic_three_slope_strip.GridBound C :=
    hgrid 2 (Or.inr rfl)
  let g := σ - 12 * θ - 17 * e
  have hg : 0 < g := by dsimp [g]; linarith
  obtain ⟨ρa, hρa, ha⟩ :=
    Submission.Obl.br3_weighted_projection_of_ren_wang.eventually_rpow_le
      (show 0 < 2 * e by positivity) (show (0 : ℝ) < 1 / 8 by norm_num)
  obtain ⟨ρb, hρb, hb⟩ :=
    Submission.Obl.br3_weighted_projection_of_ren_wang.eventually_rpow_le
      hg (show 0 < 1 / (32 * C) by positivity)
  refine ⟨min ρa ρb, lt_min hρa hρb, ?_⟩
  intro ρ hρ hρ0 s p hs hs1 hp hp3 hps n m x v q μ ν hx hv hq hqsum hμ hν hcap hdom hproj
  have hρa' : ρ < ρa := ((lt_min_iff.mp hρ0).1.trans_le (min_le_left _ _))
  have hρb' : ρ < ρb := ((lt_min_iff.mp hρ0).1.trans_le (min_le_right _ _))
  have hρ1 : ρ ≤ 1 := (lt_min_iff.mp hρ0).2.le
  have hsmall : (ρ ^ (-e)) ^ 3 * (2 * ρ ^ (5 * e)) ≤ (1 : ℝ) / 2 := by
    calc
      _ = 2 * (ρ ^ ((-e) * 3) * ρ ^ (5 * e)) := by
        rw [← Real.rpow_mul_natCast hρ.le (-e) 3]
        ring
      _ = 2 * ρ ^ (2 * e) := by
        rw [← Real.rpow_add hρ]
        congr 2
        ring
      _ ≤ 2 * (1 / 8) := mul_le_mul_of_nonneg_left (ha ρ hρ hρa') (by norm_num)
      _ ≤ 1 / 2 := by norm_num
  have hgap : 16 * (ρ ^ (-e)) ^ 6 * (ρ ^ (p - e)) ^ 2 *
      (C / ((ρ ^ θ) ^ 2) ^ 6 * (ρ ^ (-p + s - 3 * e)) ^ 3) < 1 := by
    have hid : 16 * (ρ ^ (-e)) ^ 6 * (ρ ^ (p - e)) ^ 2 *
        (C / ((ρ ^ θ) ^ 2) ^ 6 * (ρ ^ (-p + s - 3 * e)) ^ 3) =
        16 * C * ρ ^ (-p + 3 * s - 12 * θ - 17 * e) := by
      simp only [← Real.rpow_mul_natCast hρ.le]
      rw [div_eq_mul_inv, ← Real.rpow_neg hρ.le]
      calc
        _ = 16 * C * (ρ ^ ((-e) * 6) * ρ ^ ((p - e) * 2) *
            ρ ^ (-(θ * 2 * 6)) * ρ ^ ((-p + s - 3 * e) * 3)) := by ring
        _ = _ := by
          rw [← Real.rpow_add hρ, ← Real.rpow_add hρ, ← Real.rpow_add hρ]
          congr 2
          ring
    rw [hid]
    calc
      _ ≤ 16 * C * ρ ^ g := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        apply Real.rpow_le_rpow_of_exponent_ge hρ hρ1
        dsimp [g]
        linarith
      _ ≤ 16 * C * (1 / (32 * C)) :=
        mul_le_mul_of_nonneg_left (hb ρ hρ hρb') (by positivity)
      _ = 1 / 2 := by field_simp; ring
      _ < 1 := by norm_num
  exact Submission.Obl.br3_isotropic_three_slope_strip.finite_strip C hC.le hg2
    (Real.rpow_pos_of_pos hρ θ) (Real.rpow_pos_of_pos hρ (5 * e)).le
    (Real.rpow_pos_of_pos hρ (-e)).le (Real.rpow_pos_of_pos hρ (p - e)).le
    hsmall hgap x v q μ ν hx hv hq hqsum hμ hν hcap hdom hproj
