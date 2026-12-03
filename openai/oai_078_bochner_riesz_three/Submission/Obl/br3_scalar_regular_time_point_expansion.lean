import Mathlib
import ChallengeDeps
import Submission.Obl.br3_scalar_regular_time_point_expansion.Collision
import Submission.Obl.br3_scalar_regular_time_point_expansion.Aggregation
import Submission.Obl.br3_scalar_regular_time_point_expansion.Intersections
import Submission.Obl.br3_weighted_graph_separation.Scales
set_option linter.unusedVariables false

/-!
# `Submission.br3_scalar_regular_time_point_expansion`

Prove the theorem at the end of this file and keep its statement exactly as
it is. Put helper declarations in `namespace Submission.Obl.br3_scalar_regular_time_point_expansion`, where others can
reuse them, or make them `private`. Only this file and `Submission/Obl/br3_scalar_regular_time_point_expansion/`
belong to this obligation.
-/

theorem Submission.br3_scalar_regular_time_point_expansion : (∃ C : ℝ, 0 < C ∧ ∀ d : ℕ, (d = 1 ∨ d = 2) → ∀ v : Fin (d + 1) → Fin d → ℝ, (∀ j k, |v j k| ≤ 2) → ∀ D : ℝ, 0 < D → D ≤ |Matrix.det (fun i j : Fin (d + 1) => Fin.cases (1 : ℝ) (fun k => v j k) i)| → ∀ E : Finset (Fin (d + 1) → ℤ), (E.card : ℝ) ^ d ≤ C / D ^ 6 * ∏ j : Fin (d + 1), ((E.image (fun x => fun k : Fin d => ⌊(x k.succ : ℝ) - v j k * (x 0 : ℝ)⌋)).card : ℝ)) → ∀ K α κ : ℝ, 1 ≤ K → 0 < α → 0 < κ → ∃ η ρ₀ : ℝ, 0 < η ∧ 0 < ρ₀ ∧ ∀ ρ : ℝ, 0 < ρ → ρ < min ρ₀ 1 → ∀ s : ℝ, 0 ≤ s → s ≤ 1 → ∀ n m : ℕ, ∀ (p : Fin n → Fin m → ℝ) (μ : Fin n → ℝ) (ν : Fin m → ℝ) (A V : Fin n → ℝ) (c x : Fin m → ℝ), (∀ i j, 0 ≤ p i j) → (∑ i, ∑ j, p i j) = 1 → (∀ i, μ i = ∑ j, p i j) → (∀ j, ν j = ∑ i, p i j) → (∀ i, |A i| ≤ K ∧ |V i| ≤ 2) → (∀ j, c j ∈ Set.Icc (0 : ℝ) 1 ∧ |x j| ≤ K) → (∀ j k, c j ≠ c k → ρ ≤ |c j - c k|) → (∀ i j, 0 < p i j → |A i + c j * V i - x j| ≤ K * ρ) → (∀ u : ℝ, 0 ≤ u → u ≤ 1 → ∀ i : Fin n, (((Finset.univ.filter (fun j => 0 < p i j)).image (fun j => ⌊c j / ρ ^ u⌋)).card : ℝ) ≤ ρ ^ (-s * u - η) ∧ ∀ j : Fin m, (∑ k, if (⌊c k / ρ ^ u⌋ : ℤ) = ⌊c j / ρ ^ u⌋ then p i k else 0) ≤ ρ ^ (s * u - η) * μ i) → ∀ P : Fin m → ℤ × ℤ, (∀ j, P j = (⌊c j / ρ⌋, ⌊x j / ρ⌋)) → (∀ d z : ℝ, 0 ≤ d → d ≤ 1 → ∀ j : Fin m, (∑ i ∈ Finset.univ.filter (fun i => |V i - z| ≤ ρ ^ d), ∑ k, if P k = P j then p i k else 0) ≤ ρ ^ (α * d - η) * ∑ k, if P k = P j then ν k else 0) → ρ ^ (-2 * s + κ) ≤ (((Finset.univ.filter (fun j => 0 < ν j)).image P).card : ℝ) := by
  classical
  rintro ⟨C, hC, hgrid⟩ K α κ hK hα hκ
  let a : ℝ := min (1 / 2) (κ / 24)
  have ha : 0 < a := lt_min (by norm_num) (by positivity)
  have ha1 : a ≤ 1 := (min_le_left _ _).trans (by norm_num)
  have hak : a ≤ κ / 24 := min_le_right _ _
  let η : ℝ := min (α * a / 2) (κ / 16)
  have hη : 0 < η := lt_min (by positivity) (by positivity)
  have hηa : η ≤ α * a / 2 := min_le_left _ _
  have hηk : η ≤ κ / 16 := min_le_right _ _
  have hαa : 0 < α * a - η := by nlinarith [mul_pos hα ha]
  have hbudget : 0 < κ - 6 * a - 2 * η := by linarith
  let B : ℝ := (2 * (K + 4) + 3) ^ 2
  have hB : 0 < B := by dsimp [B]; positivity
  obtain ⟨r₁, hr₁, hsmall₁⟩ :=
    Submission.Obl.br3_weighted_graph_separation.exists_small_power hαa
      (by norm_num : (0 : ℝ) < 2)
  obtain ⟨r₂, hr₂, hsmall₂⟩ :=
    Submission.Obl.br3_weighted_graph_separation.exists_small_power hbudget
      (show 0 < 2 * C * B by positivity)
  refine ⟨η, min r₁ r₂, hη, lt_min hr₁ hr₂, ?_⟩
  intro ρ hρ hρsmall s hs hs1 n m p μ ν A V c x hp hpsum hμ hν hAV hcx hsep
    hline hregular P hP hslopes
  have hρr : ρ < min r₁ r₂ := hρsmall.trans_le (min_le_left _ _)
  have hε : ρ ^ (α * a - η) ≤ 1 / 2 := by
    have hh := hsmall₁ ρ hρ (hρr.trans_le (min_le_left _ _))
    linarith
  have hconst : 2 * C * B * ρ ^ (κ - 6 * a - 2 * η) ≤ 1 :=
    hsmall₂ ρ hρ (hρr.trans_le (min_le_right _ _))
  have hscalar : Submission.Obl.br3_scalar_regular_time_point_expansion.ScalarGridBound C := by
    intro v hv D hD hdet E
    simpa only [pow_one] using hgrid 1 (Or.inl rfl) v hv D hD hdet E
  let S := (Finset.univ.filter (fun j => 0 < ν j)).image P
  let q : Fin n → ℤ × ℤ → ℝ := fun i z => Submission.Lib.BR3Transport.fiberMass (p i) P z
  have hμ0 (i : Fin n) : 0 ≤ μ i := by
    rw [hμ]
    exact Finset.sum_nonneg fun j _ => hp i j
  have hν0 (j : Fin m) : 0 ≤ ν j := by
    rw [hν]
    exact Finset.sum_nonneg fun i _ => hp i j
  have hμsum : ∑ i, μ i = 1 := by simpa only [hμ] using hpsum
  have hνsum : ∑ j, ν j = 1 := by
    simp_rw [hν]
    rw [Finset.sum_comm]
    exact hpsum
  have hq0 (i : Fin n) (z : ℤ × ℤ) : 0 ≤ q i z :=
    Submission.Lib.BR3Transport.fiberMass_nonneg (p i) P (hp i) z
  have hqm (z : ℤ × ℤ) : ∑ i, q i z = Submission.Lib.BR3Transport.fiberMass ν P z :=
    Submission.Obl.br3_scalar_regular_time_point_expansion.point_mass_marginal p ν P hν z
  have hqsum : ∑ z ∈ S, ∑ i, q i z = 1 := by
    simp_rw [hqm]
    rw [Submission.Obl.br3_scalar_regular_time_point_expansion.sum_point_mass_support ν P hν0]
    exact hνsum
  have hatom (i : Fin n) (z : ℤ × ℤ) : q i z ≤ ρ ^ (s - η) * μ i := by
    apply Submission.Obl.br3_scalar_regular_time_point_expansion.point_mass_le_time_atom
      p μ c x P hp hμ0 (Real.rpow_pos_of_pos hρ _).le hP
    intro k j
    simpa only [Real.rpow_one, mul_one] using (hregular 1 (by norm_num) (by norm_num) k).2 j
  have hnear (z : ℤ × ℤ) (hz : z ∈ S) (i : Fin n) :
      (∑ j ∈ Finset.univ.filter (fun j => |V j - V i| ≤ ρ ^ a), q j z) ≤
        ρ ^ (α * a - η) * ∑ j, q j z := by
    obtain ⟨j, hj, hjz⟩ := Finset.mem_image.mp hz
    rw [hqm]
    subst z
    exact hslopes a (V i) ha.le ha1 j
  have hcommon (i j : Fin n) (hij : ¬|V j - V i| ≤ ρ ^ a) :
      ((S.filter (fun z => 0 < q i z ∧ 0 < q j z)).card : ℝ) ≤
        C / (ρ ^ a) ^ 6 * B := by
    apply Submission.Obl.br3_scalar_regular_time_point_expansion.two_slope_grid_count hC.le hscalar
      (Real.rpow_pos_of_pos hρ a) (by linarith : 0 ≤ K + 4)
      ![V i, V j] ![A i / ρ, A j / ρ]
    · intro k
      fin_cases k
      · exact (hAV i).2
      · exact (hAV j).2
    · simpa only [Matrix.cons_val_one, Matrix.cons_val_zero] using (not_le.mp hij).le
    · intro k z hz
      have hzq := (Finset.mem_filter.mp hz).2
      fin_cases k
      · obtain ⟨l, hlz, hpl⟩ :=
          Submission.Obl.br3_scalar_regular_time_point_expansion.point_mass_witness p P hp i z hzq.1
        have hh := Submission.Obl.br3_scalar_regular_time_point_expansion.rounded_intercept_bound
          hρ (hAV i).2 (hline i l hpl)
        have hzP : z = (⌊c l / ρ⌋, ⌊x l / ρ⌋) := hlz.symm.trans (hP l)
        simpa [hzP] using hh
      · obtain ⟨l, hlz, hpl⟩ :=
          Submission.Obl.br3_scalar_regular_time_point_expansion.point_mass_witness p P hp j z hzq.2
        have hh := Submission.Obl.br3_scalar_regular_time_point_expansion.rounded_intercept_bound
          hρ (hAV j).2 (hline j l hpl)
        have hzP : z = (⌊c l / ρ⌋, ⌊x l / ρ⌋) := hlz.symm.trans (hP l)
        simpa [hzP] using hh
  have hcount := Submission.Obl.br3_scalar_regular_time_point_expansion.weighted_transverse_count
    S q μ (fun i j => |V j - V i| ≤ ρ ^ a) (ρ ^ (s - η)) (ρ ^ (α * a - η))
    (C / (ρ ^ a) ^ 6 * B) hq0 hμ0 (Real.rpow_pos_of_pos hρ _).le hε
    (by positivity) hμsum hqsum hatom hnear hcommon
  have hpower : ρ ^ (-2 * s + κ) * (ρ ^ (s - η)) ^ 2 / (ρ ^ a) ^ 6 =
      ρ ^ (κ - 6 * a - 2 * η) := by
    rw [← Real.rpow_mul_natCast hρ.le, ← Real.rpow_mul_natCast hρ.le,
      ← Real.rpow_add hρ, ← Real.rpow_sub hρ]
    congr 1
    ring
  have hcoeff : ρ ^ (-2 * s + κ) *
      (2 * (C / (ρ ^ a) ^ 6 * B) * (ρ ^ (s - η)) ^ 2) ≤ 1 := by
    calc
      _ = (2 * C * B) * (ρ ^ (-2 * s + κ) * (ρ ^ (s - η)) ^ 2 / (ρ ^ a) ^ 6) := by ring
      _ = (2 * C * B) * ρ ^ (κ - 6 * a - 2 * η) := by rw [hpower]
      _ ≤ 1 := hconst
  have hpositive : 0 < 2 * (C / (ρ ^ a) ^ 6 * B) * (ρ ^ (s - η)) ^ 2 := by positivity
  exact (mul_le_mul_iff_left₀ hpositive).mp (hcoeff.trans hcount)
