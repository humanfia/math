import Submission.Obl.br3_isotropic_uniform_rate_gap.PhysicalGrid
import Submission.Obl.br3_isotropic_uniform_rate_gap.StarDeficit

namespace Submission.Obl.br3_isotropic_uniform_rate_gap

open Finset

/-- The observed time and the center of its terminal position rectangle. -/
def anchoredPoint {Ω : Type*} (c : Ω → ℝ) (w : Ω → Fin 2 → ℝ) (ω : Ω) : Fin 3 → ℝ :=
  Fin.cases (c ω) (w ω)

/-- Quantizing both coordinates of a bounded-slope intercept costs at most 3. -/
theorem floor_intercept_error (a b v : ℝ) (hv : |v| ≤ 2) :
    |((⌊b⌋ : ℝ) - v * (⌊a⌋ : ℝ)) - (b - v * a)| ≤ 3 := by
  have hfloor (x : ℝ) : |(⌊x⌋ : ℝ) - x| ≤ 1 :=
    abs_le.mpr ⟨by linarith [Int.lt_floor_add_one x], by linarith [Int.floor_le x]⟩
  calc
    _ = |((⌊b⌋ : ℝ) - b) - v * ((⌊a⌋ : ℝ) - a)| := by congr 1; ring
    _ ≤ |(⌊b⌋ : ℝ) - b| + |v| * |(⌊a⌋ : ℝ) - a| := by
      simpa only [abs_mul] using abs_sub ((⌊b⌋ : ℝ) - b) (v * ((⌊a⌋ : ℝ) - a))
    _ ≤ 1 + 2 * 1 := add_le_add (hfloor b)
      (mul_le_mul hv (hfloor a) (abs_nonneg _) (by norm_num))
    _ = 3 := by norm_num

/-- A coarse velocity bin determines the next-grid intercept on one particle
and parent time cell, up to a fixed terminal-position error. -/
theorem anchored_intercept_variation {M : ℕ} (k : ℕ)
    (t t' x x' A V v e : ℝ) (he : 0 ≤ e) (hv : |v| ≤ 2)
    (hbin : (M : ℝ) * |V - v| ≤ 1)
    (hparent : scalarPrefix M k t' = scalarPrefix M k t)
    (hx : |x - (A + t * V)| ≤ e) (hx' : |x' - (A + t' * V)| ≤ e) :
    |(⌊(scalarPrefix M (k + 1) x' : ℝ) - v *
        (scalarPrefix M (k + 1) t' : ℝ)⌋ : ℝ) -
      (⌊(scalarPrefix M (k + 1) x : ℝ) - v *
        (scalarPrefix M (k + 1) t : ℝ)⌋ : ℝ)| ≤
          8 + 2 * e * (M : ℝ) ^ (k + 1) := by
  let S : ℝ := (M : ℝ) ^ (k + 1)
  have hS : 0 ≤ S := pow_nonneg (Nat.cast_nonneg _) _
  have ht0 := Int.abs_sub_lt_one_of_floor_eq_floor hparent
  have ht : |S * (t' - t)| ≤ (M : ℝ) := by
    calc
      _ = |(M : ℝ) * ((M : ℝ) ^ k * t' - (M : ℝ) ^ k * t)| := by
        congr 1
        dsimp [S]
        rw [pow_succ]
        ring
      _ = (M : ℝ) * |(M : ℝ) ^ k * t' - (M : ℝ) ^ k * t| := by
        rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg M)]
      _ ≤ (M : ℝ) * 1 := mul_le_mul_of_nonneg_left ht0.le (Nat.cast_nonneg _)
      _ = _ := mul_one _
  have hvtime : |V - v| * |S * (t' - t)| ≤ 1 := by
    exact (mul_le_mul_of_nonneg_left ht (abs_nonneg _)).trans
      (by simpa only [mul_comm] using hbin)
  have hline : |(S * x' - v * (S * t')) - (S * x - v * (S * t))| ≤ 2 * e * S + 1 := by
    calc
      _ = |S * ((x' - (A + t' * V)) - (x - (A + t * V))) +
          (V - v) * (S * (t' - t))| := by congr 1; ring
      _ ≤ S * (|x' - (A + t' * V)| + |x - (A + t * V)|) +
          |V - v| * |S * (t' - t)| := by
        apply (abs_add_le _ _).trans
        rw [abs_mul, abs_of_nonneg hS, abs_mul]
        exact add_le_add (mul_le_mul_of_nonneg_left (abs_sub _ _) hS) le_rfl
      _ ≤ S * (e + e) + 1 := add_le_add
        (mul_le_mul_of_nonneg_left (add_le_add hx' hx) hS) hvtime
      _ = _ := by ring
  have he0 := floor_intercept_error (S * t) (S * x) v hv
  have he1 := floor_intercept_error (S * t') (S * x') v hv
  have hraw : |((⌊S * x'⌋ : ℝ) - v * (⌊S * t'⌋ : ℝ)) -
      ((⌊S * x⌋ : ℝ) - v * (⌊S * t⌋ : ℝ))| ≤ 7 + 2 * e * S := by
    have he0' : |(S * x - v * (S * t)) -
        ((⌊S * x⌋ : ℝ) - v * (⌊S * t⌋ : ℝ))| ≤ 3 := by rwa [abs_sub_comm]
    calc
      _ = |(((⌊S * x'⌋ : ℝ) - v * (⌊S * t'⌋ : ℝ)) - (S * x' - v * (S * t'))) +
          ((S * x' - v * (S * t')) - (S * x - v * (S * t))) +
          ((S * x - v * (S * t)) - ((⌊S * x⌋ : ℝ) - v * (⌊S * t⌋ : ℝ)))| := by
        congr 1
        ring
      _ ≤ _ := abs_add_three _ _ _
      _ ≤ 3 + (2 * e * S + 1) + 3 := add_le_add (add_le_add he1 hline) he0'
      _ = _ := by ring
  have hh := Submission.Obl.br3_isotropic_grid_projections.floor_sub_abs_le hraw
  change |(⌊(⌊S * x'⌋ : ℝ) - v * (⌊S * t'⌋ : ℝ)⌋ : ℝ) -
    (⌊(⌊S * x⌋ : ℝ) - v * (⌊S * t⌋ : ℝ)⌋ : ℝ)| ≤ 8 + 2 * e * S
  linarith only [hh]

/-- On a particle and parent-point fiber, the next-grid intercept has a fixed
entropy cost, even when terminal centers differ from the true trajectory. -/
theorem anchored_intercept_condEnt_le {Ω T : Type*} [Fintype Ω] [DecidableEq T]
    (P : Ω → ℝ) (hP : ∀ ω, 0 ≤ P ω) (hP1 : ∑ ω, P ω = 1)
    (particle : Ω → T) (c : Ω → ℝ) (w : Ω → Fin 2 → ℝ)
    (V A rep : T → Fin 2 → ℝ) (M k : ℕ) (e C : ℝ) (he : 0 ≤ e) (hC : 0 ≤ C)
    (hrep : ∀ t j, |rep t j| ≤ 2) (hbin : ∀ t j, (M : ℝ) * |V t j - rep t j| ≤ 1)
    (herror : ∀ ω, 0 < P ω → ∀ j, |w ω j - (A (particle ω) j + c ω * V (particle ω) j)| ≤ e)
    (hbudget : e * (M : ℝ) ^ (k + 1) ≤ C) :
    Obs.condEnt P (fun ω => singleIntercept (rep (particle ω))
      (vectorPrefix M (k + 1) (anchoredPoint c w ω)))
      (fun ω => (particle ω, vectorPrefix M k (anchoredPoint c w ω))) ≤
        2 * Real.log (18 + 4 * C) := by
  classical
  let point := fun ω => vectorPrefix M (k + 1) (anchoredPoint c w ω)
  let parent := fun ω => vectorPrefix M k (anchoredPoint c w ω)
  let proj := fun ω => singleIntercept (rep (particle ω)) (point ω)
  have hcard (ω : Ω) (hω : 0 < P ω) :
      (((univ.filter (fun ω' => 0 < P ω' ∧
        (particle ω', parent ω') = (particle ω, parent ω))).image proj).card : ℝ) ≤
          (18 + 4 * C) ^ 2 := by
    calc
      _ ≤ (2 * (8 + 2 * C) + 2) ^ 2 := by
        apply integer_box_card _ (fun j => (proj ω j : ℝ)) (by positivity)
        intro z hz j
        obtain ⟨ω', hω', rfl⟩ := mem_image.mp hz
        have hω'pos := (mem_filter.mp hω').2.1
        have heq := (mem_filter.mp hω').2.2
        have hT : particle ω' = particle ω := congrArg Prod.fst heq
        have ht : scalarPrefix M k (c ω') = scalarPrefix M k (c ω) :=
          congrFun (congrArg Prod.snd heq) 0
        have hh := anchored_intercept_variation k (c ω) (c ω') (w ω j) (w ω' j)
          (A (particle ω) j) (V (particle ω) j) (rep (particle ω) j) e he
          (hrep _ _) (hbin _ _) ht (herror ω hω j)
          (by simpa only [hT] using herror ω' hω'pos j)
        have hh' : |(proj ω' j : ℝ) - (proj ω j : ℝ)| ≤
            8 + 2 * e * (M : ℝ) ^ (k + 1) := by
          simpa only [proj, singleIntercept, point, vectorPrefix,
            anchoredPoint, Fin.cases_zero, Fin.cases_succ, hT] using hh
        linarith only [hh', hbudget]
      _ = _ := by congr 1; ring
  have hh := Obs.condEnt_le_log_of_card hP proj (fun ω => (particle ω, parent ω)) hcard
  rw [hP1, mul_one, Real.log_pow] at hh
  exact hh

end Submission.Obl.br3_isotropic_uniform_rate_gap
