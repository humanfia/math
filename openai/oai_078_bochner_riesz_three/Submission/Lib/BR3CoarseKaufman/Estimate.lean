import Mathlib
import Submission.Lib.BR3CoarseKaufman.Coarse

/-!
# Estimates applied to coarse configurations

`coarse_estimate`: an estimate for configurations `Cfg ρ' η' s' d'` (in the shape of the
frozen families `R`, `A`, endpoint, epsilon) applies at the coarse scale `6 / 2^(N k)` to
an exactly regular configuration whose occupied cell counts at all levels `j ≤ k` grow at
least like `(2^(N j))^d'` (points) and `(2^(N j))^s'` (each attached family).  The output
is a bound for the ORIGINAL union, with the original `m`, losing only the factor `64`.

`saturated_bound`: the endpoint case `d' + s' ≥ 2`.
-/

namespace Submission.Lib.BR3CoarseKaufman

open scoped BigOperators
open Finset
open Submission.Lib.BR3Incidence (Plane)

/-- **Coarse estimate.** -/
theorem coarse_estimate {q : ℕ → Plane → Fin 2 → ℤ} {N k : ℕ} {ρ η' s' d' b α D c B : ℝ}
    {P : Finset Plane} {m : ℕ} {T : Plane → Finset Plane}
    (hN : 0 < N) (hq : ∀ j x i, q j x i = ⌊(2 : ℝ) ^ (N * j) * x i⌋)
    (hR : ∀ ρ' : ℝ, 0 < ρ' → ρ' < D → ∀ (P' : Finset Plane) (m' : ℕ)
      (T' : Plane → Finset Plane), Cfg ρ' η' s' d' P' m' T' →
        c * ρ' ^ (-b + α) * m' ≤ ((P'.biUnion T').card : ℝ))
    (hc : 0 ≤ c) (hs0 : 0 ≤ s') (hs1 : s' ≤ 1) (hd0 : 0 ≤ d') (hd2 : d' ≤ 2) (hB : 1 ≤ B)
    (hPne : P.Nonempty) (hPbox : ∀ x ∈ P, |x 0| ≤ 1 ∧ |x 1| ≤ 1) (hm : 0 < m)
    (hT : ∀ x ∈ P, (T x).card = m ∧ (∀ l ∈ T x, |l 0| ≤ 1 ∧ |l 1| ≤ 1) ∧
      (∀ l ∈ T x, |x 1 - l 0 * x 0 - l 1| ≤ ρ))
    (hPreg : ∀ j ≤ k, ∀ x ∈ P, ∀ y ∈ P,
      (P.filter (fun z => q j z = q j x)).card = (P.filter (fun z => q j z = q j y)).card)
    (hTreg : ∀ j ≤ k, ∀ x ∈ P, ∀ y ∈ P, ∀ l ∈ T x, ∀ l' ∈ T y,
      ((T x).filter (fun z => q j z = q j l)).card = ((T y).filter (fun z => q j z = q j l')).card)
    (hPlev : ∀ j ≤ k, ((2 : ℝ) ^ (N * j)) ^ d' ≤ B * (P.image (q j)).card)
    (hTlev : ∀ x ∈ P, ∀ j ≤ k, ((2 : ℝ) ^ (N * j)) ^ s' ≤ B * ((T x).image (q j)).card)
    (hρ : ρ ≤ 4 / (2 : ℝ) ^ (N * k))
    (hD : 6 / (2 : ℝ) ^ (N * k) < D)
    (hη : 128 * (36 * B * (2 : ℝ) ^ ((N : ℝ) * 2)) ≤ (6 / (2 : ℝ) ^ (N * k)) ^ (-η')) :
    c * (6 / (2 : ℝ) ^ (N * k)) ^ (-b + α) * m ≤ 64 * ((P.biUnion T).card : ℝ) := by
  classical
  set M : ℝ := (2 : ℝ) ^ (N * k) with hMdef
  have hM : 0 < M := by positivity
  obtain ⟨x₀, hx₀⟩ := hPne
  have hT0 : (T x₀).Nonempty := by
    apply card_pos.mp
    rw [(hT x₀ hx₀).1]
    exact hm
  obtain ⟨l₀, hl₀⟩ := hT0
  set μ := ((T x₀).filter (fun z => q k z = q k l₀)).card with hμdef
  have hμ : ∀ x ∈ P, ∀ l ∈ T x, ((T x).filter (fun z => q k z = q k l)).card = μ :=
    fun x hx l hl => hTreg k le_rfl x hx x₀ hx₀ l hl l₀ hl₀
  set A : ℝ := 36 * B * (2 : ℝ) ^ ((N : ℝ) * 2) with hAdef
  have h2N : 1 ≤ (2 : ℝ) ^ ((N : ℝ) * 2) := Real.one_le_rpow (by norm_num) (by positivity)
  have hA0 : 0 ≤ A := by positivity
  have hNmono : ∀ t : ℝ, t ≤ 2 → (2 : ℝ) ^ ((N : ℝ) * t) ≤ (2 : ℝ) ^ ((N : ℝ) * 2) := by
    intro t ht
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    exact mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg _)
  have hPball : ∀ (z : Plane) (r : ℝ), 6 / M ≤ r → r ≤ 1 →
      (((P.image (q k)).filter (fun c => ∃ x ∈ P, q k x = c ∧ dist x z ≤ r)).card : ℝ) ≤
        A * r ^ d' * (P.image (q k)).card := by
    intro z r hr _
    have h := cells_ball_of_levels hN hq hPreg ⟨x₀, hx₀⟩ hd0 hd2 hB hPlev z r hr
    have hr0 : 0 < r := lt_of_lt_of_le (by positivity) hr
    calc _ ≤ (36 * B * (2 : ℝ) ^ ((N : ℝ) * d')) * r ^ d' * (P.image (q k)).card := h
      _ ≤ A * r ^ d' * (P.image (q k)).card := by
          apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
          apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg hr0.le _)
          exact mul_le_mul_of_nonneg_left (hNmono d' hd2) (by positivity)
  have hTball : ∀ x ∈ P, ∀ (z : Plane) (r : ℝ), 6 / M ≤ r → r ≤ 2 →
      ((((T x).image (q k)).filter (fun c => ∃ l ∈ T x, q k l = c ∧ dist l z ≤ r)).card : ℝ) ≤
        A * r ^ s' * ((T x).image (q k)).card := by
    intro x hx z r hr _
    have hTx : (T x).Nonempty := by
      apply card_pos.mp
      rw [(hT x hx).1]
      exact hm
    have h := cells_ball_of_levels (S := T x) hN hq
      (fun j hj l hl l' hl' => hTreg j hj x hx x hx l hl l' hl') hTx hs0 (by linarith) hB
      (hTlev x hx) z r hr
    have hr0 : 0 < r := lt_of_lt_of_le (by positivity) hr
    calc _ ≤ (36 * B * (2 : ℝ) ^ ((N : ℝ) * s')) * r ^ s' * ((T x).image (q k)).card := h
      _ ≤ A * r ^ s' * ((T x).image (q k)).card := by
          apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
          apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg hr0.le _)
          exact mul_le_mul_of_nonneg_left (hNmono s' (by linarith)) (by positivity)
  obtain ⟨P', m', T', hcfg, hunion, hmm, -, -⟩ := coarse_transfer (ρ := ρ) (η' := η') (s := s')
    (d := d') (M := M) (A := A) (P := P) (m := m) (μ := μ) (T := T) (g := q k) hM
    (fun x i => hq k x i) ⟨x₀, hx₀⟩ hPbox hm hT hμ hρ hs0 hs1 hA0 hη hPball hTball
  have hρ' : 0 < 6 / M := by positivity
  have hest := hR (6 / M) hρ' hD P' m' T' hcfg
  have hpow : 0 ≤ c * (6 / M) ^ (-b + α) := mul_nonneg hc (Real.rpow_nonneg hρ'.le _)
  have h1 : ((P'.biUnion T').card : ℝ) * μ ≤ (P.biUnion T).card := by exact_mod_cast hunion
  have h2 : (m : ℝ) ≤ 64 * m' * μ := by exact_mod_cast hmm
  calc c * (6 / M) ^ (-b + α) * m ≤ c * (6 / M) ^ (-b + α) * (64 * m' * μ) :=
        mul_le_mul_of_nonneg_left h2 hpow
    _ = 64 * ((c * (6 / M) ^ (-b + α) * m') * μ) := by ring
    _ ≤ 64 * (((P'.biUnion T').card : ℝ) * μ) := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        exact mul_le_mul_of_nonneg_right hest (Nat.cast_nonneg _)
    _ ≤ 64 * ((P.biUnion T).card : ℝ) := mul_le_mul_of_nonneg_left h1 (by norm_num)


/-- **Coarse estimate, occupied line cells.**  The same hypotheses bound the number of
occupied level-`k` line cells of the original union by the coarse estimate times the number
of occupied level-`k` cells of one attached family. -/
theorem coarse_estimate_cells {q : ℕ → Plane → Fin 2 → ℤ} {N k : ℕ} {ρ η' s' d' b α D c B : ℝ}
    {P : Finset Plane} {m : ℕ} {T : Plane → Finset Plane}
    (hN : 0 < N) (hq : ∀ j x i, q j x i = ⌊(2 : ℝ) ^ (N * j) * x i⌋)
    (hR : ∀ ρ' : ℝ, 0 < ρ' → ρ' < D → ∀ (P' : Finset Plane) (m' : ℕ)
      (T' : Plane → Finset Plane), Cfg ρ' η' s' d' P' m' T' →
        c * ρ' ^ (-b + α) * m' ≤ ((P'.biUnion T').card : ℝ))
    (hc : 0 ≤ c) (hs0 : 0 ≤ s') (hs1 : s' ≤ 1) (hd0 : 0 ≤ d') (hd2 : d' ≤ 2) (hB : 1 ≤ B)
    (hPne : P.Nonempty) (hPbox : ∀ x ∈ P, |x 0| ≤ 1 ∧ |x 1| ≤ 1) (hm : 0 < m)
    (hT : ∀ x ∈ P, (T x).card = m ∧ (∀ l ∈ T x, |l 0| ≤ 1 ∧ |l 1| ≤ 1) ∧
      (∀ l ∈ T x, |x 1 - l 0 * x 0 - l 1| ≤ ρ))
    (hPreg : ∀ j ≤ k, ∀ x ∈ P, ∀ y ∈ P,
      (P.filter (fun z => q j z = q j x)).card = (P.filter (fun z => q j z = q j y)).card)
    (hTreg : ∀ j ≤ k, ∀ x ∈ P, ∀ y ∈ P, ∀ l ∈ T x, ∀ l' ∈ T y,
      ((T x).filter (fun z => q j z = q j l)).card = ((T y).filter (fun z => q j z = q j l')).card)
    (hPlev : ∀ j ≤ k, ((2 : ℝ) ^ (N * j)) ^ d' ≤ B * (P.image (q j)).card)
    (hTlev : ∀ x ∈ P, ∀ j ≤ k, ((2 : ℝ) ^ (N * j)) ^ s' ≤ B * ((T x).image (q j)).card)
    (hρ : ρ ≤ 4 / (2 : ℝ) ^ (N * k))
    (hD : 6 / (2 : ℝ) ^ (N * k) < D)
    (hη : 128 * (36 * B * (2 : ℝ) ^ ((N : ℝ) * 2)) ≤ (6 / (2 : ℝ) ^ (N * k)) ^ (-η')) :
    ∀ x ∈ P, c * (6 / (2 : ℝ) ^ (N * k)) ^ (-b + α) * ((T x).image (q k)).card ≤
      64 * (((P.biUnion T).image (q k)).card : ℝ) := by
  classical
  set M : ℝ := (2 : ℝ) ^ (N * k) with hMdef
  have hM : 0 < M := by positivity
  obtain ⟨x₀, hx₀⟩ := hPne
  have hT0 : (T x₀).Nonempty := by
    apply card_pos.mp
    rw [(hT x₀ hx₀).1]
    exact hm
  obtain ⟨l₀, hl₀⟩ := hT0
  set μ := ((T x₀).filter (fun z => q k z = q k l₀)).card with hμdef
  have hμ : ∀ x ∈ P, ∀ l ∈ T x, ((T x).filter (fun z => q k z = q k l)).card = μ :=
    fun x hx l hl => hTreg k le_rfl x hx x₀ hx₀ l hl l₀ hl₀
  set A : ℝ := 36 * B * (2 : ℝ) ^ ((N : ℝ) * 2) with hAdef
  have h2N : 1 ≤ (2 : ℝ) ^ ((N : ℝ) * 2) := Real.one_le_rpow (by norm_num) (by positivity)
  have hA0 : 0 ≤ A := by positivity
  have hNmono : ∀ t : ℝ, t ≤ 2 → (2 : ℝ) ^ ((N : ℝ) * t) ≤ (2 : ℝ) ^ ((N : ℝ) * 2) := by
    intro t ht
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    exact mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg _)
  have hPball : ∀ (z : Plane) (r : ℝ), 6 / M ≤ r → r ≤ 1 →
      (((P.image (q k)).filter (fun c => ∃ x ∈ P, q k x = c ∧ dist x z ≤ r)).card : ℝ) ≤
        A * r ^ d' * (P.image (q k)).card := by
    intro z r hr _
    have h := cells_ball_of_levels hN hq hPreg ⟨x₀, hx₀⟩ hd0 hd2 hB hPlev z r hr
    have hr0 : 0 < r := lt_of_lt_of_le (by positivity) hr
    calc _ ≤ (36 * B * (2 : ℝ) ^ ((N : ℝ) * d')) * r ^ d' * (P.image (q k)).card := h
      _ ≤ A * r ^ d' * (P.image (q k)).card := by
          apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
          apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg hr0.le _)
          exact mul_le_mul_of_nonneg_left (hNmono d' hd2) (by positivity)
  have hTball : ∀ x ∈ P, ∀ (z : Plane) (r : ℝ), 6 / M ≤ r → r ≤ 2 →
      ((((T x).image (q k)).filter (fun c => ∃ l ∈ T x, q k l = c ∧ dist l z ≤ r)).card : ℝ) ≤
        A * r ^ s' * ((T x).image (q k)).card := by
    intro x hx z r hr _
    have hTx : (T x).Nonempty := by
      apply card_pos.mp
      rw [(hT x hx).1]
      exact hm
    have h := cells_ball_of_levels (S := T x) hN hq
      (fun j hj l hl l' hl' => hTreg j hj x hx x hx l hl l' hl') hTx hs0 (by linarith) hB
      (hTlev x hx) z r hr
    have hr0 : 0 < r := lt_of_lt_of_le (by positivity) hr
    calc _ ≤ (36 * B * (2 : ℝ) ^ ((N : ℝ) * s')) * r ^ s' * ((T x).image (q k)).card := h
      _ ≤ A * r ^ s' * ((T x).image (q k)).card := by
          apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
          apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg hr0.le _)
          exact mul_le_mul_of_nonneg_left (hNmono s' (by linarith)) (by positivity)
  obtain ⟨P', m', T', hcfg, -, -, hcoarse, hF64⟩ := coarse_transfer (ρ := ρ) (η' := η') (s := s')
    (d := d') (M := M) (A := A) (P := P) (m := m) (μ := μ) (T := T) (g := q k) hM
    (fun x i => hq k x i) ⟨x₀, hx₀⟩ hPbox hm hT hμ hρ hs0 hs1 hA0 hη hPball hTball
  intro x hx
  have hρ' : 0 < 6 / M := by positivity
  have hest := hR (6 / M) hρ' hD P' m' T' hcfg
  have hpow : 0 ≤ c * (6 / M) ^ (-b + α) := mul_nonneg hc (Real.rpow_nonneg hρ'.le _)
  have h1 : ((P'.biUnion T').card : ℝ) ≤ ((P.biUnion T).image (q k)).card := by
    exact_mod_cast hcoarse
  have h2 : (((T x).image (q k)).card : ℝ) ≤ 64 * m' := by exact_mod_cast hF64 x hx
  calc c * (6 / M) ^ (-b + α) * ((T x).image (q k)).card ≤ c * (6 / M) ^ (-b + α) * (64 * m') :=
        mul_le_mul_of_nonneg_left h2 hpow
    _ = 64 * (c * (6 / M) ^ (-b + α) * m') := by ring
    _ ≤ 64 * ((P'.biUnion T').card : ℝ) := mul_le_mul_of_nonneg_left hest (by norm_num)
    _ ≤ 64 * (((P.biUnion T).image (q k)).card : ℝ) := mul_le_mul_of_nonneg_left h1 (by norm_num)

/-- The shape of the frozen family `R` (with `C = Cfg`). -/
def RBound (s d b : ℝ) : Prop :=
  ∀ α : ℝ, 0 < α → ∃ η D c : ℝ, 0 < η ∧ 0 < D ∧ 0 < c ∧ ∀ ρ : ℝ, 0 < ρ → ρ < D →
    ∀ (P : Finset Plane) (m : ℕ) (T : Plane → Finset Plane), Cfg ρ η s d P m T →
      c * ρ ^ (-b + α) * m ≤ ((P.biUnion T).card : ℝ)

/-- **Saturated coarse scale.**  If the occupied counts of all levels `j ≤ k` grow like
`(2^(N j))^d'` for points and `(2^(N j))^s'` for every attached family, with
`d' + s' ≥ 2` and `0 < s' < 1`, the endpoint family at `(s', 2 - s')` bounds the ORIGINAL
union by the planar exponent at the coarse scale `6 / 2^(N k)`.  The constants `η, D, c`
depend only on `s'` and `α`. -/
theorem saturated_bound {s' : ℝ} (hEnd : RBound s' (2 - s') 1) (hs : 0 < s') (hs1 : s' < 1)
    {α : ℝ} (hα : 0 < α) :
    ∃ η D c : ℝ, 0 < η ∧ 0 < D ∧ 0 < c ∧
    ∀ {q : ℕ → Plane → Fin 2 → ℤ} {N k : ℕ} {ρ d' B : ℝ} {P : Finset Plane} {m : ℕ}
      {T : Plane → Finset Plane},
      0 < N → (∀ j x i, q j x i = ⌊(2 : ℝ) ^ (N * j) * x i⌋) →
      2 - s' ≤ d' → 1 ≤ B →
      P.Nonempty → (∀ x ∈ P, |x 0| ≤ 1 ∧ |x 1| ≤ 1) → 0 < m →
      (∀ x ∈ P, (T x).card = m ∧ (∀ l ∈ T x, |l 0| ≤ 1 ∧ |l 1| ≤ 1) ∧
        (∀ l ∈ T x, |x 1 - l 0 * x 0 - l 1| ≤ ρ)) →
      (∀ j ≤ k, ∀ x ∈ P, ∀ y ∈ P,
        (P.filter (fun z => q j z = q j x)).card = (P.filter (fun z => q j z = q j y)).card) →
      (∀ j ≤ k, ∀ x ∈ P, ∀ y ∈ P, ∀ l ∈ T x, ∀ l' ∈ T y,
        ((T x).filter (fun z => q j z = q j l)).card =
          ((T y).filter (fun z => q j z = q j l')).card) →
      (∀ j ≤ k, ((2 : ℝ) ^ (N * j)) ^ d' ≤ B * (P.image (q j)).card) →
      (∀ x ∈ P, ∀ j ≤ k, ((2 : ℝ) ^ (N * j)) ^ s' ≤ B * ((T x).image (q j)).card) →
      ρ ≤ 4 / (2 : ℝ) ^ (N * k) → 6 / (2 : ℝ) ^ (N * k) < D →
      128 * (36 * B * (2 : ℝ) ^ ((N : ℝ) * 2)) ≤ (6 / (2 : ℝ) ^ (N * k)) ^ (-η) →
      c * (6 / (2 : ℝ) ^ (N * k)) ^ (-1 + α) * m ≤ 64 * ((P.biUnion T).card : ℝ) := by
  obtain ⟨η, D, c, hη, hD, hc, hR⟩ := hEnd α hα
  refine ⟨η, D, c, hη, hD, hc, ?_⟩
  intro q N k ρ d' B P m T hN hq hd' hB hPne hPbox hm hT hPreg hTreg hPlev hTlev hρ hDk hηk
  have hPlev' : ∀ j ≤ k, ((2 : ℝ) ^ (N * j)) ^ (2 - s') ≤ B * (P.image (q j)).card := by
    intro j hj
    refine le_trans ?_ (hPlev j hj)
    apply Real.rpow_le_rpow_of_exponent_le _ hd'
    exact one_le_pow₀ (by norm_num)
  exact coarse_estimate hN hq hR hc.le hs.le hs1.le (by linarith) (by linarith) hB hPne hPbox hm
    hT hPreg hTreg hPlev' hTlev hρ hDk hηk

end Submission.Lib.BR3CoarseKaufman
