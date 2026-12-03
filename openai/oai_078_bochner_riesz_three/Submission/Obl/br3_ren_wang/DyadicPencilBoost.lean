import Mathlib

/-!
A finite family of supporting slopes captures a pencil-profile excess.
The family and its gain precede the profile and its terminal clock.
This is a scalar fact about actual lower prefix laws, not a geometric
incidence theorem.
-/

set_option autoImplicit false

namespace Submission.Obl.br3_ren_wang.DyadicPencilBoost

open Finset
open scoped BigOperators

/-- A terminal excess is visible to one of finitely many genuine
conditional pencil exponents. The gain loses only the number of chosen
dyadic slopes, rather than an additional power of the profile excess. -/
theorem exists_dyadic_boosted_tail_of_errors {g : ℝ → ℝ} {s m L θ η : ℝ} {M : ℕ}
    (hs : 0 < s) (hs1 : s < 1) (hm : 0 < m)
    (hL : 0 < L) (hL1 : L ≤ 1) (hθ : 0 < θ) (hM : 0 < M)
    (hη : 0 ≤ η)
    (hmesh : min (m / 2) ((1 - s) / 2) / (2 : ℝ) ^ M + η ≤
      min (m / 2) ((1 - s) / 2) * θ / 2)
    (hzero : g 0 = 0) (hcont : ContinuousOn g (Set.Icc (0 : ℝ) L))
    (hbase : ∀ t ∈ Set.Icc (0 : ℝ) L, s * t - η ≤ g t)
    (hinc : ∀ u ∈ Set.Icc (0 : ℝ) L, ∀ v ∈ Set.Icc (0 : ℝ) L,
      u ≤ v → g v - g u ≤ v - u + η)
    (hexcess : s * L + θ ≤ g L) :
    let δ₀ := min (m / 2) ((1 - s) / 2)
    ∃ (j : ℕ) (c : ℝ), 1 ≤ j ∧ j ≤ M ∧ 0 ≤ c ∧ c < L ∧
      θ / (2 * M) ≤ L - c ∧
      (∀ t ∈ Set.Icc (0 : ℝ) (L - c),
        (s + δ₀ / (2 : ℝ) ^ j) * t ≤ g (c + t) - g c) ∧
      s * L + δ₀ * θ / (2 * M) ≤
        s * c + (s + δ₀ / (2 : ℝ) ^ j) * (L - c) := by
  dsimp only
  classical
  let δ₀ := min (m / 2) ((1 - s) / 2)
  have hδ₀ : 0 < δ₀ := lt_min (by positivity) (by positivity)
  have hδ₀1 : δ₀ ≤ 1 := (min_le_right _ _).trans (by linarith only [hs])
  let δ := fun i : ℕ => δ₀ / (2 : ℝ) ^ i
  have hδ (i : ℕ) : 0 < δ i := by dsimp only [δ]; positivity
  have hδle (i : ℕ) : δ i ≤ δ₀ := div_le_self hδ₀.le (one_le_pow₀ (by norm_num))
  have hhalf (i : ℕ) : δ i = 2 * δ (i + 1) := by
    dsimp only [δ]
    rw [pow_succ]
    field_simp
  let F := fun (i : ℕ) (u : ℝ) => g u - (s + δ i) * u
  have hex (i : ℕ) : ∃ c ∈ Set.Icc (0 : ℝ) L,
      IsMinOn (F i) (Set.Icc (0 : ℝ) L) c :=
    isCompact_Icc.exists_isMinOn (Set.nonempty_Icc.mpr hL.le)
      (hcont.sub (continuousOn_const.mul continuousOn_id))
  choose c hc hmin using hex
  let V := fun i : ℕ => F i (c i) + δ i * L
  have hV0 : δ₀ * θ - η ≤ V 0 := by
    let E := g (c 0) - s * c 0
    let b := L - c 0
    have hE : 0 ≤ E + η := by
      have hh := hbase _ (hc 0)
      dsimp only [E]
      linarith only [hh]
    have hb : 0 ≤ b := sub_nonneg.mpr (hc 0).2
    have hh := hinc (c 0) (hc 0) L ⟨hL.le, le_rfl⟩ (hc 0).2
    have hθE : θ ≤ E + (1 - s) * b + η := by
      dsimp only [E, b]
      nlinarith only [hh, hexcess]
    have hmul := mul_le_mul_of_nonneg_left hθE hδ₀.le
    have hsaveE := mul_nonneg (sub_nonneg.mpr hδ₀1) hE
    have hsaveb := mul_nonneg (mul_nonneg hδ₀.le hs.le) hb
    have hVeq : V 0 = E + δ₀ * b := by
      dsimp only [V, F, δ, E, b]
      norm_num
      ring
    rw [hVeq]
    nlinarith only [hmul, hsaveE, hsaveb]
  have hVM : V M ≤ δ₀ * θ / 2 - η := by
    have hh : F M (c M) ≤ F M 0 := hmin M ⟨le_rfl, hL.le⟩
    have hFzero : F M 0 = 0 := by simp only [F, hzero, mul_zero, sub_zero]
    rw [hFzero] at hh
    have hLmul := mul_le_mul_of_nonneg_left hL1 (hδ M).le
    change δ M + η ≤ δ₀ * θ / 2 at hmesh
    dsimp only [V]
    linarith only [hh, hLmul, hmesh]
  have hstep (i : ℕ) : V i - V (i + 1) ≤ δ (i + 1) * (L - c (i + 1)) := by
    have hh : F i (c i) ≤ F i (c (i + 1)) := hmin i (hc (i + 1))
    have hd := hhalf i
    dsimp only [V, F] at *
    rw [hd] at hh ⊢
    nlinarith only [hh]
  have hsum : δ₀ * θ / 2 ≤
      ∑ i ∈ range M, δ (i + 1) * (L - c (i + 1)) := by
    have hh := sum_le_sum (fun i (_ : i ∈ range M) => hstep i)
    rw [sum_range_sub'] at hh
    linarith only [hh, hV0, hVM]
  have hMr : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  have hlarge : ∃ i ∈ range M, δ₀ * θ / (2 * M) ≤
      δ (i + 1) * (L - c (i + 1)) := by
    by_contra! hn
    have hh := sum_lt_sum_of_nonempty
      (show (range M).Nonempty from ⟨0, mem_range.mpr hM⟩) hn
    simp only [sum_const, card_range, nsmul_eq_mul] at hh
    have hcancel : (M : ℝ) * (δ₀ * θ / (2 * M)) = δ₀ * θ / 2 := by
      field_simp
    rw [hcancel] at hh
    linarith only [hh, hsum]
  obtain ⟨i, hi, hbig⟩ := hlarge
  let j := i + 1
  have hjM : j ≤ M := by have hh := mem_range.mp hi; dsimp only [j]; omega
  have hlen : θ / (2 * M) ≤ L - c j := by
    have hh := mul_le_mul_of_nonneg_right (hδle j) (sub_nonneg.mpr (hc j).2)
    change δ₀ * θ / (2 * M) ≤ δ j * (L - c j) at hbig
    apply (mul_le_mul_iff_right₀ hδ₀).mp
    calc
      δ₀ * (θ / (2 * M)) = δ₀ * θ / (2 * M) := by ring
      _ ≤ δ j * (L - c j) := hbig
      _ ≤ δ₀ * (L - c j) := hh
  have hcLt : c j < L := by
    have hpos : 0 < θ / (2 * M) := by positivity
    linarith only [hlen, hpos]
  refine ⟨j, c j, by dsimp only [j]; omega, hjM, (hc j).1, hcLt, hlen, ?_, ?_⟩
  · intro t ht
    have hh : F j (c j) ≤ F j (c j + t) := hmin j
      ⟨by linarith only [(hc j).1, ht.1], by linarith only [ht.2]⟩
    dsimp only [F] at hh
    nlinarith only [hh]
  · change δ₀ * θ / (2 * M) ≤ δ j * (L - c j) at hbig
    dsimp only [δ] at hbig
    nlinarith only [hbig]

/-- The exact-profile form of the robust finite-family selection. -/
theorem exists_dyadic_boosted_tail {g : ℝ → ℝ} {s m L θ : ℝ} {M : ℕ}
    (hs : 0 < s) (hs1 : s < 1) (hm : 0 < m)
    (hL : 0 < L) (hL1 : L ≤ 1) (hθ : 0 < θ) (hM : 0 < M)
    (hmesh : 1 / (2 : ℝ) ^ M ≤ θ / 2)
    (hzero : g 0 = 0) (hcont : ContinuousOn g (Set.Icc (0 : ℝ) L))
    (hbase : ∀ t ∈ Set.Icc (0 : ℝ) L, s * t ≤ g t)
    (hinc : ∀ u ∈ Set.Icc (0 : ℝ) L, ∀ v ∈ Set.Icc (0 : ℝ) L,
      u ≤ v → g v - g u ≤ v - u)
    (hexcess : s * L + θ ≤ g L) :
    let δ₀ := min (m / 2) ((1 - s) / 2)
    ∃ (j : ℕ) (c : ℝ), 1 ≤ j ∧ j ≤ M ∧ 0 ≤ c ∧ c < L ∧
      θ / (2 * M) ≤ L - c ∧
      (∀ t ∈ Set.Icc (0 : ℝ) (L - c),
        (s + δ₀ / (2 : ℝ) ^ j) * t ≤ g (c + t) - g c) ∧
      s * L + δ₀ * θ / (2 * M) ≤
        s * c + (s + δ₀ / (2 : ℝ) ^ j) * (L - c) := by
  have hδ₀ : 0 ≤ min (m / 2) ((1 - s) / 2) := by positivity
  have hh := mul_le_mul_of_nonneg_left hmesh hδ₀
  have hmesh' : min (m / 2) ((1 - s) / 2) / (2 : ℝ) ^ M + (0 : ℝ) ≤
      min (m / 2) ((1 - s) / 2) * θ / 2 := by
    convert hh using 1 <;> ring
  exact exists_dyadic_boosted_tail_of_errors hs hs1 hm hL hL1 hθ hM le_rfl hmesh'
    hzero hcont (by simpa only [sub_zero] using hbase)
    (by simpa only [add_zero] using hinc) hexcess

end Submission.Obl.br3_ren_wang.DyadicPencilBoost
