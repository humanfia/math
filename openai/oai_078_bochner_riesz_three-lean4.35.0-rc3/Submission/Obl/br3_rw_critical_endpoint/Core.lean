import Mathlib
import Submission.Obl.br3_rw_critical_endpoint.Heavy

/-!
# The bootstrap step at one scale

At a fixed scale `δ`, with the numerical conditions `hF1`, `hF2`, `hC3`, `hC4`,
`hC5` (verified for small `δ` in `Step.lean`), the endpoint bound with exponent
`-1 + a` at all scales below `ρa` gives `Tg * m ≤ #U` for every configuration
at scale `δ`.
-/

namespace Submission.Obl.br3_rw_critical_endpoint.Boot

open scoped BigOperators
open Submission.Lib.BR3HighLow (incidenceCount HighLow)
open Submission.Lib.BR3Incidence (Plane)

lemma incidenceCount_le_mul (r : ℝ) (P L : Finset Plane) :
    incidenceCount r P L ≤ (P.card : ℝ) * L.card := by
  classical
  unfold incidenceCount
  calc
    _ ≤ ∑ _x ∈ P, (L.card : ℝ) := Finset.sum_le_sum fun _ _ =>
      Nat.cast_le.mpr (Finset.card_filter_le _ _)
    _ = _ := by simp

/-- The square of a weighted high term. -/
lemma term_bound {A K δ R Y Z : ℝ} {j N : ℕ} (hA : 1 ≤ A) (hK : 0 < K) (hjN : j ≤ N)
    (hR : R = K ^ j * δ) (hδ : 0 < δ) (hY : 0 ≤ Y) (hZ : 0 ≤ Z)
    (hsq : A ^ (2 * N + 2) * K ^ 4 * ((δ / R) ^ 2 * Y) ≤ Z ^ 2) :
    (A / K) ^ j * (A * K ^ 2 * Real.sqrt Y) ≤ Z := by
  have hA0 : 0 ≤ A := by linarith
  have hlhs : 0 ≤ (A / K) ^ j * (A * K ^ 2 * Real.sqrt Y) := by positivity
  apply (pow_le_pow_iff_left₀ hlhs hZ (two_ne_zero)).mp
  have hKj : 0 < K ^ j := pow_pos hK j
  have hδR : δ / R = 1 / K ^ j := by rw [hR]; field_simp
  have hAj : A ^ (2 * j + 2) ≤ A ^ (2 * N + 2) := pow_le_pow_right₀ hA (by omega)
  calc
    ((A / K) ^ j * (A * K ^ 2 * Real.sqrt Y)) ^ 2 =
        A ^ (2 * j + 2) * K ^ 4 * ((δ / R) ^ 2 * Y) := by
      rw [hδR, mul_pow, mul_pow, mul_pow, Real.sq_sqrt hY, div_pow, div_pow]
      field_simp
      ring
    _ ≤ A ^ (2 * N + 2) * K ^ 4 * ((δ / R) ^ 2 * Y) := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact mul_le_mul_of_nonneg_right hAj (by positivity)
    _ ≤ Z ^ 2 := hsq

lemma fine_scale_factor {R δ s a : ℝ} (hδ : 0 < δ) (hδR : δ ≤ R) (ha : 0 ≤ a) :
    (δ / R) ^ 2 * (R ^ (2 - s) * ((3 * R) ^ (1 - a) * R ^ s) / R) ≤ 3 * δ ^ (2 - a) := by
  have hR : 0 < R := hδ.trans_le hδR
  have h1 : R ^ (2 - s) * R ^ s = R ^ 2 := by
    rw [← Real.rpow_add hR]; norm_num
  have h2 : (3 * R) ^ (1 - a) = 3 ^ (1 - a) * (R * R ^ (-a)) := by
    rw [Real.mul_rpow (by norm_num) hR.le, sub_eq_add_neg, Real.rpow_add hR, Real.rpow_one]
  have h3 : (3 : ℝ) ^ (1 - a) ≤ 3 := by
    calc (3 : ℝ) ^ (1 - a) ≤ (3 : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      _ = 3 := Real.rpow_one 3
  have h4 : R ^ (-a) ≤ δ ^ (-a) := Real.rpow_le_rpow_of_nonpos hδ hδR (by linarith)
  have h5 : δ ^ (2 - a) = δ ^ 2 * δ ^ (-a) := by
    rw [sub_eq_add_neg, Real.rpow_add hδ]; norm_num
  have heq : (δ / R) ^ 2 * (R ^ (2 - s) * ((3 * R) ^ (1 - a) * R ^ s) / R) =
      3 ^ (1 - a) * δ ^ 2 * R ^ (-a) := by
    rw [h2]
    have : R ^ (2 - s) * (3 ^ (1 - a) * (R * R ^ (-a)) * R ^ s) =
        3 ^ (1 - a) * R ^ (-a) * R * (R ^ (2 - s) * R ^ s) := by ring
    rw [this, h1]
    field_simp
  rw [heq, h5]
  have hδ2 : 0 ≤ δ ^ 2 := by positivity
  have hRa : 0 ≤ R ^ (-a) := Real.rpow_nonneg hR.le _
  calc 3 ^ (1 - a) * δ ^ 2 * R ^ (-a) ≤ 3 * δ ^ 2 * δ ^ (-a) := by
        apply mul_le_mul (mul_le_mul_of_nonneg_right h3 hδ2) h4 hRa (by positivity)
    _ = _ := by ring

lemma coarse_scale_factor {R δ τ s : ℝ} (hR : 0 < R) (hτ : 0 < τ) (hτR : τ ≤ R) :
    (δ / R) ^ 2 * (R ^ (2 - s) * R ^ s / R) ≤ δ ^ 2 * (1 / τ) := by
  have h1 : R ^ (2 - s) * R ^ s = R ^ 2 := by
    rw [← Real.rpow_add hR]; norm_num
  rw [h1]
  have : (δ / R) ^ 2 * (R ^ 2 / R) = δ ^ 2 * (1 / R) := by field_simp
  rw [this]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact one_div_le_one_div_of_le hτ hτR

/-- The high term at a fine scale. -/
lemma fine_term {A K δ R η a s Tg J ca D E p u m : ℝ} {N : ℕ}
    (hA : 0 ≤ A) (hδ : 0 < δ) (hδR : δ ≤ R) (ha : 0 ≤ a)
    (hca : 0 < ca) (hTg : 0 ≤ Tg) (hm : 0 ≤ m) (hp : 0 ≤ p) (hJ : 0 ≤ J) (hN : 1 ≤ N)
    (_hD : 0 ≤ D) (hD' : D ≤ 2 * (δ ^ (-η) * R ^ (2 - s) * p))
    (hE : 0 ≤ E)
    (hE' : E ≤ 2 * (9 * (Tg * m * (128 * J) * (3 * R) ^ (1 - a) * R ^ s * δ ^ (-η) *
      (4 * N) / ca)))
    (hu : 0 ≤ u) (hu' : u ≤ Tg * m)
    (hC4 : A ^ (2 * N + 2) * K ^ 4 * (55296 * N * J / ca) * (δ ^ (-η)) ^ 2 *
      δ ^ (2 - a) * Tg ^ 2 ≤ 1 / (64 * N ^ 2)) :
    A ^ (2 * N + 2) * K ^ 4 * ((δ / R) ^ 2 * (D * E * p * u / R)) ≤ (p * m / (8 * N)) ^ 2 := by
  have hR : 0 < R := hδ.trans_le hδR
  have hNr : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hL0 : 0 < δ ^ (-η) := Real.rpow_pos_of_pos hδ _
  have hβ0 : 0 ≤ Tg * m * (128 * J) * (3 * R) ^ (1 - a) * R ^ s * δ ^ (-η) * (4 * N) / ca := by
    have := Real.rpow_nonneg (by linarith : (0 : ℝ) ≤ 3 * R) (1 - a)
    have := Real.rpow_nonneg hR.le s
    positivity
  have hX0 : 0 ≤ δ ^ (-η) * R ^ (2 - s) * p := by
    have := Real.rpow_nonneg hR.le (2 - s)
    positivity
  have hY : D * E * p * u / R ≤
      (2 * (δ ^ (-η) * R ^ (2 - s) * p)) *
        (2 * (9 * (Tg * m * (128 * J) * (3 * R) ^ (1 - a) * R ^ s * δ ^ (-η) * (4 * N) / ca))) *
        p * (Tg * m) / R := by
    apply div_le_div_of_nonneg_right _ hR.le
    apply mul_le_mul _ hu' hu (by positivity)
    apply mul_le_mul_of_nonneg_right _ hp
    exact mul_le_mul hD' hE' hE (by positivity)
  have hfac := fine_scale_factor (s := s) hδ hδR ha
  have hkey : (δ / R) ^ 2 * ((2 * (δ ^ (-η) * R ^ (2 - s) * p)) *
        (2 * (9 * (Tg * m * (128 * J) * (3 * R) ^ (1 - a) * R ^ s * δ ^ (-η) * (4 * N) / ca))) *
        p * (Tg * m) / R) =
      (18432 * N * J / ca) * (δ ^ (-η)) ^ 2 * (Tg * m * p) ^ 2 *
        ((δ / R) ^ 2 * (R ^ (2 - s) * ((3 * R) ^ (1 - a) * R ^ s) / R)) := by
    field_simp
    ring
  have hAK : 0 ≤ A ^ (2 * N + 2) * K ^ 4 := by positivity
  have hδR2 : 0 ≤ (δ / R) ^ 2 := by positivity
  calc
    A ^ (2 * N + 2) * K ^ 4 * ((δ / R) ^ 2 * (D * E * p * u / R)) ≤
        A ^ (2 * N + 2) * K ^ 4 * ((18432 * N * J / ca) * (δ ^ (-η)) ^ 2 * (Tg * m * p) ^ 2 *
          ((δ / R) ^ 2 * (R ^ (2 - s) * ((3 * R) ^ (1 - a) * R ^ s) / R))) := by
      rw [← hkey]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hY hδR2) hAK
    _ ≤ A ^ (2 * N + 2) * K ^ 4 * ((18432 * N * J / ca) * (δ ^ (-η)) ^ 2 * (Tg * m * p) ^ 2 *
          (3 * δ ^ (2 - a))) := by
      apply mul_le_mul_of_nonneg_left _ hAK
      exact mul_le_mul_of_nonneg_left hfac (by positivity)
    _ = (A ^ (2 * N + 2) * K ^ 4 * (55296 * N * J / ca) * (δ ^ (-η)) ^ 2 *
          δ ^ (2 - a) * Tg ^ 2) * (p * m) ^ 2 := by ring
    _ ≤ (1 / (64 * N ^ 2)) * (p * m) ^ 2 := mul_le_mul_of_nonneg_right hC4 (by positivity)
    _ = (p * m / (8 * N)) ^ 2 := by field_simp; ring

/-- The high term at a coarse scale. -/
lemma coarse_term {A K δ R τ η s Tg D E p u m : ℝ} {N : ℕ}
    (hA : 0 ≤ A) (hδ : 0 < δ) (hR : 0 < R) (hτ : 0 < τ) (hτR : τ ≤ R)
    (hTg : 0 ≤ Tg) (hm : 0 ≤ m) (hp : 0 ≤ p) (hN : 1 ≤ N)
    (_hD : 0 ≤ D) (hD' : D ≤ 2 * (δ ^ (-η) * R ^ (2 - s) * p))
    (hE : 0 ≤ E) (hE' : E ≤ 2 * (9 * (2 * (Tg * m) * R ^ s * δ ^ (-η) * (4 * N))))
    (hu : 0 ≤ u) (hu' : u ≤ Tg * m)
    (hC5 : A ^ (2 * N + 2) * K ^ 4 * (288 * N) * (δ ^ (-η)) ^ 2 * δ ^ 2 * (1 / τ) *
      Tg ^ 2 ≤ 1 / (64 * N ^ 2)) :
    A ^ (2 * N + 2) * K ^ 4 * ((δ / R) ^ 2 * (D * E * p * u / R)) ≤ (p * m / (8 * N)) ^ 2 := by
  have hNr : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hL0 : 0 < δ ^ (-η) := Real.rpow_pos_of_pos hδ _
  have hX0 : 0 ≤ δ ^ (-η) * R ^ (2 - s) * p := by
    have := Real.rpow_nonneg hR.le (2 - s)
    positivity
  have hβ0 : 0 ≤ 2 * (Tg * m) * R ^ s * δ ^ (-η) * (4 * N) := by
    have := Real.rpow_nonneg hR.le s
    positivity
  have hY : D * E * p * u / R ≤
      (2 * (δ ^ (-η) * R ^ (2 - s) * p)) * (2 * (9 * (2 * (Tg * m) * R ^ s * δ ^ (-η) *
        (4 * N)))) * p * (Tg * m) / R := by
    apply div_le_div_of_nonneg_right _ hR.le
    apply mul_le_mul _ hu' hu (by positivity)
    apply mul_le_mul_of_nonneg_right _ hp
    exact mul_le_mul hD' hE' hE (by positivity)
  have hfac := coarse_scale_factor (s := s) (δ := δ) hR hτ hτR
  have hkey : (δ / R) ^ 2 * ((2 * (δ ^ (-η) * R ^ (2 - s) * p)) * (2 * (9 * (2 * (Tg * m) *
        R ^ s * δ ^ (-η) * (4 * N)))) * p * (Tg * m) / R) =
      (288 * N) * (δ ^ (-η)) ^ 2 * (Tg * m * p) ^ 2 *
        ((δ / R) ^ 2 * (R ^ (2 - s) * R ^ s / R)) := by
    field_simp
    ring
  have hAK : 0 ≤ A ^ (2 * N + 2) * K ^ 4 := by positivity
  have hδR2 : 0 ≤ (δ / R) ^ 2 := by positivity
  calc
    A ^ (2 * N + 2) * K ^ 4 * ((δ / R) ^ 2 * (D * E * p * u / R)) ≤
        A ^ (2 * N + 2) * K ^ 4 * ((288 * N) * (δ ^ (-η)) ^ 2 * (Tg * m * p) ^ 2 *
          ((δ / R) ^ 2 * (R ^ (2 - s) * R ^ s / R))) := by
      rw [← hkey]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hY hδR2) hAK
    _ ≤ A ^ (2 * N + 2) * K ^ 4 * ((288 * N) * (δ ^ (-η)) ^ 2 * (Tg * m * p) ^ 2 *
          (δ ^ 2 * (1 / τ))) := by
      apply mul_le_mul_of_nonneg_left _ hAK
      exact mul_le_mul_of_nonneg_left hfac (by positivity)
    _ = (A ^ (2 * N + 2) * K ^ 4 * (288 * N) * (δ ^ (-η)) ^ 2 * δ ^ 2 * (1 / τ) *
          Tg ^ 2) * (p * m) ^ 2 := by ring
    _ ≤ (1 / (64 * N ^ 2)) * (p * m) ^ 2 := mul_le_mul_of_nonneg_right hC5 (by positivity)
    _ = (p * m / (8 * N)) ^ 2 := by field_simp; ring

/-- The lines of the fibers are covered by the light part and the heavy parts. -/
lemma cover_sum {P : Finset Plane} {T : Plane → Finset Plane} {m n : ℕ}
    (UL : Finset Plane) (heavy : ℕ → Finset Plane)
    (hT : ∀ p ∈ P, (T p).card = m)
    (hcov : ∀ p ∈ P, ∀ l ∈ T p, l ∈ UL ∨ ∃ j < n, l ∈ heavy j) :
    (P.card : ℝ) * m ≤ ∑ p ∈ P, ((T p ∩ UL).card : ℝ) +
      ∑ j ∈ Finset.range n, ∑ p ∈ P, ((T p ∩ heavy j).card : ℝ) := by
  classical
  have hcover : ∀ p ∈ P, (m : ℝ) ≤ ((T p ∩ UL).card : ℝ) +
      ∑ j ∈ Finset.range n, ((T p ∩ heavy j).card : ℝ) := by
    intro p hp
    have hsub : T p ⊆ (T p ∩ UL) ∪ (Finset.range n).biUnion (fun j => T p ∩ heavy j) := by
      intro l hl
      rcases hcov p hp l hl with h | ⟨j, hj, hjl⟩
      · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hl, h⟩)
      · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨j, Finset.mem_range.mpr hj,
          Finset.mem_inter.mpr ⟨hl, hjl⟩⟩)
    have h1 := Finset.card_le_card hsub
    have h2 := Finset.card_union_le (T p ∩ UL)
      ((Finset.range n).biUnion (fun j => T p ∩ heavy j))
    have h3 := Finset.card_biUnion_le (s := Finset.range n) (t := fun j => T p ∩ heavy j)
    rw [hT p hp] at h1
    have : m ≤ (T p ∩ UL).card + ∑ j ∈ Finset.range n, (T p ∩ heavy j).card := by omega
    exact_mod_cast this
  calc
    (P.card : ℝ) * m = ∑ _p ∈ P, (m : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ p ∈ P, (((T p ∩ UL).card : ℝ) +
        ∑ j ∈ Finset.range n, ((T p ∩ heavy j).card : ℝ)) := Finset.sum_le_sum hcover
    _ = _ := by rw [Finset.sum_add_distrib, Finset.sum_comm]

lemma mul_div_eight {N x : ℝ} (hN : N ≠ 0) : N * (x / (8 * N)) = x / 8 := by
  field_simp

set_option maxHeartbeats 1000000 in
/-- The bootstrap step at a fixed scale. -/
theorem core {s a ηa ρa ca A : ℝ} (hs : 0 < s) (hs1 : s < 1) (ha : 0 ≤ a)
    (hB : ∀ ρ : ℝ, 0 < ρ → ρ < ρa → ∀ (P : Finset Plane) (m : ℕ) (T : Plane → Finset Plane),
      Cfg ρ ηa s P m T → ca * ρ ^ (-1 + a) * m ≤ ((P.biUnion T).card : ℝ))
    (hηa : 0 < ηa) (hca : 0 < ca) (hHL : HighLow A) (hA : 1 ≤ A)
    {δ η K τ Tg : ℝ} {N J : ℕ} (hδ : 0 < δ) (hδ1 : δ < 1) (hη : 0 ≤ η) (hK : 2 ≤ K)
    (hN1 : 1 ≤ N) (hN : ∀ n : ℕ, K ^ n * δ ≤ 1 → n ≤ N)
    (hJ1 : 1 ≤ J) (hJ : 36 / δ ^ 2 < 2 ^ J)
    (hτ : 0 < τ) (hF1 : 3 * τ < ρa)
    (hF2 : 128 * ((J : ℝ) * J) * (δ ^ (-η) * (4 * N)) ≤ (3 * τ) ^ (-ηa))
    (hTg : 0 < Tg)
    (hC3 : A ^ N * K * δ * Tg ≤ 1 / 8)
    (hC4 : A ^ (2 * N + 2) * K ^ 4 * (55296 * N * J / ca) * (δ ^ (-η)) ^ 2 *
      δ ^ (2 - a) * Tg ^ 2 ≤ 1 / (64 * N ^ 2))
    (hC5 : A ^ (2 * N + 2) * K ^ 4 * (288 * N) * (δ ^ (-η)) ^ 2 * δ ^ 2 * (1 / τ) *
      Tg ^ 2 ≤ 1 / (64 * N ^ 2))
    (P : Finset Plane) (m : ℕ) (T : Plane → Finset Plane) (hcfg : Cfg δ η s P m T) :
    Tg * m ≤ ((P.biUnion T).card : ℝ) := by
  classical
  by_contra hlt
  push Not at hlt
  have hUbox := box_of_union hcfg
  have hcfg' := hcfg
  obtain ⟨hPne, hPbox, hPsep, hPfrost, hmpos, hfib⟩ := hcfg'
  obtain ⟨U, hU⟩ : ∃ U : Finset Plane, U = P.biUnion T := ⟨_, rfl⟩
  rw [← hU] at hlt hUbox
  have hm : (0 : ℝ) < m := by exact_mod_cast hmpos
  have hPpos : (0 : ℝ) < P.card := by exact_mod_cast Finset.card_pos.mpr hPne
  have hL0 : 0 < δ ^ (-η) := Real.rpow_pos_of_pos hδ _
  have hNr : (1 : ℝ) ≤ N := by exact_mod_cast hN1
  ------------------------------------------------------------------
  -- cardinality bounds
  have h2J : ((2 ^ J : ℕ) : ℝ) = (2 : ℝ) ^ J := by push_cast; ring
  have hPJ : P.card < 2 ^ J := by
    have h1 := card_le_of_separated hδ hδ1.le P hPbox hPsep
    have : (P.card : ℝ) < ((2 ^ J : ℕ) : ℝ) := by rw [h2J]; linarith
    exact_mod_cast this
  have hmJ : m < 2 ^ J := by
    obtain ⟨x, hx⟩ := hPne
    have h1 := card_le_of_separated hδ hδ1.le (T x) (hfib x hx).2.1 (hfib x hx).2.2.1
    rw [(hfib x hx).1] at h1
    have : (m : ℝ) < ((2 ^ J : ℕ) : ℝ) := by rw [h2J]; linarith
    exact_mod_cast this
  ------------------------------------------------------------------
  -- the scales
  have hK1 : 1 < K := by linarith
  have hKpos : 0 < K := by linarith
  have hex : ∃ n : ℕ, 1 < K ^ (n + 1) * δ := by
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (1 / δ) hK1
    refine ⟨n, ?_⟩
    have h1 : 1 / δ < K ^ (n + 1) := by
      refine hn.trans_le ?_
      rw [pow_succ]
      exact le_mul_of_one_le_right (by positivity) hK1.le
    rw [div_lt_iff₀ hδ] at h1
    linarith
  obtain ⟨n, hn_spec, hn_min⟩ : ∃ n : ℕ, 1 < K ^ (n + 1) * δ ∧
      ∀ j < n, K ^ (j + 1) * δ ≤ 1 :=
    ⟨Nat.find hex, Nat.find_spec hex, fun j hj => not_lt.mp (Nat.find_min hex hj)⟩
  have hnN : n ≤ N := by
    apply hN
    rcases Nat.eq_zero_or_pos n with h0 | hpos
    · rw [h0, pow_zero, one_mul]; exact hδ1.le
    · have := hn_min (n - 1) (by omega)
      rwa [Nat.sub_add_cancel hpos] at this
  obtain ⟨R, hR⟩ : ∃ R : ℕ → ℝ, ∀ j, R j = K ^ j * δ := ⟨_, fun j => rfl⟩
  have hRpos : ∀ j, 0 < R j := fun j => by rw [hR]; positivity
  have hRge : ∀ j, δ ≤ R j := fun j => by
    rw [hR]; exact le_mul_of_one_le_left hδ.le (one_le_pow₀ hK1.le)
  have hRsucc : ∀ j, K * R j = R (j + 1) := fun j => by rw [hR, hR, pow_succ]; ring
  have hKR : ∀ j < n, K * R j ≤ 1 := fun j hj => by
    rw [hRsucc, hR]; exact hn_min j hj
  have hR2 : ∀ j < n, 2 * R j ≤ 1 := fun j hj => by
    have := hKR j hj
    have := hRpos j
    nlinarith
  have hR1 : ∀ j < n, R j ≤ 1 := fun j hj => by
    have := hR2 j hj
    have := hRpos j
    linarith
  ------------------------------------------------------------------
  -- thresholds, heavy parts and the light part
  have hθ1 : (1 : ℝ) ≤ 4 * N := by linarith
  obtain ⟨β, hβ⟩ : ∃ β : ℝ → ℝ, ∀ r, β r = if r < τ then
      Tg * m * (128 * J) * (3 * r) ^ (1 - a) * r ^ s * δ ^ (-η) * (4 * N) / ca
    else 2 * (Tg * m) * r ^ s * δ ^ (-η) * (4 * N) := ⟨_, fun r => rfl⟩
  have hβnn : ∀ r, 0 < r → 0 ≤ β r := by
    intro r hr
    rw [hβ]
    have h1 := Real.rpow_nonneg (by linarith : (0 : ℝ) ≤ 3 * r) (1 - a)
    have h2 := Real.rpow_nonneg hr.le s
    split_ifs <;> positivity
  obtain ⟨heavy, hheavy⟩ : ∃ H : ℕ → Finset Plane, ∀ j, H j =
      U.filter (fun l => β (R j) ≤ ((U.filter (fun z => cell (R j) z = cell (R j) l)).card : ℝ)) :=
    ⟨_, fun j => rfl⟩
  obtain ⟨UL, hUL⟩ : ∃ L : Finset Plane, L = U.filter (fun l => ∀ j < n,
      ((U.filter (fun z => cell (R j) z = cell (R j) l)).card : ℝ) < β (R j)) := ⟨_, rfl⟩
  ------------------------------------------------------------------
  -- heavy parts carry few incidences
  have hstepA : ∀ j < n,
      ∑ p ∈ P, ((T p ∩ heavy j).card : ℝ) < 2 * (1 / (4 * (N : ℝ))) * P.card * m := by
    intro j hj
    by_contra hge
    push Not at hge
    have hHU : heavy j ⊆ U := by rw [hheavy j]; exact Finset.filter_subset _ _
    rw [hU] at hHU
    by_cases hfine : R j < τ
    · have hloss : 128 * ((J : ℝ) * J) * (δ ^ (-η) * (4 * N)) ≤ (3 * R j) ^ (-ηa) := by
        refine hF2.trans ?_
        exact Real.rpow_le_rpow_of_nonpos (by linarith [hRpos j]) (by linarith) (by linarith)
      have hh := heavy_fine hs hs1 hB hca hcfg hδ hδ1 hη (hRge j) (by linarith) hθ1 hJ1 hPJ
        hmJ hloss (heavy j) hHU (by
          intro l hl
          rw [hheavy j] at hl
          have := (Finset.mem_filter.mp hl).2
          rw [hβ, ite_eq_left hfine, hU] at this
          exact this) hge hTg.le
      rw [← hU] at hh
      linarith
    · have hh := heavy_coarse hs hs1 hcfg hδ (hRge j) (hR2 j hj) hθ1 (heavy j) (by
          intro l hl
          rw [hheavy j] at hl
          have := (Finset.mem_filter.mp hl).2
          rw [hβ, ite_eq_right hfine, hU] at this
          exact this) hge
      rw [← hU] at hh
      linarith
  ------------------------------------------------------------------
  -- the light part carries half of the incidences
  have hcov := cover_sum (P := P) (T := T) (m := m) (n := n) UL heavy
    (fun p hp => (hfib p hp).1) (by
      intro p hp l hl
      have hlU : l ∈ U := by rw [hU]; exact Finset.mem_biUnion.mpr ⟨p, hp, hl⟩
      by_cases hlight : ∀ j < n,
          ((U.filter (fun z => cell (R j) z = cell (R j) l)).card : ℝ) < β (R j)
      · left
        rw [hUL]
        exact Finset.mem_filter.mpr ⟨hlU, hlight⟩
      · right
        push Not at hlight
        obtain ⟨j, hj, hjl⟩ := hlight
        refine ⟨j, hj, ?_⟩
        rw [hheavy j]
        exact Finset.mem_filter.mpr ⟨hlU, hjl⟩)
  have hlightsum : (P.card : ℝ) * m / 2 ≤ ∑ p ∈ P, ((T p ∩ UL).card : ℝ) := by
    have h2 : ∑ j ∈ Finset.range n, ∑ p ∈ P, ((T p ∩ heavy j).card : ℝ) ≤
        n * (2 * (1 / (4 * (N : ℝ))) * P.card * m) := by
      calc
        _ ≤ ∑ _j ∈ Finset.range n, (2 * (1 / (4 * (N : ℝ))) * P.card * m) :=
          Finset.sum_le_sum (fun j hj => (hstepA j (Finset.mem_range.mp hj)).le)
        _ = _ := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have h3 : (n : ℝ) * (2 * (1 / (4 * (N : ℝ))) * P.card * m) ≤ (P.card : ℝ) * m / 2 := by
      have hnr : (n : ℝ) ≤ N := by exact_mod_cast hnN
      have hPm : 0 ≤ (P.card : ℝ) * m := by positivity
      have : (n : ℝ) * (2 * (1 / (4 * (N : ℝ)))) ≤ 1 / 2 := by
        rw [show (n : ℝ) * (2 * (1 / (4 * (N : ℝ)))) = n / (2 * N) by field_simp; ring]
        rw [div_le_iff₀ (by positivity)]
        linarith
      calc (n : ℝ) * (2 * (1 / (4 * (N : ℝ))) * P.card * m) =
            ((n : ℝ) * (2 * (1 / (4 * (N : ℝ))))) * ((P.card : ℝ) * m) := by ring
        _ ≤ (1 / 2) * ((P.card : ℝ) * m) := mul_le_mul_of_nonneg_right this hPm
        _ = _ := by ring
    linarith
  have hR0 : R 0 = δ := by rw [hR]; simp
  have hF0 : (P.card : ℝ) * m / 2 ≤ incidenceCount (R 0) P UL := by
    rw [hR0]
    refine hlightsum.trans ?_
    unfold incidenceCount
    apply Finset.sum_le_sum
    intro p hp
    apply Nat.cast_le.mpr
    apply Finset.card_le_card
    intro l hl
    exact Finset.mem_filter.mpr ⟨(Finset.mem_inter.mp hl).2,
      (hfib p hp).2.2.2.2 l (Finset.mem_inter.mp hl).1⟩
  ------------------------------------------------------------------
  -- the light part: local counts and the iteration
  have hULU : UL ⊆ U := by rw [hUL]; exact Finset.filter_subset _ _
  have hULbox : ∀ l ∈ UL, |l 0| ≤ 1 ∧ |l 1| ≤ 1 := fun l hl => hUbox l (hULU hl)
  have hULcard : (UL.card : ℝ) < Tg * m :=
    lt_of_le_of_lt (by exact_mod_cast Finset.card_le_card hULU) hlt
  have hULne : UL.Nonempty := by
    by_contra h0
    rw [Finset.not_nonempty_iff_eq_empty] at h0
    have h1 : incidenceCount (R 0) P UL = 0 := by
      rw [h0]; unfold incidenceCount; simp
    have h2 : (0 : ℝ) < P.card * m / 2 := div_pos (mul_pos hPpos hm) two_pos
    linarith
  have hULlight : ∀ j < n, ∀ y ∈ UL,
      ((U.filter (fun z => cell (R j) z = cell (R j) y)).card : ℝ) < β (R j) := by
    intro j hj y hy
    rw [hUL] at hy
    exact (Finset.mem_filter.mp hy).2 j hj
  obtain ⟨Dp, hDp⟩ : ∃ D : ℕ → ℕ, ∀ j, D j = ⌈δ ^ (-η) * R j ^ (2 - s) * P.card⌉₊ :=
    ⟨_, fun j => rfl⟩
  obtain ⟨El, hEl⟩ : ∃ E : ℕ → ℕ, ∀ j, E j = ⌈9 * β (R j)⌉₊ := ⟨_, fun j => rfl⟩
  have hPloc' : ∀ j < n, ∀ x ∈ P, ((P.filter (fun y => dist y x ≤ R j)).card : ℝ) ≤
      δ ^ (-η) * R j ^ (2 - s) * P.card :=
    fun j hj x _ => hPfrost x (R j) (hRge j) (hR1 j hj)
  have hULloc' : ∀ j < n, ∀ x ∈ UL, ((UL.filter (fun y => dist y x ≤ R j)).card : ℝ) ≤
      9 * β (R j) := by
    intro j hj x _
    exact local_count_of_light (hRpos j) (hβnn _ (hRpos j)) U UL hULU (hULlight j hj) x
  have hPloc : ∀ j < n, ∀ x ∈ P, (P.filter (fun y => dist y x ≤ R j)).card ≤ Dp j := by
    intro j hj x hx
    rw [hDp]
    exact Nat.cast_le.mp ((hPloc' j hj x hx).trans (Nat.le_ceil _))
  have hULloc : ∀ j < n, ∀ x ∈ UL, (UL.filter (fun y => dist y x ≤ R j)).card ≤ El j := by
    intro j hj x hx
    rw [hEl]
    exact Nat.cast_le.mp ((hULloc' j hj x hx).trans (Nat.le_ceil _))
  have hselfP : ∀ j, ∀ x ∈ P, 0 < (P.filter (fun y => dist y x ≤ R j)).card := fun j x hx =>
    Finset.card_pos.mpr ⟨x, Finset.mem_filter.mpr ⟨hx, by simp [(hRpos j).le]⟩⟩
  have hselfU : ∀ j, ∀ x ∈ UL, 0 < (UL.filter (fun y => dist y x ≤ R j)).card := fun j x hx =>
    Finset.card_pos.mpr ⟨x, Finset.mem_filter.mpr ⟨hx, by simp [(hRpos j).le]⟩⟩
  have hone_P : ∀ j < n, (1 : ℝ) ≤ δ ^ (-η) * R j ^ (2 - s) * P.card := by
    intro j hj
    obtain ⟨x, hx⟩ := hPne
    have h2 : (1 : ℝ) ≤ (P.filter (fun y => dist y x ≤ R j)).card := by
      exact_mod_cast hselfP j x hx
    exact h2.trans (hPloc' j hj x hx)
  have hone_U : ∀ j < n, (1 : ℝ) ≤ 9 * β (R j) := by
    intro j hj
    obtain ⟨x, hx⟩ := hULne
    have h2 : (1 : ℝ) ≤ (UL.filter (fun y => dist y x ≤ R j)).card := by
      exact_mod_cast hselfU j x hx
    exact h2.trans (hULloc' j hj x hx)
  have hrec : ∀ j < n, incidenceCount (R j) P UL ≤
      A * K ^ 2 * Real.sqrt (((Dp j : ℝ) * El j) * (P.card : ℝ) * UL.card / R j) +
        A / K * incidenceCount (R (j + 1)) P UL := by
    intro j hj
    obtain ⟨x, hx⟩ := hPne
    obtain ⟨y, hy⟩ := hULne
    have := colored_step hHL (by linarith) (hRpos j) hK (hKR j hj) P UL hPbox hULbox
      ((hselfP j x hx).trans_le (hPloc j hj x hx)) ((hselfU j y hy).trans_le (hULloc j hj y hy))
      (hPloc j hj) (hULloc j hj)
    rw [hRsucc] at this
    exact this
  have hiter := iterate_le (F := fun j => incidenceCount (R j) P UL)
    (H := fun j => A * K ^ 2 *
      Real.sqrt (((Dp j : ℝ) * El j) * (P.card : ℝ) * UL.card / R j))
    (c := A / K) (by positivity) n hrec
  ------------------------------------------------------------------
  -- each high term is small
  have hterm : ∀ j < n, (A / K) ^ j * (A * K ^ 2 *
      Real.sqrt (((Dp j : ℝ) * El j) * (P.card : ℝ) * UL.card / R j)) ≤
      (P.card : ℝ) * m / (8 * N) := by
    intro j hj
    have hDle : (Dp j : ℝ) ≤ 2 * (δ ^ (-η) * R j ^ (2 - s) * P.card) := by
      rw [hDp]
      have := Nat.ceil_lt_add_one (by linarith [hone_P j hj] :
        0 ≤ δ ^ (-η) * R j ^ (2 - s) * P.card)
      linarith [hone_P j hj]
    have hEle : (El j : ℝ) ≤ 2 * (9 * β (R j)) := by
      rw [hEl]
      have := Nat.ceil_lt_add_one (by linarith [hone_U j hj] : 0 ≤ 9 * β (R j))
      linarith [hone_U j hj]
    have hY0 : 0 ≤ ((Dp j : ℝ) * El j) * (P.card : ℝ) * UL.card / R j :=
      div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
        (Nat.cast_nonneg _)) (Nat.cast_nonneg _)) (hRpos j).le
    have hZ0 : 0 ≤ (P.card : ℝ) * m / (8 * N) :=
      div_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (by linarith)
    apply term_bound hA hKpos (hj.le.trans hnN) (hR j) hδ hY0 hZ0
    by_cases hfine : R j < τ
    · rw [hβ, ite_eq_left hfine] at hEle
      exact fine_term (by linarith) hδ (hRge j) ha hca hTg.le hm.le (Nat.cast_nonneg _)
        (Nat.cast_nonneg _) hN1 (Nat.cast_nonneg _) hDle (Nat.cast_nonneg _) hEle
        (Nat.cast_nonneg _) hULcard.le hC4
    · rw [hβ, ite_eq_right hfine] at hEle
      exact coarse_term (by linarith) hδ (hRpos j) hτ (not_lt.mp hfine) hTg.le hm.le
        (Nat.cast_nonneg _) hN1 (Nat.cast_nonneg _) hDle (Nat.cast_nonneg _) hEle
        (Nat.cast_nonneg _) hULcard.le hC5
  ------------------------------------------------------------------
  -- the terminal term is small
  have hPm0 : 0 ≤ (P.card : ℝ) * m := mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hfinal : (A / K) ^ n * incidenceCount (R n) P UL ≤ (P.card : ℝ) * m / 8 := by
    have h1 : incidenceCount (R n) P UL ≤ (P.card : ℝ) * (Tg * m) :=
      (incidenceCount_le_mul _ P UL).trans
        (mul_le_mul_of_nonneg_left hULcard.le (Nat.cast_nonneg _))
    have hKn : 0 < K ^ n := pow_pos hKpos n
    have h2 : (A / K) ^ n ≤ A ^ N * K * δ := by
      rw [div_pow]
      have hAn : A ^ n ≤ A ^ N := pow_le_pow_right₀ hA hnN
      have h3 : 1 < K * δ * K ^ n := by
        calc 1 < K ^ (n + 1) * δ := hn_spec
          _ = K * δ * K ^ n := by rw [pow_succ]; ring
      rw [div_le_iff₀ hKn]
      calc A ^ n ≤ A ^ N := hAn
        _ = A ^ N * 1 := by ring
        _ ≤ A ^ N * (K * δ * K ^ n) :=
          mul_le_mul_of_nonneg_left h3.le (by positivity)
        _ = _ := by ring
    calc
      (A / K) ^ n * incidenceCount (R n) P UL ≤ (A ^ N * K * δ) * ((P.card : ℝ) * (Tg * m)) :=
        mul_le_mul h2 h1 (Submission.Lib.BR3HighLow.incidenceCount_nonneg _ _ _)
          (by positivity)
      _ = (A ^ N * K * δ * Tg) * ((P.card : ℝ) * m) := by ring
      _ ≤ (1 / 8) * ((P.card : ℝ) * m) := mul_le_mul_of_nonneg_right hC3 hPm0
      _ = _ := by ring
  ------------------------------------------------------------------
  -- the contradiction
  have hsum : ∑ j ∈ Finset.range n, (A / K) ^ j * (A * K ^ 2 *
      Real.sqrt (((Dp j : ℝ) * El j) * (P.card : ℝ) * UL.card / R j)) ≤
      (P.card : ℝ) * m / 8 := by
    calc
      _ ≤ ∑ _j ∈ Finset.range n, (P.card : ℝ) * m / (8 * N) :=
        Finset.sum_le_sum (fun j hj => hterm j (Finset.mem_range.mp hj))
      _ = n * ((P.card : ℝ) * m / (8 * N)) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ ≤ N * ((P.card : ℝ) * m / (8 * N)) := by
        apply mul_le_mul_of_nonneg_right _
          (div_nonneg hPm0 (by linarith))
        exact_mod_cast hnN
      _ = _ := mul_div_eight (by linarith)
  have hF0' := hF0.trans hiter
  have : (P.card : ℝ) * m / 2 ≤ (P.card : ℝ) * m / 8 + (P.card : ℝ) * m / 8 :=
    hF0'.trans (add_le_add hsum hfinal)
  have hpos : (0 : ℝ) < P.card * m := mul_pos hPpos hm
  linarith

end Submission.Obl.br3_rw_critical_endpoint.Boot
