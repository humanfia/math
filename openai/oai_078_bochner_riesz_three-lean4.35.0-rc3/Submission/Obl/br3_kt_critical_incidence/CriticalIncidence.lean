import Submission.Obl.br3_kt_critical_incidence.KatzTao
import Submission.Obl.br3_kt_critical_incidence.Iteration

namespace Submission.Obl.br3_kt_critical_incidence

open Submission.Lib.BR3HighLow

lemma KatzTao.card_le {δ t C : ℝ} {S : Finset Plane}
    (h : KatzTao δ t C S) (hδ : δ ≤ 1)
    (hbox : ∀ x ∈ S, |x 0| ≤ 1 ∧ |x 1| ≤ 1) :
    (S.card : ℝ) ≤ C * (2 / δ) ^ t := by
  classical
  have hfilter : S.filter (fun x => dist x (0 : Plane) ≤ 2) = S := by
    apply Finset.filter_eq_self.mpr
    intro x hx
    have hd : dist x 0 ≤ |x 0| + |x 1| := by
      simpa using Submission.Lib.BR3Incidence.plane_dist_le x 0
    exact hd.trans (by linarith [(hbox x hx).1, (hbox x hx).2])
  simpa only [hfilter] using h (0 : Plane) 2 (by linarith)

/-- The terminal incidence bound, with a constant linear in the ball-count loss. -/
theorem katzTao_product_bound {δ C d e : ℝ}
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hC : 1 ≤ C) (hde : d + e = 3)
    (P L : Finset Plane)
    (hPbox : ∀ x ∈ P, |x 0| ≤ 1 ∧ |x 1| ≤ 1)
    (hLbox : ∀ x ∈ L, |x 0| ≤ 1 ∧ |x 1| ≤ 1)
    (hP : KatzTao δ d C P) (hL : KatzTao δ e C L) :
    (P.card : ℝ) * L.card ≤
      (4 * C / δ) * Real.sqrt ((P.card : ℝ) * L.card / δ) := by
  have hp := hP.card_le hδ1 hPbox
  have hl := hL.card_le hδ1 hLbox
  have hprod : (P.card : ℝ) * L.card ≤ 8 * C ^ 2 / δ ^ 3 := by
    calc
      _ ≤ (C * (2 / δ) ^ d) * (C * (2 / δ) ^ e) :=
        mul_le_mul hp hl (Nat.cast_nonneg _) (by positivity)
      _ = C ^ 2 * (2 / δ) ^ (d + e) := by
        rw [Real.rpow_add (by positivity : 0 < 2 / δ)]
        ring
      _ = _ := by rw [hde, Real.rpow_ofNat]; field_simp; ring
  let q := Real.sqrt ((P.card : ℝ) * L.card / δ)
  have hq : 0 ≤ q := Real.sqrt_nonneg _
  have hsq : q ^ 2 = (P.card : ℝ) * L.card / δ := Real.sq_sqrt (by positivity)
  have hqbound : δ ^ 2 * q ≤ 4 * C := by
    apply (sq_le_sq₀ (by positivity) (by linarith)).mp
    calc
      _ = δ ^ 3 * ((P.card : ℝ) * L.card) := by
        rw [mul_pow, hsq]
        field_simp <;> ring
      _ ≤ 8 * C ^ 2 := by
        have hh := (le_div_iff₀ (pow_pos hδ 3)).mp hprod
        nlinarith
      _ ≤ _ := by nlinarith [sq_nonneg C]
  have hh := mul_le_mul_of_nonneg_right hqbound hq
  have hmass : δ * q ^ 2 = (P.card : ℝ) * L.card := by
    rw [hsq]
    field_simp
  change (P.card : ℝ) * L.card ≤ 4 * C / δ * q
  rw [show 4 * C / δ * q = (4 * C * q) / δ by ring]
  apply (le_div_iff₀ hδ).mpr
  calc
    ((P.card : ℝ) * L.card) * δ = δ ^ 2 * q * q := by rw [← hmass]; ring
    _ ≤ 4 * C * q := hh

/-- Critical absolute ball-count incidence estimate. The loss constant is uniform
in both exponents and is linear in their common ball-count constant. -/
theorem critical_katzTao_incidence (ε : ℝ) (hε : 0 < ε) :
    ∃ B : ℝ, 0 < B ∧ ∀ δ C d e : ℝ, 0 < δ → δ ≤ 1 → 1 ≤ C →
      0 ≤ d → 0 ≤ e → d + e = 3 → ∀ P L : Finset Plane,
      (∀ x ∈ P, |x 0| ≤ 1 ∧ |x 1| ≤ 1) →
      (∀ x ∈ L, |x 0| ≤ 1 ∧ |x 1| ≤ 1) →
      KatzTao δ d C P → KatzTao δ e C L →
      incidenceCount δ P L ≤
        B * C * δ ^ (-ε) * Real.sqrt ((P.card : ℝ) * L.card / δ) := by
  classical
  obtain ⟨A, hA, h⟩ := Submission.br3_discrete_high_low
  have hHL : HighLow A := h
  let K : ℝ := max 2 ((2 * A) ^ ε⁻¹)
  have hK : 2 ≤ K := le_max_left _ _
  have hK0 : 0 < K := by linarith
  have hKpow : 2 * A ≤ K ^ ε := by
    calc
      _ = ((2 * A) ^ ε⁻¹) ^ ε := by
        rw [Real.rpow_inv_rpow (by linarith : 0 ≤ 2 * A) hε.ne']
      _ ≤ _ := Real.rpow_le_rpow (by positivity) (le_max_right _ _) hε.le
  have hcontract : A / K * K ^ (1 - ε) ≤ 1 / 2 := by
    have hpowpos := Real.rpow_pos_of_pos hK0 ε
    calc
      _ = A / K ^ ε := by
        rw [Real.rpow_sub hK0, Real.rpow_one]
        field_simp
      _ ≤ _ := (div_le_iff₀ hpowpos).mpr (by linarith)
  refine ⟨4 * A * K ^ 2, by positivity, ?_⟩
  intro δ C d e hδ hδ1 hC hd he hde P L hPbox hLbox hP hL
  let q := Real.sqrt ((P.card : ℝ) * L.card / δ)
  have hq : 0 ≤ q := Real.sqrt_nonneg _
  have hmass := katzTao_product_bound hδ hδ1 hC hde P L hPbox hLbox hP hL
  have hrec (R : ℝ) (hδR : δ ≤ R) (hKR : K * R ≤ 1) :
      incidenceCount R P L ≤
        (2 * A * C * K ^ 2 / δ * q) * R +
          (A / K) * incidenceCount (K * R) P L := by
    have hh := katzTao_high_low hHL (by linarith) hδ hδR hK hKR hC hd he hde
      P L hPbox hLbox hP hL
    convert hh using 1 <;> dsimp [q] <;> ring
  have hcount (R : ℝ) : incidenceCount R P L ≤ (P.card : ℝ) * L.card := by
    unfold incidenceCount
    calc
      _ ≤ ∑ _x ∈ P, (L.card : ℝ) := Finset.sum_le_sum fun _ _ =>
        Nat.cast_le.mpr (Finset.card_filter_le _ _)
      _ = _ := by simp
  have hcoef : K ≤ A * K ^ 2 := by
    have hKK : K ≤ K ^ 2 := by nlinarith
    exact hKK.trans (le_mul_of_one_le_left (sq_nonneg _) hA)
  have hterminal : K * ((P.card : ℝ) * L.card) ≤ 4 * A * C * K ^ 2 / δ * q := by
    calc
      _ ≤ K * (4 * C / δ * q) := mul_le_mul_of_nonneg_left hmass hK0.le
      _ = K * (4 * C / δ * q) := rfl
      _ ≤ (A * K ^ 2) * (4 * C / δ * q) :=
        mul_le_mul_of_nonneg_right hcoef (by positivity)
      _ = _ := by ring
  have hi := high_low_iteration (F := fun R => incidenceCount R P L)
    (A := A) (K := K) (ε := ε)
    (a := 2 * A * C * K ^ 2 / δ * q) (b := (P.card : ℝ) * L.card)
    (M := 4 * A * C * K ^ 2 / δ * q)
    hδ hδ1 (by linarith) (by linarith) hε.le (by positivity) (by positivity)
    (by positivity) (le_of_eq (by ring)) hterminal hcontract hrec hcount
  calc
    _ ≤ _ := hi
    _ = _ := by
      rw [Real.rpow_sub hδ, Real.rpow_one, Real.rpow_neg hδ.le]
      dsimp [q]
      field_simp <;> ring

end Submission.Obl.br3_kt_critical_incidence
