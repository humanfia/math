import Submission.Obl.br3_critical_sparse_of_kt.HighLow
import Submission.Obl.br3_kt_critical_incidence.CriticalIncidence

-- Adapted from this LOT tree, o077, session x0285, b9ef326/cb7a46e,
-- Submission/Obl/br3_rw_critical_endpoint/KatzTao.lean and CriticalIncidence.lean.
-- The generalization here keeps the two absolute ball-count constants separate.
-- The colored high-low helpers retain their earlier o012/x0234 provenance.
namespace Submission.Obl.br3_critical_sparse_of_kt

open scoped BigOperators
open Submission.Lib.BR3HighLow

abbrev KatzTao := Submission.Obl.br3_kt_critical_incidence.KatzTao

theorem katzTao_high_low_two {A δ R K CP CL d e : ℝ}
    (h : HighLow A) (hA : 0 ≤ A) (hδ : 0 < δ) (hδR : δ ≤ R)
    (hK : 2 ≤ K) (hKR : K * R ≤ 1) (hCP : 1 ≤ CP) (hCL : 1 ≤ CL)
    (hd : 0 ≤ d) (he : 0 ≤ e) (hde : d + e = 3)
    (P L : Finset Plane)
    (hPbox : ∀ x ∈ P, |x 0| ≤ 1 ∧ |x 1| ≤ 1)
    (hLbox : ∀ x ∈ L, |x 0| ≤ 1 ∧ |x 1| ≤ 1)
    (hP : KatzTao δ d CP P) (hL : KatzTao δ e CL L) :
    incidenceCount R P L ≤
      2 * A * Real.sqrt (CP * CL) * K ^ 2 * (R / δ) *
        Real.sqrt ((P.card : ℝ) * L.card / δ) +
      A / K * incidenceCount (K * R) P L := by
  classical
  obtain ⟨f, hf, hD⟩ := hP.color_bound hδ hδR hd hCP
  obtain ⟨g, hg, hE⟩ := hL.color_bound hδ hδR he hCL
  have hRp : 0 < R := hδ.trans_le hδR
  have hq : 0 ≤ R / δ := by positivity
  have hprod : (⌈CP * (R / δ) ^ d⌉₊ : ℝ) * (⌈CL * (R / δ) ^ e⌉₊ : ℝ) ≤
      4 * (CP * CL) * (R / δ) ^ (3 : ℕ) := by
    calc
      _ ≤ (2 * CP * (R / δ) ^ d) * (2 * CL * (R / δ) ^ e) :=
        mul_le_mul hD hE (Nat.cast_nonneg _) (by positivity)
      _ = 4 * (CP * CL) * (R / δ) ^ (d + e) := by
        rw [Real.rpow_add (by positivity : 0 < R / δ)]
        ring
      _ = _ := by rw [hde, Real.rpow_ofNat]
  have hsqrt : Real.sqrt (((⌈CP * (R / δ) ^ d⌉₊ : ℝ) * ⌈CL * (R / δ) ^ e⌉₊) *
      (P.card : ℝ) * L.card / R) ≤
      2 * Real.sqrt (CP * CL) * (R / δ) * Real.sqrt ((P.card : ℝ) * L.card / δ) := by
    apply (Real.sqrt_le_iff).mpr
    refine ⟨by positivity, ?_⟩
    calc
      _ ≤ (4 * (CP * CL) * (R / δ) ^ (3 : ℕ)) * (P.card : ℝ) * L.card / R := by
        exact div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hprod
            (Nat.cast_nonneg _)) (Nat.cast_nonneg _)) hRp.le
      _ = _ := by
        simp only [mul_pow, Real.sq_sqrt (by positivity : 0 ≤ CP * CL),
          Real.sq_sqrt (by positivity : 0 ≤ (P.card : ℝ) * L.card / δ)]
        field_simp
        ring
  have hwide := high_low_of_two_colorings h hA hRp hK hKR P L f g
    (by
      intro S hS
      simp only [Finset.mem_insert, Finset.mem_singleton] at hS
      rcases hS with rfl | rfl
      · exact hPbox
      · exact hLbox)
    (fun x hx y hy hne hfg => (hf x hx y hy hne hfg).le)
    (fun x hx y hy hne hfg => (hg x hx y hy hne hfg).le)
  calc
    _ ≤ _ := hwide
    _ ≤ A * K ^ 2 * (2 * Real.sqrt (CP * CL) * (R / δ) *
        Real.sqrt ((P.card : ℝ) * L.card / δ)) +
        A / K * incidenceCount (K * R) P L :=
      add_le_add (mul_le_mul_of_nonneg_left hsqrt (mul_nonneg hA (sq_nonneg K))) le_rfl
    _ = _ := by ring

theorem katzTao_product_bound_two {δ CP CL d e : ℝ}
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hCP : 1 ≤ CP) (hCL : 1 ≤ CL) (hde : d + e = 3)
    (P L : Finset Plane)
    (hPbox : ∀ x ∈ P, |x 0| ≤ 1 ∧ |x 1| ≤ 1)
    (hLbox : ∀ x ∈ L, |x 0| ≤ 1 ∧ |x 1| ≤ 1)
    (hP : KatzTao δ d CP P) (hL : KatzTao δ e CL L) :
    (P.card : ℝ) * L.card ≤
      (4 * Real.sqrt (CP * CL) / δ) * Real.sqrt ((P.card : ℝ) * L.card / δ) := by
  have hp := hP.card_le hδ1 hPbox
  have hl := hL.card_le hδ1 hLbox
  have hCPCL : 0 ≤ CP * CL := by positivity
  have hprod : (P.card : ℝ) * L.card ≤ 8 * (CP * CL) / δ ^ 3 := by
    calc
      _ ≤ (CP * (2 / δ) ^ d) * (CL * (2 / δ) ^ e) :=
        mul_le_mul hp hl (Nat.cast_nonneg _) (by positivity)
      _ = (CP * CL) * (2 / δ) ^ (d + e) := by
        rw [Real.rpow_add (by positivity : 0 < 2 / δ)]
        ring
      _ = _ := by rw [hde, Real.rpow_ofNat]; field_simp; ring
  let q := Real.sqrt ((P.card : ℝ) * L.card / δ)
  have hq : 0 ≤ q := Real.sqrt_nonneg _
  have hsq : q ^ 2 = (P.card : ℝ) * L.card / δ := Real.sq_sqrt (by positivity)
  have hqbound : δ ^ 2 * q ≤ 4 * Real.sqrt (CP * CL) := by
    apply (sq_le_sq₀ (by positivity) (by positivity)).mp
    calc
      _ = δ ^ 3 * ((P.card : ℝ) * L.card) := by
        rw [mul_pow, hsq]
        field_simp <;> ring
      _ ≤ 8 * (CP * CL) := by
        have hh := (le_div_iff₀ (pow_pos hδ 3)).mp hprod
        nlinarith
      _ ≤ _ := by rw [mul_pow, Real.sq_sqrt hCPCL]; nlinarith
  have hh := mul_le_mul_of_nonneg_right hqbound hq
  have hmass : δ * q ^ 2 = (P.card : ℝ) * L.card := by
    rw [hsq]
    field_simp
  change (P.card : ℝ) * L.card ≤ 4 * Real.sqrt (CP * CL) / δ * q
  rw [show 4 * Real.sqrt (CP * CL) / δ * q = (4 * Real.sqrt (CP * CL) * q) / δ by ring]
  apply (le_div_iff₀ hδ).mpr
  calc
    ((P.card : ℝ) * L.card) * δ = δ ^ 2 * q * q := by rw [← hmass]; ring
    _ ≤ 4 * Real.sqrt (CP * CL) * q := hh

/-- Complementary absolute ball counts with distinct constants enter through
their geometric mean. No separation of either population is assumed. -/
theorem critical_katzTao_incidence_two (ε : ℝ) (hε : 0 < ε) :
    ∃ B : ℝ, 0 < B ∧ ∀ δ CP CL d e : ℝ,
      0 < δ → δ ≤ 1 → 1 ≤ CP → 1 ≤ CL →
      0 ≤ d → 0 ≤ e → d + e = 3 → ∀ P L : Finset Plane,
      (∀ x ∈ P, |x 0| ≤ 1 ∧ |x 1| ≤ 1) →
      (∀ x ∈ L, |x 0| ≤ 1 ∧ |x 1| ≤ 1) →
      KatzTao δ d CP P → KatzTao δ e CL L →
      incidenceCount δ P L ≤ B * Real.sqrt (CP * CL) * δ ^ (-ε) *
        Real.sqrt ((P.card : ℝ) * L.card / δ) := by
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
  intro δ CP CL d e hδ hδ1 hCP hCL hd he hde P L hPbox hLbox hP hL
  let G := Real.sqrt (CP * CL)
  have hG : 0 ≤ G := Real.sqrt_nonneg _
  let q := Real.sqrt ((P.card : ℝ) * L.card / δ)
  have hq : 0 ≤ q := Real.sqrt_nonneg _
  have hmass := katzTao_product_bound_two hδ hδ1 hCP hCL hde
    P L hPbox hLbox hP hL
  have hrec (R : ℝ) (hδR : δ ≤ R) (hKR : K * R ≤ 1) :
      incidenceCount R P L ≤
        (2 * A * G * K ^ 2 / δ * q) * R +
          (A / K) * incidenceCount (K * R) P L := by
    have hh := katzTao_high_low_two hHL (by linarith) hδ hδR hK hKR
      hCP hCL hd he hde P L hPbox hLbox hP hL
    convert hh using 1 <;> dsimp [G, q] <;> ring
  have hcount (R : ℝ) : incidenceCount R P L ≤ (P.card : ℝ) * L.card :=
    incidenceCount_le_product R P L
  have hcoef : K ≤ A * K ^ 2 := by
    have hKK : K ≤ K ^ 2 := by nlinarith
    exact hKK.trans (le_mul_of_one_le_left (sq_nonneg _) hA)
  have hterminal : K * ((P.card : ℝ) * L.card) ≤ 4 * A * G * K ^ 2 / δ * q := by
    calc
      _ ≤ K * (4 * G / δ * q) := mul_le_mul_of_nonneg_left hmass hK0.le
      _ ≤ (A * K ^ 2) * (4 * G / δ * q) :=
        mul_le_mul_of_nonneg_right hcoef (by positivity)
      _ = _ := by ring
  have hi := high_low_iteration (F := fun R => incidenceCount R P L)
    (A := A) (K := K) (ε := ε)
    (a := 2 * A * G * K ^ 2 / δ * q) (b := (P.card : ℝ) * L.card)
    (M := 4 * A * G * K ^ 2 / δ * q)
    hδ hδ1 (by linarith) (by linarith) hε.le (by positivity) (by positivity)
    (by positivity) (le_of_eq (by ring)) hterminal hcontract hrec hcount
  calc
    _ ≤ _ := hi
    _ = _ := by
      rw [Real.rpow_sub hδ, Real.rpow_one, Real.rpow_neg hδ.le]
      dsimp [G, q]
      field_simp <;> ring

end Submission.Obl.br3_critical_sparse_of_kt

