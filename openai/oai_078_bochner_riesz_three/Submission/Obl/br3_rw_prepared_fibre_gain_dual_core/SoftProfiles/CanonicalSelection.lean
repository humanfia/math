/-
Adapted from this LOT tree, o005, session x0114, commit 00d0a13c298df97ae07d05c68ae0ed41bcc29f15.
Source: Submission/Obl/br3_ren_wang/SoftProfiles/CanonicalSelection.lean.
Only the owned module and namespace prefix changes. Existing provenance is retained below.
-/
import Submission.Obl.br3_rw_small_slope_preprojection_extraction.Longitudinal.Fragmentation

/-
Strengthened from accepted o162, Longitudinal/Fragmentation.lean,
equal_degree_heavy_cells. The explicit degree and population bounds in
its constructive proof are retained in the conclusion.
The original source attributes this construction to o078/x0518,
commit8af322e04b402c7050d3c81763d9a8a11308f1e6,
Submission/Obl/br3_rw_subcritical_step/Fragmentation.lean.
-/
namespace Submission.Obl.br3_rw_prepared_fibre_gain_dual_core.SoftProfiles.CanonicalDegree

open Submission.Obl.br3_rw_small_slope_preprojection_extraction.Longitudinal

theorem equal_degree_heavy_cells_with_bounds {I X A B : Type*}
    [DecidableEq A] [DecidableEq B] (P : Finset I) (T : I → Finset X)
    (old : X → A) (new : X → B) (K μ n q : ℕ)
    (hK : 0 < K) (hμ : 0 < μ) (hn : 0 < n) (hq : 0 < q)
    (color : B → Fin q)
    (hdegree : ∀ x ∈ P, ((T x).image old).card = n)
    (huniform : ∀ x ∈ P, ∀ a ∈ (T x).image old,
      ((T x).filter (fun l => old l = a)).card = μ)
    (hforward : ∀ x ∈ P, ∀ a,
      (((T x).filter (fun l => old l = a)).image new).card ≤ K)
    (hreverse : ∀ x ∈ P, ∀ b,
      (((T x).filter (fun l => new l = b)).image old).card ≤ K) :
    ∃ n' μ' : ℕ, 0 < n' ∧ 0 < μ' ∧
      μ' ≤ μ ∧ (n : ℝ) ≤ 2 * K * q * n' ∧
      (n : ℝ) * μ ≤ (4 * (K : ℝ) ^ 2 * q) * (n' : ℝ) * μ' ∧
      ∀ x ∈ P, ∃ (S : Finset B) (c : Fin q),
        S ⊆ (T x).image new ∧ S.card = n' ∧
        ∀ b ∈ S, color b = c ∧ μ' ≤ ((T x).filter (fun l => new l = b)).card := by
  classical
  have hKr : (0 : ℝ) < K := Nat.cast_pos.mpr hK
  have hμr : (0 : ℝ) < μ := Nat.cast_pos.mpr hμ
  have hnr : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hqr : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  let n' : ℕ := ⌈(n : ℝ) / (2 * K * q)⌉₊
  let μ' : ℕ := ⌈(μ : ℝ) / (2 * K)⌉₊
  have hn' : (n : ℝ) / (2 * K * q) ≤ n' := Nat.le_ceil _
  have hμ' : (μ : ℝ) / (2 * K) ≤ μ' := Nat.le_ceil _
  have hn'pos : 0 < n' := by
    have hh : (0 : ℝ) < n' := (by positivity : (0 : ℝ) < n / (2 * K * q)).trans_le hn'
    exact_mod_cast hh
  have hμ'pos : 0 < μ' := by
    have hh : (0 : ℝ) < μ' := (by positivity : (0 : ℝ) < μ / (2 * K)).trans_le hμ'
    exact_mod_cast hh
  have hnmul : (n : ℝ) ≤ 2 * K * q * n' :=
    (div_le_iff₀ (by positivity : (0 : ℝ) < 2 * K * q)).mp hn' |>.trans_eq (mul_comm _ _)
  have hμmul : (μ : ℝ) ≤ 2 * K * μ' :=
    (div_le_iff₀ (by positivity : (0 : ℝ) < 2 * K)).mp hμ' |>.trans_eq (mul_comm _ _)
  have hμ'le : μ' ≤ μ := by
    apply Nat.ceil_le.mpr
    apply (div_le_iff₀ (by positivity : (0 : ℝ) < 2 * K)).mpr
    have hK1 : (1 : ℝ) ≤ K := by exact_mod_cast hK
    nlinarith
  refine ⟨n', μ', hn'pos, hμ'pos, hμ'le, hnmul, ?_, ?_⟩
  · calc
      (n : ℝ) * μ ≤ (2 * K * q * n') * (2 * K * μ') :=
        mul_le_mul hnmul hμmul hμr.le (by positivity)
      _ = (4 * (K : ℝ) ^ 2 * q) * n' * μ' := by ring
  intro x hx
  obtain ⟨C, hCT, hCsize, hCheavy⟩ := heavy_cells_of_bounded_fragmentation
    (T x) old new K μ hK hμ (huniform x hx) (hforward x hx) (hreverse x hx)
  rw [hdegree x hx] at hCsize
  have hC : C.Nonempty := by
    by_contra hh
    have he := Finset.not_nonempty_iff_eq_empty.mp hh
    simp only [he, Finset.card_empty, Nat.cast_zero, mul_zero] at hCsize
    linarith
  obtain ⟨D, c, hDC, hD, hDsize, hDcolor⟩ := colored_cell_subset hq C hC color
  have hDsize' : (C.card : ℝ) ≤ (q : ℝ) * D.card := by exact_mod_cast hDsize
  have hnbound : (n : ℝ) / (2 * K * q) ≤ D.card := by
    apply (div_le_iff₀ (by positivity : (0 : ℝ) < 2 * K * q)).mpr
    nlinarith
  have hnD : n' ≤ D.card := Nat.ceil_le.mpr hnbound
  obtain ⟨S, hSD, hScard⟩ := Finset.exists_subset_card_eq hnD
  refine ⟨S, c, hSD.trans (hDC.trans hCT), hScard, ?_⟩
  intro b hb
  refine ⟨hDcolor b (hSD hb), Nat.ceil_le.mpr ?_⟩
  apply (div_le_iff₀ (by positivity : (0 : ℝ) < 2 * K)).mpr
  nlinarith [hCheavy b (hDC (hSD hb))]


end Submission.Obl.br3_rw_prepared_fibre_gain_dual_core.SoftProfiles.CanonicalDegree
