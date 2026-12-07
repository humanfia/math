/-
Adapted from: here:o040
Source: Submission/Obl/br3_transport_of_cap_bounds/FiniteGroupedSlices.lean,
branch x0145 through f1e1d91f (OriginalFrameProducts from the same session).
Earlier attributions are retained below.
-/

import Submission.Lib.BR3OriginalMiddle.GroupWindowMass

namespace Submission.Lib.BR3OriginalMiddle

open Finset Submission.Lib.BR3FiniteCore
open scoped Classical

variable {Ω S B : Type*} [Fintype Ω] [DecidableEq S] [DecidableEq B]

/-- Sum whole named code fibers from one parent without charging the
number of occupied child codes. -/
theorem sum_fiberIn_image_parent_le (p : Ω → ℝ) (hp : ∀ ω, 0 ≤ p ω)
    (F : Ω → S) (parent : Ω → B) (decode : S → B)
    (hdecode : ∀ ω, decode (F ω) = parent ω) (E : Finset Ω) (b : B)
    (hE : ∀ ω ∈ E, parent ω = b) :
    (∑ a ∈ E.image F, fiberIn p univ F a) ≤ fiberIn p univ parent b := by
  rw [← finiteCore_pullback_mass]
  apply sum_le_sum_of_subset_of_nonneg _ (fun ω _ _ => hp ω)
  intro ω hω
  obtain ⟨ω', hω', heq⟩ := mem_image.mp (mem_filter.mp hω).2
  have hparent := congrArg decode heq
  simp only [hdecode] at hparent
  exact mem_filter.mpr ⟨mem_univ _, hparent.symm.trans (hE ω' hω')⟩

/-- A finite code determining a parent and a scalar finest bin
expands the scalar window by one mesh while keeping the EXACT parent. -/
theorem sum_fiberIn_image_parent_window_le (p : Ω → ℝ) (hp : ∀ ω, 0 ≤ p ω)
    {ρ : ℝ} (hρ : 0 < ρ) (F : Ω → S) (parent : Ω → B) (value : Ω → ℝ)
    (decodeParent : S → B) (decodeFine : S → ℤ)
    (hparent : ∀ ω, decodeParent (F ω) = parent ω)
    (hf : ∀ ω, decodeFine (F ω) = FiniteBlocks.bin ρ (value ω))
    (E : Finset Ω) (b : B) (z r : ℝ)
    (hE : ∀ ω ∈ E, parent ω = b ∧ |value ω - z| ≤ r) :
    (∑ a ∈ E.image F, fiberIn p univ F a) ≤
      setMass p (univ.filter (fun ω => parent ω = b ∧ |value ω - z| ≤ r + ρ)) := by
  rw [← finiteCore_pullback_mass]
  apply sum_le_sum_of_subset_of_nonneg _ (fun ω _ _ => hp ω)
  intro ω hω
  obtain ⟨ω', hω', heq⟩ := mem_image.mp (mem_filter.mp hω).2
  have hparentEq := congrArg decodeParent heq
  simp only [hparent] at hparentEq
  have hbin := congrArg decodeFine heq
  simp only [hf] at hbin
  have hnear := (FiniteBlocks.abs_sub_lt_of_bin_eq hρ hbin).le
  refine mem_filter.mpr ⟨mem_univ _, hparentEq.symm.trans (hE ω' hω').1, ?_⟩
  calc
    _ ≤ |value ω - value ω'| + |value ω' - z| := abs_sub_le _ _ _
    _ ≤ ρ + r := add_le_add (by simpa only [abs_sub_comm] using hnear) (hE ω' hω').2
    _ = _ := add_comm _ _

/-- Whole finest-code fibers arising in an arbitrary scalar window
remain in its one-mesh enlargement. -/
theorem sum_fiberIn_image_window_le (p : Ω → ℝ) (hp : ∀ ω, 0 ≤ p ω)
    {ρ : ℝ} (hρ : 0 < ρ) (F : Ω → S) (value : Ω → ℝ) (decode : S → ℤ)
    (hcode : ∀ ω, decode (F ω) = FiniteBlocks.bin ρ (value ω))
    (E : Finset Ω) (z r : ℝ) (hE : ∀ ω ∈ E, |value ω - z| ≤ r) :
    (∑ a ∈ E.image F, fiberIn p univ F a) ≤
      setMass p (univ.filter (fun ω => |value ω - z| ≤ r + ρ)) := by
  have hsub : E.image F ⊆ (univ.filter (fun ω => |value ω - z| ≤ r)).image F := by
    apply image_subset_image
    exact fun ω hω => mem_filter.mpr ⟨mem_univ _, hE ω hω⟩
  exact (sum_le_sum_of_subset_of_nonneg hsub (fun a _ _ => fiberIn_nonneg hp _ _ _)).trans
    (sum_fiberIn_window_le p hp hρ F value decode hcode z r)

/-- On a fixed pair of outer group codes, a three-group product
retains the full middle population. The only slice cost is the actual
parent likelihood ratio, independent of the number of parent values. -/
theorem three_group_fixed_outer_slice (p : Ω → ℝ) (hp : ∀ ω, 0 ≤ p ω)
    (G : Fin 3 → Ω → S) {K A M : ℝ} (hK : 0 ≤ K) (hM : 0 < M)
    (hprod : ∀ a, fiberIn p univ (fun ω => fun j => G j ω) a ≤
      K * ∏ j, fiberIn p univ (G j) (a j))
    (x z : S) (E : Finset Ω) (hE : ∀ ω ∈ E, G 0 ω = x ∧ G 2 ω = z)
    (hratio : fiberIn p univ (G 0) x * fiberIn p univ (G 2) z ≤ A * M) :
    (∑ ω ∈ E, p ω) / M ≤ K * A * ∑ a ∈ E.image (G 1), fiberIn p univ (G 1) a := by
  let T : Fin 3 → Finset S := ![{x}, E.image (G 1), {z}]
  have hpoint : ∀ ω ∈ E, 0 < p ω → ∀ j, G j ω ∈ T j := by
    intro ω hω _ j
    fin_cases j
    · change G 0 ω ∈ ({x} : Finset S)
      exact mem_singleton.mpr (hE ω hω).1
    · exact mem_image_of_mem (G 1) hω
    · change G 2 ω ∈ ({z} : Finset S)
      exact mem_singleton.mpr (hE ω hω).2
  have h := mass_le_product p hp (fun ω j => G j ω) (by norm_num : (0 : ℝ) ≤ 1)
    (by simpa only [mul_one] using hprod) T E hpoint
  simp only [mul_one] at h
  rw [Fin.prod_univ_three] at h
  change (∑ ω ∈ E, p ω) ≤ K *
    ((∑ a ∈ ({x} : Finset S), fiberIn p univ (G 0) a) *
      (∑ a ∈ E.image (G 1), fiberIn p univ (G 1) a) *
      (∑ a ∈ ({z} : Finset S), fiberIn p univ (G 2) a)) at h
  simp only [sum_singleton] at h
  apply (div_le_iff₀ hM).mpr
  calc
    _ ≤ K * (fiberIn p univ (G 0) x *
        (∑ a ∈ E.image (G 1), fiberIn p univ (G 1) a) * fiberIn p univ (G 2) z) := h
    _ = (K * ∑ a ∈ E.image (G 1), fiberIn p univ (G 1) a) *
        (fiberIn p univ (G 0) x * fiberIn p univ (G 2) z) := by ring
    _ ≤ (K * ∑ a ∈ E.image (G 1), fiberIn p univ (G 1) a) * (A * M) :=
      mul_le_mul_of_nonneg_left hratio (mul_nonneg hK (sum_nonneg fun a _ => fiberIn_nonneg hp _ _ _))
    _ = _ := by ring

/-- On a finite `(X,N)` parent, the second actual group product combines
an `L|N` cap and the original `Z` cap. The loss is the parent likelihood
ratio, with no factor depending on the number of `X` or `N` bins. -/
theorem three_group_double_slice_window (p : Ω → ℝ) (hp : ∀ ω, 0 ≤ p ω)
    (G : Fin 3 → Ω → S) (N : Ω → B) (L Z : Ω → ℝ)
    (decodeN : S → B) (decodeL decodeZ : S → ℤ)
    {ρ K A AL AZ x z M : ℝ} (hρ : 0 < ρ) (hK : 0 ≤ K)
    (hAL : 0 ≤ AL) (hAZ : 0 ≤ AZ) (hM : 0 < M)
    (hparent : ∀ ω, decodeN (G 1 ω) = N ω)
    (hL : ∀ ω, decodeL (G 1 ω) = FiniteBlocks.bin ρ (L ω))
    (hZ : ∀ ω, decodeZ (G 2 ω) = FiniteBlocks.bin ρ (Z ω))
    (hprod : ∀ a, fiberIn p univ (fun ω => fun j => G j ω) a ≤
      K * ∏ j, fiberIn p univ (G j) (a j))
    (hLcap : ∀ n t R, ρ ≤ R →
      setMass p (univ.filter (fun ω => N ω = n ∧ |L ω - t| ≤ R)) ≤
        AL * R ^ x * fiberIn p univ N n)
    (hZcap : ∀ t R, ρ ≤ R →
      setMass p (univ.filter (fun ω => |Z ω - t| ≤ R)) ≤ AZ * R ^ z)
    (x0 : S) (n0 : B) (tL tZ r : ℝ) (hr : ρ ≤ r) (E : Finset Ω)
    (hE : ∀ ω ∈ E, G 0 ω = x0 ∧ N ω = n0 ∧ |L ω - tL| ≤ r ∧ |Z ω - tZ| ≤ r)
    (hratio : fiberIn p univ (G 0) x0 * fiberIn p univ N n0 ≤ A * M) :
    (∑ ω ∈ E, p ω) / M ≤ K * A * AL * AZ * (r + ρ) ^ (x + z) := by
  let T : Fin 3 → Finset S := ![{x0}, E.image (G 1), E.image (G 2)]
  have hpoint : ∀ ω ∈ E, 0 < p ω → ∀ j, G j ω ∈ T j := by
    intro ω hω _ j
    fin_cases j
    · change G 0 ω ∈ ({x0} : Finset S)
      exact mem_singleton.mpr (hE ω hω).1
    · exact mem_image_of_mem (G 1) hω
    · exact mem_image_of_mem (G 2) hω
  have hmain := mass_le_product p hp (fun ω j => G j ω) (by norm_num : (0 : ℝ) ≤ 1)
    (by simpa only [mul_one] using hprod) T E hpoint
  simp only [mul_one] at hmain
  rw [Fin.prod_univ_three] at hmain
  change (∑ ω ∈ E, p ω) ≤ K *
    ((∑ a ∈ ({x0} : Finset S), fiberIn p univ (G 0) a) *
      (∑ a ∈ E.image (G 1), fiberIn p univ (G 1) a) *
      (∑ a ∈ E.image (G 2), fiberIn p univ (G 2) a)) at hmain
  simp only [sum_singleton] at hmain
  have hscale : ρ ≤ r + ρ := by linarith only [hr, hρ]
  have hmiddle : (∑ a ∈ E.image (G 1), fiberIn p univ (G 1) a) ≤
      AL * (r + ρ) ^ x * fiberIn p univ N n0 := by
    exact (sum_fiberIn_image_parent_window_le p hp hρ (G 1) N L decodeN decodeL
      hparent hL E n0 tL r (fun ω hω => ⟨(hE ω hω).2.1, (hE ω hω).2.2.1⟩)).trans
        (hLcap n0 tL (r + ρ) hscale)
  have hlast : (∑ a ∈ E.image (G 2), fiberIn p univ (G 2) a) ≤ AZ * (r + ρ) ^ z := by
    have hsub : E.image (G 2) ⊆ (univ.filter (fun ω => |Z ω - tZ| ≤ r)).image (G 2) := by
      apply image_subset_image
      intro ω hω
      exact mem_filter.mpr ⟨mem_univ _, (hE ω hω).2.2.2⟩
    calc
      _ ≤ ∑ a ∈ (univ.filter (fun ω => |Z ω - tZ| ≤ r)).image (G 2), fiberIn p univ (G 2) a :=
        sum_le_sum_of_subset_of_nonneg hsub (fun a _ _ => fiberIn_nonneg hp _ _ _)
      _ ≤ setMass p (univ.filter (fun ω => |Z ω - tZ| ≤ r + ρ)) :=
        sum_fiberIn_window_le p hp hρ (G 2) Z decodeZ hZ tZ r
      _ ≤ _ := hZcap tZ (r + ρ) hscale
  have hR : 0 < r + ρ := hρ.trans_le hscale
  have hμX := fiberIn_nonneg hp univ (G 0) x0
  have hμN := fiberIn_nonneg hp univ N n0
  have hmiddle0 : 0 ≤ AL * (r + ρ) ^ x * fiberIn p univ N n0 := by positivity
  have hfactor : 0 ≤ K * AL * AZ * (r + ρ) ^ x * (r + ρ) ^ z := by positivity
  apply (div_le_iff₀ hM).mpr
  calc
    _ ≤ K * (fiberIn p univ (G 0) x0 *
        (AL * (r + ρ) ^ x * fiberIn p univ N n0) * (AZ * (r + ρ) ^ z)) := by
      apply hmain.trans
      exact mul_le_mul_of_nonneg_left (mul_le_mul
        (mul_le_mul_of_nonneg_left hmiddle hμX) hlast
        (sum_nonneg fun a _ => fiberIn_nonneg hp _ _ _)
        (mul_nonneg hμX hmiddle0)) hK
    _ = (K * AL * AZ * (r + ρ) ^ x * (r + ρ) ^ z) *
        (fiberIn p univ (G 0) x0 * fiberIn p univ N n0) := by ring
    _ ≤ (K * AL * AZ * (r + ρ) ^ x * (r + ρ) ^ z) * (A * M) :=
      mul_le_mul_of_nonneg_left hratio hfactor
    _ = _ := by rw [Real.rpow_add hR]; ring

end Submission.Lib.BR3OriginalMiddle
