/- Adapted from this LOT tree, o283, branch x1017, commit 12abe255e34030f9ba73e13c1fc4628338c19074.
   Source: Submission/Obl/k4_quadratic_original_reference_completion/GroupFormats.lean.
   Only this helper is reused (renamed into our namespace); the refuted o283 theorem is not used. -/
import Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource.InterceptBounds
import Submission.Obl.k4_quadratic_atlas_normalization.RefinementFormat
import Submission.Lib.K4XInterface.Formats

/-!
# Formats of intercept groups

The own intercept of a fragment line, `R(Χ v) - P₂ v` at the fragment's block start, is one
polynomial of degree at most two in the six trajectory coefficients (`fixedTrace`). Hence the
set of lines with a given intercept code is a Boolean combination of two sign conditions of
degree two, whatever the code, the width and the coefficients: intercept groups can be used as
formatted chart assignments.
-/

namespace Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource

open MvPolynomial
open Submission.Lib.K4XInterface

noncomputable section

variable {W : ℕ} {p : OriginalPath W}

/-- The own intercept of fragment `v` as a polynomial in the trajectory coefficients. -/
def ownInterceptPoly (a : AtlasData p) (v : Fin a.n) : MvPolynomial (Fin 6) ℝ :=
  Submission.Obl.k4_quadratic_atlas_normalization.fixedTrace
    (p.test (a.original v) - rename Fin.castSucc (a.potential v))
    ((p.bin (a.original v) : ℝ) / (2 : ℝ) ^ p.T a.level)

theorem ownInterceptPoly_totalDegree (a : AtlasData p) (v : Fin a.n)
    (hR : (p.test (a.original v)).totalDegree ≤ 2) (hP : (a.potential v).totalDegree ≤ 2) :
    (ownInterceptPoly a v).totalDegree ≤ 2 := by
  refine (Submission.Obl.k4_quadratic_atlas_normalization.fixedTrace_degree _ _).trans ?_
  refine (totalDegree_sub _ _).trans (max_le hR ?_)
  exact (totalDegree_rename_le _ _).trans hP

theorem eval_ownInterceptPoly (a : AtlasData p) (v : Fin a.n) (i : ℕ) (x : Fin 6 → ℝ) :
    eval x (ownInterceptPoly a v) = a.ownIntercept v (i, x) := by
  rw [ownInterceptPoly, Submission.Obl.k4_quadratic_atlas_normalization.eval_fixedTrace _ _ i,
    eval_sub, eval_rename]
  rfl

/-- **Intercept groups are formatted.** -/
theorem fmt_interceptCode (a : AtlasData p) (v : Fin a.n)
    (hR : (p.test (a.original v)).totalDegree ≤ 2) (hP : (a.potential v).totalDegree ≤ 2)
    {w : ℝ} (hw : 0 < w) (g : ℤ) (i : ℕ) :
    gfmt 6 2 2 {x | (i, x) ∈ {l : Trajectory | a.interceptCode v w l = g}} := by
  have hdeg := ownInterceptPoly_totalDegree a v hR hP
  have h1 := gfmt_nonneg (ownInterceptPoly a v - C ((g : ℝ) * w))
  have h2 := gfmt_compl (gfmt_nonneg (ownInterceptPoly a v - C (((g : ℝ) + 1) * w)))
  have hd1 : (ownInterceptPoly a v - C ((g : ℝ) * w)).totalDegree ≤ 2 :=
    (totalDegree_sub _ _).trans (max_le hdeg (by rw [totalDegree_C]; omega))
  have hd2 : (ownInterceptPoly a v - C (((g : ℝ) + 1) * w)).totalDegree ≤ 2 :=
    (totalDegree_sub _ _).trans (max_le hdeg (by rw [totalDegree_C]; omega))
  have h := gfmt_inter h1 h2
  have hset : {x | (i, x) ∈ {l : Trajectory | a.interceptCode v w l = g}} =
      {x | 0 ≤ eval x (ownInterceptPoly a v - C ((g : ℝ) * w))} ∩
        {x | 0 ≤ eval x (ownInterceptPoly a v - C (((g : ℝ) + 1) * w))}ᶜ := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_compl_iff, eval_sub, eval_C,
      eval_ownInterceptPoly a v i x, AtlasData.interceptCode, Int.floor_eq_iff, not_le]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨?_, ?_⟩
      · have := (le_div_iff₀ hw).mp h1
        linarith
      · have := (div_lt_iff₀ hw).mp h2
        linarith
    · rintro ⟨h1, h2⟩
      refine ⟨(le_div_iff₀ hw).mpr (by linarith), (div_lt_iff₀ hw).mpr (by linarith)⟩
  rw [hset]
  have hH : (1 : ℝ) + 1 = 2 := by norm_num
  rw [← hH]
  exact gfmt_mono le_rfl (max_le hd1 hd2) h

/-- The same group condition read on incidences (seven coordinates, time last). -/
theorem fmt_interceptCode_incidence (a : AtlasData p) (v : Fin a.n)
    (hR : (p.test (a.original v)).totalDegree ≤ 2) (hP : (a.potential v).totalDegree ≤ 2)
    {w : ℝ} (hw : 0 < w) (g : ℤ) (i : ℕ) :
    gfmt 7 2 2 {x₁ : Fin 7 → ℝ | ((i, fun j₁ : Fin 6 => x₁ j₁.castSucc), x₁ 6) ∈
      {q : Incidence | a.interceptCode v w q.1 = g}} := by
  obtain ⟨m, hm, P, hP', b, hb⟩ := fmt_interceptCode a v hR hP hw g i
  refine ⟨m, hm, fun k => rename Fin.castSucc (P k),
    fun k => (totalDegree_rename_le _ _).trans (hP' k), b, fun x₁ => ?_⟩
  have h := hb (fun j₁ : Fin 6 => x₁ j₁.castSucc)
  simp only [Set.mem_ofPred_eq] at h ⊢
  have hk : ∀ k, eval x₁ (rename Fin.castSucc (P k)) =
      eval (fun j₁ : Fin 6 => x₁ j₁.castSucc) (P k) := fun k => by rw [eval_rename]; rfl
  rw [h]
  simp only [hk]

end

end Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource
