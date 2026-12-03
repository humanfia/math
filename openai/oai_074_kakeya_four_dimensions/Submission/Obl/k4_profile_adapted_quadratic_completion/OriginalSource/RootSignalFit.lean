import Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource.RulingRoots
import Submission.Lib.K4PotentialGroupSources.HiddenError

/-!
# Actual deep tests on the common class root graph

Root replacement leaves the visible base unchanged. The accepted hidden-coordinate Taylor
bound transfers the actual old test value to that SAME exact class graph, with no raw
coefficient budget and no normalization of the original source measure.
-/

namespace Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource

open MeasureTheory Set MvPolynomial
open Submission.Obl.k4_profile_adapted_quadratic_completion.QuadraticRuling

noncomputable section

def AtlasData.classRootPoint {W : ℕ} {p : OriginalPath W} (a : AtlasData p)
    (v : Fin a.n) (width : ℝ) (g : ℤ) (positive : Bool) (x : Fin 4 → ℝ) : Fin 4 → ℝ :=
  Function.update x 3 (realRootGraph (a.groupResidual v width g) positive (Fin.init x))

theorem AtlasData.classRootPoint_base {W : ℕ} {p : OriginalPath W} (a : AtlasData p)
    (v : Fin a.n) (width : ℝ) (g : ℤ) (positive : Bool) (x : Fin 4 → ℝ) :
    a.classRootPoint v width g positive x ∘ Fin.castSucc = x ∘ Fin.castSucc := by
  funext i
  fin_cases i <;> rfl

section Actual

variable {W m Mp Dp : ℕ} {p : OriginalPath W} {Nk L κ₁ δ₀ σ : ℝ}
    {ω : Fin W → ℝ} {ν : Fin W → Measure Trajectory}
    {E : Fin W → Set Incidence} {B : Fin W → ℝ} {f : ℝ → ℝ} {s : ℕ → ℝ}
    (hp : p.Valid 0 Nk L ω ν E B f κ₁ m s δ₀ Mp Dp σ)
    {a : AtlasData p} {gain : ℝ} {Mf Df : ℕ} {α e : ℝ}
    {H : Fin W → Set Incidence}
    (ha : a.Valid Nk L ω ν E B m s gain Mf Df 2 α e H)

include hp ha in
/-- Every genuine counted class/deep-packet intersection maps to the SAME root graph on
which the original deep test has value at most three original slack thicknesses. -/
theorem actual_old_test_fit_at_class_root (hNk : 0 < Nk)
    (v : Fin a.n) (b : Fin p.C) (hworld : p.world (a.original v) = p.world b)
    (hB : 0 < B (p.world b)) (z : Incidence)
    (hzv : z ∈ a.counted v) (hzb : z ∈ p.counted b)
    {width : ℝ} (hw : 0 < width) (g : ℤ) (hcode : a.interceptCode v width z.1 = g)
    (hsmall : 4 * (Nk ^ α) ^ 3 *
      (Nk ^ α * delta Nk (p.r a.level + e *
        (Real.log ((2 : ℝ) ^ p.T a.level) / Real.log Nk)) + width / 2) ≤ delta Nk (p.r a.level))
    (hgap : 2 * Nk ^ α * (Nk ^ α * delta Nk (p.r a.level + e *
      (Real.log ((2 : ℝ) ^ p.T a.level) / Real.log Nk)) + width / 2) ≤
        delta Nk (p.r (p.lev b))) :
    |eval (a.classRootPoint v width g
      (decide (0 ≤ eval (point z.1 z.2) (pderiv (3 : Fin 4) (p.test (a.original v)))))
      (point z.1 z.2)) (p.test b)| ≤ 3 * p.κ * delta Nk (p.r (p.lev b)) := by
  let ε := Nk ^ α * delta Nk (p.r a.level + e *
    (Real.log ((2 : ℝ) ^ p.T a.level) / Real.log Nk)) + width / 2
  let x := point z.1 z.2
  let w := realRootGraph (a.groupResidual v width g)
    (decide (0 ≤ eval x (pderiv (3 : Fin 4) (p.test (a.original v))))) (Fin.init x)
  have hκ : 0 < p.κ := zero_lt_one.trans_le hp.one_le_slack
  have hslack : 0 < Nk ^ α := Real.rpow_pos_of_pos hNk α
  have hδ : 0 < delta Nk (p.r (p.lev b)) := Submission.Lib.K4XInterface.gδ_pos _ _
  have hδfit : 0 < delta Nk (p.r a.level + e *
    (Real.log ((2 : ℝ) ^ p.T a.level) / Real.log Nk)) := Submission.Lib.K4XInterface.gδ_pos _ _
  have hε : 0 ≤ ε := by dsimp [ε]; positivity
  have hBv : 0 < B (p.world (a.original v)) := by rwa [hworld]
  have hdist := ha.counted_near_classRootGraph hNk v hBv z hzv hw g hcode hsmall
  change |w - x 3| ≤ 2 * Nk ^ α * ε / B (p.world (a.original v)) at hdist
  rw [hworld] at hdist
  have hfit : |B (p.world b) * x 3 - B (p.world b) * w| ≤ 2 * Nk ^ α * ε := by
    rw [← mul_sub, abs_mul, abs_of_pos hB, abs_sub_comm]
    exact (mul_le_mul_of_nonneg_left hdist hB.le).trans_eq (by field_simp)
  have hs := hp.counted_support b z hzb
  have hwhole := ((hp.chart b).2.2.2.2.2.2.2.2.2.1 z.1 hs.2.1).2.2 z.2 hs.2.2.1
  have herr := Submission.Lib.K4PotentialGroupSources.HiddenError.hidden_replacement_error
    (p.test b) (hp.chart b).2.2.2.2.1 z (B (p.world b) * w)
    hκ.le hB hδ (by positivity : 0 ≤ 2 * Nk ^ α * ε) hgap hfit hwhole.2.2.1 hwhole.2.2.2
  have hwdiv : B (p.world b) * w / B (p.world b) = w := mul_div_cancel_left₀ _ hB.ne'
  rw [hwdiv] at herr
  change |eval x (p.test b) - eval (Function.update x 3 w) (p.test b)| ≤
    2 * p.κ * (2 * Nk ^ α * ε) at herr
  have hval : |eval x (p.test b)| ≤ p.κ * delta Nk (p.r (p.lev b)) := hwhole.2.1
  change |eval (Function.update x 3 w) (p.test b)| ≤ _
  calc
    _ = |(eval (Function.update x 3 w) (p.test b) - eval x (p.test b)) + eval x (p.test b)| := by
      congr 1
      ring
    _ ≤ |eval (Function.update x 3 w) (p.test b) - eval x (p.test b)| + |eval x (p.test b)| :=
      abs_add_le _ _
    _ ≤ 2 * p.κ * (2 * Nk ^ α * ε) + p.κ * delta Nk (p.r (p.lev b)) := by
      rw [abs_sub_comm]
      exact add_le_add herr hval
    _ ≤ _ := by
      have hh := mul_le_mul_of_nonneg_left hgap hκ.le
      change p.κ * (2 * Nk ^ α * ε) ≤ p.κ * delta Nk (p.r (p.lev b)) at hh
      nlinarith only [hh]

end Actual

end

end Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource
