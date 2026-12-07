import Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource.RulingTangents
import Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource.InterceptBounds
import Submission.Obl.k4_profile_adapted_quadratic_completion.QuadraticRuling.Secant

namespace Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource
open MeasureTheory Set MvPolynomial
open Submission.Obl.k4_profile_adapted_quadratic_completion.QuadraticRuling
open Submission.Lib.K4ScalarCoreTools.Finalization
noncomputable section

section Actual
variable {W : ℕ} {p : OriginalPath W} {a : AtlasData p}
    {Nk L : ℝ} {ω : Fin W → ℝ} {ν : Fin W → Measure Trajectory}
    {E : Fin W → Set Incidence} {B : Fin W → ℝ}
    {m : ℕ} {s : ℕ → ℝ} {gain : ℝ} {Mf Df : ℕ} {α e : ℝ}
    {H : Fin W → Set Incidence}
    (ha : a.Valid Nk L ω ν E B m s gain Mf Df 2 α e H)

include ha in
/-- Every actual counted point lies in the scalar band of its ORIGINAL
line intercept. This is the input atlas fit, not a selected-group fit. -/
theorem AtlasData.Valid.ruling_residual_counted_fit (v : Fin a.n)
    (z : Incidence) (hz : z ∈ a.counted v) :
    |eval (point z.1 z.2) (a.rulingResidual v)-a.ownIntercept v z.1| ≤
      Nk^α*delta Nk (p.r a.level+e*(Real.log ((2:ℝ)^p.T a.level)/Real.log Nk)) := by
  have hc := (ha.2.2.2.2.2.2.2.2.1 v).2.1
  have hs := hc.2.2.2.2.2.2.2.2.2.2.1 z hz
  have h := ha.quadratic_own_fit v z.1 hs.2.1 z.2 hs.2.2.1
  simpa only [AtlasData.rulingResidual,eval_residualTest,sub_zero] using h

include ha in
/-- Two real points in the same actual intercept bin have nearby residual
values, even when their native visible base points are different. -/
theorem AtlasData.Valid.ruling_group_value_close (v : Fin a.n)
    (z z' : Incidence) (hz : z ∈ a.counted v) (hz' : z' ∈ a.counted v)
    {width : ℝ} (hw : 0 < width)
    (hcode : a.interceptCode v width z.1 = a.interceptCode v width z'.1) :
    |eval (point z'.1 z'.2) (a.rulingResidual v)-eval (point z.1 z.2) (a.rulingResidual v)| ≤
      2*(Nk^α*delta Nk (p.r a.level+e*(Real.log ((2:ℝ)^p.T a.level)/Real.log Nk)))+width := by
  let c := interceptCenter width (a.interceptCode v width z.1)
  have hc : |c-a.ownIntercept v z.1| ≤ width/2 :=
    interceptCenter_sub_bound hw _ rfl
  have hc' : |c-a.ownIntercept v z'.1| ≤ width/2 :=
    interceptCenter_sub_bound hw _ hcode.symm
  have h₁ := ha.ruling_residual_counted_fit v z hz
  have h₂ := ha.ruling_residual_counted_fit v z' hz'
  have h₃ : |a.ownIntercept v z'.1-a.ownIntercept v z.1| ≤ width := by
    calc
      _ = |(a.ownIntercept v z'.1-c)+(c-a.ownIntercept v z.1)| := by congr 1; ring
      _ ≤ |a.ownIntercept v z'.1-c|+|c-a.ownIntercept v z.1| := abs_add_le _ _
      _ ≤ _ := by rw [abs_sub_comm (a.ownIntercept v z'.1) c]; linarith
  calc
    _ = |(eval (point z'.1 z'.2) (a.rulingResidual v)-a.ownIntercept v z'.1)+
        (a.ownIntercept v z'.1-a.ownIntercept v z.1)+
        (a.ownIntercept v z.1-eval (point z.1 z.2) (a.rulingResidual v))| := by congr 1; ring
    _ ≤ (|eval (point z'.1 z'.2) (a.rulingResidual v)-a.ownIntercept v z'.1|+
        |a.ownIntercept v z'.1-a.ownIntercept v z.1|)+
        |a.ownIntercept v z.1-eval (point z.1 z.2) (a.rulingResidual v)| :=
      (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    _ ≤ _ := by rw [abs_sub_comm (a.ownIntercept v z.1) _]; linarith

include ha in
/-- The two derivative-sign branches manufacture actual hidden-point
proximity inside one original group. No prescribed roots are supplied. -/
theorem AtlasData.Valid.ruling_group_hidden_close (hNk : 0 < Nk)
    (v : Fin a.n) (hB : 0 < B (p.world (a.original v)))
    (z z' : Incidence) (hz : z ∈ a.counted v) (hz' : z' ∈ a.counted v)
    {width G δ : ℝ} (hw : 0 < width) (hG : 0 ≤ G) (hδ : 0 ≤ δ)
    (hcode : a.interceptCode v width z.1 = a.interceptCode v width z'.1)
    (hbase : ∀ i : Fin 3, |point z'.1 z'.2 i.castSucc-point z.1 z.2 i.castSucc| ≤ δ)
    (hg : ∀ i : Fin 3, |tangentCoefficient (a.rulingResidual v) (point z.1 z.2) i.castSucc| ≤ G)
    (hg' : ∀ i : Fin 3, |tangentCoefficient (a.rulingResidual v) (point z'.1 z'.2) i.castSucc| ≤ G)
    (hbranch : (0 ≤ tangentCoefficient (a.rulingResidual v) (point z.1 z.2) 3 ∧
        0 ≤ tangentCoefficient (a.rulingResidual v) (point z'.1 z'.2) 3) ∨
      (tangentCoefficient (a.rulingResidual v) (point z.1 z.2) 3 ≤ 0 ∧
        tangentCoefficient (a.rulingResidual v) (point z'.1 z'.2) 3 ≤ 0)) :
    |point z'.1 z'.2 3-point z.1 z.2 3| ≤
      (2*(Nk^α*delta Nk (p.r a.level+e*(Real.log ((2:ℝ)^p.T a.level)/Real.log Nk)))+
        width+6*G*δ)/(2*(B (p.world (a.original v))/(2*Nk^α))) := by
  let b := B (p.world (a.original v))/(2*Nk^α)
  have hb : 0 < b := by dsimp [b]; positivity
  have hf := ha.ruling_hidden_tangent_floor hNk v z hz
  have hf' := ha.ruling_hidden_tangent_floor hNk v z' hz'
  have hsign : (b ≤ tangentCoefficient (a.rulingResidual v) (point z.1 z.2) 3 ∧
      b ≤ tangentCoefficient (a.rulingResidual v) (point z'.1 z'.2) 3) ∨
      (tangentCoefficient (a.rulingResidual v) (point z.1 z.2) 3 ≤ -b ∧
      tangentCoefficient (a.rulingResidual v) (point z'.1 z'.2) 3 ≤ -b) := by
    rcases hbranch with h | h
    · left
      rw [abs_of_nonneg h.1] at hf
      rw [abs_of_nonneg h.2] at hf'
      exact ⟨hf,hf'⟩
    · right
      rw [abs_of_nonpos h.1] at hf
      rw [abs_of_nonpos h.2] at hf'
      exact ⟨by linarith,by linarith⟩
  have hval := ha.ruling_group_value_close v z z' hz hz' hw hcode
  exact same_branch_hidden_close (a.rulingResidual v) (ha.rulingResidual_degree v)
    (point z.1 z.2) (point z'.1 z'.2) hb hG ((abs_nonneg _).trans hval) hδ
    hbase hg hg' hsign hval

end Actual
end
end Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource
