import Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource.RulingGroups
import Submission.Obl.k4_profile_adapted_quadratic_completion.QuadraticRuling.RealRoots

/-!
# Fixed root graphs for the actual original intercept classes

The atlas supplies the true value fit, hidden derivative floor and hidden curvature ceiling.
Consequently the smallness condition involves only the original class precision and slack,
not its raw polynomial coefficient budget. The two root graphs are fixed before selecting
any counted point or any deep original packet.
-/

namespace Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource

open MeasureTheory Set MvPolynomial
open Submission.Obl.k4_profile_adapted_quadratic_completion.QuadraticRuling
open Submission.Lib.K4ScalarCoreTools.Finalization

noncomputable section

def AtlasData.groupResidual {W : ℕ} {p : OriginalPath W} (a : AtlasData p)
    (v : Fin a.n) (width : ℝ) (g : ℤ) : Poly :=
  residualTest (p.test (a.original v)) (a.potential v) (interceptCenter width g)

def AtlasData.classRootGraph {W : ℕ} {p : OriginalPath W} (a : AtlasData p)
    (v : Fin a.n) (width : ℝ) (g : ℤ) (positive : Bool) (x : Base) : ℝ :=
  realRootGraph (a.groupResidual v width g) positive (fun i : Fin 3 => x i)

theorem AtlasData.measurable_classRootGraph {W : ℕ} {p : OriginalPath W} (a : AtlasData p)
    (v : Fin a.n) (width : ℝ) (g : ℤ) (positive : Bool) :
    Measurable (a.classRootGraph v width g positive) :=
  (measurable_realRootGraph _ _).comp (by fun_prop)

section Actual

variable {W : ℕ} {p : OriginalPath W} {a : AtlasData p}
    {Nk L : ℝ} {ω : Fin W → ℝ} {ν : Fin W → Measure Trajectory}
    {E : Fin W → Set Incidence} {B : Fin W → ℝ}
    {m : ℕ} {s : ℕ → ℝ} {gain : ℝ} {Mf Df : ℕ} {α e : ℝ}
    {H : Fin W → Set Incidence}
    (ha : a.Valid Nk L ω ν E B m s gain Mf Df 2 α e H)

include ha in
theorem AtlasData.Valid.groupResidual_degree (v : Fin a.n) (width : ℝ) (g : ℤ) :
    (a.groupResidual v width g).totalDegree ≤ 2 := by
  have hc := (ha.2.2.2.2.2.2.2.2.1 v).2
  exact residualTest_degree hc.1.2.2.2.2.1 hc.2.2.2.2.2.1 _

include ha in
/-- Actual counted points are in the band of their globally fixed class polynomial. -/
theorem AtlasData.Valid.groupResidual_counted_fit (v : Fin a.n) (z : Incidence)
    (hz : z ∈ a.counted v) {width : ℝ} (hw : 0 < width) (g : ℤ)
    (hcode : a.interceptCode v width z.1 = g) :
    |eval (point z.1 z.2) (a.groupResidual v width g)| ≤
      Nk ^ α * delta Nk (p.r a.level + e *
        (Real.log ((2 : ℝ) ^ p.T a.level) / Real.log Nk)) + width / 2 := by
  have hf := ha.ruling_residual_counted_fit v z hz
  have hc : |interceptCenter width g - a.ownIntercept v z.1| ≤ width / 2 :=
    interceptCenter_sub_bound hw _ hcode
  have he : eval (point z.1 z.2) (a.groupResidual v width g) =
      eval (point z.1 z.2) (a.rulingResidual v) - interceptCenter width g := by
    simp only [AtlasData.groupResidual, AtlasData.rulingResidual, eval_residualTest, sub_zero]
  rw [he]
  exact (abs_sub_le _ (a.ownIntercept v z.1) _).trans
    (add_le_add hf (by simpa only [abs_sub_comm] using hc))

/-- The class potential and intercept do not change either original hidden derivative. -/
theorem AtlasData.groupResidual_hidden_derivative (v : Fin a.n) (width : ℝ) (g : ℤ) :
    pderiv (3 : Fin 4) (a.groupResidual v width g) = pderiv 3 (p.test (a.original v)) :=
  Submission.Lib.K4ContactNormalization.pderiv_baseCalibratedTest _ _

include ha in
/-- The scalar precision budget manufactures a common measurable root graph at each ACTUAL
class point. The error and smallness condition are independent of `Mf`. -/
theorem AtlasData.Valid.counted_near_classRootGraph (hNk : 0 < Nk)
    (v : Fin a.n) (hB : 0 < B (p.world (a.original v))) (z : Incidence)
    (hz : z ∈ a.counted v) {width : ℝ} (hw : 0 < width) (g : ℤ)
    (hcode : a.interceptCode v width z.1 = g)
    (hsmall : 4 * (Nk ^ α) ^ 3 *
      (Nk ^ α * delta Nk (p.r a.level + e *
        (Real.log ((2 : ℝ) ^ p.T a.level) / Real.log Nk)) + width / 2) ≤ delta Nk (p.r a.level)) :
    |a.classRootGraph v width g
        (decide (0 ≤ eval (point z.1 z.2) (pderiv (3 : Fin 4) (p.test (a.original v)))))
        (WithLp.toLp 2 (fun i : Fin 3 => point z.1 z.2 i.castSucc)) - point z.1 z.2 3| ≤
      2 * Nk ^ α * (Nk ^ α * delta Nk (p.r a.level + e *
        (Real.log ((2 : ℝ) ^ p.T a.level) / Real.log Nk)) + width / 2) /
          B (p.world (a.original v)) := by
  let ε := Nk ^ α * delta Nk (p.r a.level + e *
    (Real.log ((2 : ℝ) ^ p.T a.level) / Real.log Nk)) + width / 2
  let b := B (p.world (a.original v)) / Nk ^ α
  let A := Nk ^ α * B (p.world (a.original v)) ^ 2 / delta Nk (p.r a.level)
  have hslack : 0 < Nk ^ α := Real.rpow_pos_of_pos hNk α
  have hδ : 0 < delta Nk (p.r a.level) := Submission.Lib.K4XInterface.gδ_pos _ _
  have hδfit : 0 < delta Nk (p.r a.level + e *
      (Real.log ((2 : ℝ) ^ p.T a.level) / Real.log Nk)) := Submission.Lib.K4XInterface.gδ_pos _ _
  have hε : 0 ≤ ε := by dsimp [ε]; positivity
  have hb : 0 < b := div_pos hB hslack
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hc := (ha.2.2.2.2.2.2.2.2.1 v).2.1
  have hs := hc.2.2.2.2.2.2.2.2.2.2.1 z hz
  have hwhole := (hc.2.2.2.2.2.2.2.2.2.1 z.1 hs.2.1).2.2 z.2 hs.2.2.1
  have hd₁ := AtlasData.groupResidual_hidden_derivative (a := a) v width g
  have hd₂ : pderiv (3 : Fin 4) (pderiv (3 : Fin 4) (a.groupResidual v width g)) =
      pderiv 3 (pderiv 3 (p.test (a.original v))) := by rw [hd₁]
  have hfloor : b ≤ |eval (point z.1 z.2) (pderiv (3 : Fin 4) (a.groupResidual v width g))| := by
    rw [hd₁]
    exact hs.2.2.2
  have hcurv : |eval (point z.1 z.2)
      (pderiv (3 : Fin 4) (pderiv (3 : Fin 4) (a.groupResidual v width g)))| ≤ A := by
    rw [hd₂]
    exact hwhole.2.2.2
  have hsmall' : 4 * A * ε ≤ b ^ 2 := by
    have hfactor : 4 * (Nk ^ α) ^ 3 * ε / delta Nk (p.r a.level) ≤ 1 :=
      (div_le_one hδ).mpr hsmall
    calc
      _ = (4 * (Nk ^ α) ^ 3 * ε / delta Nk (p.r a.level)) * b ^ 2 := by
        dsimp [A, b]
        field_simp [hslack.ne', hδ.ne', hB.ne'] <;> ring
      _ ≤ 1 * b ^ 2 := mul_le_mul_of_nonneg_right hfactor (sq_nonneg _)
      _ = _ := one_mul _
  have h := realRootGraph_close_of_bounds (a.groupResidual v width g)
    (ha.groupResidual_degree v width g) (point z.1 z.2) hb hε hA
    (ha.groupResidual_counted_fit v z hz hw g hcode) hfloor hcurv hsmall'
  rw [hd₁] at h
  apply h.trans_eq
  dsimp [b, ε]
  field_simp [hslack.ne', hB.ne'] <;> ring

end Actual

end

end Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource
