/- Adapted from this LOT tree, o289, branch x1048, commit d19f4f04.
Source: Submission/Obl/k4_profile_adapted_potential_completion/Quadratic/OriginalSupportGeometry.lean.
Concrete original-law construction; earlier same-tree provenance retained below. -/
/- Adapted from this LOT tree, o283, branch x1015, commit 2dc55c9aa24de2b53dd248fb781998584b975e84.
   Source: Submission/Obl/k4_quadratic_original_reference_completion/OriginalSupportGeometry.lean.
   Concrete original-law construction; no completion end theorem is used. -/
import Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource.OriginalJointSupport
import Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource.Support.FrameLines
import Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource.InterceptBounds

/-! The actual affine base and potential used in original packet filling. -/

namespace Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource

open MeasureTheory Set MvPolynomial
open Submission.Lib.K4OriginalGeometricReference.PhysicalGraphCells
open Submission.Lib.K4XInterface

noncomputable section

/-- Undo the physical-time base frame, without changing the hidden scale. -/
def originalSupportUnbase {W : ℕ} (p : OriginalPath W) (b : Fin p.C)
    (z : Fin 3 → ℝ) : Fin 3 → ℝ :=
  let y := p.center b+z 0 • p.velocity b+(2:ℝ)^p.T (p.lev b) •
    Matrix.toEuclideanLin (p.frame b) (WithLp.toLp 2 ![z 1,z 2])
  ![z 0,y 0,y 1]

theorem originalSupportUnbase_base {W : ℕ} (p : OriginalPath W) (b : Fin p.C)
    (hQ : (p.frame b).det ≠ 0) (z : Incidence) :
    originalSupportUnbase p b (originalSupportBase p b z) = point z.1 z.2 ∘ Fin.castSucc := by
  have hT : (2:ℝ)^p.T (p.lev b) ≠ 0 := by positivity
  have he := Support.gy_eq_frame hQ (p.center b) (p.velocity b) z.1 z.2
  have hvec : WithLp.toLp 2
      ![((2:ℝ)^p.T (p.lev b))⁻¹ *
        Submission.Obl.k4_clean_cover_graph_atlas.zc (p.frame b) (p.center b) (p.velocity b) z.1 z.2 0,
        ((2:ℝ)^p.T (p.lev b))⁻¹ *
        Submission.Obl.k4_clean_cover_graph_atlas.zc (p.frame b) (p.center b) (p.velocity b) z.1 z.2 1] =
      ((2:ℝ)^p.T (p.lev b))⁻¹ •
        Submission.Obl.k4_clean_cover_graph_atlas.zc (p.frame b) (p.center b) (p.velocity b) z.1 z.2 := by
    ext i
    fin_cases i <;> simp
  rw [originalSupportBase,Support.affineBase_frame]
  dsimp only [originalSupportUnbase]
  simp only [Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,
    Matrix.head_cons,Matrix.tail_cons]
  rw [hvec,map_smul,smul_smul,mul_inv_cancel₀ hT,one_smul,← he]
  funext i
  fin_cases i <;> rfl

/-- The potential is pulled back through the SAME affine base as the
joint support, so its own-intercept fit is unchanged. -/
def originalSupportPotential {W : ℕ} (p : OriginalPath W) (b : Fin p.C)
    (P : MvPolynomial (Fin 3) ℝ) (z : Fin 3 → ℝ) : ℝ :=
  eval (originalSupportUnbase p b z) P

theorem originalSupportPotential_base {W : ℕ} (p : OriginalPath W) (b : Fin p.C)
    (hQ : (p.frame b).det ≠ 0) (P : MvPolynomial (Fin 3) ℝ) (z : Incidence) :
    originalSupportPotential p b P (originalSupportBase p b z) =
      eval (point z.1 z.2 ∘ Fin.castSucc) P := by
  rw [originalSupportPotential,originalSupportUnbase_base p b hQ]

section Actual
variable {W m Mp Dp : ℕ} {p : OriginalPath W} {Nk L κ₁ δ₀ σp : ℝ}
    {ω : Fin W → ℝ} {ν : Fin W → Measure Trajectory}
    {E : Fin W → Set Incidence} {B : Fin W → ℝ} {f : ℝ → ℝ} {s : ℕ → ℝ}
    (hp : p.Valid 0 Nk L ω ν E B f κ₁ m s δ₀ Mp Dp σp)

theorem originalSupportVelocity_eq (b : Fin p.C) (l : Trajectory) :
    Support.frameVelocity (p.T (p.lev b)) (p.velocity b) (p.frame b) l =
      nativePlanarVelocity p b l := by
  ext i
  fin_cases i <;>
    simp [Support.frameVelocity,nativePlanarVelocity,originalFrame,
      Submission.Lib.K4ChartLifting.Frame.normTraj,
      Submission.Lib.K4ChartLifting.Frame.normCoeff,
      originalClockLength,Submission.Lib.K4ChartLifting.velocity,gv,
      Matrix.toLpLin_apply,Matrix.vecHead,Matrix.vecTail]

include hp in
theorem originalSupportVelocity_bound (b : Fin p.C) (l : Trajectory)
    (hl : l ∈ p.assigned b) :
    ‖Support.frameVelocity (p.T (p.lev b)) (p.velocity b) (p.frame b) l‖ ≤ 2*p.κ := by
  rw [originalSupportVelocity_eq]
  exact nativePlanarVelocity_bound hp b l hl

include hp in
/-- The physical-time affine intercept is bounded on the full original
assignment, using its whole-block chart and native speed bound. -/
theorem originalSupportIntercept_bound (b : Fin p.C) (l : Trajectory)
    (hl : l ∈ p.assigned b) :
    ‖Support.frameIntercept (p.T (p.lev b)) (p.center b) (p.velocity b) (p.frame b) l‖ ≤
      3*p.κ := by
  let t₀ := originalClockStart p b
  let h := originalClockLength p b
  let Z := Submission.Obl.k4_clean_cover_graph_atlas.zc (p.frame b) (p.center b) (p.velocity b) l t₀
  let V := Support.frameVelocity (p.T (p.lev b)) (p.velocity b) (p.frame b) l
  let emb : Plane → Base := fun w => WithLp.toLp 2 ![0,w 0,w 1]
  have hemb (w : Plane) : ‖emb w‖ = ‖w‖ := by
    simp [emb,EuclideanSpace.norm_eq,Fin.sum_univ_succ,Fin.sum_univ_two]
  have ht : 0 ≤ t₀ ∧ t₀ ≤ 1 := by
    dsimp only [t₀,originalClockStart]
    exact ⟨by positivity,(div_le_one (by positivity)).mpr (by
      exact_mod_cast (hp.label_bin b).le)⟩
  have hh : 0 ≤ h ∧ h ≤ 1 := by
    dsimp only [h,originalClockLength]
    exact ⟨by positivity,inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))⟩
  have hZ : ‖Z‖ ≤ p.κ := by
    exact (((hp.chart b).2.2.2.2.2.2.2.2.2.1 l hl).2.2 t₀ ⟨le_rfl,by
      dsimp only [t₀,originalClockStart]
      exact div_le_div_of_nonneg_right (by linarith) (by positivity)⟩).1
  have hV : ‖V‖ ≤ 2*p.κ := originalSupportVelocity_bound hp b l hl
  have heq : Support.frameIntercept (p.T (p.lev b)) (p.center b) (p.velocity b) (p.frame b) l =
      emb (h • Z-t₀ • V) := by
    have hz := Support.zc_eq_add (p.frame b) (p.center b) (p.velocity b) l t₀
    ext i
    fin_cases i <;>
      simp [Support.frameIntercept,emb,h,Z,V,Support.frameVelocity,hz,originalClockLength] <;> ring
  rw [heq,hemb]
  calc
    _ ≤ ‖h • Z‖+‖t₀ • V‖ := norm_sub_le _ _
    _ = h*‖Z‖+t₀*‖V‖ := by rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,
      abs_of_nonneg hh.1,abs_of_nonneg ht.1]
    _ ≤ 3*p.κ := by
      have hκ : 0 ≤ p.κ := (zero_lt_one.trans_le hp.one_le_slack).le
      nlinarith [mul_le_mul hZ hh.2 hh.1 hκ,mul_le_mul hV ht.2 ht.1 (by positivity : 0 ≤ 2*p.κ)]

include hp in
/-- Resolving a large potential coefficient only requires a finer base
mesh. It changes neither the joint-support volume nor a group floor. -/
theorem originalSupportPotential_cell_bound (hN : 1 ≤ Nk) (b : Fin p.C)
    (P : MvPolynomial (Fin 3) ℝ) {bm width : ℝ} (hbm : 0 < bm)
    (hsmall : bm*(Nk^Mp+2*p.κ+1) ≤ 1)
    (hpot : Submission.Lib.K4ChartLifting.coeffL1 P*(1+2*Nk^Mp)^P.totalDegree *
      (bm*(Nk^Mp+2*p.κ+1)) ≤ width)
    {z z' : Incidence} (hz : z ∈ p.counted b) (hz' : z' ∈ p.counted b)
    (hcell : baseCode bm (originalSupportBase p b z) =
      baseCode bm (originalSupportBase p b z')) :
    |originalSupportPotential p b P (originalSupportBase p b z)-
      originalSupportPotential p b P (originalSupportBase p b z')| ≤ width := by
  have hNk : 0 < Nk := zero_lt_one.trans_le hN
  have hκ : 0 < p.κ := zero_lt_one.trans_le hp.one_le_slack
  have hc := hp.chart b
  have hcoord := (hc.2.2.2.2.2.2.2.2.2.1 z'.1 (hp.counted_support b z' hz').2.1).2.1
  have ht := (hp.counted_support b z' hz').2.2.1
  have htunit := Support.block_unit (hp.label_bin b) ht
  have hpoint := Support.graphPoint_bound (one_le_pow₀ hN) hcoord htunit.1 htunit.2
  have hu : ‖p.velocity b‖ ≤ Nk^Mp := (le_add_of_nonneg_left (norm_nonneg _)).trans hc.2.1
  have hphys := Support.physical_close_of_code hc.1 hc.2.2.2.1 hu hbm hcell
  rw [originalSupportPotential_base p b hc.1,originalSupportPotential_base p b hc.1]
  apply (Submission.Lib.K4ContactTransfer.abs_eval_sub_le P
    (point z.1 z.2 ∘ Fin.castSucc) (point z'.1 z'.2 ∘ Fin.castSucc)
    (by positivity : 0 ≤ 2*Nk^Mp)
    (fun i => hpoint i.castSucc) (by positivity) hsmall hphys).trans hpot

end Actual

end

end Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource
