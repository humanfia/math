-- Adapted from this LOT tree, o058/x0145 at 68539d0, QuadraticDifference.lean.
import Submission.Obl.Weinstein__perturbedRampUpperLimit.ReferenceFlow.CylinderOperator

/-! # Lipschitz regularity in the graph norm for bounded quadratic flows -/

noncomputable section
namespace Submission.Obl.Weinstein__perturbedRampUpperLimit.ReferenceFlow.CylinderEstimate

open Function Set Filter Real
open scoped Topology NNReal

variable {X Y W : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- Polarization of the quadratic term at the ends of a time increment. -/
def translatedCoefficient (B : W →L[ℝ] W →L[ℝ] Y) (w : ℝ → W) (h t : ℝ) : W →L[ℝ] Y :=
  B.flip (w (t+h)) + B (w t)

theorem coefficient_bound (B : W →L[ℝ] W →L[ℝ] Y) {w : ℝ → W} {a : ℝ}
    (hw : QuarterBound w a) (h : ℝ) :
    QuarterBound (translatedCoefficient B w h) (‖B.flip‖*a+‖B‖*a) :=
  ((hw.shift h).map B.flip).add (hw.map B)

theorem quadratic_difference (B : W →L[ℝ] W →L[ℝ] Y) (w : ℝ → W) (h t : ℝ) :
    difference h (fun u => B (w u) (w u)) t = translatedCoefficient B w h t (difference h w t) := by
  simp only [difference,translatedCoefficient,add_apply,ContinuousLinearMap.flip_apply,
    map_smul,map_sub,smul_add,smul_sub]
  abel

theorem Solves.quadratic_difference {J T : X →L[ℝ] Y} (L : X →L[ℝ] W) (B : W →L[ℝ] W →L[ℝ] Y)
    {x : ℝ → X} {p : ℝ → Y} (flow : Solves J T x (fun t => B (L (x t)) (L (x t))+p t))
    (h : ℝ) : Solves J T (difference h x) (fun t =>
      translatedCoefficient B (fun s => L (x s)) h t (L (difference h x t)) + difference h p t) := by
  intro t
  dsimp only
  rw [map_difference L h x t]
  simpa only [difference_add,CylinderEstimate.quadratic_difference] using flow.diff h t

theorem quadratic_source_bound (L : X →L[ℝ] W) (B : W →L[ℝ] W →L[ℝ] Y) {x : ℝ → X} {p : ℝ → Y}
    {R P : ℝ} (xr : ∀ t, ‖x t‖ ≤ R) (pm : ∀ t, ‖p t‖ ≤ P) (t : ℝ) :
    ‖B (L (x t)) (L (x t))+p t‖ ≤ ‖B‖*(‖L‖*R)^2+P := by
  have hr := (norm_nonneg _).trans (xr t)
  have low := (L.le_opNorm (x t)).trans (mul_le_mul_of_nonneg_left (xr t) (norm_nonneg _))
  have hB := (B.le_opNorm _).trans (mul_le_mul_of_nonneg_left low (norm_nonneg _))
  have est := ((B (L (x t))).le_opNorm _).trans (mul_le_mul hB low (norm_nonneg _) (by positivity))
  exact (norm_add_le _ _).trans (add_le_add (est.trans_eq (by ring)) (pm t))

theorem CylinderOperator.quadratic_lipschitz [CompleteSpace Y] {J T : X →L[ℝ] Y}
    (op : CylinderOperator J T) (L : X →L[ℝ] W) (B : W →L[ℝ] W →L[ℝ] Y) {C : ℝ} (hC : 0 ≤ C)
    (interp : ∀ z, ‖L z‖^4 ≤ C*‖J z‖*‖z‖^3) {x : ℝ → X} {p p' : ℝ → Y} {R P G : ℝ}
    (cx : Continuous x) (xr : ∀ t, ‖x t‖ ≤ R) (pm : ∀ t, ‖p t‖ ≤ P)
    (pd : ∀ t, HasDerivAt p (p' t) t) (pg : QuarterBound p' G)
    (flow : Solves J T x (fun t => B (L (x t)) (L (x t))+p t)) :
    ∃ k : ℝ≥0, LipschitzWith k x := by
  let M := ‖B‖*(‖L‖*R)^2+P
  have fm := quadratic_source_bound L B xr pm
  have hR := (norm_nonneg _).trans (xr 0)
  obtain ⟨a,get⟩ := quarter_on_graph J L (M := M) hC hR interp
  have low := get x _ cx xr fm (op.control flow)
  have coeff (h : ℝ) := coefficient_bound B low h
  obtain ⟨E,hE,bound⟩ := op.linear L hC (coeff 0).nonneg interp
  let u := (R+M).toNNReal
  have hj : LipschitzWith u (fun t => J (x t)) := (op.control flow).lipschitz xr fm
  have hn : 0 ≤ E*((u:ℝ)+G) := mul_nonneg (by linarith) (add_nonneg u.coe_nonneg pg.nonneg)
  refine ⟨⟨_,hn⟩,lipschitz_of_difference_bound hn (fun h hh => ?_)⟩
  apply bound (difference h x) (translatedCoefficient B (fun s => L (x s)) h) (difference h p)
    (difference_continuous cx h) _ _ (coeff h) (pg.of_derivative_difference pd hh) (flow.quadratic_difference L B h)
  · refine ⟨|h⁻¹| * (2*R),fun t => ?_⟩
    rw [difference,norm_smul,Real.norm_eq_abs]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    linarith only [norm_sub_le (x (t+h)) (x t),xr (t+h),xr t]
  · intro t
    rw [map_difference]
    exact difference_bound_of_lip hj hh t

end Submission.Obl.Weinstein__perturbedRampUpperLimit.ReferenceFlow.CylinderEstimate
