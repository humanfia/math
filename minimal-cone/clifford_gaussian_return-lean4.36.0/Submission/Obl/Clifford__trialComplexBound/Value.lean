-- Adapted from o046, x0120 c95f367, Clifford__stripDescent/Complex/Value.lean.
import Submission.Obl.Clifford__trialComplexBound.Tube
import Submission.Obl.Clifford__trialComplexBound.Jet
import Submission.Obl.Clifford__trialComplexBound.Arithmetic

/-! ## Analytic continuation of the cleared expression -/
open Submission.Lib.CliffordAngular.Angular Submission.Lib.CliffordEllipse.Ellipse
open scoped ContDiff
open Submission.Obl.Clifford__trialGrowth
set_option autoImplicit false
noncomputable section
namespace Submission.Obl.Clifford__trialComplexBound.ExtensionBound

def oneS : Plane := (1,0)
def oneY : Plane := (0,1)

def value (G : Space → ℂ) (p : Space) :=
  evaluate 1 (5/32) (3/2) p.1 p.2 (G p) (dir oneS G p) (dir oneY G p)
    (dir oneS (dir oneS G) p)
    (dir oneY (dir oneS G) p + dir oneS (dir oneY G) p)
    (dir oneY (dir oneY G) p) (1-p.1)

variable {G : Space → ℂ} {u : Function2}

theorem value_le (hG : ContDiff ℂ ∞ G) (hb : ∀ z ∈ tube (7/20), ‖G z‖ ≤ 32)
    {p : Space} (hp : p ∈ core) : ‖value G p‖ ≤ 10^29 := by
  obtain ⟨hs,hy,hw⟩ := positions hp
  obtain ⟨hu,h1,h2⟩ := cauchy_bounds hp hG hb
  have vs : ‖oneS‖ ≤ 1 := by simp [oneS,Prod.norm_def]
  have vy : ‖oneY‖ ≤ 1 := by simp [oneY,Prod.norm_def]
  refine absolute _ _ _ _ _ _ _ _ hs hy hw hu ((dir_le vs).trans h1) ((dir_le vy).trans h1)
    ((dir2_le hG vs vs).trans h2) ?_ ((dir2_le hG vy vy).trans h2)
  exact (norm_add_le _ _).trans ((add_le_add ((dir2_le hG vy vs).trans h2)
    ((dir2_le hG vs vy).trans h2)).trans (by norm_num))

structure Entire where
  run : Space → ℂ
  smooth : Differentiable ℂ run

namespace Entire
scoped instance : Add Entire :=
  ⟨fun a b => ⟨fun p => a.run p+b.run p,a.smooth.fun_add b.smooth⟩⟩
scoped instance : Sub Entire :=
  ⟨fun a b => ⟨fun p => a.run p-b.run p,a.smooth.fun_sub b.smooth⟩⟩
scoped instance : Mul Entire :=
  ⟨fun a b => ⟨fun p => a.run p*b.run p,a.smooth.fun_mul b.smooth⟩⟩
scoped instance : SMul ℤ Entire :=
  ⟨fun z a => ⟨fun p => z • a.run p,by
    simp only [zsmul_eq_mul]
    exact (differentiable_const _).fun_mul a.smooth⟩⟩
end Entire
open scoped Entire

theorem smooth_value (h : ContDiff ℂ ∞ G) : Differentiable ℂ (value G) := by
  have hS := dir_smooth oneS h
  have hY := dir_smooth oneY h
  exact (evaluate (α := Entire)
    ⟨fun _ => 1,differentiable_const _⟩ ⟨fun _ => 5/32,differentiable_const _⟩
    ⟨fun _ => 3/2,differentiable_const _⟩ ⟨Prod.fst,differentiable_fst⟩
    ⟨Prod.snd,differentiable_snd⟩ ⟨G,h.differentiable (by simp)⟩
    ⟨_,hS.differentiable (by simp)⟩ ⟨_,hY.differentiable (by simp)⟩
    ⟨_,(dir_smooth oneS hS).differentiable (by simp)⟩
    ⟨_,((dir_smooth oneY hS).add (dir_smooth oneS hY)).differentiable (by simp)⟩
    ⟨_,(dir_smooth oneY hY).differentiable (by simp)⟩
    ⟨_,(differentiable_const 1).fun_sub differentiable_fst⟩).smooth

set_option maxHeartbeats 3000000 in
theorem evaluate_cast (s y a b c d e f : ℝ) :
    evaluate 1 (5/32) (3/2) (s:ℂ) y a b c d e f (1-s) =
    ((evaluate 1 (5/32) (3/2) s y a b c d e f (1-s):ℝ):ℂ) := by
  simp only [evaluate,whole,zsmul_eq_mul]
  push_cast
  rfl

theorem value_real (hG : ContDiff ℂ ∞ G) (hu : ContDiff ℝ ∞ u)
    (he : Agrees G (triangle u)) (s y : ℝ) :
    value G (s,y) = ((y * Repair.expression s (y^2) (jet u (s,y^2)) : ℝ):ℂ) := by
  have ht : ContDiff ℝ ∞ (triangle u) :=
    hu.comp (contDiff_fst.prodMk (contDiff_snd.pow 2))
  have hs := he.dir_eq hG ht oneS
  have hy := he.dir_eq hG ht oneY
  change value G (emb (s,y)) = _
  rw [value,he,hs,hy,hs.dir_eq (dir_smooth _ hG) (realDir_smooth _ ht),
    hs.dir_eq (dir_smooth _ hG) (realDir_smooth _ ht),
    hy.dir_eq (dir_smooth _ hG) (realDir_smooth _ ht),
    hy.dir_eq (dir_smooth _ hG) (realDir_smooth _ ht),← Complex.ofReal_add]
  rw [← whole_jet hu]
  exact evaluate_cast s y _ _ _ _ _ _

end Submission.Obl.Clifford__trialComplexBound.ExtensionBound
