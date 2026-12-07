import Submission.Obl.SphereFlow__PIC2__flat_extension_model.ComplexPlane
import Submission.Obl.SphereFlow__PIC2__flat_extension_model.ComplexCurvature
import Submission.Obl.SphereFlow__PIC2__flat_extension_model.OrthogonalPositivity

namespace Submission.Obl.SphereFlow__PIC2__flat_extension_model

theorem complexVec_parts {n : ℕ} (z : Fin n → ℂ) :
    complexVec (fun i => (z i).re) (fun i => (z i).im) = z := by
  funext i
  apply Complex.ext <;> simp [complexVec]

theorem csection_realFrame {n : ℕ} (R : Tensor n) (hR : Algebraic R) (u v : CVec n) :
    csection R (fun i => u i) (fun i => v i) =
      isotropic R (fun c i => realFrame u v c i) := by
  have h := csection_eq_isotropic R hR (fun c i => realFrame u v c i)
  simpa only [realFrame, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    realVec, imagVec, WithLp.toLp_ofLp, complexVec_parts] using h

theorem csection_nonneg {n : ℕ} (hn : 4 ≤ n) (R : Tensor n) (hR : Algebraic R)
    (hP : PIC2 R) (z w : Fin n → ℂ) : 0 ≤ csection R z w := by
  obtain ⟨u,v,a,b,c,d,hz,hw,horth,h10,h32⟩ :=
    complex_pair_normal_form (WithLp.toLp 2 z) (WithLp.toLp 2 w)
  have hz' : a • (fun i => u i) + b • (fun i => v i) = z := by
    funext i
    exact congrArg (fun x : CVec n => x i) hz
  have hw' : c • (fun i => u i) + d • (fun i => v i) = w := by
    funext i
    exact congrArg (fun x : CVec n => x i) hw
  rw [← hz', ← hw', csection_combo R hR]
  apply mul_nonneg (Complex.normSq_nonneg _)
  rw [csection_realFrame R hR]
  exact orthogonal_isotropic_nonneg hn R hP (realFrame u v) horth h10 h32

theorem arbitrary_isotropic_nonneg {n : ℕ} (hn : 4 ≤ n) (R : Tensor n)
    (hR : Algebraic R) (hP : PIC2 R) (e : Fin 4 → Vec n) : 0 ≤ isotropic R e := by
  rw [← csection_eq_isotropic R hR e]
  exact csection_nonneg hn R hR hP _ _

end Submission.Obl.SphereFlow__PIC2__flat_extension_model
