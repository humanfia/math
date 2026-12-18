-- Adapted from o046, x0120 c95f367, Clifford__stripDescent/Complex/Jet.lean.
import Submission.Lib.CliffordEllipse

/-! ## Complex derivatives in the two real directions -/
open Set Filter Submission.Lib.CliffordEllipse.Ellipse
open scoped ContDiff Topology
set_option autoImplicit false
noncomputable section
namespace Submission.Obl.Clifford__trialComplexBound.ExtensionBound

theorem scalar_unique {f g : ℂ → ℂ} (hf : Differentiable ℂ f)
    (hg : Differentiable ℂ g) (h : ∀ r : ℝ, f r = g r) : f = g := by
  have ht := (Complex.continuous_ofReal.continuousWithinAt (x := 0)).tendsto_nhdsWithin
    (show MapsTo Complex.ofReal {0}ᶜ {0}ᶜ by intro r hr; simpa using hr)
  exact AnalyticOnNhd.eq_of_frequently_eq (fun z _ => hf.analyticAt z)
    (fun z _ => hg.analyticAt z) (ht.frequently (Frequently.of_forall h))

theorem complex_unique {P Q : Space → ℂ} (hP : Differentiable ℂ P)
    (hQ : Differentiable ℂ Q) (h : ∀ s y : ℝ, P (s,y) = Q (s,y)) : P = Q := by
  have he (s : ℝ) : (fun y : ℂ => P (s,y)) = (fun y : ℂ => Q (s,y)) :=
    scalar_unique (hP.comp ((differentiable_const _).prodMk differentiable_id))
      (hQ.comp ((differentiable_const _).prodMk differentiable_id)) (h s)
  funext ⟨s,y⟩
  exact congrFun (scalar_unique
    (f := fun z : ℂ => P (z,y)) (g := fun z : ℂ => Q (z,y))
    (hP.comp (differentiable_id.prodMk (differentiable_const _)))
    (hQ.comp (differentiable_id.prodMk (differentiable_const _)))
    (fun r => congrFun (he r) y)) s

def Agrees (P : Space → ℂ) (f : Plane → ℝ) :=
  ∀ p, P (emb p) = (f p : ℂ)

def dir (v : Plane) (P : Space → ℂ) (p : Space) := fderiv ℂ P p (emb v)
def realDir (v : Plane) (f : Plane → ℝ) (p : Plane) := fderiv ℝ f p v

variable {P : Space → ℂ} {f : Plane → ℝ} {v w : Plane} {p : Space}

theorem dir_smooth (v : Plane) (h : ContDiff ℂ ∞ P) : ContDiff ℂ ∞ (dir v P) :=
  (h.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

theorem realDir_smooth (v : Plane) (h : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (realDir v f) :=
  (h.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

theorem Agrees.dir_eq (h : Agrees P f) (hP : ContDiff ℂ ∞ P) (hf : ContDiff ℝ ∞ f) (v : Plane) :
    Agrees (dir v P) (realDir v f) := by
  intro x
  have ha := (((hP.differentiable (by simp) (emb x)).hasFDerivAt.restrictScalars ℝ).comp x
    emb.hasFDerivAt)
  have hb := Complex.ofRealCLM.hasFDerivAt.comp x (hf.differentiable (by simp) x).hasFDerivAt
  have he : P ∘ emb = Complex.ofRealCLM ∘ f := funext h
  rw [he] at ha
  exact DFunLike.congr_fun (ha.unique hb) v

theorem emb_le (hv : ‖v‖ ≤ 1) : ‖emb v‖ ≤ 1 :=
  (emb.le_opNorm_of_le hv).trans (by simpa using emb_norm)

theorem dir_le (hv : ‖v‖ ≤ 1) : ‖dir v P p‖ ≤ ‖fderiv ℂ P p‖ := by
  simpa [dir] using (fderiv ℂ P p).le_opNorm_of_le (emb_le hv)

theorem dir2_le (hP : ContDiff ℂ ∞ P) (hv : ‖v‖ ≤ 1) (hw : ‖w‖ ≤ 1) :
    ‖dir v (dir w P) p‖ ≤ ‖fderiv ℂ (fderiv ℂ P) p‖ := by
  have h := ((hP.fderiv_right (m := ∞) (by simp)).differentiable (by simp) p).hasFDerivAt
  have he : dir v (dir w P) p = fderiv ℂ (fderiv ℂ P) p (emb v) (emb w) := by
    unfold dir
    rw [(h.clm_apply (hasFDerivAt_const (emb w) p)).fderiv]
    simp
  rw [he]
  apply le_trans ((fderiv ℂ (fderiv ℂ P) p (emb v)).le_opNorm_of_le (emb_le hw))
  rw [mul_one]
  simpa using (fderiv ℂ (fderiv ℂ P) p).le_opNorm_of_le (emb_le hv)

end Submission.Obl.Clifford__trialComplexBound.ExtensionBound
