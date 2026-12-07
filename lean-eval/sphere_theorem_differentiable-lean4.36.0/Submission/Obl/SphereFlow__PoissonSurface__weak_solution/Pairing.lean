import Submission.Obl.SphereFlow__conformal_surface_rounding.Conformal

open Bundle MeasureTheory
open scoped Manifold ContDiff Topology

set_option linter.unusedSectionVars false

namespace Submission.Obl.SphereFlow__PoissonSurface__weak_solution

open Submission.Obl.SphereFlow__conformal_surface_rounding

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (TangentSpace I : M → Type _)]

/-- The pointwise Dirichlet pairing. -/
noncomputable def pairing (a b : M → ℝ) (x : M) : ℝ :=
  inner ℝ (grad I a x) (grad I b x)

lemma pairing_symm (a b : M → ℝ) (x : M) : pairing (I := I) a b x = pairing (I := I) b a x :=
  real_inner_comm _ _

lemma pairing_self_nonneg (a : M → ℝ) (x : M) : 0 ≤ pairing (I := I) a a x :=
  real_inner_self_nonneg

/-- The intrinsic pairing satisfies the frame formula in the frozen statement. -/
lemma pairing_frame (hdim : Module.finrank ℝ E = 2) (a b : M → ℝ) (x : M)
    (e₁ e₂ : TangentSpace I x)
    (h11 : inner ℝ e₁ e₁ = (1 : ℝ)) (h22 : inner ℝ e₂ e₂ = (1 : ℝ))
    (h12 : inner ℝ e₁ e₂ = (0 : ℝ)) :
    pairing (I := I) a b x =
      mvfderiv I a x e₁ * mvfderiv I b x e₁ +
      mvfderiv I a x e₂ * mvfderiv I b x e₂ := by
  have ha := parseval_two hdim e₁ e₂ (grad I a x) h11 h22 h12
  have hb := parseval_two hdim e₁ e₂ (grad I b x) h11 h22 h12
  have hab := parseval_two hdim e₁ e₂ (grad I a x + grad I b x) h11 h22 h12
  simp only [inner_add_left, inner_add_right, inner_grad,
    real_inner_comm (grad I b x) (grad I a x)] at ha hb hab
  dsimp [pairing]
  rw [real_inner_comm, inner_grad]
  nlinarith

lemma grad_add {a b : M → ℝ} (ha : ContMDiff I 𝓘(ℝ, ℝ) ∞ a)
    (hb : ContMDiff I 𝓘(ℝ, ℝ) ∞ b) (x : M) :
    grad I (a + b) x = grad I a x + grad I b x := by
  simp only [grad, mvfderiv_add ((ha x).mdifferentiableAt (by simp))
    ((hb x).mdifferentiableAt (by simp)), map_add]

lemma grad_smul {a : M → ℝ} (ha : ContMDiff I 𝓘(ℝ, ℝ) ∞ a) (c : ℝ) (x : M) :
    grad I (c • a) x = c • grad I a x := by
  have hd : mvfderiv I (c • a) x = c • mvfderiv I a x := by
    have h := mvfderiv_fun_smul (I := I) (a := fun _ : M => c)
      mdifferentiableAt_const ((ha x).mdifferentiableAt (by simp))
    simpa [Pi.smul_def, mvfderiv_const] using h
  simp only [grad, hd, map_smul, RingHom.id_apply]

lemma grad_const (c : ℝ) (x : M) : grad I (fun _ : M => c) x = 0 := by
  simp [grad, mvfderiv_const]

lemma pairing_add_left {a b : M → ℝ} (ha : ContMDiff I 𝓘(ℝ, ℝ) ∞ a)
    (hb : ContMDiff I 𝓘(ℝ, ℝ) ∞ b) (c : M → ℝ) (x : M) :
    pairing (I := I) (a + b) c x = pairing (I := I) a c x + pairing (I := I) b c x := by
  simp only [pairing, grad_add ha hb, inner_add_left]

lemma pairing_smul_left {a : M → ℝ} (ha : ContMDiff I 𝓘(ℝ, ℝ) ∞ a)
    (b : M → ℝ) (c : ℝ) (x : M) :
    pairing (I := I) (c • a) b x = c * pairing (I := I) a b x := by
  simp only [pairing, grad_smul ha, real_inner_smul_left]

lemma pairing_const_left (c : ℝ) (a : M → ℝ) (x : M) :
    pairing (I := I) (fun _ : M => c) a x = 0 := by
  simp only [pairing, grad_const, inner_zero_left]

variable [IsContMDiffRiemannianBundle I ∞ E (TangentSpace I : M → Type _)]

lemma contMDiff_pairing {a b : M → ℝ} (ha : ContMDiff I 𝓘(ℝ, ℝ) ∞ a)
    (hb : ContMDiff I 𝓘(ℝ, ℝ) ∞ b) :
    ContMDiff I 𝓘(ℝ, ℝ) ∞ (pairing (I := I) a b) :=
  contMDiff_inner (contMDiff_grad ha) (contMDiff_grad hb)

end Submission.Obl.SphereFlow__PoissonSurface__weak_solution
