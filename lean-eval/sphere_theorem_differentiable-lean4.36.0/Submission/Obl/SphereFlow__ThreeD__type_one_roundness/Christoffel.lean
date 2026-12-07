import Mathlib

/-!
# Christoffel symbols of a coordinate metric

For `G : E → E →L[ℝ] E →L[ℝ] ℝ` (a metric in coordinates on a finite-dimensional space),
`christoffelLower G u v w z = ½ (dG v w z + dG w v z - dG z v w)` with `dG = fderiv ℝ G u`, and
`christoffel G u : E →L[ℝ] E →L[ℝ] E` raises the last index with the inverse of `G u`. Where `G u`
is positive definite, `G u (Γ v w) z = Γ♭ v w z`; with `G` symmetric, `Γ` is symmetric and
`G (Γ v a) b + G a (Γ v b) = dG v a b` (metric compatibility).
Piece (M2) of the Myers backup inside o083.
-/

set_option maxSynthPendingDepth 4

namespace Submission.Obl.SphereFlow__ThreeD__type_one_roundness

namespace ParallelTransport

open Set Filter
open scoped Topology ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- Swap of the last two arguments of a continuous bilinear form, as a continuous linear map. -/
noncomputable def flipL : (E →L[ℝ] E →L[ℝ] ℝ) →L[ℝ] (E →L[ℝ] E →L[ℝ] ℝ) :=
  ((ContinuousLinearMap.flipₗᵢ ℝ E E ℝ).toContinuousLinearEquiv :
    (E →L[ℝ] E →L[ℝ] ℝ) →L[ℝ] (E →L[ℝ] E →L[ℝ] ℝ))

theorem flipL_apply (B : E →L[ℝ] E →L[ℝ] ℝ) (v w : E) : flipL B v w = B w v := rfl

/-- The Christoffel symbols of the first kind of a trilinear derivative `T = dG`. -/
noncomputable def lowerOf (T : E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) : E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ :=
  (1 / 2 : ℝ) • (T + T.flip - flipL.comp T.flip)

theorem lowerOf_apply (T : E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) (v w z : E) :
    lowerOf T v w z = (1 / 2 : ℝ) * (T v w z + T w v z - T z v w) := by
  simp [lowerOf, flipL_apply]

/-- `lowerOf` is a continuous linear map of the trilinear form. -/
noncomputable def lowerOfL :
    (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) →L[ℝ] (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) :=
  (1 / 2 : ℝ) • (ContinuousLinearMap.id ℝ _ +
    ((ContinuousLinearMap.flipₗᵢ ℝ E E (E →L[ℝ] ℝ)).toContinuousLinearEquiv :
      (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) →L[ℝ] (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ)) -
    (ContinuousLinearMap.compL ℝ E (E →L[ℝ] E →L[ℝ] ℝ) (E →L[ℝ] E →L[ℝ] ℝ) flipL).comp
      ((ContinuousLinearMap.flipₗᵢ ℝ E E (E →L[ℝ] ℝ)).toContinuousLinearEquiv :
        (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) →L[ℝ] (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ)))

theorem lowerOfL_apply (T : E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) : lowerOfL T = lowerOf T := by
  ext v w z
  simp [lowerOfL, lowerOf, flipL_apply]

/-- Christoffel symbols of the first kind of `G` at `u`. -/
noncomputable def christoffelLower (G : E → E →L[ℝ] E →L[ℝ] ℝ) (u : E) :
    E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ :=
  lowerOf (fderiv ℝ G u)

/-- Christoffel symbols (second kind) of `G` at `u`, as a bilinear map `E × E → E`. -/
noncomputable def christoffel (G : E → E →L[ℝ] E →L[ℝ] ℝ) (u : E) : E →L[ℝ] E →L[ℝ] E :=
  (ContinuousLinearMap.compL ℝ E (E →L[ℝ] ℝ) E
    (ContinuousLinearMap.inverse (G u))).comp (christoffelLower G u)

theorem christoffel_apply (G : E → E →L[ℝ] E →L[ℝ] ℝ) (u v w : E) :
    christoffel G u v w = ContinuousLinearMap.inverse (G u) (christoffelLower G u v w) := rfl

/-- A positive definite bilinear form on a finite-dimensional space is an isomorphism onto the
dual. -/
theorem exists_equiv_of_pos {B : E →L[ℝ] E →L[ℝ] ℝ} (hpos : ∀ v, v ≠ 0 → 0 < B v v) :
    ∃ e : E ≃L[ℝ] (E →L[ℝ] ℝ), (e : E →L[ℝ] E →L[ℝ] ℝ) = B := by
  have hinj : Function.Injective (B : E →ₗ[ℝ] (E →L[ℝ] ℝ)) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro a ha
    by_contra hne
    have h1 := hpos a hne
    have h2 : B a = 0 := ha
    rw [h2] at h1
    simp at h1
  have hdim : Module.finrank ℝ E = Module.finrank ℝ (E →L[ℝ] ℝ) := by
    rw [← (LinearMap.toContinuousLinearMap : (E →ₗ[ℝ] ℝ) ≃ₗ[ℝ] (E →L[ℝ] ℝ)).finrank_eq]
    exact (Subspace.dual_finrank_eq).symm
  let e₀ : E ≃ₗ[ℝ] (E →L[ℝ] ℝ) := LinearMap.linearEquivOfInjective _ hinj hdim
  refine ⟨e₀.toContinuousLinearEquiv, ?_⟩
  ext a
  rfl

/-- Where `G u` is positive definite, `Γ` raises `Γ♭` with `G u`. -/
theorem christoffel_spec {G : E → E →L[ℝ] E →L[ℝ] ℝ} {u : E}
    (hpos : ∀ v, v ≠ 0 → 0 < G u v v) (v w z : E) :
    G u (christoffel G u v w) z = christoffelLower G u v w z := by
  obtain ⟨e, he⟩ := exists_equiv_of_pos hpos
  rw [christoffel_apply, ← he, ContinuousLinearMap.inverse_equiv]
  simp

/-- The derivative of a symmetric family of bilinear forms is symmetric. -/
theorem fderiv_symm {G : E → E →L[ℝ] E →L[ℝ] ℝ} {u : E} (hG : DifferentiableAt ℝ G u)
    (hsymm : ∀ x a b, G x a b = G x b a) (v a b : E) :
    fderiv ℝ G u v a b = fderiv ℝ G u v b a := by
  have key : ∀ a b : E, fderiv ℝ (fun x => G x a b) u v = fderiv ℝ G u v a b := by
    intro a b
    have h1 : HasFDerivAt (fun x => G x a b)
        ((ContinuousLinearMap.apply ℝ ℝ b).comp
          ((ContinuousLinearMap.apply ℝ (E →L[ℝ] ℝ) a).comp (fderiv ℝ G u))) u := by
      have := ((ContinuousLinearMap.apply ℝ (E →L[ℝ] ℝ) a).hasFDerivAt.comp u
        hG.hasFDerivAt)
      exact (ContinuousLinearMap.apply ℝ ℝ b).hasFDerivAt.comp u this
    rw [h1.fderiv]
    rfl
  rw [← key a b, ← key b a]
  congr 2
  funext x
  exact hsymm x a b

/-- `Γ` is symmetric (torsion free). -/
theorem christoffel_symm (G : E → E →L[ℝ] E →L[ℝ] ℝ) {u : E} (hG : DifferentiableAt ℝ G u)
    (hsymm : ∀ x a b, G x a b = G x b a) (v w : E) :
    christoffel G u v w = christoffel G u w v := by
  rw [christoffel_apply, christoffel_apply]
  congr 1
  ext z
  simp only [christoffelLower, lowerOf_apply]
  rw [fderiv_symm hG hsymm z v w]
  ring

/-- Metric compatibility of `Γ`: `G (Γ v a) b + G a (Γ v b) = dG v a b`. -/
theorem christoffel_compat {G : E → E →L[ℝ] E →L[ℝ] ℝ} {u : E} (hG : DifferentiableAt ℝ G u)
    (hsymm : ∀ x a b, G x a b = G x b a) (hpos : ∀ v, v ≠ 0 → 0 < G u v v) (v a b : E) :
    G u (christoffel G u v a) b + G u a (christoffel G u v b) = fderiv ℝ G u v a b := by
  rw [hsymm u a, christoffel_spec hpos, christoffel_spec hpos]
  simp only [christoffelLower, lowerOf_apply]
  rw [fderiv_symm hG hsymm v b a, fderiv_symm hG hsymm b v a]
  ring

end ParallelTransport

end Submission.Obl.SphereFlow__ThreeD__type_one_roundness
