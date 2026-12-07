import ChallengeDeps
import Mathlib.Analysis.Calculus.ContDiff.Comp

namespace Submission.Obl.Root

open LeanEval.KnotTheory

/-- Apply the terminal spatial diffeomorphism to every horizontal slice of a disk. -/
theorem smoothlySlice_of_ambientImage {J K : Knot} (Φ : AmbientIsotopy)
    (image_eq : Φ.H 1 '' Set.range J.curve = Set.range K.curve)
    (slice : J.SmoothlySlice) : K.SmoothlySlice := by
  obtain ⟨D, hD, h_inj, h_upper, h_floor, h_imm, h_boundary⟩ := slice
  let f : R3 × ℝ → R3 × ℝ := fun q => (Φ.H 1 q.1, q.2)
  let g : R3 × ℝ → R3 × ℝ := fun q => (Φ.Hinv 1 q.1, q.2)
  have hf : ContDiff ℝ (⊤ : ℕ∞) f :=
    (Φ.smooth.comp (contDiff_const.prodMk contDiff_fst)).prodMk contDiff_snd
  have hg : ContDiff ℝ (⊤ : ℕ∞) g :=
    (Φ.smooth_inv.comp (contDiff_const.prodMk contDiff_fst)).prodMk contDiff_snd
  have hgf : Function.LeftInverse g f := fun p => Prod.ext (Φ.inv_left 1 p.1) rfl
  have deriv_inj (q) : Function.Injective (fderiv ℝ f q) := by
    have hd := ((hg.differentiable (by decide) (f q)).hasFDerivAt).comp q
      ((hf.differentiable (by decide) q).hasFDerivAt)
    rw [show g ∘ f = id from funext hgf] at hd
    have inv : Function.LeftInverse (fderiv ℝ g (f q)) (fderiv ℝ f q) :=
      fun v => DFunLike.congr_fun (hd.unique (hasFDerivAt_id q)) v
    exact inv.injective
  refine ⟨f ∘ D, hf.comp hD, ?_, h_upper, h_floor, ?_, ?_⟩
  · intro x hx y hy h
    exact h_inj hx hy (hgf.injective h)
  · intro p hp
    rw [fderiv_comp p (hf.differentiable (by decide) _) (hD.differentiable (by decide) p)]
    exact (deriv_inj (D p)).comp (h_imm p hp)
  · rw [← image_eq, ← h_boundary, Set.image_image]
    rfl

end Submission.Obl.Root
