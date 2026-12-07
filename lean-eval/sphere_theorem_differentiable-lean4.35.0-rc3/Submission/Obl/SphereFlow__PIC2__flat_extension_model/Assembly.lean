import Submission.Obl.SphereFlow__PIC2__flat_extension_model.Lift

namespace Submission.Obl.SphereFlow__PIC2__flat_extension_model

theorem extend_pic_of_arbitrary {n : ℕ} (R : Tensor n)
    (h : ∀ e : Fin 4 → Vec n, 0 ≤ isotropic R e) : PIC (extend R) := by
  intro e _
  simpa only [isotropic, eval_extend] using h (fun c i => e c (i.castAdd 2))

theorem extension_model_of_arbitrary {n : ℕ}
    (h : ∀ R : Tensor n, Algebraic R → PIC2 R → ∀ e : Fin 4 → Vec n,
      0 ≤ isotropic R e) :
    ∃ P : Tensor n →L[ℝ] Tensor (n+2),
      (∀ R, Algebraic R → Algebraic (P R)) ∧
      (∀ R, Algebraic R → (PIC2 R ↔ PIC (P R))) ∧
      (∀ R, P (hamilton R) = hamilton (P R)) ∧
      ∀ e, Ortho e → ∀ a b : ℝ, a ∈ Set.Icc (-1 : ℝ) 1 → b ∈ Set.Icc (-1 : ℝ) 1 →
        ∃ f, Ortho f ∧ ∀ R, isotropic (P R) f = weighted R e a b := by
  refine ⟨extension n, extend_algebraic, ?_, extend_hamilton, exists_lift⟩
  intro R hR
  exact ⟨fun hP => extend_pic_of_arbitrary R (h R hR hP), pic2_of_extend_pic R⟩

end Submission.Obl.SphereFlow__PIC2__flat_extension_model
