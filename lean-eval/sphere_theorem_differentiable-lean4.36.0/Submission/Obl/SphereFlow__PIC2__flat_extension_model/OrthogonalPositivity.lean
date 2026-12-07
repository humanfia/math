import Submission.Obl.SphereFlow__PIC2__flat_extension_model.Basic
import Submission.Obl.SphereFlow__PIC2__flat_extension_model.Normalize

namespace Submission.Obl.SphereFlow__PIC2__flat_extension_model

theorem isotropic_scaled_nonneg {n : ℕ} (R : Tensor n) (hR : PIC2 R)
    (e : Fin 4 → Vec n) (he : Ortho e) (s : Fin 4 → ℝ) (hs : ∀ c, 0 ≤ s c)
    (h10 : s 1 ≤ s 0) (h32 : s 3 ≤ s 2) :
    0 ≤ isotropic R (fun c => s c • e c) := by
  by_cases h0 : s 0 = 0
  · have h1 : s 1 = 0 := by linarith [hs 1]
    simp only [isotropic, eval_smul, h0, h1]
    norm_num
  by_cases h2 : s 2 = 0
  · have h3 : s 3 = 0 := by linarith [hs 3]
    simp only [isotropic, eval_smul, h2, h3]
    norm_num
  have hp0 : 0 < s 0 := lt_of_le_of_ne (hs 0) (Ne.symm h0)
  have hp2 : 0 < s 2 := lt_of_le_of_ne (hs 2) (Ne.symm h2)
  have ha : s 3 / s 2 ∈ Set.Icc (-1 : ℝ) 1 := by
    constructor
    · linarith [div_nonneg (hs 3) (hs 2)]
    · exact (div_le_one hp2).mpr h32
  have hb : s 1 / s 0 ∈ Set.Icc (-1 : ℝ) 1 := by
    constructor
    · linarith [div_nonneg (hs 1) (hs 0)]
    · exact (div_le_one hp0).mpr h10
  have hid : isotropic R (fun c => s c • e c) =
      (s 0)^2 * (s 2)^2 * weighted R e (s 3 / s 2) (s 1 / s 0) := by
    simp only [isotropic, eval_smul, weighted]
    field_simp
    <;> ring
  rw [hid]
  exact mul_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)) (hR e he _ _ ha hb)

theorem orthogonal_isotropic_nonneg {n : ℕ} (hn : 4 ≤ n) (R : Tensor n) (hR : PIC2 R)
    (v : Fin 4 → EuclideanSpace ℝ (Fin n))
    (hv : ∀ c d, c ≠ d → inner ℝ (v c) (v d) = 0)
    (h10 : ‖v 1‖ ≤ ‖v 0‖) (h32 : ‖v 3‖ ≤ ‖v 2‖) :
    0 ≤ isotropic R (fun c i => v c i) := by
  obtain ⟨e,he,hscale⟩ := orthogonal_four_normalize (by simpa using hn) v hv
  have he' : Ortho (fun c i => e c i) := by
    intro c d
    simpa [PiLp.inner_apply, mul_comm] using (orthonormal_iff_ite.mp he c d)
  have hf : (fun c i => v c i) = (fun c => ‖v c‖ • (fun i => e c i)) := by
    funext c i
    exact congrArg (fun x : EuclideanSpace ℝ (Fin n) => x i) (hscale c)
  rw [hf]
  exact isotropic_scaled_nonneg R hR _ he' _ (fun c => norm_nonneg (v c)) h10 h32

end Submission.Obl.SphereFlow__PIC2__flat_extension_model
