import ChallengeDeps
import Submission.Helpers
import Submission.Obl.Root.Normalized
set_option backward.isDefEq.respectTransparency false
open EuclideanGeometry

namespace Submission

/-- If `τ` is real then `{0, 1, τ}` is collinear over `ℝ` in `ℂ`. -/
private lemma collinear_zero_one_of_im_eq_zero {τ : ℂ} (h : τ.im = 0) :
    Collinear ℝ ({0, 1, τ} : Set ℂ) := by
  have hτ : τ = ((τ.re : ℝ) : ℂ) := by
    apply Complex.ext <;> simp [h]
  rw [collinear_iff_exists_forall_eq_smul_vadd]
  refine ⟨0, 1, ?_⟩
  intro x hx
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
  rcases hx with rfl | rfl | rfl
  · exact ⟨0, by simp⟩
  · exact ⟨1, by simp⟩
  · refine ⟨x.re, ?_⟩
    rw [hτ]
    simp [vadd_eq_add]

/-- With the configuration described above, the circumcentre
`O` of triangle `AKL` satisfies `OM = ON`, where `M`, `N` are the midpoints of
`AB`, `AC`. -/
theorem main_theorem
    (A B C K L O : Plane)
    -- `ABC` is a nondegenerate triangle.
    (hABC : ¬ Collinear ℝ ({A, B, C} : Set Plane))
    -- `M`, `N` are the midpoints of `AB`, `AC`.
    (M N : Plane) (hM : M = midpoint ℝ A B) (hN : N = midpoint ℝ A C)
    -- `K` is inside triangle `BMC`; `L` is inside triangle `BNC`.
    (hK : InsideTriangle B M C K)
    (hL : InsideTriangle B N C L)
    -- `K` inside angle `∠ L B A`; `L` inside angle `∠ A C K`.
    (hKangle : InsideAngle L B A K)
    (hLangle : InsideAngle A C K L)
    -- The three angle equalities.
    (h1 : ∠ K B A = ∠ A C L)
    (h2 : ∠ L B K = ∠ L N C)
    (h3 : ∠ L C K = ∠ B M K)
    -- `O` is the circumcentre of triangle `AKL`.
    (hO : IsCircumcentre A K L O) :
    dist O M = dist O N := by
  have hAB : A ≠ B := by
    rintro rfl
    exact hABC (by simpa using collinear_pair ℝ A C)
  obtain ⟨hA0, hB1, hM', hN', hnc, hK', hL', hKang', hLang', h1', h2', h3', hO', hconc⟩ :=
    Submission.Obl.Root.reduce_to_normalized A B C K L M N O hAB hM hN hABC hK hL
      hKangle hLangle h1 h2 h3 hO
  -- `τ = Φ(C) = (cf C - cf A)/(cf B - cf A)` is not real.
  have hτim : (Submission.Obl.Root.Phi A B C).im ≠ 0 := by
    intro him
    apply hnc
    rw [hA0, hB1]
    exact collinear_zero_one_of_im_eq_zero him
  -- Rewrite the normalised hypotheses.
  rw [hB1, hM'] at hK'
  rw [hB1, hN'] at hL'
  rw [hB1, hA0] at hKang'
  rw [hA0] at hLang'
  rw [hA0] at hO'
  have e1 : Submission.Obl.Root.angle3 (Submission.Obl.Root.Phi A B K) 1 0 =
      Submission.Obl.Root.angle3 0 (Submission.Obl.Root.Phi A B C) (Submission.Obl.Root.Phi A B L) := by
    have := h1'
    rw [hA0, hB1] at this
    simpa [Submission.Obl.Root.angle3, EuclideanGeometry.angle, vsub_eq_sub] using this
  have e2 : Submission.Obl.Root.angle3 (Submission.Obl.Root.Phi A B L) 1 (Submission.Obl.Root.Phi A B K) =
      Submission.Obl.Root.angle3 (Submission.Obl.Root.Phi A B L) (Submission.Obl.Root.Phi A B C / 2)
        (Submission.Obl.Root.Phi A B C) := by
    have := h2'
    rw [hB1, hN'] at this
    simpa [Submission.Obl.Root.angle3, EuclideanGeometry.angle, vsub_eq_sub] using this
  have e3 : Submission.Obl.Root.angle3 (Submission.Obl.Root.Phi A B L) (Submission.Obl.Root.Phi A B C)
        (Submission.Obl.Root.Phi A B K) =
      Submission.Obl.Root.angle3 1 (1 / 2) (Submission.Obl.Root.Phi A B K) := by
    have := h3'
    rw [hB1, hM'] at this
    simpa [Submission.Obl.Root.angle3, EuclideanGeometry.angle, vsub_eq_sub] using this
  have hmain := Submission.Obl.Root.normalized_main (Submission.Obl.Root.Phi A B C)
    (Submission.Obl.Root.Phi A B K) (Submission.Obl.Root.Phi A B L) (Submission.Obl.Root.Phi A B O)
    hτim hK' hL' hKang' hLang' e1 e2 e3 hO'
  exact hconc.mp (by rw [hM', hN']; exact hmain)

end Submission
