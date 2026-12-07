import Submission.Port.RealIrreducible
import Submission.Obl.transit_gate_passage.ModelEndpoints
import Submission.Obl.transit_gate_passage.RootChoice

/-! Algebraic normalization of an ordered conjugate residue pair. -/

open Complex
open scoped ComplexConjugate

namespace Submission.Obl.transit_gate_passage

/-- The normalized scale and height place the split roots at ±i h and normalize their reciprocals. -/
theorem normalized_root_algebra {Rs Rt s t As At : ℂ}
    (hs : As = Rs / (s - t) + 1 / 2) (ht : At = -Rt / (s - t) + 1 / 2)
    (hst : s ≠ t) (hconj : At = conj As) (him : As.im < 0) :
    let Q := 2 / (Rs + Rt)
    let m := (s + t) / 2
    let h : ℝ := ‖Q * (s - t)‖ / 2
    let A : ℝ := (As + At).re / 2
    Q ≠ 0 ∧ 0 < h ∧ Q * (s - m) = Complex.I * (h : ℂ) ∧
      Q * (t - m) = -Complex.I * (h : ℂ) ∧
      Q * Rs = modelReciprocal A (Complex.I * (h : ℂ)) ∧
      Q * Rt = modelReciprocal A (-Complex.I * (h : ℂ)) := by
  dsimp only
  obtain ⟨hRR, hQ⟩ := harmonic_normalization hs ht hst hconj him
  have hT : 0 < -As.im := neg_pos.mpr him
  have hi : ((-As.im : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hT.ne'
  have hA : (As + At).re / 2 = As.re := by rw [hconj]; simp
  have hh : ‖(2 / (Rs + Rt)) * (s - t)‖ / 2 = 1 / (2 * (-As.im)) := by
    rw [hQ, norm_div, norm_I, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hT]
    ring
  rw [hA, hh]
  have hq0 : (2 : ℂ) / (Rs + Rt) ≠ 0 := div_ne_zero (by norm_num) hRR
  have hleft : (2 / (Rs + Rt)) * (s - (s + t) / 2) =
      Complex.I * ((1 / (2 * (-As.im)) : ℝ) : ℂ) := by
    calc
      _ = ((2 / (Rs + Rt)) * (s - t)) / 2 := by ring
      _ = _ := by rw [hQ]; push_cast; ring
  have hright : (2 / (Rs + Rt)) * (t - (s + t) / 2) =
      -Complex.I * ((1 / (2 * (-As.im)) : ℝ) : ℂ) := by
    calc
      _ = -((2 / (Rs + Rt)) * (s - (s + t) / 2)) := by ring
      _ = _ := by rw [hleft]; ring
  have hRs : Rs = (As - 1 / 2) * (s - t) := by
    rw [hs]
    field_simp
    ring
  have hRt : Rt = -(At - 1 / 2) * (s - t) := by
    rw [ht]
    field_simp
    ring
  refine ⟨hq0, by positivity, hleft, hright, ?_, ?_⟩
  · calc
      _ = (As - 1 / 2) * ((2 / (Rs + Rt)) * (s - t)) := by
        linear_combination (2 / (Rs + Rt)) * hRs
      _ = _ := by
        rw [hQ]
        unfold modelReciprocal
        push_cast
        field_simp
        apply Complex.ext <;> simp [him.ne] <;> field_simp [him.ne] <;> ring
  · calc
      _ = -(At - 1 / 2) * ((2 / (Rs + Rt)) * (s - t)) := by
        linear_combination (2 / (Rs + Rt)) * hRt
      _ = _ := by
        rw [hQ, hconj]
        unfold modelReciprocal
        push_cast
        field_simp
        apply Complex.ext <;> simp [him.ne] <;> field_simp [him.ne] <;> ring

/-- The factorization is transported by the affine normalized chart. -/
theorem normalized_factorization {F U : ℂ → ℂ} {Q m s t v : ℂ} {h : ℝ}
    (hQ : Q ≠ 0) (hs : Q * (s - m) = Complex.I * (h : ℂ))
    (ht : Q * (t - m) = -Complex.I * (h : ℂ))
    (hfac : F (m + v / Q) - (m + v / Q) =
      U (m + v / Q) * ((m + v / Q - s) * (m + v / Q - t))) :
    Q * (F (m + v / Q) - m) =
      v + (v ^ 2 + (h : ℂ) ^ 2) * (U (m + v / Q) / Q) := by
  have hvs : Q * (m + v / Q - s) = v - Complex.I * (h : ℂ) := by
    calc
      _ = v - Q * (s - m) := by field_simp; ring
      _ = _ := by rw [hs]
  have hvt : Q * (m + v / Q - t) = v + Complex.I * (h : ℂ) := by
    calc
      _ = v - Q * (t - m) := by field_simp; ring
      _ = _ := by rw [ht]; ring
  have he : (v - Complex.I * (h : ℂ)) * (v + Complex.I * (h : ℂ)) =
      v ^ 2 + (h : ℂ) ^ 2 := by ring_nf; simp
  apply (mul_left_cancel₀ hQ)
  calc
    Q * (Q * (F (m + v / Q) - m)) =
        Q * v + U (m + v / Q) *
          ((Q * (m + v / Q - s)) * (Q * (m + v / Q - t))) := by
      have hh := congrArg (fun w : ℂ => Q ^ 2 * w) hfac
      field_simp at hh ⊢
      linear_combination hh
    _ = _ := by rw [hvs, hvt, he]; field_simp

end Submission.Obl.transit_gate_passage
