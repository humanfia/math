import Submission.Port.RealIrreducible
import Submission.Obl.transit_gate_passage.SymmetricPhase

/-! The real symmetric logarithmic model after normalizing the split roots to ± i h. -/

open Complex
open scoped ComplexConjugate

namespace Submission.Obl.transit_gate_passage

noncomputable def modelCoordinate (A h : ℝ) (v : ℂ) : ℂ :=
  ((A : ℂ) - Complex.I / (2 * (h : ℂ))) * Complex.log ((h : ℂ) + Complex.I * v) +
  ((A : ℂ) + Complex.I / (2 * (h : ℂ))) * Complex.log ((h : ℂ) - Complex.I * v) +
  (Real.pi : ℂ) / (2 * (h : ℂ))

/-- At real spatial points the normalized coordinate is real. -/
theorem modelCoordinate_real (A : ℝ) {h : ℝ} (hh : 0 < h) (x : ℝ) :
    (modelCoordinate A h (x : ℂ)).im = 0 := by
  have hs : (h : ℂ) + Complex.I * (x : ℂ) ∈ Complex.slitPlane := by
    apply Complex.mem_slitPlane_iff.mpr
    left
    simpa using hh
  have hc : Complex.log ((h : ℂ) - Complex.I * (x : ℂ)) =
      conj (Complex.log ((h : ℂ) + Complex.I * (x : ℂ))) := by
    convert Complex.log_conj ((h : ℂ) + Complex.I * (x : ℂ))
      (Complex.slitPlane_arg_ne_pi hs) using 1
    simp [sub_eq_add_neg]
  apply Complex.conj_eq_iff_im.mp
  simp only [modelCoordinate, hc, map_add, map_mul, map_sub, map_div₀,
    Complex.conj_ofReal, Complex.conj_I, map_ofNat, Complex.conj_conj]
  ring

/-- The pole cancellation gives a simple rational derivative. -/
theorem hasDerivAt_modelCoordinate (A : ℝ) {h : ℝ} {v : ℂ} (hh : h ≠ 0)
    (hleft : (h : ℂ) + Complex.I * v ∈ Complex.slitPlane)
    (hright : (h : ℂ) - Complex.I * v ∈ Complex.slitPlane) :
    HasDerivAt (modelCoordinate A h)
      ((1 + 2 * (A : ℂ) * v) / (v ^ 2 + (h : ℂ) ^ 2)) v := by
  have hl := (((hasDerivAt_id v).const_mul Complex.I).const_add (h : ℂ)).clog hleft
  have hr := ((hasDerivAt_const v (h : ℂ)).sub
    ((hasDerivAt_id v).const_mul Complex.I)).clog hright
  have hd := ((hl.const_mul ((A : ℂ) - Complex.I / (2 * (h : ℂ)))).add
    (hr.const_mul ((A : ℂ) + Complex.I / (2 * (h : ℂ))))).add_const
      ((Real.pi : ℂ) / (2 * (h : ℂ)))
  have hhn : (h : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hh
  have hn₁ := Complex.slitPlane_ne_zero hleft
  have hn₂ := Complex.slitPlane_ne_zero hright
  have hn : v ^ 2 + (h : ℂ) ^ 2 ≠ 0 := by
    have he : v ^ 2 + (h : ℂ) ^ 2 =
        ((h : ℂ) + Complex.I * v) * ((h : ℂ) - Complex.I * v) := by
      ring_nf
      simp
    rw [he]
    exact mul_ne_zero hn₁ hn₂
  convert hd using 1
  · rfl
  · simp only [mul_one, zero_sub, id_eq, Pi.sub_apply]
    change (1 + 2 * (A : ℂ) * v) / (v ^ 2 + (h : ℂ) ^ 2) =
      ((A : ℂ) - Complex.I / (2 * (h : ℂ))) * (Complex.I / ((h : ℂ) + Complex.I * v)) +
      ((A : ℂ) + Complex.I / (2 * (h : ℂ))) * (-Complex.I / ((h : ℂ) - Complex.I * v))
    rw [show v ^ 2 + (h : ℂ) ^ 2 =
      ((h : ℂ) + Complex.I * v) * ((h : ℂ) - Complex.I * v) by ring_nf; simp]
    have hn₁' : (h : ℂ) + v * Complex.I ≠ 0 := by simpa only [mul_comm] using hn₁
    have hn₂' : (h : ℂ) - v * Complex.I ≠ 0 := by simpa only [mul_comm] using hn₂
    field_simp [hn₁', hn₂', hhn]
    ring_nf
    simp

/-- The two large residues determine the spatial normalization by their bounded reciprocals. -/
theorem harmonic_normalization {Rs Rt s t As At : ℂ}
    (hs : As = Rs / (s - t) + 1 / 2) (ht : At = -Rt / (s - t) + 1 / 2)
    (hst : s ≠ t) (hconj : At = conj As) (him : As.im < 0) :
    Rs + Rt ≠ 0 ∧
      (2 / (Rs + Rt)) * (s - t) = Complex.I / (-As.im : ℝ) := by
  have hd : s - t ≠ 0 := sub_ne_zero.mpr hst
  have hsum : Rs + Rt = (As - At) * (s - t) := by
    rw [hs, ht]
    field_simp
    ring
  have hdiff : As - At = ((-2 * (-As.im) : ℝ) : ℂ) * Complex.I := by
    rw [hconj]
    apply Complex.ext <;> simp <;> ring
  have hi : (-As.im : ℝ) ≠ 0 := ne_of_gt (neg_pos.mpr him)
  have hic : ((-As.im : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hi
  have hdiff0 : As - At ≠ 0 := by
    rw [hdiff]
    exact mul_ne_zero (by exact_mod_cast mul_ne_zero (by norm_num : (-2 : ℝ) ≠ 0) hi) Complex.I_ne_zero
  refine ⟨hsum ▸ mul_ne_zero hdiff0 hd, ?_⟩
  rw [hsum, hdiff]
  push_cast
  field_simp
  ring_nf
  simp

/-- Translation and rotation identify the paired-root coordinate with the symmetric model. -/
theorem symmetricCoordinate_eq_model {As At Q s t w : ℂ}
    (hconj : At = conj As) (him : As.im < 0)
    (hQ : Q * (s - t) = Complex.I / (-As.im : ℝ)) :
    symmetricCoordinate As At Q s t w =
      modelCoordinate As.re (1 / (2 * (-As.im))) (Q * (w - (s + t) / 2)) := by
  have hi : ((-As.im : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt (neg_pos.mpr him))
  have hhalf : Complex.I * Q * (s - t) / 2 = -((1 / (2 * (-As.im)) : ℝ) : ℂ) := by
    calc
      _ = Complex.I * (Q * (s - t)) / 2 := by ring
      _ = _ := by
        rw [hQ]
        push_cast
        field_simp
        simp [Complex.I_sq, div_eq_mul_inv]
  have hs : Complex.I * Q * (w - s) =
      ((1 / (2 * (-As.im)) : ℝ) : ℂ) + Complex.I * (Q * (w - (s + t) / 2)) := by
    linear_combination -hhalf
  have ht : -Complex.I * Q * (w - t) =
      ((1 / (2 * (-As.im)) : ℝ) : ℂ) - Complex.I * (Q * (w - (s + t) / 2)) := by
    linear_combination -hhalf
  have hAs : As = (As.re : ℂ) - Complex.I / (2 * ((1 / (2 * (-As.im)) : ℝ) : ℂ)) := by
    push_cast
    field_simp
    apply Complex.ext <;> simp
  have hAt : At = (As.re : ℂ) + Complex.I / (2 * ((1 / (2 * (-As.im)) : ℝ) : ℂ)) := by
    rw [hconj]
    push_cast
    field_simp
    apply Complex.ext <;> simp
  have hconst : (Real.pi : ℂ) * Complex.I / 2 * (As - At) =
      (Real.pi : ℂ) / (2 * ((1 / (2 * (-As.im)) : ℝ) : ℂ)) := by
    rw [hconj]
    push_cast
    field_simp
    apply Complex.ext <;> simp <;> ring
  unfold symmetricCoordinate modelCoordinate
  rw [hs, ht]
  linear_combination
    hAs * Complex.log (((1 / (2 * (-As.im)) : ℝ) : ℂ) + Complex.I * (Q * (w - (s + t) / 2))) +
    hAt * Complex.log (((1 / (2 * (-As.im)) : ℝ) : ℂ) - Complex.I * (Q * (w - (s + t) / 2))) + hconst

end Submission.Obl.transit_gate_passage
