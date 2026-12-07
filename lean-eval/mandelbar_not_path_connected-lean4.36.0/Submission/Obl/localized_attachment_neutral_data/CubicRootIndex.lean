import Submission.Port.RealIrreducible
import Mathlib

/-! Elementary cubic root bounds and the cancellation of three simple root indices. -/

noncomputable section
open Complex Polynomial Filter Topology

namespace Submission.Obl.localized_attachment_neutral_data

lemma exists_three_cubic_roots (A B C : ℂ) :
    ∃ s t u : ℂ, ∀ w : ℂ,
      w ^ 3 + C * w ^ 2 + B * w + A = (w - s) * (w - t) * (w - u) := by
  let p : ℂ[X] := Polynomial.C 1 * X ^ 3 + Polynomial.C C * X ^ 2 +
    Polynomial.C B * X + Polynomial.C A
  have hm : p.Monic := leadingCoeff_cubic (by norm_num : (1 : ℂ) ≠ 0)
  have hd : p.natDegree = 3 := natDegree_cubic (by norm_num : (1 : ℂ) ≠ 0)
  have hc : p.roots.card = 3 := (IsAlgClosed.card_roots_eq_natDegree (p := p)).trans hd
  obtain ⟨s, t, u, hroots⟩ := Multiset.card_eq_three.mp hc
  refine ⟨s, t, u, fun w => ?_⟩
  have he := congrArg (Polynomial.eval w) ((IsAlgClosed.splits p).eq_prod_roots_of_monic hm)
  rw [hroots] at he
  simpa [p, mul_assoc] using he

lemma cubic_root_norm_lt {A B C w : ℂ} {r : ℝ} (hr : 0 < r)
    (hA : ‖A‖ < r ^ 3 / 4) (hB : ‖B‖ < r ^ 2 / 4) (hC : ‖C‖ < r / 4)
    (hw : w ^ 3 + C * w ^ 2 + B * w + A = 0) : ‖w‖ < r := by
  by_contra! hwr
  have hp : 0 < ‖w‖ := hr.trans_le hwr
  have he : w ^ 3 = -(C * w ^ 2 + B * w + A) := by linear_combination hw
  have hnorm : ‖w‖ ^ 3 ≤ ‖C‖ * ‖w‖ ^ 2 + ‖B‖ * ‖w‖ + ‖A‖ := by
    calc
      ‖w‖ ^ 3 = ‖C * w ^ 2 + B * w + A‖ := by rw [← norm_pow, he, norm_neg]
      _ ≤ ‖C * w ^ 2‖ + ‖B * w‖ + ‖A‖ := norm_add₃_le
      _ = _ := by simp only [norm_mul, norm_pow]
  have ha : ‖A‖ < ‖w‖ ^ 3 / 4 := hA.trans_le (by gcongr)
  have hb : ‖B‖ * ‖w‖ < ‖w‖ ^ 3 / 4 := by
    calc
      ‖B‖ * ‖w‖ < r ^ 2 / 4 * ‖w‖ := mul_lt_mul_of_pos_right hB hp
      _ ≤ ‖w‖ ^ 2 / 4 * ‖w‖ := by gcongr
      _ = _ := by ring
  have hc : ‖C‖ * ‖w‖ ^ 2 < ‖w‖ ^ 3 / 4 := by
    calc
      ‖C‖ * ‖w‖ ^ 2 < r / 4 * ‖w‖ ^ 2 := mul_lt_mul_of_pos_right hC (sq_pos_of_pos hp)
      _ ≤ ‖w‖ / 4 * ‖w‖ ^ 2 := by gcongr
      _ = _ := by ring
  nlinarith [pow_pos hp 3]

lemma cubic_partial_fraction_sum {s t u : ℂ} (hst : s ≠ t) (hsu : s ≠ u) (htu : t ≠ u) :
    ((s - t) * (s - u))⁻¹ + ((t - s) * (t - u))⁻¹ +
      ((u - s) * (u - t))⁻¹ = 0 := by
  field_simp
  <;> ring

lemma deriv_of_eventually_unit_cubic {F U : ℂ → ℂ} {s t u : ℂ}
    (hF : DifferentiableAt ℂ F s) (hU : DifferentiableAt ℂ U s)
    (he : (fun w => F w - w) =ᶠ[𝓝 s]
      (fun w => U w * ((w - s) * (w - t) * (w - u)))) :
    deriv F s - 1 = U s * ((s - t) * (s - u)) := by
  have hp := (((hasDerivAt_id s).sub_const s).mul ((hasDerivAt_id s).sub_const t)).mul
    ((hasDerivAt_id s).sub_const u)
  have hh : HasDerivAt (fun w => U w * ((w - s) * (w - t) * (w - u)))
      (U s * ((s - t) * (s - u))) s := by
    convert hU.hasDerivAt.mul hp using 1 <;> simp [funext_iff]
  exact (hF.hasDerivAt.sub (hasDerivAt_id s)).unique (hh.congr_of_eventuallyEq he)

/-- Three simple roots cannot all have positive real derivatives after multiplication
by units in one open half-plane. -/
lemma cubic_positive_derivatives_impossible {s t u Us Ut Uu θ : ℂ} {ls lt lu : ℝ}
    (hs : Us * ((s - t) * (s - u)) = (ls : ℂ))
    (ht : Ut * ((t - s) * (t - u)) = (lt : ℂ))
    (hu : Uu * ((u - s) * (u - t)) = (lu : ℂ))
    (hls : 0 < ls) (hlt : 0 < lt) (hlu : 0 < lu)
    (hUs : 0 < (θ * Us).re) (hUt : 0 < (θ * Ut).re) (hUu : 0 < (θ * Uu).re) : False := by
  have hst : s ≠ t := by
    intro he
    simp only [he, sub_self, zero_mul, mul_zero] at hs
    exact (ne_of_gt hls) (Complex.ofReal_eq_zero.mp hs.symm)
  have hsu : s ≠ u := by
    intro he
    simp only [he, sub_self, mul_zero] at hs
    exact (ne_of_gt hls) (Complex.ofReal_eq_zero.mp hs.symm)
  have htu : t ≠ u := by
    intro he
    simp only [he, sub_self, mul_zero] at ht
    exact (ne_of_gt hlt) (Complex.ofReal_eq_zero.mp ht.symm)
  have hindex (U D : ℂ) (l : ℝ) (hl : 0 < l) (he : U * D = (l : ℂ)) :
      θ * D⁻¹ = (θ * U) / (l : ℂ) := by
    have hDn : D ≠ 0 := by
      intro hn
      rw [hn, mul_zero] at he
      exact (ne_of_gt hl) (Complex.ofReal_eq_zero.mp he.symm)
    apply (eq_div_iff (Complex.ofReal_ne_zero.mpr (ne_of_gt hl))).mpr
    rw [← he]
    field_simp
  have hsI := hindex Us ((s - t) * (s - u)) ls hls hs
  have htI := hindex Ut ((t - s) * (t - u)) lt hlt ht
  have huI := hindex Uu ((u - s) * (u - t)) lu hlu hu
  have hz := congrArg (fun v : ℂ => (θ * v).re) (cubic_partial_fraction_sum hst hsu htu)
  rw [mul_add, mul_add, hsI, htI, huI] at hz
  simp only [Complex.add_re, Complex.div_ofReal_re, mul_zero, Complex.zero_re] at hz
  have := div_pos hUs hls
  have := div_pos hUt hlt
  have := div_pos hUu hlu
  linarith

end Submission.Obl.localized_attachment_neutral_data
