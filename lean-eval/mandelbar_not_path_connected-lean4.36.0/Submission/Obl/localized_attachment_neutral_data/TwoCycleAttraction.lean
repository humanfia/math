import Submission.Port.RealIrreducible
import Submission.Obl.localized_attachment_neutral_data.PolynomialSecant

/-! Local attraction of two-cycles near a cusp with positive cubic coefficient. -/

open Complex Polynomial Filter Topology
open scoped ComplexConjugate

namespace Submission.Obl.localized_attachment_neutral_data

lemma norm_one_sub_mul_sq (r : ℝ) (w : ℂ) :
    ‖1 - (r : ℂ) * w‖ ^ 2 = 1 - 2 * r * w.re + r ^ 2 * ‖w‖ ^ 2 := by
  rw [Complex.sq_norm, Complex.sq_norm]
  simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.mul_re,
    Complex.mul_im, Complex.one_re, Complex.one_im, Complex.ofReal_re, Complex.ofReal_im]
  ring

lemma two_cycle_secant_unit {p : ℂ[X]} {x y : ℂ} (hxy : x ≠ y)
    (hx : p.eval x = conj y) (hy : p.eval y = conj x) :
    ‖polynomialSecant p x y‖ = 1 ∧
      (x - y) ^ 2 = -(‖x - y‖ ^ 2 : ℝ) * conj (polynomialSecant p x y) := by
  set s := polynomialSecant p x y
  have hsec : (x - y) * s = -conj (x - y) := by
    rw [polynomialSecant_mul_sub, hx, hy, map_sub]
    ring
  have hn : ‖x - y‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hxy)
  have hs : ‖s‖ = 1 := by
    have h := congrArg norm hsec
    simp only [norm_mul, norm_neg, Complex.norm_conj] at h
    exact (mul_left_cancel₀ hn (by simpa using h : ‖x - y‖ * ‖s‖ = ‖x - y‖ * 1))
  have hunit : s * conj s = 1 := by rw [Complex.mul_conj', hs]; norm_num
  have he : s * (x - y) ^ 2 = -(‖x - y‖ ^ 2 : ℝ) := by
    have h := congrArg (fun u : ℂ => u * (x - y)) hsec
    have hm : conj (x - y) * (x - y) = (‖x - y‖ ^ 2 : ℝ) := by
      rw [mul_comm, Complex.mul_conj']
      push_cast
      rfl
    rw [neg_mul, hm] at h
    linear_combination h
  refine ⟨hs, ?_⟩
  calc (x - y) ^ 2 = (s * conj s) * (x - y) ^ 2 := by rw [hunit, one_mul]
    _ = (s * (x - y) ^ 2) * conj s := by ring
    _ = _ := by rw [he]

/-- The secant defect controls the multiplier of an antiholomorphic two-cycle. -/
lemma two_cycle_multiplier_lt_one {p : ℂ[X]} {x y : ℂ} (hxy : x ≠ y)
    (hx : p.eval x = conj y) (hy : p.eval y = conj x)
    (hsmall : ‖x - y‖ ^ 2 *
        ‖polynomialSecantDefect p x y * conj (polynomialSecant p x y) ^ 3‖ ^ 2 <
      2 * (polynomialSecantDefect p x y * conj (polynomialSecant p x y) ^ 3).re) :
    ‖p.derivative.eval x * p.derivative.eval y‖ < 1 := by
  obtain ⟨hs, hdelta⟩ := two_cycle_secant_unit hxy hx hy
  set s := polynomialSecant p x y
  set k := polynomialSecantDefect p x y * conj s ^ 3
  set r : ℝ := ‖x - y‖ ^ 2
  have hr : 0 < r := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hxy))
  have hu : s ^ 2 * conj s ^ 2 = 1 := by
    rw [← mul_pow, Complex.mul_conj', hs]
    norm_num
  have he : (p.derivative.eval x * p.derivative.eval y) * conj s ^ 2 = 1 - (r : ℂ) * k := by
    rw [polynomialSecantDefect_identity, hdelta]
    dsimp only [r, k]
    push_cast
    linear_combination hu
  have hn : ‖p.derivative.eval x * p.derivative.eval y‖ = ‖1 - (r : ℂ) * k‖ := by
    rw [← he]
    simp only [norm_mul, norm_pow, Complex.norm_conj, hs, one_pow, mul_one]
  rw [hn]
  have h2 : r * ‖k‖ ^ 2 < 2 * k.re := hsmall
  have hsq := norm_one_sub_mul_sq r k
  have hmul := mul_lt_mul_of_pos_left h2 hr
  nlinarith [norm_nonneg (1 - (r : ℂ) * k)]

/-- A positive diagonal secant defect forces every nearby distinct two-cycle to attract.
The parameter family only needs continuous coefficients and a uniform finite degree bound. -/
theorem eventually_attracting_two_cycles {A : Type*} [TopologicalSpace A]
    (P : A → ℂ[X]) (N : ℕ) (hN : ∀ a, (P a).natDegree < N)
    (hP : ∀ k, Continuous (fun a => (P a).coeff k)) (a₀ : A) (z : ℂ)
    (hpos : 0 < (((P a₀).derivative.eval z * (taylor z (P a₀)).coeff 3 -
        (taylor z (P a₀)).coeff 2 ^ 2) * conj ((P a₀).derivative.eval z) ^ 3).re) :
    ∀ᶠ v : A × ℂ × ℂ in 𝓝 (a₀, z, z),
      v.2.1 ≠ v.2.2 → (P v.1).eval v.2.1 = conj v.2.2 →
      (P v.1).eval v.2.2 = conj v.2.1 →
      ‖(P v.1).derivative.eval v.2.1 * (P v.1).derivative.eval v.2.2‖ < 1 := by
  let k : A × ℂ × ℂ → ℂ := fun v => polynomialSecantDefect (P v.1) v.2.1 v.2.2 *
    conj (polynomialSecant (P v.1) v.2.1 v.2.2) ^ 3
  have hPf : ∀ j, Continuous (fun v : A × ℂ × ℂ => (P v.1).coeff j) :=
    fun j => (hP j).comp continuous_fst
  have hNf : ∀ v : A × ℂ × ℂ, (P v.1).natDegree < N := fun v => hN v.1
  have hk : Continuous k :=
    (continuous_polynomialSecantDefect (fun v : A × ℂ × ℂ => P v.1) N hNf hPf
      (continuous_fst.comp continuous_snd) (continuous_snd.comp continuous_snd)).mul
      ((continuous_conj.comp (continuous_polynomialSecant (fun v : A × ℂ × ℂ => P v.1)
        N hNf hPf (continuous_fst.comp continuous_snd)
        (continuous_snd.comp continuous_snd))).pow 3)
  have hv : 0 < (k (a₀, z, z)).re := by
    simpa [k, polynomialSecantDefect_diagonal, polynomialSecant_diagonal] using hpos
  have hopen : IsOpen {v : A × ℂ × ℂ |
      ‖v.2.1 - v.2.2‖ ^ 2 * ‖k v‖ ^ 2 < 2 * (k v).re} := by
    apply isOpen_lt
    · exact (((continuous_fst.comp continuous_snd).sub
        (continuous_snd.comp continuous_snd)).norm.pow 2).mul (hk.norm.pow 2)
    · exact continuous_const.mul (Complex.continuous_re.comp hk)
  have hmem : (a₀, z, z) ∈ {v : A × ℂ × ℂ |
      ‖v.2.1 - v.2.2‖ ^ 2 * ‖k v‖ ^ 2 < 2 * (k v).re} := by
    simp only [sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, zero_mul, Set.mem_ofPred_eq]
    linarith
  filter_upwards [hopen.mem_nhds hmem] with v hv hxy hx hy
  exact two_cycle_multiplier_lt_one hxy hx hy hv

end Submission.Obl.localized_attachment_neutral_data
