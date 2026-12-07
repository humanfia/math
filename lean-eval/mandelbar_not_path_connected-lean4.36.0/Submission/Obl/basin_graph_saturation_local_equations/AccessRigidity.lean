import Submission.Port.RealIrreducible
import Submission.Obl.basin_graph_saturation_local_equations.Landing
import Submission.Obl.basin_graph_saturation_local_equations.HalfPlane

/-!
# Rigidity of a conjugacy at a fixed access

Let `E` be holomorphic near the parabolic point `z`, conjugate `F = T̄_c^10` to
`G = T̄_{conj c}^10` there, and satisfy the two-sided Green bound
`A g_c ≤ g_{conj c} ∘ E ≤ B g_c`. If the ray of a direction `ξ` with `ξ ^ 1024 = ξ` lands at `z`,
then in Böttcher coordinates `E` is an exact power map on the access along this ray:
`b' (E (b⁻¹ (ξ e^Z))) = exp (l Z + κ)` for `Z` in a horodisc at `0`.

The continuity of `b⁻¹` up to the circle (o039) puts a whole horodisc of the logarithmic Böttcher
coordinate into the domain of `E`. The conjugacy makes the logarithm of the composite homogeneous
for `Z ↦ 1024 Z`, and the Green bound pinches its real part, so local half-plane rigidity applies.
-/

namespace Submission.Obl.basin_graph_saturation_local_equations

open Set Filter Topology Function Metric
open LeanEval.ComplexAnalysis
open scoped ComplexConjugate
open Submission.Obl.root_parabolic_basin_boettcher (Escapes escapes_apply_iff escapes_iterate_iff)

/-- A nonvanishing holomorphic function on a disc has a holomorphic logarithm. -/
lemma exists_log_on_ball {Φ : ℂ → ℂ} {c : ℂ} {r : ℝ} (hΦ : DifferentiableOn ℂ Φ (ball c r))
    (h0 : ∀ Z ∈ ball c r, Φ Z ≠ 0) :
    ∃ W : ℂ → ℂ, DifferentiableOn ℂ W (ball c r) ∧ ∀ Z ∈ ball c r, Complex.exp (W Z) = Φ Z := by
  rcases le_or_gt r 0 with hr | hr
  · refine ⟨fun _ => 0, differentiableOn_const _, fun Z hZ => ?_⟩
    rw [ball_eq_empty.mpr hr] at hZ; exact hZ.elim
  have hdΦ : DifferentiableOn ℂ (deriv Φ) (ball c r) := hΦ.deriv isOpen_ball
  have hf : DifferentiableOn ℂ (fun Z => deriv Φ Z / Φ Z) (ball c r) := hdΦ.div hΦ h0
  obtain ⟨P, hP⟩ := hf.isExactOn_ball
  -- `Φ exp (-P)` is constant on the disc
  have hQd : DifferentiableOn ℂ (fun Z => Φ Z * Complex.exp (-P Z)) (ball c r) := by
    intro Z hZ
    exact (hΦ.differentiableAt (isOpen_ball.mem_nhds hZ)).mul
      ((hP Z hZ).differentiableAt.neg.cexp) |>.differentiableWithinAt
  have hQ' : (ball c r).EqOn (deriv fun Z => Φ Z * Complex.exp (-P Z)) 0 := by
    intro Z hZ
    have hΦZ := (hΦ.differentiableAt (isOpen_ball.mem_nhds hZ)).hasDerivAt
    have hPZ : HasDerivAt P (deriv Φ Z / Φ Z) Z := hP Z hZ
    have hnegP : HasDerivAt (fun Y => -P Y) (-(deriv Φ Z / Φ Z)) Z := hPZ.neg
    have hexpP : HasDerivAt (fun Y => Complex.exp (-P Y))
        (Complex.exp (-P Z) * -(deriv Φ Z / Φ Z)) Z := hnegP.cexp
    have hprod : HasDerivAt (fun Y => Φ Y * Complex.exp (-P Y))
        (deriv Φ Z * Complex.exp (-P Z) + Φ Z * (Complex.exp (-P Z) * -(deriv Φ Z / Φ Z))) Z :=
      hΦZ.mul hexpP
    rw [hprod.deriv, Pi.zero_apply]
    have hne := h0 Z hZ
    field_simp
    ring
  set q := Φ c * Complex.exp (-P c) with hq
  have hconst : ∀ Z ∈ ball c r, Φ Z * Complex.exp (-P Z) = q := fun Z hZ =>
    isOpen_ball.is_const_of_deriv_eq_zero (convex_ball c r).isPreconnected hQd hQ' hZ
      (mem_ball_self hr)
  have hq0 : q ≠ 0 := mul_ne_zero (h0 c (mem_ball_self hr)) (Complex.exp_ne_zero _)
  refine ⟨fun Z => P Z + Complex.log q, fun Z hZ =>
    ((hP Z hZ).differentiableAt.add_const _).differentiableWithinAt, fun Z hZ => ?_⟩
  rw [Complex.exp_add, Complex.exp_log hq0, ← hconst Z hZ, ← mul_assoc, mul_comm (Complex.exp _),
    mul_assoc, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, mul_one]

variable {c : ℂ} {b : OpenPartialHomeomorph ℂ ℂ}

lemma tantibar_conj_sq_iterate_two (ζ : ℂ) : (conj ((conj ζ) ^ 2)) ^ 2 = ζ ^ 4 := by
  rw [map_pow, Complex.conj_conj, ← pow_mul]

/-- Two steps of the inverse Böttcher coordinate: `T̄²` becomes `ζ ↦ ζ⁴`. -/
lemma IsBoettcher.tantibar_iterate_symm (hb : IsBoettcher c b) (n : ℕ) {ζ : ℂ} (hζ : 1 < ‖ζ‖) :
    (Tantibar c)^[2 * n] (b.symm ζ) = b.symm (ζ ^ (4 ^ n)) := by
  induction n generalizing ζ with
  | zero => simp
  | succ n ih =>
    have h1 : 1 < ‖(conj ζ) ^ 2‖ := by
      rw [norm_pow, Complex.norm_conj]; nlinarith
    have h4 : 1 < ‖ζ ^ 4‖ := by
      rw [norm_pow]; exact one_lt_pow₀ hζ (by norm_num)
    rw [show 2 * (n + 1) = 2 * n + 1 + 1 by ring, iterate_succ_apply, iterate_succ_apply,
      hb.tantibar_symm hζ, hb.tantibar_symm h1, tantibar_conj_sq_iterate_two, ih h4, ← pow_mul,
      ← pow_succ']

lemma IsBoettcher.ten_symm (hb : IsBoettcher c b) {ζ : ℂ} (hζ : 1 < ‖ζ‖) :
    (Tantibar c)^[10] (b.symm ζ) = b.symm (ζ ^ 1024) := by
  have := hb.tantibar_iterate_symm 5 hζ
  norm_num at this
  exact this

lemma IsBoettcher.apply_ten (hb : IsBoettcher c b) {w : ℂ} (hw : Escapes c w) :
    b ((Tantibar c)^[10] w) = (b w) ^ 1024 := by
  have hbw := hb.one_lt_norm hw
  have hw' : b.symm (b w) = w := b.left_inv (hb.mem_source hw)
  have h := hb.ten_symm hbw
  rw [hw'] at h
  rw [h, hb.apply_symm]
  rw [norm_pow]; exact one_lt_pow₀ hbw (by norm_num)

/-- **Rigidity at a fixed access.** -/
theorem access_rigidity {z : ℂ}
    (hinj : Function.Injective (fun n : ℕ => (Tantibar c)^[n] 0))
    (hfix : (Tantibar c)^[5] z = z)
    (hper : ∀ n : ℕ, 0 < n → n < 5 → (Tantibar c)^[n] z ≠ z)
    (hd : deriv ((Tantibar c)^[10]) z = 1)
    (hd2 : deriv (deriv ((Tantibar c)^[10])) z ≠ 0)
    (ht : Tendsto (fun n : ℕ => (Tantibar c)^[5 * n] c) atTop (𝓝 z))
    (hb : IsBoettcher c b) {b' : OpenPartialHomeomorph ℂ ℂ} (hb' : IsBoettcher (conj c) b')
    {E : ℂ → ℂ} {N : Set ℂ} (hNo : IsOpen N) (hzN : z ∈ N) (hE : DifferentiableOn ℂ E N)
    (hconj : ∀ w ∈ N, E ((Tantibar c)^[10] w) = (Tantibar (conj c))^[10] (E w))
    {A B : ℝ} (hA : 0 < A)
    (hratio : ∀ w ∈ N, A * green c b w ≤ green (conj c) b' (E w) ∧
      green (conj c) b' (E w) ≤ B * green c b w)
    {ξ : ℂ} (hξ : ‖ξ‖ = 1) (hξD : ξ ^ 1024 = ξ)
    (hland : Tendsto (fun s : ℝ => b.symm ((s : ℂ) * ξ)) (𝓝[>] 1) (𝓝 z)) :
    ∃ r > (0 : ℝ), ∃ l : ℝ, ∃ κ : ℂ, ∀ Z ∈ ball (r : ℂ) r,
      b' (E (b.symm (ξ * Complex.exp Z))) = Complex.exp (l * Z + κ) := by
  obtain ⟨ε, hε, hεN⟩ := Metric.isOpen_iff.mp hNo z hzN
  obtain ⟨δ, hδ, hδc⟩ := hb.symm_near_landing hinj hfix hper hd hd2 ht hξ hland ε hε
  set r : ℝ := min (1 / 4) (δ / 8) with hrdef
  have hr : 0 < r := by positivity
  -- points of the horodisc give points of `N` near `z`
  have hZre : ∀ Z ∈ ball (r : ℂ) r, 0 < Z.re := fun Z hZ => horodisc_re_pos hZ
  have hZnorm : ∀ Z ∈ ball (r : ℂ) r, ‖Z‖ < 2 * r := by
    intro Z hZ
    have := norm_le_norm_add_norm_sub' Z (r : ℂ)
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr] at this
    have h := mem_ball_iff_norm.mp hZ
    linarith
  have hζ : ∀ Z ∈ ball (r : ℂ) r, 1 < ‖ξ * Complex.exp Z‖ := by
    intro Z hZ
    rw [norm_mul, hξ, one_mul, Complex.norm_exp]
    exact Real.one_lt_exp_iff.mpr (hZre Z hZ)
  have hclose : ∀ Z ∈ ball (r : ℂ) r, ‖ξ * Complex.exp Z - ξ‖ < δ := by
    intro Z hZ
    have hZ1 : ‖Z‖ ≤ 1 := by
      have := hZnorm Z hZ
      have : r ≤ 1 / 4 := min_le_left _ _
      linarith
    rw [show ξ * Complex.exp Z - ξ = ξ * (Complex.exp Z - 1) by ring, norm_mul, hξ, one_mul]
    calc ‖Complex.exp Z - 1‖ ≤ 2 * ‖Z‖ := Complex.norm_exp_sub_one_le hZ1
      _ < 2 * (2 * r) := by linarith [hZnorm Z hZ]
      _ ≤ δ := by
          have : r ≤ δ / 8 := min_le_right _ _
          linarith
  set w : ℂ → ℂ := fun Z => b.symm (ξ * Complex.exp Z) with hw
  have hwN : ∀ Z ∈ ball (r : ℂ) r, w Z ∈ N := fun Z hZ =>
    hεN (mem_ball.mpr (hδc _ (hζ Z hZ) (hclose Z hZ)))
  have hgw : ∀ Z ∈ ball (r : ℂ) r, green c b (w Z) = Z.re := by
    intro Z hZ
    simp only [w]
    rw [hb.green_symm (hζ Z hZ), norm_mul, hξ, one_mul, Complex.norm_exp, Real.log_exp]
  have hEesc : ∀ Z ∈ ball (r : ℂ) r, Escapes (conj c) (E (w Z)) := by
    intro Z hZ
    apply hb'.escapes_iff_green_pos.mpr
    have := (hratio _ (hwN Z hZ)).1
    rw [hgw Z hZ] at this
    nlinarith [hZre Z hZ]
  -- the composite in Böttcher coordinates
  set Φ : ℂ → ℂ := fun Z => b' (E (w Z)) with hΦ
  have hΦd : DifferentiableOn ℂ Φ (ball (r : ℂ) r) := by
    intro Z hZ
    have h1 : DifferentiableAt ℂ (fun Z => b.symm (ξ * Complex.exp Z)) Z := by
      have hT : ξ * Complex.exp Z ∈ b.target := by rw [hb.target_eq]; exact hζ Z hZ
      exact ((hb.symm_analytic _ hT).differentiableAt).comp Z
        ((differentiableAt_const ξ).mul differentiableAt_id.cexp)
    have h2 : DifferentiableAt ℂ E (w Z) := hE.differentiableAt (hNo.mem_nhds (hwN Z hZ))
    have h3 : DifferentiableAt ℂ (fun y => b' y) (E (w Z)) :=
      (hb'.analytic _ (hb'.mem_source (hEesc Z hZ))).differentiableAt
    exact (h3.comp Z (h2.comp Z h1)).differentiableWithinAt
  have hΦ0 : ∀ Z ∈ ball (r : ℂ) r, Φ Z ≠ 0 := by
    intro Z hZ
    have := hb'.one_lt_norm (hEesc Z hZ)
    intro h; simp only [Φ] at h; rw [h, norm_zero] at this; linarith
  obtain ⟨W0, hW0d, hW0⟩ := exists_log_on_ball hΦd hΦ0
  -- homogeneity of `Φ` under `Z ↦ 1024 Z`
  have hΦhom : ∀ Z ∈ ball (r : ℂ) r, (1024 : ℂ) * Z ∈ ball (r : ℂ) r →
      Φ ((1024 : ℂ) * Z) = (Φ Z) ^ 1024 := by
    intro Z hZ _
    have hpow : ξ * Complex.exp ((1024 : ℂ) * Z) = (ξ * Complex.exp Z) ^ 1024 := by
      rw [mul_pow, hξD, ← Complex.exp_nat_mul]; norm_num
    simp only [Φ, w]
    rw [hpow, ← hb.ten_symm (hζ Z hZ), hconj _ (hwN Z hZ), hb'.apply_ten (hEesc Z hZ)]
  -- the logarithm is homogeneous up to a constant
  set S' : Set ℂ := ball ((r / 1024 : ℝ) : ℂ) (r / 1024) with hS'
  have hS'sub : ∀ Z ∈ S', Z ∈ ball (r : ℂ) r ∧ (1024 : ℂ) * Z ∈ ball (r : ℂ) r := by
    intro Z hZ
    have h1024 : (1024 : ℂ) * Z ∈ ball (r : ℂ) r := by
      rw [mem_ball_iff_norm] at hZ ⊢
      calc ‖(1024 : ℂ) * Z - r‖ = 1024 * ‖Z - ((r / 1024 : ℝ) : ℂ)‖ := by
            have h1024 : ‖(1024 : ℂ)‖ = 1024 := by norm_num
            have heq : (1024 : ℂ) * Z - r = (1024 : ℂ) * (Z - ((r / 1024 : ℝ) : ℂ)) := by
              push_cast; ring
            rw [heq, norm_mul, h1024]
        _ < 1024 * (r / 1024) := by linarith
        _ = r := by ring
    refine ⟨?_, h1024⟩
    have := horodisc_div_mem (D := 1024) (by norm_num) hr h1024
    rwa [show (1024 : ℂ) * Z / ((1024 : ℝ) : ℂ) = Z by push_cast; field_simp] at this
  set h : ℂ → ℂ := fun Z => W0 ((1024 : ℂ) * Z) - 1024 * W0 Z with hhdef
  have hhd : DifferentiableOn ℂ h S' := by
    intro Z hZ
    obtain ⟨h1, h2⟩ := hS'sub Z hZ
    have d1 : DifferentiableAt ℂ W0 ((1024 : ℂ) * Z) :=
      hW0d.differentiableAt (isOpen_ball.mem_nhds h2)
    have d2 : DifferentiableAt ℂ W0 Z := hW0d.differentiableAt (isOpen_ball.mem_nhds h1)
    exact ((d1.comp Z (differentiableAt_id.const_mul _)).sub (d2.const_mul _)).differentiableWithinAt
  have hexp1 : ∀ Z ∈ S', Complex.exp (h Z) = 1 := by
    intro Z hZ
    obtain ⟨h1, h2⟩ := hS'sub Z hZ
    simp only [h]
    have hpow : Complex.exp (1024 * W0 Z) = (Complex.exp (W0 Z)) ^ 1024 := by
      rw [← Complex.exp_nat_mul]; norm_num
    rw [Complex.exp_sub, hW0 _ h2, hΦhom Z h1 h2, hpow, hW0 Z h1]
    exact div_self (pow_ne_zero _ (hΦ0 Z h1))
  have hh' : S'.EqOn (deriv h) 0 := by
    intro Z hZ
    have hdh := (hhd.differentiableAt (isOpen_ball.mem_nhds hZ)).hasDerivAt
    have hconst : ∀ᶠ Y in 𝓝 Z, Complex.exp (h Y) = 1 :=
      Filter.eventually_of_mem (isOpen_ball.mem_nhds hZ) hexp1
    have hd0 : HasDerivAt (fun Y => Complex.exp (h Y)) 0 Z :=
      (hasDerivAt_const Z (1 : ℂ)).congr_of_eventuallyEq hconst
    have := hdh.cexp.unique hd0
    rw [hexp1 Z hZ, one_mul] at this
    rw [Pi.zero_apply]; exact this
  have hrpos : 0 < r / 1024 := by positivity
  set C0 := h ((r / 1024 : ℝ) : ℂ) with hC0
  have hhconst : ∀ Z ∈ S', h Z = C0 := fun Z hZ =>
    isOpen_ball.is_const_of_deriv_eq_zero (convex_ball _ _).isPreconnected hhd hh' hZ
      (mem_ball_self hrpos)
  have hC0re : C0.re = 0 := by
    have := hexp1 _ (mem_ball_self hrpos)
    rw [← hC0] at this
    have hn := congrArg norm this
    rw [Complex.norm_exp, norm_one] at hn
    exact Real.exp_eq_one_iff _ |>.mp hn
  -- the normalized logarithm
  set W : ℂ → ℂ := fun Z => W0 Z + C0 / 1023 with hWdef
  have hWd : DifferentiableOn ℂ W (ball (r : ℂ) r) := hW0d.add_const _
  have hWhom : ∀ Z ∈ ball (r : ℂ) r, ((1024 : ℝ) : ℂ) * Z ∈ ball (r : ℂ) r →
      W (((1024 : ℝ) : ℂ) * Z) = ((1024 : ℝ) : ℂ) * W Z := by
    intro Z hZ hDZ
    have hZS : Z ∈ S' := by
      rw [mem_ball_iff_norm] at hDZ ⊢
      calc ‖Z - ((r / 1024 : ℝ) : ℂ)‖ = ‖((1024 : ℝ) : ℂ) * Z - r‖ / 1024 := by
            have h1024 : ‖((1024 : ℝ) : ℂ)‖ = 1024 := by norm_num
            have heq : ((1024 : ℝ) : ℂ) * Z - r = ((1024 : ℝ) : ℂ) * (Z - ((r / 1024 : ℝ) : ℂ)) := by
              push_cast; ring
            rw [heq, norm_mul, h1024]
            ring
        _ < r / 1024 := by linarith
    have := hhconst Z hZS
    simp only [h] at this
    simp only [W]
    push_cast at this ⊢
    linear_combination this
  have hWbd : ∀ Z ∈ ball (r : ℂ) r, A * Z.re ≤ (W Z).re ∧ (W Z).re ≤ B * Z.re := by
    intro Z hZ
    have hre : (W Z).re = green (conj c) b' (E (w Z)) := by
      simp only [W]
      rw [Complex.add_re, Complex.div_ofNat_re, hC0re, zero_div, add_zero]
      rw [green_of_escapes (hEesc Z hZ)]
      have := congrArg (fun x => Real.log ‖x‖) (hW0 Z hZ)
      simp only [Complex.norm_exp, Real.log_exp] at this
      exact this
    rw [hre, ← hgw Z hZ]
    exact hratio _ (hwN Z hZ)
  obtain ⟨l, hl⟩ := eq_real_mul_of_horodisc_homogeneous (D := 1024) (by norm_num) hr hWd hWhom hWbd
  refine ⟨r, hr, l, -(C0 / 1023), fun Z hZ => ?_⟩
  have h1 := hW0 Z hZ
  have h2 := hl Z hZ
  simp only [W] at h2
  show Φ Z = _
  rw [← h1]
  congr 1
  linear_combination h2

end Submission.Obl.basin_graph_saturation_local_equations
