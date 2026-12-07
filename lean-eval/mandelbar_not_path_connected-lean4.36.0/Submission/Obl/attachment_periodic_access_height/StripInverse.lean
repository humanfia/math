import Submission.Port.RealIrreducible
import Submission.Obl.attachment_periodic_access_height.StripExtension
import Submission.Obl.attachment_periodic_access_height.CycleBounds
import Submission.Obl.attachment_periodic_access_height.NearTranslation

/-!
# The inverse Fatou coordinate continued along the middle strip

At a simple parabolic parameter (`Data c z`) with a normalized attracting coordinate `Φ` on `U`
(`Att c z Φ U`), points of the critical orbit inside `U` have heights `±t`, where `t` is the
eventual critical height (`critical_orbit_height`). Hence the inverse `Φ⁻¹` continues along the strip
`{|Im ζ| < h}`, `h ≤ |t|`, to an injective holomorphic `χ` with `F_c ∘ χ = χ ∘ (· + 1)`
(`exists_strip_inverse`): the critical values of `F_c = f_c^10` are `f_c^k(c)`, `k < 10`, and an
orbit reaching `Φ⁻¹` of the strip never meets them.
-/

open Complex Filter Topology Set Function Metric Polynomial
open scoped ComplexConjugate
open LeanEval.ComplexAnalysis Submission.Seed.Mandelbar

namespace Submission.Obl.attachment_periodic_access_height

/-- `F_c = f_c^10` as a polynomial. -/
noncomputable def tenPoly (c : ℂ) : ℂ[X] := (secondIterate c).comp^[5] X

lemma tenPoly_eval (c w : ℂ) : (tenPoly c).eval w = (Tantibar c)^[10] w := by
  rw [tenPoly, iterate_comp_eval, eval_X, show (10 : ℕ) = 2 * 5 from rfl, iterate_two_mul]

lemma tenPoly_eval_fun (c : ℂ) : (fun w => (tenPoly c).eval w) = (Tantibar c)^[10] := by
  funext w; exact tenPoly_eval c w

lemma tenPoly_derivative_eval (c w : ℂ) :
    (tenPoly c).derivative.eval w = deriv ((Tantibar c)^[10]) w := by
  rw [← Polynomial.deriv, tenPoly_eval_fun]

/-- The critical values of `F_c` are among `f_c^k(c)`, `k < 10`. -/
lemma critical_value_mem {c w : ℂ} (h : deriv ((Tantibar c)^[10]) w = 0) :
    ∃ k < 10, (Tantibar c)^[10] w = (Tantibar c)^[k] c := by
  have hn := norm_deriv_iterate_ten_eq_prod c w
  rw [h, norm_zero] at hn
  obtain ⟨j, hj, hj0⟩ := Finset.prod_eq_zero_iff.mp hn.symm
  have hj10 : j < 10 := Finset.mem_range.mp hj
  have hfj : (Tantibar c)^[j] w = 0 := by
    have : ‖(Tantibar c)^[j] w‖ = 0 := by linarith [norm_nonneg ((Tantibar c)^[j] w)]
    exact norm_eq_zero.mp this
  refine ⟨9 - j, by omega, ?_⟩
  have h10 : (10 : ℕ) = (9 - j) + 1 + j := by omega
  rw [h10, Function.iterate_add_apply, Function.iterate_add_apply, hfj, Function.iterate_one]
  congr 1
  simp [Tantibar]

/-- Orbits in `U` and the critical orbit: every critical orbit point in `U` has height `±t`. -/
theorem critical_orbit_height {c z : ℂ} {Φ : ℂ → ℂ} {U : Set ℂ} (hD : Data c z)
    (hA : Att c z Φ U) {t₀ : ℝ}
    (ht₀ : ∀ᶠ n : ℕ in atTop, (Φ ((Tantibar c)^[10 * n] c)).im = t₀)
    {N : ℕ} (hN : (Tantibar c)^[N] c ∈ U) : |(Φ ((Tantibar c)^[N] c)).im| = |t₀| := by
  obtain ⟨-, -, hz5, hper, -, -, hcz⟩ := hD
  obtain ⟨-, -, hU5, hUz, -, -, hΦ5, -, hev⟩ := hA
  have hF : ∀ w ∈ U, (Tantibar c)^[10] w ∈ U ∧ Φ ((Tantibar c)^[10] w) = Φ w + 1 := by
    intro w hw
    have h1 := hU5 hw
    rw [show (10 : ℕ) = 5 + 5 from rfl, Function.iterate_add_apply]
    refine ⟨hU5 h1, ?_⟩
    rw [hΦ5 _ h1, hΦ5 w hw]
    simp only [map_add, Complex.conj_conj, map_div₀, map_one, map_ofNat]
    ring
  have hFm : ∀ m : ℕ, ∀ w ∈ U, (Tantibar c)^[10 * m] w ∈ U ∧
      (Φ ((Tantibar c)^[10 * m] w)).im = (Φ w).im := by
    intro m
    induction m with
    | zero => intro w hw; simpa using hw
    | succ m ih =>
      intro w hw
      obtain ⟨h1, h2⟩ := ih w hw
      rw [show 10 * (m + 1) = 10 + 10 * m by ring, Function.iterate_add_apply]
      obtain ⟨h3, h4⟩ := hF _ h1
      refine ⟨h3, ?_⟩
      rw [h4, Complex.add_im, Complex.one_im, add_zero, h2]
  set q := N / 10 with hq
  set k := N % 10 with hk
  have hNqk : N = k + 10 * q := by omega
  have hk10 : k < 10 := Nat.mod_lt _ (by norm_num)
  -- the points `F^m (f^N c) = f^k (F^(q+m) c)`
  have horbit : ∀ m : ℕ, (Tantibar c)^[10 * m] ((Tantibar c)^[N] c) =
      (Tantibar c)^[k] ((Tantibar c)^[10 * (q + m)] c) := by
    intro m
    rw [← Function.iterate_add_apply, ← Function.iterate_add_apply, hNqk]
    congr 1
    ring
  obtain ⟨M₀, hM₀⟩ := eventually_atTop.mp (hev.and ht₀)
  by_cases hk5 : k % 5 = 0
  · have hk' : k = 0 ∨ k = 5 := by omega
    obtain ⟨hU', him⟩ := hFm M₀ _ hN
    obtain ⟨hcU, hct⟩ := hM₀ (q + M₀) (by omega)
    rw [horbit] at hU' him
    rcases hk' with hk0 | hk0
    · rw [hk0, Function.iterate_zero, id] at him
      rw [← him, hct]
    · rw [hk0, hΦ5 _ hcU] at him
      simp only [Complex.add_im, Complex.conj_im] at him
      norm_num at him
      rw [← him, hct, abs_neg]
  · exfalso
    -- the orbit converges to `z` and to `f^k z`
    have h1 : Tendsto (fun m : ℕ => (Tantibar c)^[10 * m] ((Tantibar c)^[N] c)) atTop (𝓝 z) := by
      have := hUz _ hN
      exact this
    have h2 : Tendsto (fun m : ℕ => (Tantibar c)^[10 * m] ((Tantibar c)^[N] c)) atTop
        (𝓝 ((Tantibar c)^[k] z)) := by
      simp_rw [horbit]
      have hcont : Continuous ((Tantibar c)^[k]) :=
        (Submission.Seed.Mandelbar.continuous_iterate_tantibar k).comp
          (continuous_const.prodMk continuous_id)
      apply (hcont.tendsto z).comp
      have h3 : Tendsto (fun m : ℕ => 2 * (q + m)) atTop atTop :=
        Filter.tendsto_atTop_atTop.mpr (fun b => ⟨b, fun m hm => by omega⟩)
      have := hcz.comp h3
      refine this.congr (fun m => ?_)
      simp only [Function.comp]
      congr 1
      ring
    have heq := tendsto_nhds_unique h2 h1
    -- `f^k z = f^(k mod 5) z ≠ z`
    have hk5' : (Tantibar c)^[k] z = (Tantibar c)^[k % 5] z := by
      have hkk : k = k % 5 + 5 * (k / 5) := by omega
      have hfix : ∀ j : ℕ, (Tantibar c)^[5 * j] z = z := by
        intro j
        induction j with
        | zero => rfl
        | succ j ih =>
          rw [show 5 * (j + 1) = 5 + 5 * j by ring, Function.iterate_add_apply, ih, hz5]
      conv_lhs => rw [hkk, Function.iterate_add_apply, hfix]
    rw [hk5'] at heq
    exact hper (k % 5) (by omega) (Nat.mod_lt _ (by norm_num)) heq

/-- **The strip inverse.** -/
theorem exists_strip_inverse {c z : ℂ} {Φ : ℂ → ℂ} {U : Set ℂ} (hD : Data c z)
    (hA : Att c z Φ U) {t₀ : ℝ}
    (ht₀ : ∀ᶠ n : ℕ in atTop, (Φ ((Tantibar c)^[10 * n] c)).im = t₀)
    {h : ℝ} (hh : 0 < h) (hht : h ≤ |t₀|) :
    ∃ χ : ℂ → ℂ, DifferentiableOn ℂ χ {ξ : ℂ | |ξ.im| < h} ∧
      InjOn χ {ξ : ℂ | |ξ.im| < h} ∧
      (∀ ξ : ℂ, |ξ.im| < h → (Tantibar c)^[10] (χ ξ) = χ (ξ + 1)) ∧
      ∃ R₁ : ℝ, ∀ ξ : ℂ, R₁ < ξ.re → |ξ.im| < h → χ ξ ∈ U ∧ Φ (χ ξ) = ξ := by
  have hA₀ := hA
  obtain ⟨hUo, -, hU5, -, hΦd, hΦi, hΦ5, hcover, -⟩ := hA
  obtain ⟨R₀, hR₀⟩ := hcover
  obtain ⟨Θ, hΦUo, hΘU, hΘΦ, hΦΘ, hΘd⟩ := exists_holomorphic_inverse hUo hΦd hΦi
  have hhalf : ∀ ξ : ℂ, R₀ < ξ.re → ξ ∈ Φ '' U := fun ξ hξ => by
    obtain ⟨w, hw, hwξ⟩ := hR₀ ξ hξ
    exact ⟨w, hw, hwξ⟩
  have hF : ∀ w ∈ U, (Tantibar c)^[10] w ∈ U ∧ Φ ((Tantibar c)^[10] w) = Φ w + 1 := by
    intro w hw
    have h1 := hU5 hw
    rw [show (10 : ℕ) = 5 + 5 from rfl, Function.iterate_add_apply]
    refine ⟨hU5 h1, ?_⟩
    rw [hΦ5 _ h1, hΦ5 w hw]
    simp only [map_add, Complex.conj_conj, map_div₀, map_one, map_ofNat]
    ring
  -- the polynomial and the regular values
  set p := tenPoly c with hp
  set CV : Set ℂ := (fun k : ℕ => (Tantibar c)^[k] c) '' Iio 10 with hCV
  have hCVf : CV.Finite := (finite_Iio 10).image _
  set B : Set ℂ := CVᶜ with hB
  have hBo : IsOpen B := hCVf.isClosed.isOpen_compl
  have hcrit : ∀ w : ℂ, p.eval w ∈ B → p.derivative.eval w ≠ 0 := by
    intro w hw h0
    rw [hp, tenPoly_derivative_eval] at h0
    obtain ⟨k, hk, hkw⟩ := critical_value_mem h0
    apply hw
    rw [hp, tenPoly_eval, hkw]
    exact ⟨k, hk, rfl⟩
  have hcov : IsCoveringMapOn p.eval B := by
    apply p.isCoveringMapOn_eval.mono
    intro y hy hyc
    obtain ⟨w, hw, rfl⟩ := hyc
    exact hcrit w hy hw
  have hiterp : ∀ (n : ℕ) (w : ℂ), p.eval^[n] w = (Tantibar c)^[10 * n] w := by
    intro n
    induction n with
    | zero => intro w; simp
    | succ n ih =>
      intro w
      rw [Function.iterate_succ_apply', ih, hp, tenPoly_eval, ← Function.iterate_add_apply]
      congr 1
      ring
  -- the extension
  have hstrip_sub : ∀ ξ : ℂ, R₀ < ξ.re → ξ ∈ Φ '' U := hhalf
  obtain ⟨χ, hχd, hχi, hχF, hχΘ⟩ := exists_strip_extension p hBo hcov hcrit (Θ := Θ) (R := R₀) hh
    (hΘd.mono fun ξ hξ => hhalf ξ hξ.1)
    (fun ξ hξ ξ' hξ' he => by rw [← hΦΘ ξ (hhalf ξ hξ.1), he, hΦΘ ξ' (hhalf ξ' hξ'.1)])
    (fun ξ h1 _ => by
      have hΘξ := hΘU (hhalf ξ h1)
      obtain ⟨h3, h4⟩ := hF _ hΘξ
      rw [hΦΘ ξ (hhalf ξ h1)] at h4
      rw [hp, tenPoly_eval, ← hΘΦ _ h3, h4])
    (fun w ξ n h1 h2 he => by
      intro hwCV
      obtain ⟨k, hk, rfl⟩ := hwCV
      rw [hiterp, ← Function.iterate_add_apply] at he
      have hmem : (Tantibar c)^[10 * n + k] c ∈ U := by rw [he]; exact hΘU (hhalf ξ h1)
      have hht' := critical_orbit_height hD hA₀ ht₀ hmem
      rw [he, hΦΘ ξ (hhalf ξ h1)] at hht'
      linarith)
  refine ⟨χ, hχd, hχi, fun ξ hξ => ?_, R₀, fun ξ h1 h2 => ?_⟩
  · rw [← tenPoly_eval, ← hp]
    exact hχF ξ hξ
  · rw [hχΘ ξ h1 h2]
    exact ⟨hΘU (hhalf ξ h1), hΦΘ ξ (hhalf ξ h1)⟩

end Submission.Obl.attachment_periodic_access_height
