import Submission.Port.RealIrreducible
import Submission.Obl.basin_graph_saturation_local_equations.Cylinder
import Submission.Obl.basin_graph_saturation_local_equations.AccessFixed
import Submission.Obl.basin_graph_saturation_local_equations.Angles

/-!
# Boxes at the accesses to the parabolic point, and their cylinder projection

For a direction `ξ` fixed by `ζ ↦ ζ ^ 1024` whose ray lands at `z`, the *box* is the set of points
`b⁻¹ (ξ e^Z)` with `Z` in the half-disc `{0 < Re Z, |Z| < δ}`. The backward branch `Z ↦ Z / 1024`
of `F = f^10` maps the box into itself, and its orbits converge to `z`; by o066 they eventually
enter the outgoing coordinate `Ψ`. Reading off `exp (2πi Ψ⁻¹)` there defines the cylinder
projection `cylProj` of the box, which is continuous, maps the ray of `ξ` into the loop of the lift
of that ray, and meets the loop of another direction `ξ'` only if `|ξ' - ξ| ≤ 2 |Z|`.
-/

namespace Submission.Obl.basin_graph_saturation_local_equations

open Set Filter Topology Function Metric
open LeanEval.ComplexAnalysis
open Submission.Obl.root_parabolic_basin_boettcher (Escapes)
open Submission.Obl.periodic_escaping_access_fundamental_loop (Petal Outgoing Access)

variable {c : ℂ} {b : OpenPartialHomeomorph ℂ ℂ}

/-- The point with logarithmic Böttcher coordinate `Z` relative to the direction `ξ`. -/
noncomputable def boxPt (b : OpenPartialHomeomorph ℂ ℂ) (ξ Z : ℂ) : ℂ :=
  b.symm (ξ * Complex.exp Z)

lemma one_lt_norm_dir_mul_exp {ξ Z : ℂ} (hξ : ‖ξ‖ = 1) (hZ : 0 < Z.re) :
    1 < ‖ξ * Complex.exp Z‖ := by
  rw [norm_mul, hξ, one_mul, Complex.norm_exp]; exact Real.one_lt_exp_iff.mpr hZ

lemma re_div_pow_pos {Z : ℂ} (hZ : 0 < Z.re) (n : ℕ) : 0 < (Z / 1024 ^ n).re := by
  have h : (Z / 1024 ^ n).re = Z.re / 1024 ^ n := by
    rw [show (1024 : ℂ) ^ n = ((1024 ^ n : ℝ) : ℂ) by push_cast; rfl, Complex.div_ofReal_re]
  rw [h]; positivity

lemma norm_div_pow_le {Z : ℂ} (n : ℕ) : ‖Z / 1024 ^ n‖ ≤ ‖Z‖ := by
  rw [norm_div, norm_pow]
  exact div_le_self (norm_nonneg _) (one_le_pow₀ (by norm_num))

lemma boxPt_escapes (hb : IsBoettcher c b) {ξ Z : ℂ} (hξ : ‖ξ‖ = 1) (hZ : 0 < Z.re) :
    Escapes c (boxPt b ξ Z) :=
  hb.symm_escapes (one_lt_norm_dir_mul_exp hξ hZ)

lemma apply_boxPt (hb : IsBoettcher c b) {ξ Z : ℂ} (hξ : ‖ξ‖ = 1) (hZ : 0 < Z.re) :
    b (boxPt b ξ Z) = ξ * Complex.exp Z :=
  hb.apply_symm (one_lt_norm_dir_mul_exp hξ hZ)

/-- The backward branch: `F (boxPt (Z / 1024)) = boxPt Z`. -/
lemma ten_boxPt (hb : IsBoettcher c b) {ξ Z : ℂ} (hξ : ‖ξ‖ = 1) (hξD : ξ ^ 1024 = ξ)
    (hZ : 0 < Z.re) : (Tantibar c)^[10] (boxPt b ξ (Z / 1024)) = boxPt b ξ Z := by
  have hZ' : 0 < (Z / 1024).re := by simpa using re_div_pow_pos hZ 1
  rw [boxPt, hb.ten_symm (one_lt_norm_dir_mul_exp hξ hZ'), mul_pow, hξD,
    ← Complex.exp_nat_mul, boxPt]
  congr 2
  push_cast
  field_simp

lemma ten_boxPt_succ (hb : IsBoettcher c b) {ξ Z : ℂ} (hξ : ‖ξ‖ = 1) (hξD : ξ ^ 1024 = ξ)
    (hZ : 0 < Z.re) (n : ℕ) :
    (Tantibar c)^[10] (boxPt b ξ (Z / 1024 ^ (n + 1))) = boxPt b ξ (Z / 1024 ^ n) := by
  have h := ten_boxPt hb hξ hξD (re_div_pow_pos hZ n)
  rwa [div_div, ← pow_succ] at h

/-- Box points are uniformly close to the landing point of the direction. -/
lemma boxPt_near {z : ℂ}
    (hinj : Function.Injective (fun n : ℕ => (Tantibar c)^[n] 0))
    (hfix : (Tantibar c)^[5] z = z)
    (hper : ∀ n : ℕ, 0 < n → n < 5 → (Tantibar c)^[n] z ≠ z)
    (hd : deriv ((Tantibar c)^[10]) z = 1)
    (hd2 : deriv (deriv ((Tantibar c)^[10])) z ≠ 0)
    (ht : Tendsto (fun n : ℕ => (Tantibar c)^[5 * n] c) atTop (𝓝 z))
    (hb : IsBoettcher c b) {ξ : ℂ} (hξ : ‖ξ‖ = 1)
    (hland : Tendsto (fun s : ℝ => b.symm ((s : ℂ) * ξ)) (𝓝[>] 1) (𝓝 z)) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > (0 : ℝ), ∀ Z : ℂ, 0 < Z.re → ‖Z‖ < δ → dist (boxPt b ξ Z) z < ε := by
  obtain ⟨δ₀, hδ₀, hδ₀c⟩ := hb.symm_near_landing hinj hfix hper hd hd2 ht hξ hland ε hε
  refine ⟨min (δ₀ / 2) 1, by positivity, fun Z hZ hZδ => ?_⟩
  apply hδ₀c _ (one_lt_norm_dir_mul_exp hξ hZ)
  have hZ1 : ‖Z‖ ≤ 1 := hZδ.le.trans (min_le_right _ _)
  rw [show ξ * Complex.exp Z - ξ = ξ * (Complex.exp Z - 1) by ring, norm_mul, hξ, one_mul]
  calc ‖Complex.exp Z - 1‖ ≤ 2 * ‖Z‖ := Complex.norm_exp_sub_one_le hZ1
    _ < 2 * (δ₀ / 2) := by linarith [hZδ.trans_le (min_le_left _ _)]
    _ = δ₀ := by ring

/-- The backward orbit of a box point converges to the landing point. -/
lemma tendsto_boxPt_orbit {z : ℂ}
    (hinj : Function.Injective (fun n : ℕ => (Tantibar c)^[n] 0))
    (hfix : (Tantibar c)^[5] z = z)
    (hper : ∀ n : ℕ, 0 < n → n < 5 → (Tantibar c)^[n] z ≠ z)
    (hd : deriv ((Tantibar c)^[10]) z = 1)
    (hd2 : deriv (deriv ((Tantibar c)^[10])) z ≠ 0)
    (ht : Tendsto (fun n : ℕ => (Tantibar c)^[5 * n] c) atTop (𝓝 z))
    (hb : IsBoettcher c b) {ξ : ℂ} (hξ : ‖ξ‖ = 1)
    (hland : Tendsto (fun s : ℝ => b.symm ((s : ℂ) * ξ)) (𝓝[>] 1) (𝓝 z)) {Z : ℂ}
    (hZ : 0 < Z.re) :
    Tendsto (fun n : ℕ => boxPt b ξ (Z / 1024 ^ n)) atTop (𝓝 z) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨δ, hδ, hδc⟩ := boxPt_near hinj hfix hper hd hd2 ht hb hξ hland hε
  have hlim : Tendsto (fun n : ℕ => ‖Z‖ / 1024 ^ n) atTop (𝓝 0) := by
    have := tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 1024 : ℝ)) (by norm_num)
      (by norm_num)
    have h2 := this.const_mul ‖Z‖
    rw [mul_zero] at h2
    refine h2.congr fun n => ?_
    rw [one_div, inv_pow, div_eq_mul_inv]
  obtain ⟨N, hN⟩ := (hlim.eventually (gt_mem_nhds hδ)).exists_forall_of_atTop
  refine ⟨N, fun n hn => hδc _ (re_div_pow_pos hZ n) ?_⟩
  rw [norm_div, norm_pow]
  simpa using hN n hn

section Projection

variable {z : ℂ} {Ψ : ℂ → ℂ} {R : ℝ}

open Classical in
/-- The cylinder projection of the box point with coordinate `Z`: `exp (2πi ζ)` for any `ζ` far
out with `Ψ ζ` on the backward orbit of the box point. -/
noncomputable def cylProj (Ψ : ℂ → ℂ) (S₀ : ℝ) (b : OpenPartialHomeomorph ℂ ℂ) (ξ Z : ℂ) : ℂ :=
  if h : ∃ p : ℕ × ℂ, p.2.re < -S₀ ∧ Ψ p.2 = boxPt b ξ (Z / 1024 ^ p.1) then
    Complex.exp (2 * Real.pi * Complex.I * (Classical.choose h).2) else 0

variable (hb : IsBoettcher c b) {ξ : ℂ} (hξ : ‖ξ‖ = 1) (hξD : ξ ^ 1024 = ξ)
  (hΨ : Outgoing ((Tantibar c)^[5]) z Ψ R) {S₀ ε δ : ℝ} (hS₀ : R + 2 ≤ S₀)
  (hinjF : InjOn ((Tantibar c)^[10]) (ball z ε))
  (hΨε : ∀ ζ : ℂ, ζ.re < -S₀ → Ψ ζ ∈ ball z ε)
  (hboxε : ∀ W : ℂ, 0 < W.re → ‖W‖ < δ → boxPt b ξ W ∈ ball z ε)

include hb hξ hξD hΨ hS₀ hinjF hΨε hboxε in
/-- Far out, the outgoing coordinate follows the backward orbit of a box point. -/
lemma outgoing_follows_orbit {Z : ℂ} (hZ : 0 < Z.re) (hZδ : ‖Z‖ < δ) {n : ℕ} {ζ : ℂ}
    (hζ : ζ.re < -S₀) (hΨζ : Ψ ζ = boxPt b ξ (Z / 1024 ^ n)) :
    ∀ k : ℕ, Ψ (ζ - k) = boxPt b ξ (Z / 1024 ^ (n + k)) := by
  intro k
  induction k with
  | zero => simpa using hΨζ
  | succ k ih =>
    have hre : (ζ - ((k + 1 : ℕ) : ℂ)).re < -S₀ := by
      simp only [Complex.sub_re, Complex.natCast_re]; push_cast; linarith
    have h1 : (Tantibar c)^[10] (Ψ (ζ - ((k + 1 : ℕ) : ℂ))) = Ψ (ζ - k) := by
      have := hΨ.feq2 (ξ := ζ - ((k + 1 : ℕ) : ℂ)) (by linarith)
      rw [← Function.iterate_add_apply] at this
      rw [this]; congr 1; push_cast; ring
    have h2 := ten_boxPt_succ hb hξ hξD hZ (n + k)
    apply hinjF (hΨε _ hre)
      (hboxε _ (re_div_pow_pos hZ _) ((norm_div_pow_le _).trans_lt hZδ))
    rw [h1, ih, ← add_assoc, h2]

include hb hξ hξD hΨ hS₀ hinjF hΨε hboxε in
/-- **The cylinder projection is read off any far-out point of the backward orbit.** -/
lemma cylProj_eq {Z : ℂ} (hZ : 0 < Z.re) (hZδ : ‖Z‖ < δ) {n : ℕ} {ζ : ℂ}
    (hζ : ζ.re < -S₀) (hΨζ : Ψ ζ = boxPt b ξ (Z / 1024 ^ n)) :
    cylProj Ψ S₀ b ξ Z = Complex.exp (2 * Real.pi * Complex.I * ζ) := by
  have h : ∃ p : ℕ × ℂ, p.2.re < -S₀ ∧ Ψ p.2 = boxPt b ξ (Z / 1024 ^ p.1) := ⟨(n, ζ), hζ, hΨζ⟩
  rw [cylProj, dif_pos h]
  obtain ⟨hζ', hΨζ'⟩ := Classical.choose_spec h
  have hfol : ∀ {n : ℕ} {ζ : ℂ}, ζ.re < -S₀ → Ψ ζ = boxPt b ξ (Z / 1024 ^ n) →
      ∀ k : ℕ, Ψ (ζ - k) = boxPt b ξ (Z / 1024 ^ (n + k)) := fun hζ hΨζ =>
    outgoing_follows_orbit hb hξ hξD hΨ hS₀ hinjF hΨε hboxε hZ hZδ hζ hΨζ
  have hHR : ∀ w : ℂ, w.re < -S₀ → w ∈ {ξ : ℂ | ξ.re < -R} := fun w hw => by
    show w.re < -R
    linarith
  have hexpk : ∀ k : ℕ, Complex.exp (2 * Real.pi * Complex.I * k) = 1 := fun k => by
    rw [show 2 * (Real.pi : ℂ) * Complex.I * k = (k : ℂ) * (2 * Real.pi * Complex.I) by ring]
    exact Complex.exp_nat_mul_two_pi_mul_I k
  have key : ∀ (m : ℕ) (ζ' : ℂ), ζ'.re < -S₀ → Ψ ζ' = boxPt b ξ (Z / 1024 ^ m) →
      Complex.exp (2 * Real.pi * Complex.I * ζ') = Complex.exp (2 * Real.pi * Complex.I * ζ) := by
    intro m ζ' hζ' hΨζ'
    rcases le_total n m with hnm | hmn
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hnm
      have h1 := hfol hζ hΨζ k
      have hre : (ζ - k).re < -S₀ := by
        simp only [Complex.sub_re, Complex.natCast_re]; linarith [(Nat.cast_nonneg k : (0:ℝ) ≤ k)]
      have h2 : ζ - k = ζ' := hΨ.inj (hHR _ hre) (hHR _ hζ') (h1.trans hΨζ'.symm)
      rw [← h2, mul_sub, Complex.exp_sub, hexpk, div_one]
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hmn
      have h1 := hfol hζ' hΨζ' k
      have hre : (ζ' - k).re < -S₀ := by
        simp only [Complex.sub_re, Complex.natCast_re]; linarith [(Nat.cast_nonneg k : (0:ℝ) ≤ k)]
      have h2 : ζ' - k = ζ := hΨ.inj (hHR _ hre) (hHR _ hζ) (h1.trans hΨζ.symm)
      rw [← h2, mul_sub, Complex.exp_sub, hexpk, div_one]
  exact key _ _ hζ' hΨζ'

include hb hξ hξD hΨ hS₀ hinjF hΨε hboxε in
/-- **The cylinder projection is continuous on the box**, given far-out orbit points. -/
lemma continuousAt_cylProj
    (hex : ∀ Z : ℂ, 0 < Z.re → ‖Z‖ < δ →
      ∃ n : ℕ, ∃ ζ : ℂ, ζ.re < -S₀ ∧ Ψ ζ = boxPt b ξ (Z / 1024 ^ n))
    {Z : ℂ} (hZ : 0 < Z.re) (hZδ : ‖Z‖ < δ) : ContinuousAt (cylProj Ψ S₀ b ξ) Z := by
  obtain ⟨n, ζ, hζ, hΨζ⟩ := hex Z hZ hZδ
  rw [Metric.continuousAt_iff]
  intro ε' hε'
  -- continuity of `exp (2πi ·)` at `ζ`
  have hexpc : ContinuousAt (fun w : ℂ => Complex.exp (2 * Real.pi * Complex.I * w)) ζ := by
    fun_prop
  obtain ⟨ρ₁, hρ₁, hρ₁c⟩ := Metric.continuousAt_iff.mp hexpc ε' hε'
  set ρ := min ρ₁ (-S₀ - ζ.re) with hρ
  have hρpos : 0 < ρ := lt_min hρ₁ (by linarith)
  have hball : ball ζ ρ ⊆ {w : ℂ | w.re < -S₀} := by
    intro w hw
    rw [mem_ball, dist_eq_norm] at hw
    have := Complex.abs_re_le_norm (w - ζ)
    rw [Complex.sub_re] at this
    show w.re < -S₀
    have := (abs_le.mp this).2
    linarith [min_le_right ρ₁ (-S₀ - ζ.re)]
  have hballR : ball ζ ρ ⊆ {w : ℂ | w.re < -R} := fun w hw => by
    have : w.re < -S₀ := hball hw
    show w.re < -R
    linarith
  have hopen := Outgoing.isOpen_image hΨ hballR isOpen_ball
  -- the orbit point depends continuously on `Z`
  have hcont : ContinuousAt (fun W : ℂ => boxPt b ξ (W / 1024 ^ n)) Z := by
    have h1 : ContinuousAt (fun W : ℂ => ξ * Complex.exp (W / 1024 ^ n)) Z := by fun_prop
    have h2 : ContinuousAt b.symm (ξ * Complex.exp (Z / 1024 ^ n)) :=
      hb.symm_continuousOn.continuousAt
        ((isOpen_lt continuous_const continuous_norm).mem_nhds
          (one_lt_norm_dir_mul_exp hξ (re_div_pow_pos hZ n)))
    exact ContinuousAt.comp (g := b.symm) (f := fun W : ℂ => ξ * Complex.exp (W / 1024 ^ n)) h2 h1
  have hmem : boxPt b ξ (Z / 1024 ^ n) ∈ Ψ '' ball ζ ρ := ⟨ζ, mem_ball_self hρpos, hΨζ⟩
  obtain ⟨σ₁, hσ₁, hσ₁c⟩ := Metric.mem_nhds_iff.mp (hcont.preimage_mem_nhds (hopen.mem_nhds hmem))
  have hboxo : IsOpen {W : ℂ | 0 < W.re ∧ ‖W‖ < δ} :=
    (isOpen_lt continuous_const Complex.continuous_re).inter
      (isOpen_lt continuous_norm continuous_const)
  obtain ⟨σ₂, hσ₂, hσ₂c⟩ := Metric.isOpen_iff.mp hboxo Z ⟨hZ, hZδ⟩
  refine ⟨min σ₁ σ₂, lt_min hσ₁ hσ₂, fun W hW => ?_⟩
  have hW1 : W ∈ ball Z σ₁ := mem_ball.mpr (lt_of_lt_of_le hW (min_le_left _ _))
  have hW2 : W ∈ ball Z σ₂ := mem_ball.mpr (lt_of_lt_of_le hW (min_le_right _ _))
  obtain ⟨hWre, hWδ⟩ := hσ₂c hW2
  obtain ⟨ζ', hζ'ρ, hΨζ'⟩ := hσ₁c hW1
  rw [cylProj_eq hb hξ hξD hΨ hS₀ hinjF hΨε hboxε hWre hWδ (hball hζ'ρ) hΨζ',
    cylProj_eq hb hξ hξD hΨ hS₀ hinjF hΨε hboxε hZ hZδ hζ hΨζ]
  exact hρ₁c (lt_of_lt_of_le (mem_ball.mp hζ'ρ) (min_le_left _ _))

end Projection

section Rays

variable {z : ℂ} {Ψ : ℂ → ℂ} {R : ℝ}
  (hb : IsBoettcher c b) (hΨ : Outgoing ((Tantibar c)^[5]) z Ψ R) {S₀ : ℝ} (hS₀ : R + 2 ≤ S₀)

/-- The ray point of logarithmic radius `t` is the box point of the real coordinate `t`. -/
lemma rayCurve_eq_boxPt {ξ : ℂ} (s : ℝ) :
    rayCurve b ξ s = boxPt b ξ (((1024 : ℝ) ^ s : ℝ) : ℂ) := by
  rw [rayCurve, boxPt, rayRadius, Complex.ofReal_exp, mul_comm]

include hb hΨ hS₀ in
/-- **A box point on the loop of a direction `ξ'` has `ξ'` close to `ξ`.** -/
lemma cylProj_mem_loop {ξ ξ' : ℂ} (hξ : ‖ξ‖ = 1) (hξ' : ‖ξ'‖ = 1)
    {η' : ℝ → ℂ} {a' : ℝ} (hη'1 : ∀ s, η' (s + 1) = η' s + 1)
    (hη'a : ∀ s ≤ a', (η' s).re < -R - 2 ∧ Ψ (η' s) = rayCurve b ξ' s)
    (hγ' : Access ((Tantibar c)^[5]) z (rayCurve b ξ'))
    {Z : ℂ} (hZ : 0 < Z.re) (hZ1 : ‖Z‖ ≤ 1) {n : ℕ} {ζ : ℂ} (hζ : ζ.re < -S₀)
    (hΨζ : Ψ ζ = boxPt b ξ (Z / 1024 ^ n)) {s : ℝ}
    (hs : Complex.exp (2 * Real.pi * Complex.I * η' s) = Complex.exp (2 * Real.pi * Complex.I * ζ)) :
    ‖ξ' - ξ‖ ≤ 2 * ‖Z‖ := by
  obtain ⟨m, hm⟩ := Complex.exp_eq_exp_iff_exists_int.mp hs
  -- `ζ` lies on the lift of the ray of `ξ'`
  have h2pi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, Complex.I_ne_zero]
  have hζη : ζ = η' (s + (-m : ℤ)) := by
    rw [add_int_of_add_one hη'1]
    apply mul_left_cancel₀ h2pi
    push_cast
    linear_combination -hm
  have hfar : (η' (s + (-m : ℤ))).re < -R - 1 / 2 := by rw [← hζη]; linarith
  have hray := lift_far hΨ hγ' hη'1 hη'a hfar
  rw [← hζη, hΨζ, rayCurve_eq_boxPt] at hray
  -- compare Böttcher coordinates
  set W := Z / 1024 ^ n with hW
  have hWre : 0 < W.re := re_div_pow_pos hZ n
  have hb1 := apply_boxPt hb hξ hWre
  have hb2 := apply_boxPt hb hξ' (show 0 < ((((1024 : ℝ) ^ (s + (-m : ℤ)) : ℝ) : ℂ)).re by
    rw [Complex.ofReal_re]; positivity)
  rw [hray] at hb1
  rw [hb1] at hb2
  -- `ξ' = ξ e^{W - t}` with `t` real, so `|ξ'| = 1` forces `ξ' = ξ e^{i Im W}`
  set t : ℝ := (1024 : ℝ) ^ (s + (-m : ℤ)) with ht
  have hexp : ξ' = ξ * Complex.exp (W - t) := by
    rw [Complex.exp_sub, ← mul_div_assoc, hb2, mul_div_cancel_right₀ _ (Complex.exp_ne_zero _)]
  have hnorm : ‖Complex.exp (W - t)‖ = 1 := by
    have := congrArg norm hexp
    rwa [norm_mul, hξ, one_mul, hξ', eq_comm] at this
  rw [Complex.norm_exp] at hnorm
  have hre0 : (W - t).re = 0 := by
    have := Real.exp_eq_one_iff _ |>.mp hnorm
    exact this
  have hWt : W - t = ((W.im : ℝ) : ℂ) * Complex.I := by
    apply Complex.ext
    · simp only [Complex.mul_re, Complex.ofReal_re, Complex.I_re, mul_zero, Complex.ofReal_im,
        Complex.I_im, mul_one, sub_zero]
      exact hre0
    · simp [Complex.sub_im]
  have hWim : |W.im| ≤ ‖Z‖ := (Complex.abs_im_le_norm W).trans (norm_div_pow_le n)
  have hsmall : ‖((W.im : ℝ) : ℂ) * Complex.I‖ ≤ 1 := by
    rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
    linarith
  rw [hexp, hWt, show ξ * Complex.exp (((W.im : ℝ) : ℂ) * Complex.I) - ξ =
    ξ * (Complex.exp (((W.im : ℝ) : ℂ) * Complex.I) - 1) by ring, norm_mul, hξ, one_mul]
  calc ‖Complex.exp (((W.im : ℝ) : ℂ) * Complex.I) - 1‖
      ≤ 2 * ‖((W.im : ℝ) : ℂ) * Complex.I‖ := Complex.norm_exp_sub_one_le hsmall
    _ = 2 * |W.im| := by
        rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
    _ ≤ 2 * ‖Z‖ := by linarith

end Rays

end Submission.Obl.basin_graph_saturation_local_equations
