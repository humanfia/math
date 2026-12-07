import Submission.Port.RealIrreducible
import Submission.Obl.symmetric_basin_polynomial_correspondence.PowerRigidity
import Submission.Obl.symmetric_basin_polynomial_correspondence.GreenEndgame

namespace Submission.Obl.symmetric_basin_polynomial_correspondence

open Set Filter Topology Function Metric
open LeanEval.ComplexAnalysis
open scoped ComplexConjugate
open Submission.Obl.basin_graph_saturation_local_equations
open Submission.Obl.root_parabolic_basin_boettcher (Escapes)

/-- Qualitative escape preservation is enough for rigidity along a fixed external access.
The logarithm has positive real part; Schwarz rigidity supplies the missing quantitative bound. -/
theorem access_rigidity_of_escapes {c z : ℂ}
    (hinj : Injective (fun n : ℕ => (Tantibar c)^[n] 0))
    (hfix : (Tantibar c)^[5] z = z)
    (hper : ∀ n : ℕ, 0 < n → n < 5 → (Tantibar c)^[n] z ≠ z)
    (hd1 : deriv ((Tantibar c)^[10]) z = 1)
    (hd2 : deriv (deriv ((Tantibar c)^[10])) z ≠ 0)
    (hconv : Tendsto (fun n : ℕ => (Tantibar c)^[5 * n] c) atTop (𝓝 z))
    {b b' : OpenPartialHomeomorph ℂ ℂ} (hb : IsBoettcher c b) (hb' : IsBoettcher (conj c) b')
    {E : ℂ → ℂ} {N : Set ℂ} (hNo : IsOpen N) (hzN : z ∈ N)
    (hE : DifferentiableOn ℂ E N)
    (hEc : ∀ w ∈ N, E ((Tantibar c)^[10] w) = (Tantibar (conj c))^[10] (E w))
    (hesc : ∀ w ∈ N, Escapes c w → Escapes (conj c) (E w))
    {ξ : ℂ} (hξ : ‖ξ‖ = 1) (hξD : ξ ^ 1024 = ξ)
    (hland : Tendsto (fun s : ℝ => b.symm ((s : ℂ) * ξ)) (𝓝[>] 1) (𝓝 z)) :
    ∃ r > (0 : ℝ), ∃ l : ℝ, ∃ κ : ℂ, ∀ Z ∈ ball (r : ℂ) r,
      b' (E (b.symm (ξ * Complex.exp Z))) = Complex.exp ((l : ℂ) * Z + κ) := by
  obtain ⟨ε, hε, hεN⟩ := Metric.isOpen_iff.mp hNo z hzN
  obtain ⟨δ, hδ, hδb⟩ := hb.symm_near_landing hinj hfix hper hd1 hd2 hconv hξ hland ε hε
  have hexp : ContinuousAt (fun Z : ℂ => ξ * Complex.exp Z) 0 := by fun_prop
  have hnear : ∀ᶠ Z : ℂ in 𝓝 0, dist (ξ * Complex.exp Z) ξ < δ := by
    have he := hexp.tendsto (ball_mem_nhds (ξ * Complex.exp 0) hδ)
    change ∀ᶠ Z : ℂ in 𝓝 0, dist (ξ * Complex.exp Z) (ξ * Complex.exp 0) < _ at he
    simpa only [Complex.exp_zero, mul_one] using he
  obtain ⟨ρ, hρ, hρb⟩ := Metric.eventually_nhds_iff_ball.mp hnear
  let r : ℝ := ρ / 3
  have hr : 0 < r := by positivity
  have hZn : ∀ Z ∈ ball (r : ℂ) r, ‖Z‖ < ρ := by
    intro Z hZ
    have he := norm_le_norm_add_norm_sub' Z (r : ℂ)
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr] at he
    have hbZ := mem_ball_iff_norm.mp hZ
    dsimp [r] at *
    linarith
  have hζ : ∀ Z ∈ ball (r : ℂ) r, 1 < ‖ξ * Complex.exp Z‖ := by
    intro Z hZ
    rw [norm_mul, hξ, one_mul, Complex.norm_exp]
    exact Real.one_lt_exp_iff.mpr (horodisc_re_pos hZ)
  let w : ℂ → ℂ := fun Z => b.symm (ξ * Complex.exp Z)
  have hwN : ∀ Z ∈ ball (r : ℂ) r, w Z ∈ N := by
    intro Z hZ
    apply hεN
    apply mem_ball.mpr
    apply hδb _ (hζ Z hZ)
    have he := hρb Z (mem_ball_zero_iff.mpr (hZn Z hZ))
    simpa only [dist_eq_norm] using he
  have hwesc : ∀ Z ∈ ball (r : ℂ) r, Escapes (conj c) (E (w Z)) :=
    fun Z hZ => hesc _ (hwN Z hZ) (hb.symm_escapes (hζ Z hZ))
  let Φ : ℂ → ℂ := fun Z => b' (E (w Z))
  have hΦnorm : ∀ Z ∈ ball (r : ℂ) r, 1 < ‖Φ Z‖ :=
    fun Z hZ => hb'.one_lt_norm (hwesc Z hZ)
  have hΦd : DifferentiableOn ℂ Φ (ball (r : ℂ) r) := by
    intro Z hZ
    have hdw : DifferentiableAt ℂ w Z :=
      ((hb.symm_analytic _ (by rw [hb.target_eq]; exact hζ Z hZ)).differentiableAt).comp Z
        ((differentiableAt_const ξ).mul differentiableAt_id.cexp)
    have hdE := hE.differentiableAt (hNo.mem_nhds (hwN Z hZ))
    have hdb := (hb'.analytic _ (hb'.mem_source (hwesc Z hZ))).differentiableAt
    exact (hdb.comp Z (hdE.comp Z hdw)).differentiableWithinAt
  have hΦzero : ∀ Z ∈ ball (r : ℂ) r, Φ Z ≠ 0 := by
    intro Z hZ he
    have := hΦnorm Z hZ
    rw [he, norm_zero] at this
    linarith
  obtain ⟨L, hLd, hL⟩ := exists_log_on_ball hΦd hΦzero
  have hLpos : ∀ Z ∈ ball (r : ℂ) r, 0 < (L Z).re := by
    intro Z hZ
    have he := congrArg norm (hL Z hZ)
    rw [Complex.norm_exp] at he
    apply Real.one_lt_exp_iff.mp
    rw [he]
    exact hΦnorm Z hZ
  have hLhom : ∀ Z ∈ ball (r : ℂ) r, (1024 : ℂ) * Z ∈ ball (r : ℂ) r →
      Complex.exp (L ((1024 : ℂ) * Z)) = Complex.exp (L Z) ^ 1024 := by
    intro Z hZ hDZ
    rw [hL _ hDZ, hL _ hZ]
    have hpower : ξ * Complex.exp ((1024 : ℂ) * Z) = (ξ * Complex.exp Z) ^ 1024 := by
      rw [mul_pow, hξD, ← Complex.exp_nat_mul]
      norm_num
    dsimp [Φ, w]
    rw [hpower, ← hb.ten_symm (hζ Z hZ), hEc _ (hwN Z hZ), hb'.apply_ten (hwesc Z hZ)]
  obtain ⟨l, hl, κ, hκ, hpower⟩ := exp_eq_power_of_positive_log hr hLd hLpos hLhom
  refine ⟨r, hr, l, κ, fun Z hZ => ?_⟩
  exact (hL Z hZ).symm.trans (hpower Z hZ)


/-- The symmetric conjugacy acts by a rotation along every parabolic external access once it
preserves escaping points near the parabolic point. -/
theorem BasinConjugacy.horodisc_formula_of_escapes {c z : ℂ} {U : Set ℂ}
    {E : OpenPartialHomeomorph ℂ ℂ} (h : BasinConjugacy c z U E)
    {b : OpenPartialHomeomorph ℂ ℂ} (hb : IsBoettcher c b)
    {V : Set ℂ} (hVo : IsOpen V) (hzV : z ∈ V)
    (hesc : ∀ w ∈ V, Escapes c w → Escapes (conj c) (E w))
    {ξ : ℂ} (hξ : ξ ∈ anglesAt b z) :
    ∃ r > (0 : ℝ), ∃ θ : ℂ, θ ^ 1023 = 1 ∧ ∀ Z ∈ ball (r : ℂ) r,
      conjBoettcher b (E (b.symm (ξ * Complex.exp Z))) = θ * (ξ * Complex.exp Z) := by
  obtain ⟨hcU, hUo, hUc, hUb, hzU, hUmap⟩ := h.basin_props
  obtain ⟨hclU, hSc, hEt, hEa, hEsa, hEU, hEz, hEi, hEc⟩ := h.conjugacy_props
  have hnear := eventually_semiconj h.period hUo hzU hclU hEa hEc
  obtain ⟨D, hDo, hzD, hDS, hDmap, hDc⟩ := reflection_commutes_with_return h.injective h.period
    h.minimal h.multiplier h.simple h.converges h.basin_def h.basin_props hclU hEa hEsa hEU hEz
    hEi hEc hnear
  obtain ⟨N₀, hN₀, hN₀o, hzN₀⟩ := _root_.mem_nhds_iff.mp hnear
  let N : Set ℂ := D ∩ V ∩ N₀
  have hNo : IsOpen N := (hDo.inter hVo).inter hN₀o
  have hzN : z ∈ N := ⟨⟨hzD, hzV⟩, hzN₀⟩
  have hNS : N ⊆ E.source := fun w hw => hDS hw.1.1
  have hEd : DifferentiableOn ℂ (fun w => E w) N := hEa.differentiableOn.mono hNS
  have hEN : ∀ w ∈ N, E ((Tantibar c)^[10] w) = (Tantibar (conj c))^[10] (E w) :=
    fun w hw => hN₀ hw.2
  have hescN : ∀ w ∈ N, Escapes c w → Escapes (conj c) (E w) :=
    fun w hw => hesc w hw.1.2
  have hzK := not_escapes_of_periodic h.period
  have hξD := hb.angle_fixed h.injective h.period h.minimal h.multiplier h.simple h.converges hzK hξ
  obtain ⟨r, hr, l, κ, hacc⟩ := access_rigidity_of_escapes h.injective h.period h.minimal
    h.multiplier h.simple h.converges hb hb.conjugate hNo hzN hEd hEN hescN hξ.1 hξD hξ.2
  have hbc : ∀ y : ℂ, Escapes (conj c) y → b (conj y) = conj (conjBoettcher b y) := by
    intro y _
    rw [conjBoettcher_apply, Complex.conj_conj]
  obtain ⟨θ, hθ, he⟩ := access_exponent_one h.injective h.period h.multiplier h.simple h.converges
    hNo hzN hEd hEz (fun w hw => hDc w hw.1.1) (fun w hw => hEi w (hNS hw)) hEN hescN
    hb hb.conjugate hbc hξ.1 hξD hξ.2 hzK hr hacc
  exact ⟨r, hr, θ, hθ, he⟩

end Submission.Obl.symmetric_basin_polynomial_correspondence
