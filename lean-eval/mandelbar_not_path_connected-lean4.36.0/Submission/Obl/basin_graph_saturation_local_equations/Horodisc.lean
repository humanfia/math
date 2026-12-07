import Submission.Port.RealIrreducible
import Submission.Obl.basin_graph_saturation_local_equations.FixedAngles
import Submission.Obl.basin_graph_saturation_local_equations.AccessRigidity
import Submission.Obl.basin_graph_saturation_local_equations.Marking
import Submission.Obl.basin_graph_saturation_local_equations.BoettcherConj

/-!
# The horodisc formula at every angle landing at the parabolic point

Under the hypotheses of the main theorem, together with the two-sided Green comparison on a
neighbourhood `V` of the parabolic point, every external angle `ξ` landing at `z` satisfies
`b' (E (b⁻¹ (ξ e^Z))) = θ ξ e^Z` on a horodisc at `0`, with `θ ^ 1023 = 1` and
`b' = conjBoettcher b`. This assembles `IsBoettcher.angle_fixed` (the angle is fixed),
x0169's `access_rigidity` (a power law on the access) and `access_exponent_one` (the exponent
is one).
-/

namespace Submission.Obl.basin_graph_saturation_local_equations

open Set Filter Topology Function Metric
open LeanEval.ComplexAnalysis
open scoped ComplexConjugate
open Submission.Obl.root_parabolic_basin_boettcher (Escapes)

variable {c z : ℂ} {b : OpenPartialHomeomorph ℂ ℂ}

/-- A periodic point does not escape. -/
lemma not_escapes_of_periodic (hfix : (Tantibar c)^[5] z = z) : ¬ Escapes c z := by
  intro h
  apply h
  refine ⟨∑ k ∈ Finset.range 5, ‖(Tantibar c)^[k] z‖, fun n => ?_⟩
  have hp : IsPeriodicPt (Tantibar c) 5 z := hfix
  rw [← hp.iterate_mod_apply n]
  exact Finset.single_le_sum (f := fun k => ‖(Tantibar c)^[k] z‖) (fun k _ => norm_nonneg _)
    (Finset.mem_range.2 (Nat.mod_lt n (by norm_num)))

/-- The conjugacy relation `E ∘ F = G ∘ E`, known on the basin `U`, holds near the boundary point
`z` of `U` (identity theorem on a small disc). -/
lemma eventually_semiconj (hfix : (Tantibar c)^[5] z = z) {U : Set ℂ} (hUo : IsOpen U)
    (hzU : z ∈ frontier U) {E : OpenPartialHomeomorph ℂ ℂ} (hclU : closure U ⊆ E.source)
    (hEana : AnalyticOnNhd ℂ (fun w => E w) E.source)
    (hEcomm : ∀ w ∈ U, E ((Tantibar c)^[10] w) = (Tantibar (conj c))^[10] (E w)) :
    ∀ᶠ w in 𝓝 z, E ((Tantibar c)^[10] w) = (Tantibar (conj c))^[10] (E w) := by
  have hFz : (Tantibar c)^[10] z = z := by
    rw [show (10 : ℕ) = 5 + 5 from rfl, Function.iterate_add_apply, hfix, hfix]
  have hzS : z ∈ E.source := hclU (frontier_subset_closure hzU)
  have hFc : Continuous ((Tantibar c)^[10]) :=
    Submission.Obl.parabolic_boundary_conjugacy_germs.continuous_tantibar_iterate c 10
  have hW : E.source ∩ (Tantibar c)^[10] ⁻¹' E.source ∈ 𝓝 z :=
    inter_mem (E.open_source.mem_nhds hzS)
      (hFc.continuousAt.preimage_mem_nhds (by rw [hFz]; exact E.open_source.mem_nhds hzS))
  obtain ⟨ε, hε, hεW⟩ := Metric.mem_nhds_iff.1 hW
  have hFa : AnalyticOnNhd ℂ ((Tantibar c)^[10]) univ := by
    simpa using Submission.Obl.parabolic_boundary_conjugacy_germs.analytic_tantibar_ten_mul c 1
  have hGa : AnalyticOnNhd ℂ ((Tantibar (conj c))^[10]) univ := by
    simpa using
      Submission.Obl.parabolic_boundary_conjugacy_germs.analytic_tantibar_ten_mul (conj c) 1
  have h1 : AnalyticOnNhd ℂ (fun w => E ((Tantibar c)^[10] w)) (ball z ε) := fun w hw =>
    (hEana _ (hεW hw).2).comp (hFa w (mem_univ _))
  have h2 : AnalyticOnNhd ℂ (fun w => (Tantibar (conj c))^[10] (E w)) (ball z ε) := fun w hw =>
    (hGa _ (mem_univ _)).comp (hEana w (hεW hw).1)
  obtain ⟨u, huB, huU⟩ : (ball z ε ∩ U).Nonempty :=
    mem_closure_iff_nhds.1 (frontier_subset_closure hzU) _ (ball_mem_nhds z hε)
  have heq : EqOn (fun w => E ((Tantibar c)^[10] w))
      (fun w => (Tantibar (conj c))^[10] (E w)) (ball z ε) :=
    h1.eqOn_of_preconnected_of_eventuallyEq h2 (convex_ball z ε).isPreconnected huB
      (Filter.eventuallyEq_of_mem (hUo.mem_nhds huU) fun w hw => hEcomm w hw)
  filter_upwards [ball_mem_nhds z hε] with w hw using heq hw

/-- **The horodisc formula at every angle landing at `z`.** In the setting of the main theorem,
with the Green comparison `A g_c ≤ g_{conj c} ∘ E ≤ B g_c` on an open `V ∋ z`, the conjugacy is
`E = b'⁻¹ (θ b)` along the access of every angle `ξ` landing at `z`, for some `θ` with
`θ ^ 1023 = 1` (`b' = conjBoettcher b`). -/
theorem horodisc_formula
    (hinj : Injective (fun n : ℕ => (Tantibar c)^[n] 0))
    (hfix : (Tantibar c)^[5] z = z)
    (hper : ∀ n : ℕ, 0 < n → n < 5 → (Tantibar c)^[n] z ≠ z)
    (hd1 : deriv ((Tantibar c)^[10]) z = 1)
    (hd2 : deriv (deriv ((Tantibar c)^[10])) z ≠ 0)
    (hconv : Tendsto (fun n : ℕ => (Tantibar c)^[5 * n] c) atTop (𝓝 z))
    {U : Set ℂ}
    (hUdef : U = connectedComponentIn (interior {w : ℂ |
      Tendsto (fun n : ℕ => (Tantibar c)^[10 * n] w) atTop (𝓝 z)}) c)
    (hU : c ∈ U ∧ IsOpen U ∧ IsConnected U ∧ Bornology.IsBounded U ∧ z ∈ frontier U ∧
      MapsTo ((Tantibar c)^[10]) U U)
    {E : OpenPartialHomeomorph ℂ ℂ} (hclU : closure U ⊆ E.source)
    (hEana : AnalyticOnNhd ℂ (fun w => E w) E.source)
    (hEsana : AnalyticOnNhd ℂ (fun w => E.symm w) E.target)
    (hEimage : (fun w => E w) '' U = conj '' U) (hEz : E z = conj z)
    (hEinv : ∀ w ∈ E.source, conj (E (conj (E w))) = w)
    (hEcomm : ∀ w ∈ U, E ((Tantibar c)^[10] w) = (Tantibar (conj c))^[10] (E w))
    {V : Set ℂ} (hVo : IsOpen V) (hzV : z ∈ V)
    (hb : IsBoettcher c b) {A B : ℝ} (hA : 0 < A)
    (hratio : ∀ w ∈ V, A * green c b w ≤ green (conj c) (conjBoettcher b) (E w) ∧
      green (conj c) (conjBoettcher b) (E w) ≤ B * green c b w)
    {ξ : ℂ} (hξ : ξ ∈ anglesAt b z) :
    ∃ r > (0 : ℝ), ∃ θ : ℂ, θ ^ 1023 = 1 ∧ ∀ Z ∈ ball (r : ℂ) r,
      conjBoettcher b (E (b.symm (ξ * Complex.exp Z))) = θ * (ξ * Complex.exp Z) := by
  have hz : ¬ Escapes c z := not_escapes_of_periodic hfix
  have hb' : IsBoettcher (conj c) (conjBoettcher b) := hb.conjugate
  have hξ1 : ξ ^ 1024 = ξ := hb.angle_fixed hinj hfix hper hd1 hd2 hconv hz hξ
  have hnear := eventually_semiconj hfix hU.2.1 hU.2.2.2.2.1 hclU hEana hEcomm
  obtain ⟨D, hDo, hzD, hDS, -, hDcomm⟩ := reflection_commutes_with_return hinj hfix hper hd1 hd2
    hconv hUdef hU hclU hEana hEsana hEimage hEz hEinv hEcomm hnear
  obtain ⟨N₀, hN₀, hN₀o, hzN₀⟩ := _root_.mem_nhds_iff.1 hnear
  set N := D ∩ V ∩ N₀ with hNdef
  have hNo : IsOpen N := (hDo.inter hVo).inter hN₀o
  have hzN : z ∈ N := ⟨⟨hzD, hzV⟩, hzN₀⟩
  have hNS : N ⊆ E.source := fun w hw => hDS hw.1.1
  have hEd : DifferentiableOn ℂ (fun w => E w) N := (hEana.mono hNS).differentiableOn
  have hEF : ∀ w ∈ N, E ((Tantibar c)^[10] w) = (Tantibar (conj c))^[10] (E w) :=
    fun w hw => hN₀ hw.2
  have hratioN : ∀ w ∈ N, A * green c b w ≤ green (conj c) (conjBoettcher b) (E w) ∧
      green (conj c) (conjBoettcher b) (E w) ≤ B * green c b w := fun w hw => hratio w hw.1.2
  obtain ⟨r, hr, l, κ, hacc⟩ := access_rigidity hinj hfix hper hd1 hd2 hconv hb hb' hNo hzN hEd
    hEF hA hratioN hξ.1 hξ1 hξ.2
  have hesc : ∀ w ∈ N, Escapes c w → Escapes (conj c) (E w) := fun w hw hw' =>
    hb'.escapes_iff_green_pos.2
      (lt_of_lt_of_le (mul_pos hA (hb.green_pos hw')) (hratio w hw.1.2).1)
  have hbb' : ∀ y, Escapes (conj c) y → b (conj y) = conj (conjBoettcher b y) := by
    intro y _
    rw [conjBoettcher_apply, Complex.conj_conj]
  obtain ⟨θ, hθ, hθZ⟩ := access_exponent_one hinj hfix hd1 hd2 hconv hNo hzN hEd hEz
    (fun w hw => hDcomm w hw.1.1) (fun w hw => hEinv w (hNS hw)) hEF hesc hb hb' hbb' hξ.1 hξ1
    hξ.2 hz hr hacc
  exact ⟨r, hr, θ, hθ, hθZ⟩

/-- A finite family of positive numbers has a positive lower bound. -/
lemma exists_pos_le_of_finite {α : Type*} {S : Set α} (hS : S.Finite) (d : α → ℝ)
    (hd : ∀ a ∈ S, 0 < d a) : ∃ δ > (0 : ℝ), ∀ a ∈ S, δ ≤ d a := by
  rcases S.eq_empty_or_nonempty with hSe | hSne
  · exact ⟨1, one_pos, fun a ha => by rw [hSe] at ha; exact absurd ha (notMem_empty a)⟩
  · obtain ⟨a, ha, hmin⟩ := Set.exists_min_image S d hS hSne
    exact ⟨d a, hd a ha, hmin⟩

/-- **The box formula at one angle.** The horodisc formula extends, by the identity theorem, to
the half-disc `{0 < Re Z, ‖Z‖ < δ}` of the logarithmic Böttcher coordinate at `ξ`, which `b⁻¹`
maps into `V`. -/
theorem box_formula_one
    (hinj : Injective (fun n : ℕ => (Tantibar c)^[n] 0))
    (hfix : (Tantibar c)^[5] z = z)
    (hper : ∀ n : ℕ, 0 < n → n < 5 → (Tantibar c)^[n] z ≠ z)
    (hd1 : deriv ((Tantibar c)^[10]) z = 1)
    (hd2 : deriv (deriv ((Tantibar c)^[10])) z ≠ 0)
    (hconv : Tendsto (fun n : ℕ => (Tantibar c)^[5 * n] c) atTop (𝓝 z))
    {U : Set ℂ}
    (hUdef : U = connectedComponentIn (interior {w : ℂ |
      Tendsto (fun n : ℕ => (Tantibar c)^[10 * n] w) atTop (𝓝 z)}) c)
    (hU : c ∈ U ∧ IsOpen U ∧ IsConnected U ∧ Bornology.IsBounded U ∧ z ∈ frontier U ∧
      MapsTo ((Tantibar c)^[10]) U U)
    {E : OpenPartialHomeomorph ℂ ℂ} (hclU : closure U ⊆ E.source)
    (hEana : AnalyticOnNhd ℂ (fun w => E w) E.source)
    (hEsana : AnalyticOnNhd ℂ (fun w => E.symm w) E.target)
    (hEimage : (fun w => E w) '' U = conj '' U) (hEz : E z = conj z)
    (hEinv : ∀ w ∈ E.source, conj (E (conj (E w))) = w)
    (hEcomm : ∀ w ∈ U, E ((Tantibar c)^[10] w) = (Tantibar (conj c))^[10] (E w))
    {V : Set ℂ} (hVo : IsOpen V) (hzV : z ∈ V) (hVES : V ⊆ E.source)
    (hb : IsBoettcher c b) {A B : ℝ} (hA : 0 < A)
    (hratio : ∀ w ∈ V, A * green c b w ≤ green (conj c) (conjBoettcher b) (E w) ∧
      green (conj c) (conjBoettcher b) (E w) ≤ B * green c b w)
    {ξ : ℂ} (hξ : ξ ∈ anglesAt b z) :
    ∃ δ > (0 : ℝ), ∃ θ : ℂ, θ ^ 1023 = 1 ∧ ∀ Z : ℂ, 0 < Z.re → ‖Z‖ < δ →
      b.symm (ξ * Complex.exp Z) ∈ V ∧
      E (b.symm (ξ * Complex.exp Z)) = (conjBoettcher b).symm (θ * (ξ * Complex.exp Z)) := by
  obtain ⟨r, hr, θ, hθ, hθZ⟩ := horodisc_formula hinj hfix hper hd1 hd2 hconv hUdef hU hclU
    hEana hEsana hEimage hEz hEinv hEcomm hVo hzV hb hA hratio hξ
  have hb' : IsBoettcher (conj c) (conjBoettcher b) := hb.conjugate
  obtain ⟨ε, hε, hεV⟩ := Metric.isOpen_iff.1 hVo z hzV
  obtain ⟨δ₁, hδ₁, hδ₁c⟩ := hb.symm_near_landing hinj hfix hper hd1 hd2 hconv hξ.1 hξ.2 ε hε
  set δ : ℝ := min 1 (δ₁ / 2) with hδdef
  have hδ : 0 < δ := by positivity
  set H : Set ℂ := {Z : ℂ | 0 < Z.re} ∩ ball 0 δ with hHdef
  have hmemH : ∀ Z : ℂ, 0 < Z.re → ‖Z‖ < δ → Z ∈ H := fun Z h1 h2 =>
    ⟨h1, mem_ball_zero_iff.2 h2⟩
  have hζ : ∀ Z ∈ H, 1 < ‖ξ * Complex.exp Z‖ := by
    intro Z hZ
    rw [norm_mul, hξ.1, one_mul, Complex.norm_exp]
    exact Real.one_lt_exp_iff.mpr hZ.1
  have hHV : ∀ Z ∈ H, b.symm (ξ * Complex.exp Z) ∈ V := by
    intro Z hZ
    apply hεV
    rw [mem_ball]
    apply hδ₁c _ (hζ Z hZ)
    have hZn : ‖Z‖ < δ := mem_ball_zero_iff.1 hZ.2
    have hZ1 : ‖Z‖ ≤ 1 := hZn.le.trans (min_le_left _ _)
    have hZ2 : ‖Z‖ < δ₁ / 2 := lt_of_lt_of_le hZn (min_le_right _ _)
    rw [show ξ * Complex.exp Z - ξ = ξ * (Complex.exp Z - 1) by ring, norm_mul, hξ.1, one_mul]
    calc ‖Complex.exp Z - 1‖ ≤ 2 * ‖Z‖ := Complex.norm_exp_sub_one_le hZ1
      _ < δ₁ := by linarith
  have hHesc : ∀ Z ∈ H, Escapes (conj c) (E (b.symm (ξ * Complex.exp Z))) := by
    intro Z hZ
    have hw : Escapes c (b.symm (ξ * Complex.exp Z)) := hb.symm_escapes (hζ Z hZ)
    exact hb'.escapes_iff_green_pos.2
      (lt_of_lt_of_le (mul_pos hA (hb.green_pos hw)) (hratio _ (hHV Z hZ)).1)
  have hf1 : AnalyticOnNhd ℂ (fun Z => conjBoettcher b (E (b.symm (ξ * Complex.exp Z)))) H := by
    intro Z hZ
    have h1 : AnalyticAt ℂ (fun Z => ξ * Complex.exp Z) Z :=
      analyticAt_const.mul analyticAt_cexp
    have h2 : AnalyticAt ℂ (fun ζ => b.symm ζ) (ξ * Complex.exp Z) :=
      hb.symm_analytic _ (by rw [hb.target_eq]; exact hζ Z hZ)
    have h3 : AnalyticAt ℂ (fun w => E w) (b.symm (ξ * Complex.exp Z)) :=
      hEana _ (hVES (hHV Z hZ))
    have h4 : AnalyticAt ℂ (fun w => conjBoettcher b w) (E (b.symm (ξ * Complex.exp Z))) :=
      hb'.analytic _ (by rw [hb'.source_eq]; exact hHesc Z hZ)
    have h21 : AnalyticAt ℂ (fun Z => b.symm (ξ * Complex.exp Z)) Z :=
      AnalyticAt.comp (g := fun ζ => b.symm ζ) (f := fun Z => ξ * Complex.exp Z) h2 h1
    have h321 : AnalyticAt ℂ (fun Z => E (b.symm (ξ * Complex.exp Z))) Z :=
      AnalyticAt.comp (g := fun w => E w) (f := fun Z => b.symm (ξ * Complex.exp Z)) h3 h21
    exact AnalyticAt.comp (g := fun w => conjBoettcher b w)
      (f := fun Z => E (b.symm (ξ * Complex.exp Z))) h4 h321
  have hf2 : AnalyticOnNhd ℂ (fun Z => θ * (ξ * Complex.exp Z)) H := fun Z _ =>
    analyticAt_const.mul (analyticAt_const.mul analyticAt_cexp)
  -- a point of the horodisc inside the half-disc
  set t : ℝ := min r δ / 2 with htdef
  have ht0 : 0 < t := by positivity
  have htr : t ≤ r / 2 := by
    have := min_le_left r δ
    linarith
  have htδ : t < δ := by
    have := min_le_right r δ
    linarith
  have hZ₀H : ((t : ℝ) : ℂ) ∈ H := by
    refine hmemH _ (by rw [Complex.ofReal_re]; exact ht0) ?_
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht0]
    exact htδ
  have hZ₀B : ((t : ℝ) : ℂ) ∈ ball (r : ℂ) r := by
    rw [mem_ball, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
      abs_of_neg (by linarith)]
    linarith
  have hHc : IsPreconnected H :=
    ((convex_halfSpace_re_gt 0).inter (convex_ball 0 δ)).isPreconnected
  have heq : EqOn (fun Z => conjBoettcher b (E (b.symm (ξ * Complex.exp Z))))
      (fun Z => θ * (ξ * Complex.exp Z)) H :=
    hf1.eqOn_of_preconnected_of_eventuallyEq hf2 hHc hZ₀H
      (Filter.eventuallyEq_of_mem (isOpen_ball.mem_nhds hZ₀B) fun Z hZ => hθZ Z hZ)
  refine ⟨δ, hδ, θ, hθ, fun Z hZ hZδ => ⟨hHV Z (hmemH Z hZ hZδ), ?_⟩⟩
  have h := heq (hmemH Z hZ hZδ)
  simp only at h
  rw [← h]
  exact ((conjBoettcher b).left_inv
    (by rw [hb'.source_eq]; exact hHesc Z (hmemH Z hZ hZδ))).symm

/-- **The box formula.** In the setting of the main theorem, with the Green comparison on an open
`V ∋ z` contained in `E.source`: there is one radius `δ` such that for every angle `ξ` landing at
`z`, `b⁻¹` maps the half-disc `{0 < Re Z, ‖Z‖ < δ}` at `ξ` into `V`, and there
`E = b'⁻¹ (θ_ξ b)` for some `θ_ξ` with `θ_ξ ^ 1023 = 1` (`b' = conjBoettcher b`). -/
theorem box_formula
    (hinj : Injective (fun n : ℕ => (Tantibar c)^[n] 0))
    (hfix : (Tantibar c)^[5] z = z)
    (hper : ∀ n : ℕ, 0 < n → n < 5 → (Tantibar c)^[n] z ≠ z)
    (hd1 : deriv ((Tantibar c)^[10]) z = 1)
    (hd2 : deriv (deriv ((Tantibar c)^[10])) z ≠ 0)
    (hconv : Tendsto (fun n : ℕ => (Tantibar c)^[5 * n] c) atTop (𝓝 z))
    {U : Set ℂ}
    (hUdef : U = connectedComponentIn (interior {w : ℂ |
      Tendsto (fun n : ℕ => (Tantibar c)^[10 * n] w) atTop (𝓝 z)}) c)
    (hU : c ∈ U ∧ IsOpen U ∧ IsConnected U ∧ Bornology.IsBounded U ∧ z ∈ frontier U ∧
      MapsTo ((Tantibar c)^[10]) U U)
    {E : OpenPartialHomeomorph ℂ ℂ} (hclU : closure U ⊆ E.source)
    (hEana : AnalyticOnNhd ℂ (fun w => E w) E.source)
    (hEsana : AnalyticOnNhd ℂ (fun w => E.symm w) E.target)
    (hEimage : (fun w => E w) '' U = conj '' U) (hEz : E z = conj z)
    (hEinv : ∀ w ∈ E.source, conj (E (conj (E w))) = w)
    (hEcomm : ∀ w ∈ U, E ((Tantibar c)^[10] w) = (Tantibar (conj c))^[10] (E w))
    {V : Set ℂ} (hVo : IsOpen V) (hzV : z ∈ V) (hVES : V ⊆ E.source)
    (hb : IsBoettcher c b) {A B : ℝ} (hA : 0 < A)
    (hratio : ∀ w ∈ V, A * green c b w ≤ green (conj c) (conjBoettcher b) (E w) ∧
      green (conj c) (conjBoettcher b) (E w) ≤ B * green c b w) :
    ∃ δ > (0 : ℝ), ∀ ξ ∈ anglesAt b z, ∃ θ : ℂ, θ ^ 1023 = 1 ∧
      ∀ Z : ℂ, 0 < Z.re → ‖Z‖ < δ →
        b.symm (ξ * Complex.exp Z) ∈ V ∧
        E (b.symm (ξ * Complex.exp Z)) = (conjBoettcher b).symm (θ * (ξ * Complex.exp Z)) := by
  have hF : Differentiable ℂ ((Tantibar c)^[10]) := by
    simpa using
      Submission.Obl.parabolic_boundary_conjugacy_germs.differentiable_tantibar_ten_mul c 1
  have hfin := (hb.anglesAt_finite_periodic hinj hfix hper hd1 hd2 hconv hF).1
  have hone : ∀ ξ ∈ anglesAt b z, ∃ δ > (0 : ℝ), ∃ θ : ℂ, θ ^ 1023 = 1 ∧
      ∀ Z : ℂ, 0 < Z.re → ‖Z‖ < δ →
        b.symm (ξ * Complex.exp Z) ∈ V ∧
        E (b.symm (ξ * Complex.exp Z)) = (conjBoettcher b).symm (θ * (ξ * Complex.exp Z)) :=
    fun ξ hξ => box_formula_one hinj hfix hper hd1 hd2 hconv hUdef hU hclU hEana hEsana hEimage
      hEz hEinv hEcomm hVo hzV hVES hb hA hratio hξ
  choose! d hd θ hθ hθZ using hone
  obtain ⟨δ, hδ, hδle⟩ := exists_pos_le_of_finite hfin d hd
  exact ⟨δ, hδ, fun ξ hξ => ⟨θ ξ, hθ ξ hξ, fun Z hZ hZδ =>
    hθZ ξ hξ Z hZ (lt_of_lt_of_le hZδ (hδle ξ hξ))⟩⟩

end Submission.Obl.basin_graph_saturation_local_equations
