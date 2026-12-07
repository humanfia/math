import Submission.Obl.SphereFlow__surface_rounding.Complex.Cover

/-!
# The spherical potential of a degree-one map

On a compact Riemann surface `X` of genus zero there is a holomorphic map `F : X → ℙ¹` of degree
one (`exists_degree_one`, from the meromorphic function with a single simple pole); its derivative
read in charts never vanishes (`deriv_chart_ne_zero_of_degree_eq_one`).

For a complex manifold charted by isothermal charts (`IsoCover`) and a locally univalent
holomorphic `F : X → ℙ¹`, the conformal factor of the pulled-back round metric is, at `q`,
`λ_q + log (2|φ_q'| / (1 + |φ_q|²))` with `φ_q` the map `F` read in the chart at `q` and the chart
of the sphere at `F q` (`IsoCover.sphPotential`). Near `q` it is given by the formula in the
chart at `q` alone (`IsoCover.sphPotential_local`): the spherical potential transforms like a
conformal factor under holomorphic changes of variable (`sphPot_comp`), and the change of chart
of the sphere `w ↦ w⁻¹` is an isometry of the round metric (`sphPot_inv`).
-/

open Bundle Set Filter
open scoped Manifold ContDiff Topology

namespace Submission.Obl.SphereFlow__surface_rounding.Complex

/-! ## A degree-one map from a surface of genus zero -/

/-- A compact Riemann surface of genus zero has a nonconstant holomorphic map of degree one to the
Riemann sphere. -/
theorem exists_degree_one {X : Type*} [TopologicalSpace X] [T2Space X] [CompactSpace X]
    [ConnectedSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ω X] (hgen : genus X = 0) :
    ∃ F : X → OnePoint ℂ, ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω F ∧ (¬ ∃ c, ∀ x, F x = c) ∧
      RS.degree F = 1 := by
  obtain ⟨φ, Q, hpole, hreg⟩ := RS.GenusSphereHeadline.exists_simple_pole_of_genus_eq_zero hgen
  obtain ⟨f, hf, rfl⟩ := RS.MeroGermOn.exists_rep φ
  have hpole' : RS.ordAtX f Q = -1 := by
    rwa [RS.MeroGermOn.ord_mk isOpen_univ (mem_univ Q)] at hpole
  have hreg' : ∀ x, x ≠ Q → 0 ≤ RS.ordAtX f x := by
    intro x hx
    have := hreg x hx
    rwa [RS.MeroGermOn.ord_mk isOpen_univ (mem_univ x)] at this
  have hF : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω (RS.MTrace.toP1 f) := RS.MTrace.toP1_contMDiff hf
  have hpoleneg : RS.ordAtX f Q < 0 := by rw [hpole']; decide
  have hFQ : RS.MTrace.toP1 f Q = OnePoint.infty := RS.MTrace.toP1_eq_infty_iff.2 hpoleneg
  have hne : ¬ ∃ c, ∀ x, RS.MTrace.toP1 f x = c := by
    rintro ⟨c, hc⟩
    obtain ⟨x₀, hx₀⟩ :=
      Filter.nonempty_of_mem (self_mem_nhdsWithin (a := Q) (s := ({Q}ᶜ : Set X)))
    have h1 : RS.MTrace.toP1 f x₀ = c := hc x₀
    have h2 : RS.MTrace.toP1 f Q = c := hc Q
    rw [hFQ] at h2
    have h3 : RS.MTrace.toP1 f x₀ ≠ OnePoint.infty := by
      intro hcontra
      exact (not_lt.2 (hreg' x₀ hx₀)) (RS.MTrace.toP1_eq_infty_iff.1 hcontra)
    exact h3 (h1.trans h2.symm)
  have hfibereq : RS.MTrace.toP1 f ⁻¹' {OnePoint.infty} = ({Q} : Set X) := by
    ext x
    simp only [Set.mem_preimage, Set.mem_singleton_iff]
    constructor
    · intro hx
      by_contra hxQ
      have hxlt : RS.ordAtX f x < 0 := RS.MTrace.toP1_eq_infty_iff.1 hx
      exact absurd (hreg' x hxQ) (not_le.2 hxlt)
    · rintro rfl
      exact hFQ
  have hmultQ : RS.multiplicity (RS.MTrace.toP1 f) Q = 1 := by
    have hkey : (RS.multiplicity (RS.MTrace.toP1 f) Q : ℤ) = -(RS.ordAtX f Q).untop₀ :=
      RS.MTrace.multiplicity_toP1_of_ordAtX_neg hf hpoleneg
    rw [hpole'] at hkey
    have : (RS.multiplicity (RS.MTrace.toP1 f) Q : ℤ) = 1 := by rw [hkey]; decide
    exact_mod_cast this
  refine ⟨RS.MTrace.toP1 f, hF, hne, ?_⟩
  rw [← RS.fiberMultSum_eq_degree hF hne OnePoint.infty, RS.fiberMultSum_def, hfibereq,
    finsum_mem_singleton]
  exact hmultQ

/-- A holomorphic map of degree one has nonvanishing derivative in charts. -/
theorem deriv_chart_ne_zero_of_degree_eq_one {X : Type*} [TopologicalSpace X] [T2Space X]
    [CompactSpace X] [ConnectedSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ω X]
    {F : X → OnePoint ℂ} (hF : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω F) (hne : ¬ ∃ c, ∀ x, F x = c)
    (hdeg : RS.degree F = 1) (q : X) :
    deriv (chartAt ℂ (F q) ∘ F ∘ (chartAt ℂ q).symm) (chartAt ℂ q q) ≠ 0 := by
  have h1 : RS.multiplicity F q = 1 :=
    le_antisymm (hdeg ▸ RS.multiplicity_le_degree hF hne q)
      (RS.one_le_multiplicity_of_not_const hF hne q)
  have h2 : RS.multiplicityENat F q = 1 := by
    rw [← RS.natCast_multiplicity (hF q) (RS.not_eventuallyConst hF hne q), h1]
    rfl
  have hA : AnalyticAt ℂ (RS.inChartAt F q) (chartAt ℂ q q) :=
    (RS.LMCompat.contMDiffAt_iff_analyticAt_inChartAt.mp (hF q)).2
  have h3 : analyticOrderAt (RS.inChartAt F q) (chartAt ℂ q q) = ((1 : ℕ) : ℕ∞) := h2
  have h4 := ((analyticOrderAt_eq_nat_iff_iteratedDeriv_eq_zero hA).mp h3).2
  rw [iteratedDeriv_one] at h4
  have h5 : RS.inChartAt F q = fun z ↦
      (chartAt ℂ (F q) ∘ F ∘ (chartAt ℂ q).symm) z - chartAt ℂ (F q) (F q) := rfl
  rwa [h5, deriv_sub_const] at h4

/-! ## The spherical potential under changes of variable -/

/-- The spherical potential only depends on the germ of the map. -/
theorem sphPot_congr {f g : ℂ → ℂ} {z : ℂ} (h : f =ᶠ[𝓝 z] g) : sphPot f z = sphPot g z := by
  unfold sphPot
  rw [h.deriv_eq, h.eq_of_nhds]

/-- The spherical potential transforms like a conformal factor under a holomorphic change of
variable. -/
theorem sphPot_comp {φ τ : ℂ → ℂ} {ζ : ℂ} (hφ : DifferentiableAt ℂ φ (τ ζ))
    (hτ : DifferentiableAt ℂ τ ζ) (hτ' : deriv τ ζ ≠ 0) (hφ' : deriv φ (τ ζ) ≠ 0) :
    sphPot (φ ∘ τ) ζ = sphPot φ (τ ζ) + Real.log ‖deriv τ ζ‖ := by
  unfold sphPot
  rw [deriv_comp ζ hφ hτ, norm_mul, Function.comp_apply]
  have h1 : 0 < 1 + ‖φ (τ ζ)‖ ^ 2 := by positivity
  have h2 : 0 < ‖deriv φ (τ ζ)‖ := norm_pos_iff.mpr hφ'
  have h3 : 0 < ‖deriv τ ζ‖ := norm_pos_iff.mpr hτ'
  rw [← Real.log_mul (div_pos (mul_pos two_pos h2) h1).ne' h3.ne']
  congr 1
  ring

/-- The inversion `w ↦ w⁻¹` is an isometry of the round metric. -/
theorem sphPot_inv {φ : ℂ → ℂ} {z : ℂ} (hφ : DifferentiableAt ℂ φ z) (h0 : φ z ≠ 0) :
    sphPot (fun w ↦ (φ w)⁻¹) z = sphPot φ z := by
  unfold sphPot
  rw [deriv_fun_inv'' hφ h0]
  congr 1
  have hn : 0 < ‖φ z‖ := norm_pos_iff.mpr h0
  rw [norm_div, norm_neg, norm_pow, norm_inv]
  field_simp
  ring

/-- The spherical potential does not depend on the chart of the sphere. -/
theorem sphPot_sphereChart {p p' : OnePoint ℂ} {φ : ℂ → ℂ} {z : ℂ}
    (hφ : DifferentiableAt ℂ φ z) (hmem : (chartAt ℂ p).symm (φ z) ∈ (chartAt ℂ p').source) :
    sphPot (fun w ↦ chartAt ℂ p' ((chartAt ℂ p).symm (φ w))) z = sphPot φ z := by
  induction p using OnePoint.rec with
  | infty =>
    induction p' using OnePoint.rec with
    | infty =>
      congr 1
      funext w
      simp only [RS.P1.chartAt_infty, RS.P1.invChart_symm_apply]
      exact RS.P1.invChart_inversion_coe (φ w)
    | coe b =>
      simp only [RS.P1.chartAt_infty, RS.P1.chartAt_coe, RS.P1.invChart_symm_apply,
        RS.P1.coeChart_source, mem_compl_iff, mem_singleton_iff,
        RS.P1.inversion_eq_infty_iff] at hmem ⊢
      have h0 : φ z ≠ 0 := fun h ↦ hmem (by rw [h])
      simp only [RS.P1.coeChart_inversion_coe]
      exact sphPot_inv hφ h0
  | coe a =>
    induction p' using OnePoint.rec with
    | infty =>
      simp only [RS.P1.chartAt_infty, RS.P1.chartAt_coe, RS.P1.coeChart_symm_apply,
        RS.P1.invChart_source, mem_compl_iff, mem_singleton_iff, OnePoint.coe_eq_coe] at hmem ⊢
      simp only [RS.P1.invChart_apply_coe]
      exact sphPot_inv hφ hmem
    | coe b =>
      simp only [RS.P1.chartAt_coe, RS.P1.coeChart_symm_apply, RS.P1.coeChart_apply_coe]

/-- The change of chart formula for the spherical potential of a map to the sphere: read at `r`
in the chart at `q`, it is the spherical potential read in the chart at `r` plus the logarithm of
the modulus of the derivative of the transition. -/
theorem sphPot_chart_change {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    {F : X → OnePoint ℂ} {q r : X} (hFc : ContinuousAt F r)
    (hrq : r ∈ (chartAt ℂ q).source) (hFr : F r ∈ (chartAt ℂ (F q)).source)
    (hφq : DifferentiableAt ℂ (chartAt ℂ (F q) ∘ F ∘ (chartAt ℂ q).symm) (chartAt ℂ q r))
    (hφr : deriv (chartAt ℂ (F r) ∘ F ∘ (chartAt ℂ r).symm) (chartAt ℂ r r) ≠ 0)
    (hτ : deriv (chartAt ℂ r ∘ (chartAt ℂ q).symm) (chartAt ℂ q r) ≠ 0) :
    sphPot (chartAt ℂ (F q) ∘ F ∘ (chartAt ℂ q).symm) (chartAt ℂ q r) =
      sphPot (chartAt ℂ (F r) ∘ F ∘ (chartAt ℂ r).symm) (chartAt ℂ r r) +
        Real.log ‖deriv (chartAt ℂ r ∘ (chartAt ℂ q).symm) (chartAt ℂ q r)‖ := by
  have hsymm : (chartAt ℂ q).symm (chartAt ℂ q r) = r := (chartAt ℂ q).left_inv hrq
  have hτζ : (chartAt ℂ r ∘ (chartAt ℂ q).symm) (chartAt ℂ q r) = chartAt ℂ r r := by
    simp only [Function.comp_apply, hsymm]
  have hφr' : deriv (chartAt ℂ (F r) ∘ F ∘ (chartAt ℂ r).symm)
      ((chartAt ℂ r ∘ (chartAt ℂ q).symm) (chartAt ℂ q r)) ≠ 0 := by
    rw [hτζ]; exact hφr
  have hkey := sphPot_comp (differentiableAt_of_deriv_ne_zero hφr')
    (differentiableAt_of_deriv_ne_zero hτ) hτ hφr'
  rw [hτζ] at hkey
  rw [← hkey]
  -- the two readings agree near `chartAt ℂ q r`
  have hζt : chartAt ℂ q r ∈ (chartAt ℂ q).target := (chartAt ℂ q).map_source hrq
  have hcont : ContinuousAt (chartAt ℂ q).symm (chartAt ℂ q r) :=
    (chartAt ℂ q).continuousAt_symm hζt
  have h1 : ∀ᶠ w in 𝓝 (chartAt ℂ q r), (chartAt ℂ q).symm w ∈ (chartAt ℂ r).source := by
    apply hcont.preimage_mem_nhds
    rw [hsymm]
    exact (chartAt ℂ r).open_source.mem_nhds (mem_chart_source ℂ r)
  have h2 : ∀ᶠ w in 𝓝 (chartAt ℂ q r), F ((chartAt ℂ q).symm w) ∈ (chartAt ℂ (F q)).source := by
    have hc2 : ContinuousAt (F ∘ (chartAt ℂ q).symm) (chartAt ℂ q r) := by
      apply ContinuousAt.comp _ hcont
      rw [hsymm]
      exact hFc
    apply hc2.preimage_mem_nhds
    simp only [Function.comp_apply, hsymm]
    exact (chartAt ℂ (F q)).open_source.mem_nhds hFr
  have heq : (chartAt ℂ (F r) ∘ F ∘ (chartAt ℂ r).symm) ∘ (chartAt ℂ r ∘ (chartAt ℂ q).symm)
      =ᶠ[𝓝 (chartAt ℂ q r)] fun w ↦ chartAt ℂ (F r) ((chartAt ℂ (F q)).symm
        ((chartAt ℂ (F q) ∘ F ∘ (chartAt ℂ q).symm) w)) := by
    filter_upwards [h1, h2] with w hw1 hw2
    simp only [Function.comp_apply, (chartAt ℂ r).left_inv hw1, (chartAt ℂ (F q)).left_inv hw2]
  have hmem : (chartAt ℂ (F q)).symm ((chartAt ℂ (F q) ∘ F ∘ (chartAt ℂ q).symm)
      (chartAt ℂ q r)) ∈ (chartAt ℂ (F r)).source := by
    simp only [Function.comp_apply, hsymm, (chartAt ℂ (F q)).left_inv hFr]
    exact mem_chart_source ℂ (F r)
  rw [sphPot_congr heq, sphPot_sphereChart hφq hmem]

/-! ## The spherical potential on an isothermal cover -/

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

variable {g₀ : Bundle.RiemannianMetric (TangentSpace I : M → Type _)}
  {cov : CovariantDerivative I E (TangentSpace I : M → Type _)}

namespace IsoCover

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]

/-- The spherical potential of `F` at `q`: the conformal factor of the pulled-back round metric,
read in the chart at `q` and the chart of the sphere at `F q`. -/
noncomputable def sphPotential (P : IsoCover g₀ cov X) (F : X → OnePoint ℂ) (q : X) : ℝ :=
  (P.iso q).conf (P.proj q) + sphPot (chartAt ℂ (F q) ∘ F ∘ (chartAt ℂ q).symm) (chartAt ℂ q q)

omit [FiniteDimensional ℝ E] in
/-- Near `q`, the spherical potential is the conformal factor of the isothermal chart at `q` plus
the spherical potential of `F` read in the chart at `q`, a locally univalent holomorphic map. -/
theorem sphPotential_local (P : IsoCover g₀ cov X)
    (htrans : ∀ q₁ q₂ r : X, r ∈ (chartAt ℂ q₁).source → r ∈ (chartAt ℂ q₂).source →
      ‖deriv (chartAt ℂ q₂ ∘ (chartAt ℂ q₁).symm) (chartAt ℂ q₁ r)‖ =
        Real.exp ((P.iso q₂).conf (P.proj r) - (P.iso q₁).conf (P.proj r)))
    {F : X → OnePoint ℂ} (hF : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω F)
    (hloc : ∀ q, deriv (chartAt ℂ (F q) ∘ F ∘ (chartAt ℂ q).symm) (chartAt ℂ q q) ≠ 0)
    (q : X) :
    (∀ᶠ r in 𝓝 q, P.sphPotential F r = (P.iso q).conf (P.proj r) +
        sphPot (chartAt ℂ (F q) ∘ F ∘ (chartAt ℂ q).symm) (chartAt ℂ q r)) ∧
    (∀ᶠ ζ in 𝓝 (chartAt ℂ q q), AnalyticAt ℂ (chartAt ℂ (F q) ∘ F ∘ (chartAt ℂ q).symm) ζ ∧
        deriv (chartAt ℂ (F q) ∘ F ∘ (chartAt ℂ q).symm) ζ ≠ 0) := by
  have hA : AnalyticAt ℂ (chartAt ℂ (F q) ∘ F ∘ (chartAt ℂ q).symm) (chartAt ℂ q q) :=
    RS.analyticAt_inChartAt_iff.mp (RS.LMCompat.contMDiffAt_iff_analyticAt_inChartAt.mp (hF q)).2
  refine ⟨?_, hA.eventually_analyticAt.and (hA.deriv.continuousAt.eventually_ne (hloc q))⟩
  have hev_src : ∀ᶠ r in 𝓝 q, r ∈ (chartAt ℂ q).source :=
    (chartAt ℂ q).open_source.mem_nhds (mem_chart_source ℂ q)
  have hev_F : ∀ᶠ r in 𝓝 q, F r ∈ (chartAt ℂ (F q)).source :=
    hF.continuous.continuousAt.preimage_mem_nhds
      ((chartAt ℂ (F q)).open_source.mem_nhds (mem_chart_source ℂ (F q)))
  have hev_an : ∀ᶠ r in 𝓝 q,
      AnalyticAt ℂ (chartAt ℂ (F q) ∘ F ∘ (chartAt ℂ q).symm) (chartAt ℂ q r) :=
    ((chartAt ℂ q).continuousAt (mem_chart_source ℂ q)).tendsto.eventually
      hA.eventually_analyticAt
  filter_upwards [hev_src, hev_F, hev_an] with r hrq hFr hanr
  have hτn := htrans q r r hrq (mem_chart_source ℂ r)
  have hτ : deriv (chartAt ℂ r ∘ (chartAt ℂ q).symm) (chartAt ℂ q r) ≠ 0 := by
    intro h
    rw [h, norm_zero] at hτn
    exact (Real.exp_pos _).ne hτn
  have hkey := sphPot_chart_change hF.continuous.continuousAt hrq hFr hanr.differentiableAt
    (hloc r) hτ
  rw [hτn, Real.log_exp] at hkey
  rw [sphPotential, hkey]
  ring

end IsoCover

end Submission.Obl.SphereFlow__surface_rounding.Complex
