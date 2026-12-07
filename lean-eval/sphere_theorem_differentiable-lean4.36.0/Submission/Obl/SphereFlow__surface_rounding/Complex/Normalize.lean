import Submission.Obl.SphereFlow__surface_rounding.Complex.Cover

/-!
# Normalizing a degree-one map to the sphere against an anti-involution

Let `X` be a compact connected Riemann surface with a fixed-point-free anti-holomorphic
involution `σ` (an `AntiInvolution`), and let `F : X → ℙ¹` be holomorphic of degree one. We
produce a holomorphic `G : X → ℙ¹` (a Möbius transform of `F`) which intertwines `σ` with the
antipodal map `w ↦ -1/w̄` of the sphere, and whose chart derivative vanishes nowhere.

Proof: `F` is bijective; move its pole to `P` and its zero to `σ P` (`G₀`). The reflected map
`Φ = antipode ∘ G₀ ∘ σ` is holomorphic (in charts it is `z ↦ conj (g (conj z))` followed by a
Möbius map), injective, with the same (simple) zero and pole as `G₀`; so `Φ / G₀` is a
holomorphic function without poles on `X` (its lift to `ℙ¹` misses `∞`), hence a constant `λ`.
Evaluating the relation `Φ = λ G₀` at `p` and `σ p` shows that `λ` is real, and positive since
`σ` has no fixed point; then `G = √λ • G₀` works.

Main results: `exists_antipodal_degree_one`, `exists_antipodal_degree_one'` (which also records
`RS.degree G = 1` and bijectivity) and `Normalize.deriv_chart_ne_zero_of_degree_eq_one`.
-/

open Set Filter Function
open scoped Manifold ContDiff Topology ComplexConjugate

namespace Submission.Obl.SphereFlow__surface_rounding.Complex

namespace Normalize

/-! ### Conjugation and affine maps of the Riemann sphere -/

/-- Complex conjugation of the Riemann sphere (fixing `∞`). -/
noncomputable def sconj : OnePoint ℂ → OnePoint ℂ := OnePoint.map (fun z : ℂ ↦ conj z)

theorem sconj_infty : sconj OnePoint.infty = OnePoint.infty := rfl

theorem sconj_coe (z : ℂ) : sconj (z : OnePoint ℂ) = ((conj z : ℂ) : OnePoint ℂ) := rfl

attribute [local simp] sconj_infty sconj_coe

theorem sconj_sconj (p : OnePoint ℂ) : sconj (sconj p) = p := by
  induction p using OnePoint.rec with
  | infty => rfl
  | coe z => simp

theorem sconj_injective : Function.Injective sconj :=
  Function.LeftInverse.injective sconj_sconj

theorem continuous_sconj : Continuous sconj :=
  (Homeomorph.onePointCongr Complex.conjLIE.toHomeomorph).continuous

theorem chartAt_sconj (p : OnePoint ℂ) : chartAt ℂ (sconj p) = chartAt ℂ p := by
  induction p using OnePoint.rec with
  | infty => rfl
  | coe z => rw [sconj_coe, RS.P1.chartAt_coe, RS.P1.chartAt_coe]

theorem chart_sconj (p' p : OnePoint ℂ) : chartAt ℂ p' (sconj p) = conj (chartAt ℂ p' p) := by
  induction p' using OnePoint.rec with
  | infty =>
    rw [RS.P1.chartAt_infty]
    induction p using OnePoint.rec with
    | infty => simp
    | coe z => rw [sconj_coe, RS.P1.invChart_apply_coe, RS.P1.invChart_apply_coe, map_inv₀]
  | coe w =>
    rw [RS.P1.chartAt_coe]
    induction p using OnePoint.rec with
    | infty => simp
    | coe z => rfl

/-- The affine map `z ↦ c * z + b` of the Riemann sphere (fixing `∞`). -/
noncomputable def saff (c b : ℂ) : OnePoint ℂ → OnePoint ℂ :=
  OnePoint.map (fun z : ℂ ↦ c * z + b)

theorem saff_infty (c b : ℂ) : saff c b OnePoint.infty = OnePoint.infty := rfl

theorem saff_coe (c b z : ℂ) :
    saff c b (z : OnePoint ℂ) = ((c * z + b : ℂ) : OnePoint ℂ) := rfl

attribute [local simp] saff_infty saff_coe

theorem saff_injective {c : ℂ} (hc : c ≠ 0) (b : ℂ) : Function.Injective (saff c b) :=
  Option.map_injective fun _ _ h ↦ mul_left_cancel₀ hc (add_right_cancel h)

theorem saff_surjective {c : ℂ} (hc : c ≠ 0) (b : ℂ) : Function.Surjective (saff c b) := by
  intro p
  induction p using OnePoint.rec with
  | infty => exact ⟨OnePoint.infty, rfl⟩
  | coe w =>
    refine ⟨(((w - b) / c : ℂ) : OnePoint ℂ), ?_⟩
    rw [saff_coe, mul_div_cancel₀ _ hc, sub_add_cancel]

theorem continuous_saff {c : ℂ} (hc : c ≠ 0) (b : ℂ) : Continuous (saff c b) :=
  (Homeomorph.onePointCongr ((Homeomorph.mulLeft₀ c hc).trans (Homeomorph.addRight b))).continuous

set_option maxHeartbeats 20000000 in
theorem contMDiff_saff {c : ℂ} (hc : c ≠ 0) (b : ℂ) : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω (saff c b) := by
  intro p
  induction p using OnePoint.rec with
  | infty =>
    rw [RS.P1.contMDiffAt_iff_analyticAt_of_eq_infty (saff_infty c b), RS.P1.chartAt_infty,
      RS.P1.invChart_apply_infty]
    refine ⟨(continuous_saff hc b).continuousAt, ?_⟩
    have hfun : (⇑RS.P1.invChart ∘ saff c b ∘ ⇑RS.P1.invChart.symm : ℂ → ℂ) =
        fun w ↦ w / (c + b * w) := by
      funext w
      simp only [Function.comp_apply, RS.P1.invChart_symm_apply]
      by_cases hw : w = 0
      · subst hw; simp
      · rw [RS.P1.inversion_coe hw, saff_coe, RS.P1.invChart_apply_coe]
        have h : c * w⁻¹ + b = (c + b * w) * w⁻¹ := by
          rw [add_mul, mul_assoc, mul_inv_cancel₀ hw, mul_one]
        rw [h, mul_inv, inv_inv, div_eq_mul_inv, mul_comm]
    rw [hfun]
    exact analyticAt_id.fun_div (analyticAt_const.fun_add (analyticAt_const.fun_mul analyticAt_id))
      (by simpa using hc)
  | coe z =>
    have hne : saff c b (z : OnePoint ℂ) ≠ OnePoint.infty := by simp
    rw [RS.P1.contMDiffAt_iff_analyticAt_of_ne_infty hne, RS.P1.chartAt_coe]
    refine ⟨(continuous_saff hc b).continuousAt, ?_⟩
    have hfun : (⇑RS.P1.coeChart ∘ saff c b ∘ ⇑RS.P1.coeChart.symm : ℂ → ℂ) =
        fun w ↦ c * w + b := rfl
    rw [hfun]
    fun_prop

/-- The antipodal map is `w ↦ -(conj w)⁻¹` written as a composite of sphere maps. -/
theorem antipode_eq_comp (p : OnePoint ℂ) :
    antipode p = saff (-1) 0 (RS.P1.inversion (sconj p)) := by
  induction p using OnePoint.rec with
  | infty => simp
  | coe w =>
    by_cases hw : w = 0
    · subst hw; simp
    · rw [antipode_coe hw, sconj_coe, RS.P1.inversion_coe ((map_ne_zero _).2 hw), saff_coe]
      congr 1
      ring

theorem antipode_injective : Function.Injective antipode := by
  have h : antipode = saff (-1) 0 ∘ RS.P1.inversion ∘ sconj := funext antipode_eq_comp
  rw [h]
  exact (saff_injective (neg_ne_zero.2 one_ne_zero) 0).comp
    (RS.P1.inversion_involutive.injective.comp sconj_injective)

/-- Conjugating a holomorphic map by an anti-holomorphic involution gives a holomorphic map. -/
theorem contMDiff_sconj_comp {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    (σ : AntiInvolution X) {f : X → OnePoint ℂ} (hf : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω f) :
    ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω (fun p ↦ sconj (f (σ.toFun p))) := by
  intro x
  rw [RS.LMCompat.contMDiffAt_iff_analyticAt_inChartAt, RS.analyticAt_inChartAt_iff]
  refine ⟨(continuous_sconj.comp (hf.continuous.comp σ.continuous_toFun)).continuousAt, ?_⟩
  have hx : x ∈ (chartAt ℂ x).source := mem_chart_source ℂ x
  have hy : chartAt ℂ (σ.toFun x) (σ.toFun x) = conj (chartAt ℂ x x) := σ.chart_apply x x hx
  have hg : AnalyticAt ℂ (chartAt ℂ (f (σ.toFun x)) ∘ f ∘ (chartAt ℂ (σ.toFun x)).symm)
      (conj (chartAt ℂ x x)) := by
    rw [← hy]
    exact RS.analyticAt_inChartAt_iff.mp
      (RS.LMCompat.contMDiffAt_iff_analyticAt_inChartAt.mp (hf (σ.toFun x))).2
  have hev : (conj ∘ (chartAt ℂ (f (σ.toFun x)) ∘ f ∘ (chartAt ℂ (σ.toFun x)).symm) ∘ conj)
      =ᶠ[𝓝 (chartAt ℂ x x)]
      (chartAt ℂ (sconj (f (σ.toFun x))) ∘ (fun p ↦ sconj (f (σ.toFun p))) ∘
        (chartAt ℂ x).symm) := by
    filter_upwards [(chartAt ℂ x).open_target.mem_nhds (mem_chart_target ℂ x)] with z hz
    have hq : (chartAt ℂ x).symm z ∈ (chartAt ℂ x).source := (chartAt ℂ x).map_target hz
    have h1 := σ.mem_source x _ hq
    have h2 := σ.chart_apply x _ hq
    rw [(chartAt ℂ x).right_inv hz] at h2
    simp only [Function.comp_apply]
    rw [chartAt_sconj, chart_sconj, ← h2, (chartAt ℂ (σ.toFun x)).left_inv h1]
  refine AnalyticAt.congr ?_ hev
  rw [Complex.analyticAt_iff_eventually_differentiableAt] at hg ⊢
  filter_upwards [(Complex.continuous_conj.tendsto (chartAt ℂ x x)).eventually hg] with z hz
  exact differentiableAt_conj_conj_iff.mpr hz

/-! ### Injective holomorphic maps have multiplicity one -/

section Multiplicity

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]

theorem not_eventuallyConst_of_injective {Y : Type*} {F : X → Y}
    (hinj : Function.Injective F) (x : X) : ¬ Filter.EventuallyConst F (𝓝 x) := by
  intro h
  rw [RS.eventuallyConst_nhds_iff] at h
  have h2 : ∀ᶠ y in 𝓝[≠] x, F y = F x ∧ y ≠ x :=
    (h.filter_mono nhdsWithin_le_nhds).and self_mem_nhdsWithin
  obtain ⟨y, hy, hyx⟩ := h2.exists
  exact hyx (hinj hy)

theorem multiplicityENat_eq_one_of_injective {Y : Type*} [TopologicalSpace Y]
    [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) ω X] [IsManifold 𝓘(ℂ) ω Y] {F : X → Y}
    (hF : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω F) (hinj : Function.Injective F) (x : X) :
    RS.multiplicityENat F x = 1 := by
  have hnc := not_eventuallyConst_of_injective hinj x
  have h1 : RS.multiplicity F x = 1 :=
    (RS.multiplicity_eq_one_iff_injOn (hF x) hnc).2
      ⟨Set.univ, Filter.univ_mem, fun _ _ _ _ h ↦ hinj h⟩
  rw [← RS.natCast_multiplicity (hF x) hnc, h1, Nat.cast_one]

/-- A map of multiplicity one has nonvanishing derivative in charts. -/
theorem deriv_chart_ne_zero_of_multiplicityENat_eq_one {Y : Type*} [TopologicalSpace Y]
    [ChartedSpace ℂ Y] {F : X → Y} {x : X}
    (hF : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ω F x) (h1 : RS.multiplicityENat F x = 1) :
    deriv (chartAt ℂ (F x) ∘ F ∘ (chartAt ℂ x).symm) (chartAt ℂ x x) ≠ 0 := by
  have hf : AnalyticAt ℂ (chartAt ℂ (F x) ∘ F ∘ (chartAt ℂ x).symm) (chartAt ℂ x x) :=
    RS.analyticAt_inChartAt_iff.mp (RS.LMCompat.contMDiffAt_iff_analyticAt_inChartAt.mp hF).2
  have hsub : (fun z ↦ (chartAt ℂ (F x) ∘ F ∘ (chartAt ℂ x).symm) z -
      (chartAt ℂ (F x) ∘ F ∘ (chartAt ℂ x).symm) (chartAt ℂ x x)) = RS.inChartAt F x := by
    funext z
    simp only [Function.comp_apply, RS.inChartAt,
      (chartAt ℂ x).left_inv (mem_chart_source ℂ x)]
  have key := hf.analyticOrderAt_deriv_add_one
  rw [hsub, ← RS.multiplicityENat_def, h1] at key
  have h0 : analyticOrderAt (deriv (chartAt ℂ (F x) ∘ F ∘ (chartAt ℂ x).symm))
      (chartAt ℂ x x) = 0 := by
    generalize analyticOrderAt (deriv (chartAt ℂ (F x) ∘ F ∘ (chartAt ℂ x).symm))
      (chartAt ℂ x x) = a at key ⊢
    induction a using ENat.recTopCoe with
    | top => simp at key
    | coe n => norm_cast at key ⊢; omega
  rcases analyticOrderAt_eq_zero.mp h0 with h | h
  · exact absurd hf.deriv h
  · exact h

/-- A holomorphic map of degree one has nonvanishing derivative in charts everywhere. -/
theorem deriv_chart_ne_zero_of_degree_eq_one [T2Space X] [CompactSpace X] [ConnectedSpace X]
    [IsManifold 𝓘(ℂ) ω X] {F : X → OnePoint ℂ} (hF : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω F)
    (hne : ¬ ∃ c, ∀ x, F x = c) (hdeg : RS.degree F = 1) (q : X) :
    deriv (chartAt ℂ (F q) ∘ F ∘ (chartAt ℂ q).symm) (chartAt ℂ q q) ≠ 0 :=
  deriv_chart_ne_zero_of_multiplicityENat_eq_one (hF q)
    (multiplicityENat_eq_one_of_injective hF (RS.bijective_of_degree_eq_one hF hne hdeg).1 q)

/-- A nonconstant injective holomorphic map to the sphere has degree one. -/
theorem degree_eq_one_of_injective [T2Space X] [CompactSpace X] [ConnectedSpace X]
    [IsManifold 𝓘(ℂ) ω X] {G : X → OnePoint ℂ} (hG : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω G)
    (hGi : Function.Injective G) (hne : ¬ ∃ c, ∀ x, G x = c) (x₀ : X) : RS.degree G = 1 := by
  rw [RS.degree_eq_fiberMultSum hG hne (G x₀)]
  have hfib : G ⁻¹' {G x₀} = {x₀} := by
    ext x
    simp only [Set.mem_preimage, Set.mem_singleton_iff]
    exact hGi.eq_iff
  rw [hfib, finsum_mem_singleton, RS.multiplicity_def,
    multiplicityENat_eq_one_of_injective hG hGi x₀]
  rfl

end Multiplicity

/-! ### Orders of the finite part of a map of multiplicity one -/

/-- The order of `coeChart ∘ f` at a point of multiplicity one, read off the value of `f`:
`-1` at `∞`, `1` at `0`, `0` elsewhere. -/
noncomputable def ordVal (p : OnePoint ℂ) : ℤ := p.elim (-1) fun w ↦ if w = 0 then 1 else 0

theorem ordVal_infty : ordVal OnePoint.infty = -1 := rfl

theorem ordVal_zero : ordVal ((0 : ℂ) : OnePoint ℂ) = 1 := by simp [ordVal]

theorem ordVal_coe {w : ℂ} (hw : w ≠ 0) : ordVal (w : OnePoint ℂ) = 0 := by simp [ordVal, hw]

theorem meromorphicOrderAt_coeChart_comp {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    {F : X → OnePoint ℂ} {x : X} (hF : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ω F x)
    (h1 : RS.multiplicityENat F x = 1) :
    meromorphicOrderAt (RS.P1.coeChart ∘ F ∘ (chartAt ℂ x).symm) (chartAt ℂ x x) =
      ((ordVal (F x) : ℤ) : WithTop ℤ) := by
  have hx : (chartAt ℂ x).symm (chartAt ℂ x x) = x :=
    (chartAt ℂ x).left_inv (mem_chart_source ℂ x)
  rcases eq_or_ne (F x) OnePoint.infty with hFx | hFx
  · have hA : AnalyticAt ℂ (RS.P1.invChart ∘ F ∘ (chartAt ℂ x).symm) (chartAt ℂ x x) :=
      ((RS.P1.contMDiffAt_iff_analyticAt_of_eq_infty hFx).1 hF).2
    have hord : analyticOrderAt (RS.P1.invChart ∘ F ∘ (chartAt ℂ x).symm)
        (chartAt ℂ x x) = 1 := by
      rw [← h1, RS.multiplicityENat_def]
      congr 1
      funext z
      simp [RS.inChartAt, hFx]
    have heq : (RS.P1.coeChart ∘ F ∘ (chartAt ℂ x).symm : ℂ → ℂ) =
        (RS.P1.invChart ∘ F ∘ (chartAt ℂ x).symm)⁻¹ := by
      funext z
      simp only [Function.comp_apply, Pi.inv_apply]
      induction F ((chartAt ℂ x).symm z) using OnePoint.rec with
      | infty => simp
      | coe w => simp
    rw [heq, meromorphicOrderAt_inv, hA.meromorphicOrderAt_eq, hord, hFx, ordVal_infty]
    rfl
  · obtain ⟨w, hw⟩ := OnePoint.ne_infty_iff_exists.mp hFx
    have hA : AnalyticAt ℂ (RS.P1.coeChart ∘ F ∘ (chartAt ℂ x).symm) (chartAt ℂ x x) :=
      ((RS.P1.contMDiffAt_iff_analyticAt_of_ne_infty hFx).1 hF).2
    rw [hA.meromorphicOrderAt_eq, ← hw]
    by_cases hw0 : w = 0
    · subst hw0
      have hord : analyticOrderAt (RS.P1.coeChart ∘ F ∘ (chartAt ℂ x).symm)
          (chartAt ℂ x x) = 1 := by
        rw [← h1, RS.multiplicityENat_def]
        congr 1
        funext z
        simp [RS.inChartAt, ← hw]
      rw [hord, ordVal_zero]
      rfl
    · have hord : analyticOrderAt (RS.P1.coeChart ∘ F ∘ (chartAt ℂ x).symm)
          (chartAt ℂ x x) = 0 := by
        rw [hA.analyticOrderAt_eq_zero]
        simp [hx, ← hw, hw0]
      rw [hord, ordVal_coe hw0]
      rfl

/-! ### Two injective maps with the same zero and pole differ by a constant factor -/

theorem exists_ratio_eq_const {X : Type*} [TopologicalSpace X] [T2Space X] [CompactSpace X]
    [ConnectedSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ω X]
    {G Φ : X → OnePoint ℂ} (hG : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω G) (hΦ : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω Φ)
    (hGi : Function.Injective G) (hΦi : Function.Injective Φ) {P Q : X}
    (hGP : G P = OnePoint.infty) (hΦP : Φ P = OnePoint.infty)
    (hGQ : G Q = ((0 : ℂ) : OnePoint ℂ)) (hΦQ : Φ Q = ((0 : ℂ) : OnePoint ℂ)) :
    ∃ c : ℂ, ∀ x, x ≠ P → x ≠ Q → RS.P1.coeChart (Φ x) = c * RS.P1.coeChart (G x) := by
  set R : X → ℂ := fun x ↦ RS.P1.coeChart (Φ x) / RS.P1.coeChart (G x) with hR
  have hRchart : ∀ x, R ∘ (chartAt ℂ x).symm =
      (RS.P1.coeChart ∘ Φ ∘ (chartAt ℂ x).symm) / (RS.P1.coeChart ∘ G ∘ (chartAt ℂ x).symm) :=
    fun _ ↦ rfl
  have hmΦ := fun x ↦ RS.P1.meromorphicAt_coeChart_comp (hΦ x)
  have hmG := fun x ↦ RS.P1.meromorphicAt_coeChart_comp (hG x)
  have hRmero : RS.MeromorphicOnX R Set.univ := by
    intro x _
    change MeromorphicAt (R ∘ (chartAt ℂ x).symm) (chartAt ℂ x x)
    rw [hRchart]
    exact (hmΦ x).div (hmG x)
  -- the two maps have the same zeros and poles, all simple
  have hoff : ∀ f : X → OnePoint ℂ, Function.Injective f → f P = OnePoint.infty →
      f Q = ((0 : ℂ) : OnePoint ℂ) → ∀ x, x ≠ P → x ≠ Q → ordVal (f x) = 0 := by
    intro f hfi hfP hfQ x hxP hxQ
    have h1 : f x ≠ OnePoint.infty := fun h ↦ hxP (hfi (h.trans hfP.symm))
    obtain ⟨w, hw⟩ := OnePoint.ne_infty_iff_exists.mp h1
    have h2 : w ≠ 0 := by
      rintro rfl
      exact hxQ (hfi (hw.symm.trans hfQ.symm))
    rw [← hw, ordVal_coe h2]
  have hval : ∀ x, ordVal (Φ x) = ordVal (G x) := by
    intro x
    by_cases hxP : x = P
    · rw [hxP, hGP, hΦP]
    by_cases hxQ : x = Q
    · rw [hxQ, hGQ, hΦQ]
    rw [hoff Φ hΦi hΦP hΦQ x hxP hxQ, hoff G hGi hGP hGQ x hxP hxQ]
  have hRord : ∀ x, RS.ordAtX R x = 0 := by
    intro x
    rw [RS.ordAtX_def, hRchart, div_eq_mul_inv, meromorphicOrderAt_mul (hmΦ x) (hmG x).inv,
      meromorphicOrderAt_inv,
      meromorphicOrderAt_coeChart_comp (hΦ x) (multiplicityENat_eq_one_of_injective hΦ hΦi x),
      meromorphicOrderAt_coeChart_comp (hG x) (multiplicityENat_eq_one_of_injective hG hGi x),
      hval x, ← WithTop.LinearOrderedAddCommGroup.coe_neg, ← WithTop.coe_add, add_neg_cancel]
    rfl
  have hT := RS.MTrace.toP1_contMDiff hRmero
  have hTne : ∀ x, RS.MTrace.toP1 R x ≠ OnePoint.infty := by
    intro x h
    rw [RS.MTrace.toP1_eq_infty_iff, hRord x] at h
    exact lt_irrefl _ h
  obtain ⟨c, hc⟩ : ∃ c, ∀ x, RS.MTrace.toP1 R x = c := by
    by_contra hnc
    obtain ⟨x, hx⟩ := RS.surjective_of_not_const' hT hnc OnePoint.infty
    exact hTne x hx
  have hcne : c ≠ OnePoint.infty := fun h ↦ hTne P ((hc P).trans h)
  obtain ⟨c₀, hc₀⟩ := OnePoint.ne_infty_iff_exists.mp hcne
  refine ⟨c₀, fun x hxP hxQ ↦ ?_⟩
  have hGx : G x ≠ OnePoint.infty := fun h ↦ hxP (hGi (h.trans hGP.symm))
  have hΦx : Φ x ≠ OnePoint.infty := fun h ↦ hxP (hΦi (h.trans hΦP.symm))
  have hGx0 : RS.P1.coeChart (G x) ≠ 0 := by
    obtain ⟨w, hw⟩ := OnePoint.ne_infty_iff_exists.mp hGx
    rw [← hw, RS.P1.coeChart_apply_coe]
    rintro rfl
    exact hxQ (hGi (hw.symm.trans hGQ.symm))
  have hcont : ContinuousAt R x := by
    have h1 : ContinuousAt (fun y ↦ RS.P1.coeChart (Φ y)) x :=
      (RS.P1.coeChart.continuousAt (by simpa using hΦx)).comp hΦ.continuous.continuousAt
    have h2 : ContinuousAt (fun y ↦ RS.P1.coeChart (G y)) x :=
      (RS.P1.coeChart.continuousAt (by simpa using hGx)).comp hG.continuous.continuousAt
    exact h1.div h2 hGx0
  have hlim : Filter.limUnder (𝓝[≠] x) R = R x :=
    (hcont.tendsto.mono_left nhdsWithin_le_nhds).limUnder_eq
  have hRx : R x = c₀ := by
    have := (RS.MTrace.toP1_eq_coe_iff.mp ((hc x).trans hc₀.symm)).2
    rw [← hlim, this]
  rw [hR] at hRx
  simp only at hRx
  rw [div_eq_iff hGx0] at hRx
  exact hRx

/-! ### The scaling that makes the map intertwine the involution with the antipode -/

theorem exists_scale_antipodal {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    (σ : AntiInvolution X) {G : X → OnePoint ℂ} (hb : Function.Bijective G) {P : X}
    (hP : G P = OnePoint.infty) (hQ : G (σ.toFun P) = ((0 : ℂ) : OnePoint ℂ)) {lam : ℂ}
    (hrel : ∀ x, x ≠ P → x ≠ σ.toFun P →
      RS.P1.coeChart (antipode (G (σ.toFun x))) = lam * RS.P1.coeChart (G x)) :
    ∃ μ : ℂ, μ ≠ 0 ∧ ∀ p, saff μ 0 (G (σ.toFun p)) = antipode (saff μ 0 (G p)) := by
  have hσinj : Function.Injective σ.toFun := fun a b h ↦ by rw [← σ.invol a, h, σ.invol b]
  -- the finite part of `G`
  have hcoe : ∀ x, x ≠ P → G x = ((RS.P1.coeChart (G x) : ℂ) : OnePoint ℂ) := by
    intro x hx
    have h : G x ≠ OnePoint.infty := fun h ↦ hx (hb.1 (h.trans hP.symm))
    obtain ⟨w, hw⟩ := OnePoint.ne_infty_iff_exists.mp h
    rw [← hw, RS.P1.coeChart_apply_coe]
  have hne0 : ∀ x, x ≠ P → x ≠ σ.toFun P → RS.P1.coeChart (G x) ≠ 0 := by
    intro x hxP hxQ h0
    apply hxQ
    apply hb.1
    rw [hcoe x hxP, h0, hQ]
  have hσoff : ∀ x, x ≠ P → x ≠ σ.toFun P → σ.toFun x ≠ P ∧ σ.toFun x ≠ σ.toFun P := by
    intro x hxP hxQ
    refine ⟨fun h ↦ hxQ ?_, fun h ↦ hxP (hσinj h)⟩
    rw [← h, σ.invol]
  -- the reflection identity `-1 / conj (g x) = λ g (σ x)`
  have heq : ∀ x, x ≠ P → x ≠ σ.toFun P →
      -(conj (RS.P1.coeChart (G x)))⁻¹ = lam * RS.P1.coeChart (G (σ.toFun x)) := by
    intro x hxP hxQ
    obtain ⟨h1, h2⟩ := hσoff x hxP hxQ
    have h := hrel (σ.toFun x) h1 h2
    rw [σ.invol, hcoe x hxP, antipode_coe (hne0 x hxP hxQ)] at h
    simpa only [RS.P1.coeChart_apply_coe] using h
  -- a point where `G = 1`
  obtain ⟨x₁, hx₁⟩ := hb.2 ((1 : ℂ) : OnePoint ℂ)
  have hx₁P : x₁ ≠ P := by
    rintro rfl
    rw [hP] at hx₁
    exact OnePoint.infty_ne_coe _ hx₁
  have hx₁Q : x₁ ≠ σ.toFun P := by
    rintro rfl
    rw [hQ] at hx₁
    exact zero_ne_one (OnePoint.coe_injective hx₁)
  have hg₁ : RS.P1.coeChart (G x₁) = 1 := by rw [hx₁, RS.P1.coeChart_apply_coe]
  obtain ⟨hσ₁P, hσ₁Q⟩ := hσoff x₁ hx₁P hx₁Q
  have e1 := heq x₁ hx₁P hx₁Q
  have e2 := heq (σ.toFun x₁) hσ₁P hσ₁Q
  rw [σ.invol, hg₁, mul_one] at e2
  rw [hg₁, map_one, inv_one] at e1
  set u := RS.P1.coeChart (G (σ.toFun x₁)) with hu_def
  have hu : u ≠ 0 := hne0 _ hσ₁P hσ₁Q
  have hlam0 : lam ≠ 0 := by
    rintro rfl
    simp at e1
  have hcu : conj u = u := by
    have hcu0 : conj u ≠ 0 := (map_ne_zero _).2 hu
    rw [← e2] at e1
    have h1 : (conj u)⁻¹ * u = 1 := by linear_combination e1
    exact (inv_mul_eq_one₀ hcu0).mp h1
  have hlam_real : conj lam = lam := by
    rw [← e2, map_neg, map_inv₀, Complex.conj_conj, hcu]
  set r : ℝ := lam.re with hr_def
  have hr : (r : ℂ) = lam := Complex.conj_eq_iff_re.mp hlam_real
  have hr0 : r ≠ 0 := by
    intro h
    apply hlam0
    rw [← hr, h, Complex.ofReal_zero]
  have hrpos : 0 < r := by
    rcases lt_or_gt_of_ne hr0 with hneg | hpos
    · exfalso
      have hpos' : 0 < -r⁻¹ := neg_pos.2 (inv_lt_zero'.2 hneg)
      set s : ℝ := Real.sqrt (-r⁻¹) with hs_def
      have hs : 0 < s := Real.sqrt_pos.2 hpos'
      have hss : s * s = -r⁻¹ := Real.mul_self_sqrt hpos'.le
      obtain ⟨x₂, hx₂⟩ := hb.2 ((s : ℂ) : OnePoint ℂ)
      have hx₂P : x₂ ≠ P := by
        rintro rfl
        rw [hP] at hx₂
        exact OnePoint.infty_ne_coe _ hx₂
      have hx₂Q : x₂ ≠ σ.toFun P := by
        rintro rfl
        rw [hQ] at hx₂
        exact hs.ne' (by exact_mod_cast (OnePoint.coe_injective hx₂).symm)
      have hg₂ : RS.P1.coeChart (G x₂) = s := by rw [hx₂, RS.P1.coeChart_apply_coe]
      obtain ⟨hσ₂P, hσ₂Q⟩ := hσoff x₂ hx₂P hx₂Q
      have e3 := heq x₂ hx₂P hx₂Q
      rw [hg₂, Complex.conj_ofReal, ← hr] at e3
      have hsC : (s : ℂ) * s = -(r : ℂ)⁻¹ := by exact_mod_cast hss
      have hs0 : (s : ℂ) ≠ 0 := by exact_mod_cast hs.ne'
      have hr0' : (r : ℂ) ≠ 0 := by exact_mod_cast hr0
      have h2 : (r : ℂ) * (s * s) = -1 := by rw [hsC, mul_neg, mul_inv_cancel₀ hr0']
      have h3 : (r : ℂ) * s = -(s : ℂ)⁻¹ := by
        calc (r : ℂ) * s = ((r : ℂ) * (s * s)) * (s : ℂ)⁻¹ := by
              rw [mul_assoc, mul_assoc, mul_inv_cancel₀ hs0, mul_one]
          _ = -(s : ℂ)⁻¹ := by rw [h2, neg_one_mul]
      have hv : RS.P1.coeChart (G (σ.toFun x₂)) = s := by
        apply mul_left_cancel₀ hr0'
        rw [← e3, h3]
      apply σ.ne_self x₂
      apply hb.1
      rw [hcoe _ hσ₂P, hcoe _ hx₂P, hv, hg₂]
    · exact hpos
  -- the normalizing factor `μ = √λ`
  set μ : ℂ := ((Real.sqrt r : ℝ) : ℂ) with hμ_def
  have hμ0 : μ ≠ 0 := by
    rw [hμ_def]
    exact_mod_cast (Real.sqrt_pos.2 hrpos).ne'
  have hμμ : μ * μ = lam := by
    rw [hμ_def, ← Complex.ofReal_mul, Real.mul_self_sqrt hrpos.le, hr]
  have hμc : conj μ = μ := Complex.conj_ofReal _
  refine ⟨μ, hμ0, fun p ↦ ?_⟩
  by_cases hpP : p = P
  · rw [hpP, hQ, hP]
    simp
  by_cases hpQ : p = σ.toFun P
  · rw [hpQ, σ.invol, hP, hQ]
    simp
  obtain ⟨h1, h2⟩ := hσoff p hpP hpQ
  have e := heq p hpP hpQ
  have hcw : conj (RS.P1.coeChart (G p)) ≠ 0 := (map_ne_zero _).2 (hne0 p hpP hpQ)
  rw [hcoe _ h1, hcoe _ hpP, saff_coe, saff_coe, add_zero, add_zero,
    antipode_coe (mul_ne_zero hμ0 (hne0 p hpP hpQ))]
  congr 1
  have hA : (conj (RS.P1.coeChart (G p)))⁻¹ = -(lam * RS.P1.coeChart (G (σ.toFun p))) := by
    rw [← e, neg_neg]
  rw [map_mul, hμc, mul_inv, hA, ← hμμ]
  field_simp

/-! ### Normalization -/

theorem exists_antipodal_bijective {X : Type*} [TopologicalSpace X] [T2Space X]
    [CompactSpace X] [ConnectedSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ω X]
    (σ : AntiInvolution X) {F : X → OnePoint ℂ} (hF : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω F)
    (hFb : Function.Bijective F) :
    ∃ (G : X → OnePoint ℂ) (P : X), ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω G ∧ Function.Bijective G ∧
      G P = OnePoint.infty ∧ G (σ.toFun P) = ((0 : ℂ) : OnePoint ℂ) ∧
      ∀ p, G (σ.toFun p) = antipode (G p) := by
  have hσinj : Function.Injective σ.toFun := fun a b h ↦ by rw [← σ.invol a, h, σ.invol b]
  -- Step 1: move the pole of `F` to `P` and its zero to `σ P`.
  obtain ⟨P, hP⟩ := hFb.2 OnePoint.infty
  have hFσP : F (σ.toFun P) ≠ OnePoint.infty := fun h ↦ σ.ne_self P (hFb.1 (h.trans hP.symm))
  obtain ⟨a, ha⟩ := OnePoint.ne_infty_iff_exists.mp hFσP
  set G₀ : X → OnePoint ℂ := fun p ↦ saff 1 (-a) (F p) with hG₀
  have hG₀c : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω G₀ := (contMDiff_saff one_ne_zero (-a)).comp hF
  have hG₀b : Function.Bijective G₀ :=
    ⟨(saff_injective one_ne_zero _).comp hFb.1, (saff_surjective one_ne_zero _).comp hFb.2⟩
  have hG₀P : G₀ P = OnePoint.infty := by simp [hG₀, hP]
  have hG₀Q : G₀ (σ.toFun P) = ((0 : ℂ) : OnePoint ℂ) := by simp [hG₀, ← ha]
  -- Step 2: the reflected map `Φ = antipode ∘ G₀ ∘ σ` is holomorphic.
  set Φ : X → OnePoint ℂ := fun p ↦ antipode (G₀ (σ.toFun p)) with hΦ
  have hΦeq : Φ = fun p ↦ saff (-1) 0 (RS.P1.inversion (sconj (G₀ (σ.toFun p)))) := by
    funext p
    exact antipode_eq_comp _
  have hΦc : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω Φ := by
    rw [hΦeq]
    exact (contMDiff_saff (neg_ne_zero.2 one_ne_zero) 0).comp
      (RS.P1.contMDiff_inversion.comp (contMDiff_sconj_comp σ hG₀c))
  have hΦi : Function.Injective Φ := antipode_injective.comp (hG₀b.1.comp hσinj)
  have hΦP : Φ P = OnePoint.infty := by simp [hΦ, hG₀Q]
  have hΦQ : Φ (σ.toFun P) = ((0 : ℂ) : OnePoint ℂ) := by simp [hΦ, σ.invol, hG₀P]
  -- Step 3: `Φ = λ G₀`.
  obtain ⟨lam, hlam⟩ := exists_ratio_eq_const hG₀c hΦc hG₀b.1 hΦi hG₀P hΦP hG₀Q hΦQ
  -- Step 4: `λ > 0`; rescale by `√λ`.
  obtain ⟨μ, hμ, hμa⟩ := exists_scale_antipodal σ hG₀b hG₀P hG₀Q hlam
  refine ⟨fun p ↦ saff μ 0 (G₀ p), P, (contMDiff_saff hμ 0).comp hG₀c,
    ⟨(saff_injective hμ 0).comp hG₀b.1, (saff_surjective hμ 0).comp hG₀b.2⟩, ?_, ?_, hμa⟩
  · simp [hG₀P]
  · simp [hG₀Q]

end Normalize

open Normalize in
/-- A degree-one holomorphic map to the sphere can be normalized (by a Möbius transformation) so
that it intertwines the anti-involution `σ` with the antipodal map; the normalized map is still
holomorphic, nonconstant and has nonvanishing derivative in charts everywhere. -/
theorem exists_antipodal_degree_one {X : Type*} [TopologicalSpace X] [T2Space X]
    [CompactSpace X] [ConnectedSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ω X]
    (σ : AntiInvolution X) {F : X → OnePoint ℂ} (hF : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω F)
    (hne : ¬ ∃ c, ∀ x, F x = c) (hdeg : RS.degree F = 1) :
    ∃ G : X → OnePoint ℂ, ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω G ∧ (¬ ∃ c, ∀ x, G x = c) ∧
      (∀ q, deriv (chartAt ℂ (G q) ∘ G ∘ (chartAt ℂ q).symm) (chartAt ℂ q q) ≠ 0) ∧
      ∀ p, G (σ.toFun p) = antipode (G p) := by
  obtain ⟨G, P, hG, hGb, hGP, hGQ, hGa⟩ :=
    exists_antipodal_bijective σ hF (RS.bijective_of_degree_eq_one hF hne hdeg)
  refine ⟨G, hG, ?_, fun q ↦ deriv_chart_ne_zero_of_multiplicityENat_eq_one (hG q)
    (multiplicityENat_eq_one_of_injective hG hGb.1 q), hGa⟩
  rintro ⟨c, hc⟩
  have h := (hc P).trans (hc (σ.toFun P)).symm
  rw [hGP, hGQ] at h
  exact OnePoint.infty_ne_coe _ h

open Normalize in
/-- `exists_antipodal_degree_one`, also recording that the normalized map is bijective of
degree one. -/
theorem exists_antipodal_degree_one' {X : Type*} [TopologicalSpace X] [T2Space X]
    [CompactSpace X] [ConnectedSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ω X]
    (σ : AntiInvolution X) {F : X → OnePoint ℂ} (hF : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω F)
    (hne : ¬ ∃ c, ∀ x, F x = c) (hdeg : RS.degree F = 1) :
    ∃ G : X → OnePoint ℂ, ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω G ∧ (¬ ∃ c, ∀ x, G x = c) ∧
      (∀ q, deriv (chartAt ℂ (G q) ∘ G ∘ (chartAt ℂ q).symm) (chartAt ℂ q q) ≠ 0) ∧
      (∀ p, G (σ.toFun p) = antipode (G p)) ∧ RS.degree G = 1 ∧ Function.Bijective G := by
  obtain ⟨G, P, hG, hGb, hGP, hGQ, hGa⟩ :=
    exists_antipodal_bijective σ hF (RS.bijective_of_degree_eq_one hF hne hdeg)
  have hGne : ¬ ∃ c, ∀ x, G x = c := by
    rintro ⟨c, hc⟩
    have h := (hc P).trans (hc (σ.toFun P)).symm
    rw [hGP, hGQ] at h
    exact OnePoint.infty_ne_coe _ h
  exact ⟨G, hG, hGne, fun q ↦ deriv_chart_ne_zero_of_multiplicityENat_eq_one (hG q)
    (multiplicityENat_eq_one_of_injective hG hGb.1 q), hGa,
    degree_eq_one_of_injective hG hGb.1 hGne P, hGb⟩

end Submission.Obl.SphereFlow__surface_rounding.Complex
