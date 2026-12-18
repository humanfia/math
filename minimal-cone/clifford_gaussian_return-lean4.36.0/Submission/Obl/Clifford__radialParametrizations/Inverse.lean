import Mathlib
import Submission.Lib.CliffordChart
import Submission.Lib.CliffordLift.Disk

/-! Inversion near a compact set. -/
open CliffordGaussianReturn Filter Set Submission.Lib.CliffordProfile
  Submission.Lib.CliffordLift Submission.Lib.CliffordChart Submission.Lib.CliffordReturn
open scoped ContDiff Topology
set_option autoImplicit false
noncomputable section
namespace Submission.Obl.Clifford__radialParametrizations

section
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {K : Set V} {f : V → V}

theorem invertible {L : V →L[ℝ] V} (h : Function.Injective L) : L.IsInvertible := by
  have hs : Function.Surjective L.toLinearMap := LinearMap.injective_iff_surjective.mp h
  exact ⟨ContinuousLinearEquiv.ofBijective L (LinearMap.ker_eq_bot.mpr h)
    (LinearMap.range_eq_top.mpr hs), rfl⟩

theorem openAt {x : V} (h : ContDiffAt ℝ ∞ f x)
    (hi : (fderiv ℝ f x).IsInvertible) : map f (𝓝 x) = 𝓝 (f x) :=
  (h.hasStrictFDerivAt_fderiv (by simp)).map_nhds_eq_of_surj
    (LinearMap.range_eq_top.mpr hi.surjective)

theorem inverseAt {x : V} (h : ContDiffAt ℝ ∞ f x)
    (hi : (fderiv ℝ f x).IsInvertible) {g : V → V}
    (he : ∀ᶠ y in 𝓝 x, g (f y) = y) : ContDiffAt ℝ ∞ g (f x) ∧
    fderiv ℝ g (f x) = (fderiv ℝ f x).inverse := by
  have hd := h.hasStrictFDerivAt_fderiv (by simp)
  have ho := openAt h hi
  obtain ⟨L,hL⟩ := hi
  rw [← hL] at hd ⊢
  constructor
  · refine (h.to_localInverse hd.hasFDerivAt (by simp)).congr_of_eventuallyEq ?_
    rw [← ho, Filter.EventuallyEq, eventually_map]
    exact he.and hd.eventually_left_inverse |>.mono fun y hy => hy.1.trans hy.2.symm
  · simpa using (hd.to_local_left_inverse he).hasFDerivAt.fderiv

theorem inverseCompact (hK : IsCompact K) (hj : InjOn f K)
    (hs : ∀ᶠ x in 𝓝ˢ K, ContDiffAt ℝ ∞ f x)
    (hd : ∀ x ∈ K, (fderiv ℝ f x).IsInvertible) :
    ∃ g : V → V, (∀ᶠ x in 𝓝ˢ K, g (f x) = x) ∧
      ∀ᶠ y in 𝓝ˢ (f '' K), f (g y) = y ∧ ContDiffAt ℝ ∞ g y := by
  have hi : ∀ᶠ x in 𝓝ˢ K, (fderiv ℝ f x).IsInvertible := by
    rw [eventually_nhdsSet_iff_forall]
    exact fun x hx => (deriv_smooth (hs.self_of_nhdsSet x hx)).continuousAt.eventually
      (hd x hx).eventually_nhds
  have he : ∀ᶠ p in (𝓝ˢ K ×ˢ 𝓝ˢ K), f p.1 = f p.2 → p.1 = p.2 := by
    rw [← hK.nhdsSet_prod_eq hK, eventually_nhdsSet_iff_forall]
    rintro ⟨x,y⟩ ⟨hx,hy⟩
    rw [nhds_prod_eq]
    by_cases e : f x = f y
    · have ex : x = y := hj hx hy e
      subst y
      have d := (hs.self_of_nhdsSet x hx).hasStrictFDerivAt_fderiv (by simp)
      obtain ⟨L,hL⟩ := hd x hx
      rw [← hL] at d
      have hl := d.eventually_left_inverse
      filter_upwards [hl.prod_mk hl] with p hp h
      exact hp.1.symm.trans ((congrArg _ h).trans hp.2)
    · have a := (hs.self_of_nhdsSet x hx).continuousAt.tendsto.comp (tendsto_fst (g := 𝓝 y))
      have b := (hs.self_of_nhdsSet y hy).continuousAt.tendsto.comp (tendsto_snd (f := 𝓝 x))
      exact ((a.sub b).eventually_ne (sub_ne_zero.mpr e)).mono fun _ h h' => False.elim (h (sub_eq_zero.mpr h'))
  obtain ⟨U,hU,W,hW,hle⟩ := mem_prod_iff.mp he
  have hu : InjOn f (U ∩ W) := fun x hx y hy => hle (a := (x,y)) ⟨hx.1,hy.2⟩
  let g := Function.invFunOn f (U ∩ W)
  have hl : ∀ᶠ x in 𝓝ˢ K, g (f x) = x := by
    filter_upwards [inter_mem hU hW] with x hx using hu.leftInvOn_invFunOn hx
  refine ⟨g, hl, ?_⟩
  rw [eventually_nhdsSet_iff_forall]
  rintro _ ⟨x,hx,rfl⟩
  rw [← openAt (hs.self_of_nhdsSet x hx) (hd x hx), eventually_map]
  apply Eventually.filter_mono (nhds_le_nhdsSet hx)
  filter_upwards [hs, hi, hl.eventually_nhdsSet] with y hy hd' he'
  exact ⟨congrArg f he'.self_of_nhds, (inverseAt hy hd' he').1⟩

end


/-- Turn local eventual properties into uniform ones. -/
theorem tube {I V : Type} [TopologicalSpace V] {l : Filter I} {K : Set V}
    (hK : IsCompact K) {P : I → V → Prop}
    (h : ∀ x ∈ K, ∀ᶠ p in l ×ˢ 𝓝 x, P p.1 p.2) :
    ∀ᶠ i in l, ∀ x ∈ K, P i x := by
  apply hK.induction_on (p := fun s => ∀ᶠ i in l, ∀ x ∈ s, P i x)
  · simp
  · exact fun s t hst ht => ht.mono fun _ h' _ hx => h' _ (hst hx)
  · intro s t hs ht
    filter_upwards [hs,ht] with i his hit x hx
    exact hx.elim (his x) (hit x)
  · intro x hx
    obtain ⟨u,hu,v,hv,hv'⟩ := mem_prod_iff.mp (h x hx)
    exact ⟨v, mem_nhdsWithin_of_mem_nhds hv,
      (eventually_mem_set.mpr hu).mono fun i hi y hy => hv' (a := (i,y)) ⟨hi,hy⟩⟩

/-- Propagate a property with locally constant truth value along an interval. -/
theorem along {V : Type} [TopologicalSpace V] {K : Set V} {P : V → Prop}
    (hc : IsPreconnected K) {x : V} (hx : x ∈ K) (hp : P x)
    (hl : ∀ y ∈ K, ∀ᶠ z in 𝓝[K] y, P z ↔ P y) : ∀ y ∈ K, P y := by
  have := isPreconnected_iff_preconnectedSpace.mp hc
  let s : Set K := {y | P y}
  have h (y : K) : ∀ᶠ z : K in 𝓝 y, P z ↔ P y :=
    (show Tendsto (fun z : K => (z : V)) (𝓝 y) (𝓝[K] ↑y) from
      tendsto_inf.mpr ⟨continuous_subtype_val.tendsto y, tendsto_principal.mpr (Eventually.of_forall fun z => z.prop)⟩).eventually
      (hl y y.prop)
  have hs : IsClopen s :=
    ⟨isOpen_compl_iff.mp (isOpen_iff_mem_nhds.mpr fun y hy =>
        (h y).mono fun _ hz => mt hz.mp hy),
     isOpen_iff_mem_nhds.mpr fun y hy => (h y).mono fun _ hz => hz.mpr hy⟩
  have hu := hs.eq_univ ⟨⟨x,hx⟩,hp⟩
  exact fun y hy => show (⟨y, hy⟩ : K) ∈ s from hu.symm ▸ mem_univ _

end Submission.Obl.Clifford__radialParametrizations
