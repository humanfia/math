-- Adapted from o046/x0235, commit e16d62d, Submission/Obl/Piccirillo__braidRibbonSurface/IntersectionSections.lean.
import Submission.Lib.MarkedSuperlevels.Extension

namespace Submission.Obl.Piccirillo__crossSaddleWithRibbonImmersion

open Set Function Filter Topology
open scoped ContDiff Topology

variable {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- A regular zero on the center line of a smooth family has a smooth
continuation. We choose the continuation as a globally smooth function;
the defining equation and uniqueness are required only near the zero. -/
private theorem continue_zero {F : ℝ × E → V} (hF : ContDiff ℝ ∞ F) {x : E}
    (hx : F (0,x) = 0) (reg : Bijective (fderiv ℝ (fun y => F (0,y)) x)) :
    ∃ a : ℝ → E, ContDiff ℝ ∞ a ∧ a 0 = x ∧
      (∀ᶠ s in 𝓝 0, F (s,a s) = 0) ∧
      ∀ᶠ z in 𝓝 (0,x), F z = 0 → a z.1 = z.2 := by
  let partialD (z : ℝ × E) := (fderiv ℝ F z).comp (ContinuousLinearMap.inr ℝ ℝ E)
  have dc : Continuous partialD := (hF.continuous_fderiv (by decide)).clm_comp continuous_const
  have eq : fderiv ℝ (fun y => F (0,y)) x = partialD (0,x) :=
    ((hF.differentiable (by decide) (0,x)).hasFDerivAt.comp x
      (hasFDerivAt_prodMk_right (𝕜 := ℝ) (0 : ℝ) x)).fderiv
  rw [eq] at reg
  have invert : (partialD (0,x)).IsInvertible :=
    ⟨ContinuousLinearEquiv.ofBijective _ (LinearMap.ker_eq_bot.mpr reg.1)
      (LinearMap.range_eq_top.mpr reg.2), rfl⟩
  let h : ContDiffAt ℝ ∞ F (0,x) := hF.contDiffAt
  let a := h.implicitFunction (by decide) invert
  have ax : a 0 = x := h.implicitFunction_apply_self (by decide) invert
  have sa : ContDiffAt ℝ ∞ a 0 := h.contDiffAt_implicitFunction (by decide) invert
  have zero : ∀ᶠ s in 𝓝 0, F (s,a s) = 0 := hx ▸ h.eventually_apply_implicitFunction (by decide) invert
  have unique : ∀ᶠ z in 𝓝 (0,x), F z = 0 ↔ a z.1 = z.2 :=
    hx ▸ h.eventually_apply_eq_iff_implicitFunction (by decide) invert
  have graph : ContinuousAt (fun s => (s,a s)) 0 := continuousAt_id.prodMk sa.continuousAt
  have invNear : ∀ᶠ s in 𝓝 0, (partialD (s,a s)).IsInvertible := by
    apply graph.eventually (p := fun z => (partialD z).IsInvertible)
    change ∀ᶠ z in 𝓝 (0,a 0), (partialD z).IsInvertible
    rw [ax]
    exact dc.continuousAt.eventually invert.eventually_nhds
  have smooth : ∀ᶠ s in 𝓝 0, ContDiffAt ℝ ∞ a s := by
    filter_upwards [invNear, zero.eventually_nhds,
      (sa.of_le (by decide : (1 : ℕ∞ω) ≤ ∞)).eventually (by decide)] with s hi hz hs
    let h' : ContDiffAt ℝ ∞ F (s,a s) := hF.contDiffAt
    apply (h'.contDiffAt_implicitFunction (by decide) hi).congr_of_eventuallyEq
    have cg : ContinuousAt (fun r => (r,a r)) s := continuousAt_id.prodMk hs.continuousAt
    filter_upwards [cg.eventually (h'.eventually_apply_eq_iff_implicitFunction (by decide) hi),
      hz] with r hr hr0 using (hr.mp (hr0.trans hz.self_of_nhds.symm)).symm
  obtain ⟨O,atO,op,inside⟩ := mem_nhds_iff.mp smooth
  obtain ⟨g,sg,_,_,agrees⟩ := Submission.Lib.MarkedSuperlevels.compact_germ_extension
    (f := a) (isCompact_singleton (x := 0)) op (singleton_subset_iff.mpr inside)
    (fun s hs => (atO hs).contDiffWithinAt)
  have germ := agrees 0 rfl
  refine ⟨g,sg,germ.self_of_nhds.trans ax,
    (germ.and zero).mono (fun s hs => hs.1 ▸ hs.2),
    ?_⟩
  have first : ∀ᶠ z : ℝ × E in 𝓝 (0,x), g z.1 = a z.1 :=
    (continuous_fst.continuousAt (x := ((0:ℝ),x))).eventually germ
  filter_upwards [first,unique] with z he hu using fun h => he.trans (hu.mp h)

/-- All zeros of a sufficiently small slice in a compact set are precisely
the smooth continuations of its finitely many central zeros. The statement
allows an empty central fiber. -/
theorem compact_zero_sections {F : ℝ × E → V} (hF : ContDiff ℝ ∞ F)
    {K : Set E} (compact : IsCompact K)
    (regular : ∀ x ∈ K, F (0,x) = 0 →
      x ∈ interior K ∧ Bijective (fderiv ℝ (fun y => F (0,y)) x)) :
    ∃ (m : ℕ) (a : Fin m → ℝ → E), (∀ i, ContDiff ℝ ∞ (a i)) ∧
      ∀ᶠ s in 𝓝 0, BijOn (fun i => a i s) univ {x ∈ K | F (s,x) = 0} := by
  classical
  let Z := {x ∈ K | F (0,x) = 0}
  have cz : IsCompact Z := compact.inter_right
    (isClosed_eq (hF.continuous.comp (continuous_const.prodMk continuous_id)) continuous_const)
  choose a sm init sol uniq using fun i : Z =>
    continue_zero hF i.2.2 (regular i i.2.1 i.2.2).2
  have fz : Z.Finite := by
    apply cz.finite
    apply isDiscrete_iff_forall_mem_exists_isOpen.mpr
    intro x hx
    let i : Z := ⟨x,hx⟩
    have at0 : ∀ᶠ y in 𝓝 x, F (0,y) = 0 → a i 0 = y :=
      (continuous_const.prodMk continuous_id).continuousAt.eventually (uniq i)
    obtain ⟨O,sub,op,mem⟩ := mem_nhds_iff.mp at0
    refine ⟨O,op,eq_singleton_iff_unique_mem.mpr ⟨⟨mem,hx⟩,?_⟩⟩
    rintro y ⟨hy,hz⟩
    exact (sub hy hz.2).symm.trans (init i)
  let : Fintype Z := fz.fintype
  let e := (Fintype.equivFin Z).symm
  have cover : ∀ᶠ s in 𝓝 0, ∀ x ∈ K, F (s,x) = 0 → ∃ i, a i s = x := by
    apply compact.eventually_forall_of_forall_eventually
    intro x hx
    by_cases zero : F (0,x) = 0
    · let i : Z := ⟨x,hx,zero⟩
      filter_upwards [uniq i] with z hz using fun eq => ⟨i,hz eq⟩
    · filter_upwards [hF.continuous.continuousAt.eventually_ne zero] with z hz using
        fun eq => (hz eq).elim
  have each (i : Z) : ∀ᶠ s in 𝓝 0, a i s ∈ K ∧ F (s,a i s) = 0 := by
    have hk : a i 0 ∈ interior K := init i ▸ (regular i i.2.1 i.2.2).1
    have inside : ∀ᶠ s in 𝓝 0, a i s ∈ K := (sm i).continuous.continuousAt (mem_interior_iff_mem_nhds.mp hk)
    exact inside.and (sol i)
  have sep (i j : Z) : ∀ᶠ s in 𝓝 0, a i s = a j s → i = j := by
    by_cases eq : i = j
    · exact Eventually.of_forall fun _ _ => eq
    have ne : a i 0 ≠ a j 0 := by rw [init,init]; exact fun he => eq (Subtype.ext he)
    exact (((sm i).continuous.continuousAt.prodMk (sm j).continuous.continuousAt).eventually
      (isOpen_ne_fun continuous_fst continuous_snd |>.mem_nhds ne)).mono fun _ h eq => (h eq).elim
  refine ⟨_, fun i => a (e i), fun i => sm (e i), ?_⟩
  filter_upwards [cover, eventually_all.mpr each,
    eventually_all.mpr (fun i => eventually_all.mpr (sep i))] with s surj mem inj
  refine ⟨fun i _ => mem (e i), fun i _ j _ eq => e.injective (inj (e i) (e j) eq), ?_⟩
  rintro x ⟨hx,he⟩
  obtain ⟨i,hi⟩ := surj x hx he
  exact ⟨e.symm i,mem_univ _,by simpa using hi⟩

end Submission.Obl.Piccirillo__crossSaddleWithRibbonImmersion
