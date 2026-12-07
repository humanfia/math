-- Adapted from: here:o011, x0085 on x0019 at 7593d3a, BranchFibers.lean
import Submission.Lib.BranchedCoverSheets.SheetCharts

namespace Submission.Lib.BranchedCoverSheets

open LeanEval.KnotTheory Submission.Lib.RibbonSurface Submission.Lib.BraidedSurface
open Set Filter Function Metric
open scoped Topology

private theorem local_inverse {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {p : E → F} {a : E} (hs : ContDiffAt ℝ 1 p a) (hb : Bijective (fderiv ℝ p a)) :
    ∃ g : F → E, Tendsto g (𝓝 (p a)) (𝓝 a) ∧
      (∀ᶠ x in 𝓝 a, g (p x) = x) ∧ ∀ᶠ y in 𝓝 (p a), p (g y) = y := by
  let A := ContinuousLinearEquiv.ofBijective (fderiv ℝ p a) (LinearMap.ker_eq_bot.mpr hb.1)
    (LinearMap.range_eq_top.mpr hb.2)
  have hd : HasFDerivAt p (A : E →L[ℝ] F) a := (hs.differentiableAt one_ne_zero).hasFDerivAt
  have hf := hs.hasStrictFDerivAt hd one_ne_zero
  exact ⟨hf.localInverse p A a,hf.localInverse_tendsto,hf.eventually_left_inverse,hf.eventually_right_inverse⟩

private noncomputable def rootOf (z : ℂ) : ℂ := (IsAlgClosed.exists_pow_nat_eq z zero_lt_two).choose

private theorem root_sq (z : ℂ) : rootOf z ^ 2 = z :=
  (IsAlgClosed.exists_pow_nat_eq z zero_lt_two).choose_spec

private theorem root_tendsto : Tendsto rootOf (𝓝 0) (𝓝 0) := by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  have norm_eq (z : ℂ) : ‖rootOf z‖ = Real.sqrt ‖z‖ := by
    rw [← root_sq z, norm_pow, Real.sqrt_sq (norm_nonneg _)]
    rw [root_sq]
  simp only [norm_eq]
  have h : ContinuousAt (fun z : ℂ => Real.sqrt ‖z‖) 0 :=
    Real.continuous_sqrt.continuousAt.comp continuous_norm.continuousAt
  simpa using h.tendsto

/-- A simple branch point has one point in its central fiber locally and
exactly two distinct points in each neighboring punctured fiber. The
neighborhood may be chosen inside any prescribed neighborhood of the point. -/
theorem simple_local_fibers {p : Plane → ℂ} {a : Plane} (hp : ContinuousAt p a)
    (hs : SimpleAt p a) {V : Set Plane} (hV : V ∈ 𝓝 a) :
    ∃ W : Set Plane, IsOpen W ∧ a ∈ W ∧ W ⊆ V ∧
      {x ∈ W | p x = p a} = {a} ∧
      ∀ᶠ y in 𝓝 (p a), y ≠ p a → ∃ b c : Plane, b ≠ c ∧ {x ∈ W | p x = y} = {b,c} := by
  obtain ⟨u,v,su,bu,sv,bv,hua,hva,model⟩ := hs
  obtain ⟨g,hg,gu,ug⟩ := local_inverse su bu
  obtain ⟨k,_,kv,_⟩ := local_inverse sv bv
  rw [hua] at hg ug
  obtain ⟨W,hW,op,ha⟩ := _root_.mem_nhds_iff.mp (inter_mem hV (gu.and model))
  have src (x : Plane) (hx : x ∈ W) : g (u x) = x ∧ v (p x) = (u x)^2 := (hW hx).2
  have ga0 : g 0 = a := by simpa [hua] using (src a ha).1
  have central : {x ∈ W | p x = p a} = {a} := by
    apply eq_singleton_iff_unique_mem.mpr
    refine ⟨⟨ha,rfl⟩,?_⟩
    rintro x ⟨hx,he⟩
    have u0 : u x = 0 := by
      have h := (src x hx).2.symm
      rw [he,hva] at h
      exact (pow_eq_zero_iff (by decide : 2 ≠ 0)).mp h
    rw [← (src x hx).1, u0, ga0]
  refine ⟨W,op,ha,fun _ h => (hW h).1,central,?_⟩
  let r := fun y => rootOf (v y)
  have hv : Tendsto v (𝓝 (p a)) (𝓝 0) := hva ▸ sv.continuousAt.tendsto
  have hr : Tendsto r (𝓝 (p a)) (𝓝 0) := root_tendsto.comp hv
  have hn : Tendsto (fun y => -r y) (𝓝 (p a)) (𝓝 0) := by simpa using hr.neg
  have hgW := hg.eventually (op.mem_nhds ha)
  have hkv := kv.self_of_nhds
  have prep (s : ℂ → ℂ) (ht : Tendsto s (𝓝 (p a)) (𝓝 0)) :
      ∀ᶠ y in 𝓝 (p a), g (s y) ∈ W ∧ u (g (s y)) = s y ∧ k (v (p (g (s y)))) = p (g (s y)) := by
    exact (ht.eventually hgW).and ((ht.eventually ug).and ((hp.tendsto.comp (hg.comp ht)).eventually kv))
  filter_upwards [kv, prep r hr, prep (fun y => -r y) hn] with y vy h₁ h₂ hy
  have sqr : r y ^ 2 = v y := root_sq _
  have rn : r y ≠ 0 := by
    intro he
    have : v y = v (p a) := by simp [← sqr,he,hva]
    exact hy (vy.symm.trans ((congrArg k this).trans hkv))
  refine ⟨g (r y),g (-r y),?_,?_⟩
  · intro he
    have : r y = -r y := h₁.2.1.symm.trans ((congrArg u he).trans h₂.2.1)
    exact rn (by linear_combination this / 2)
  · have hits {s : ℂ} (hsq : s ^ 2 = v y) (hm : g s ∈ W)
        (hsu : u (g s) = s) (hk : k (v (p (g s))) = p (g s)) : p (g s) = y := by
      rw [← hk,(src _ hm).2,hsu,hsq,vy]
    have hit₁ := hits sqr h₁.1 h₁.2.1 h₁.2.2
    have hit₂ := hits (show (-r y) ^ 2 = v y by simpa using sqr) h₂.1 h₂.2.1 h₂.2.2
    ext x
    constructor
    · rintro ⟨hx,hxy⟩
      have he : (u x) ^ 2 = (r y) ^ 2 := (src _ hx).2.symm.trans (hxy ▸ sqr.symm)
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp he with he | he
      · exact Or.inl ((src _ hx).1.symm.trans (congrArg g he))
      · exact Or.inr ((src _ hx).1.symm.trans (congrArg g he))
    · rintro (rfl | rfl)
      · exact ⟨h₁.1,hit₁⟩
      · exact ⟨h₂.1,hit₂⟩

theorem regular_local_fibers {p : Plane → ℂ} {a : Plane} (hs : ContDiffAt ℝ 1 p a)
    (hb : PositiveAt p a) {V : Set Plane} (hV : V ∈ 𝓝 a) :
    ∃ W : Set Plane, IsOpen W ∧ a ∈ W ∧ W ⊆ V ∧
      ∀ᶠ y in 𝓝 (p a), ∃ b : Plane, {x ∈ W | p x = y} = {b} := by
  obtain ⟨g,hg,l,r⟩ := local_inverse hs (positive_bijective hb)
  obtain ⟨W,hW,op,ha⟩ := _root_.mem_nhds_iff.mp (inter_mem hV l)
  refine ⟨W,op,ha,fun _ h => (hW h).1,?_⟩
  filter_upwards [r,hg.eventually (op.mem_nhds ha)] with y hy hm
  refine ⟨g y,eq_singleton_iff_unique_mem.mpr ⟨⟨hm,hy⟩,?_⟩⟩
  rintro x ⟨hx,he⟩
  exact (hW hx).2.symm.trans (congrArg g he)

/-- All fibers are finite, including the fibers at ramification values. -/
theorem fiber_finite {d n : ℕ} (P : Projection d n) (z : ℂ) :
    {a ∈ domain d | P.base a = z}.Finite := by
  apply ((domain_compact d).inter_right (isClosed_eq P.smooth.continuous continuous_const)).finite
  apply isDiscrete_iff_forall_mem_exists_isOpen.mpr
  rintro a ha
  have he : P.base a = z := ha.2
  have iso : ∃ W : Set Plane, IsOpen W ∧ a ∈ W ∧ {x ∈ W | P.base x = z} = {a} := by
    by_cases h : a ∈ P.ramification
    · obtain ⟨W,op,hm,_,cen,_⟩ := simple_local_fibers P.smooth.continuous.continuousAt
        (P.simple a h) (univ_mem : univ ∈ 𝓝 a)
      exact ⟨W,op,hm,he ▸ cen⟩
    · obtain ⟨W,op,hm,_,hl⟩ := regular_local_fibers (P.smooth.of_le (by simp)).contDiffAt
        (P.regular a ha.1 h) (univ_mem : univ ∈ 𝓝 a)
      obtain ⟨b,hb⟩ := hl.self_of_nhds
      have hmem : a ∈ ({b} : Set Plane) := hb ▸ (show a ∈ {x ∈ W | P.base x = P.base a} from ⟨hm,rfl⟩)
      exact ⟨W,op,hm,he ▸ (mem_singleton_iff.mp hmem).symm ▸ hb⟩
  obtain ⟨W,op,hm,iso⟩ := iso
  refine ⟨W,op,eq_singleton_iff_unique_mem.mpr ⟨⟨hm,ha⟩,?_⟩⟩
  rintro b ⟨hb,hb'⟩
  exact (eq_singleton_iff_unique_mem.mp iso).2 b ⟨hb,hb'.2⟩

/-- A ramification value of a degree-n simple cover has exactly n−1
distinct preimages. Only the ramification point accounts for two nearby sheets. -/
theorem branch_fiber_count {d n : ℕ} (P : Projection d n) {a : Plane} (ha : a ∈ P.ramification) :
    {p ∈ domain d | P.base p = P.base a}.ncard + 1 = n := by
  classical
  let z := P.base a
  let C := {p ∈ domain d | P.base p = z}
  let af : C := ⟨a,(P.interiorPoints a ha).1,rfl⟩
  have finiteC : C.Finite := fiber_finite P z
  let _ := finiteC.fintype
  obtain ⟨U,hU,dis⟩ := finiteC.t2_separation
  have hzin : ‖z‖ < 1 := lt_of_le_of_ne (P.toDisk a af.property.1)
    (fun e => (P.interiorPoints _ ha).2 ((P.boundary _ af.property.1).mp e))
  have en (i : C) : U i ∩ domain d ∈ 𝓝 i.val := inter_mem ((hU i).2.mem_nhds (hU i).1)
    (interior_nhds i.property.1 (by
      intro hr
      have e := (P.boundary _ i.property.1).mpr hr
      rw [i.property.2] at e
      exact hzin.ne e))
  have patches (i : C) : ∃ W : Set Plane, IsOpen W ∧ i.val ∈ W ∧ W ⊆ U i ∩ domain d ∧
      ∀ᶠ y in 𝓝 z, y ≠ z → {p ∈ W | P.base p = y}.ncard = 1 + (if i = af then 1 else 0) := by
    by_cases hi : i = af
    · subst i
      obtain ⟨W,h₁,h₂,h₃,_,h⟩ := simple_local_fibers P.smooth.continuous.continuousAt (P.simple _ ha) (en af)
      refine ⟨W,h₁,h₂,h₃,?_⟩
      filter_upwards [h] with y hy hne
      obtain ⟨b,c,hb,he⟩ := hy hne
      simp [he,ncard_pair hb]
    · have hr : i.val ∉ P.ramification := fun h =>
        hi (Subtype.ext (P.distinctValues h ha i.property.2))
      obtain ⟨W,h₁,h₂,h₃,h⟩ := regular_local_fibers (P.smooth.of_le (by simp)).contDiffAt
        (P.regular _ i.property.1 hr) (en i)
      rw [i.property.2] at h
      refine ⟨W,h₁,h₂,h₃,?_⟩
      filter_upwards [h] with y hy _
      obtain ⟨b,hb⟩ := hy
      simp [hb,hi]
  choose W op mem sub mult using patches
  have covered : z ∉ P.base '' (domain d \ ⋃ i, W i) := by
    rintro ⟨p,⟨hp,hp'⟩,he⟩
    exact hp' (mem_iUnion_of_mem (⟨p,hp,he⟩ : C) (mem ⟨p,hp,he⟩))
  have hgood := ((domain_compact d).diff (isOpen_iUnion op)).image P.smooth.continuous
  let R := P.base '' (P.ramification : Set Plane)
  have fr : R.Finite := P.ramification.finite_toSet.image _
  have nearby : ∀ᶠ y in 𝓝 z, ‖y‖ < 1 ∧ y ∉ R \ {z} ∧ y ∉ P.base '' (domain d \ ⋃ i, W i) ∧
      ∀ i : C, y ≠ z → {p ∈ W i | P.base p = y}.ncard = 1 + (if i = af then 1 else 0) := by
    have h₁ : ∀ᶠ y in 𝓝 z, ‖y‖ < 1 := (isOpen_lt continuous_norm continuous_const).mem_nhds hzin
    have h₂ : ∀ᶠ y in 𝓝 z, y ∉ R \ {z} := (fr.sdiff (t := {z})).isClosed.isOpen_compl.mem_nhds (by simp)
    exact h₁.and (h₂.and (inter_mem (hgood.isClosed.isOpen_compl.mem_nhds covered) (Filter.eventually_all.mpr mult)))
  obtain ⟨y,⟨hd,hr,hcover,count⟩,hy⟩ := ((nearby.filter_mono nhdsWithin_le_nhds).and
    (self_mem_nhdsWithin : ∀ᶠ y in 𝓝[≠] z, y ≠ z)).exists
  let S (i : C) := {p ∈ W i | P.base p = y}
  have hs : {p ∈ domain d | P.base p = y} = ⋃ i, S i := by
    ext p
    constructor
    · rintro ⟨hp,he⟩
      have hm : p ∈ ⋃ i, W i := by
        by_contra hn
        exact hcover ⟨p,⟨hp,hn⟩,he⟩
      obtain ⟨i,hi⟩ := mem_iUnion.mp hm
      exact mem_iUnion_of_mem i ⟨hi,he⟩
    · intro h
      obtain ⟨i,h⟩ := mem_iUnion.mp h
      exact ⟨(sub i h.1).2,h.2⟩
  have sf (i : C) : (S i).Finite := (fiber_finite P y).subset fun _ hp => ⟨(sub i hp.1).2,hp.2⟩
  have sd : Pairwise (fun i j => Disjoint (S i) (S j)) := by
    intro i j hij
    exact (dis i.property j.property (fun he => hij (Subtype.ext he))).mono
      (fun _ h => (sub i h.1).1) (fun _ h => (sub j h.1).1)
  have ca := Nat.card_congr (P.sheets y hd.le (fun h => hr ⟨h,hy⟩)).some
  change C.ncard + 1 = n
  have eqsum := ncard_iUnion_of_finite sf sd
  rw [← hs] at eqsum
  simp only [Nat.card_fin] at ca
  change {p ∈ domain d | P.base p = y}.ncard = n at ca
  rw [← ca,eqsum]
  have ct (i : C) : (S i).ncard = 1 + (if i = af then 1 else 0) := count i hy
  simp [ct, finsum_eq_sum_of_fintype, Finset.sum_add_distrib]

/-- The full preimage in the surface of all exceptional values has
one fewer point per value than the same number of regular fibers. -/
theorem exceptional_preimage_count {d n : ℕ} (P : Projection d n) :
    {p ∈ domain d | P.base p ∈ P.base '' (P.ramification : Set Plane)}.ncard =
      P.ramification.card * (n - 1) := by
  classical
  let S (a : P.ramification) := {p ∈ domain d | P.base p = P.base a}
  have h : {p ∈ domain d | P.base p ∈ P.base '' (P.ramification : Set Plane)} = ⋃ a, S a := by
    ext p
    constructor
    · rintro ⟨hp,a,ha,he⟩
      exact mem_iUnion_of_mem (⟨a,ha⟩ : P.ramification) ⟨hp,he.symm⟩
    · intro h
      obtain ⟨a,ha⟩ := mem_iUnion.mp h
      exact ⟨ha.1,a,a.property,ha.2.symm⟩
  have count (a : P.ramification) : (S a).ncard = n - 1 := by
    have hc := branch_fiber_count P a.property
    change (S a).ncard + 1 = n at hc
    omega
  have dis : Pairwise (fun a b => Disjoint (S a) (S b)) := by
    intro a b hab
    apply Set.disjoint_left.mpr
    intro p hp hq
    exact hab (Subtype.ext (P.distinctValues a.property b.property (hp.2.symm.trans hq.2)))
  rw [h,ncard_iUnion_of_finite (s := S) (fun a => fiber_finite P (P.base a)) dis]
  simp [count, finsum_eq_sum_of_fintype]

end Submission.Lib.BranchedCoverSheets
