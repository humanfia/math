import Submission.Lib.RibbonLevelTransport

-- Adapted from: here:o046

namespace Submission.Lib.RibbonFloorTransport

open Set Filter Function Metric Submission.Lib.RibbonSurface Submission.Lib.RibbonLevelTransport
open scoped Topology ContDiff

private theorem height_coordinate {h : Plane → ℝ} (hs : ContDiff ℝ ∞ h) {a : Plane}
    (reg : fderiv ℝ h a ≠ 0) :
    ∃ e : OpenPartialHomeomorph Plane Plane, a ∈ e.source ∧ ∀ x, (e x).1 = h x := by
  let A := fderiv ℝ h a
  have split (v : Plane) : A v = v.1 * A (1,0) + v.2 * A (0,1) := by
    have eq : v = v.1 • ((1,0):Plane) + v.2 • ((0,1):Plane) := by ext <;> simp
    exact (congrArg A eq).trans (by simp only [map_add,map_smul,smul_eq_mul])
  have mk (L : Plane →L[ℝ] ℝ) (ker : (A.prod L).ker = ⊥) :
      ∃ e : OpenPartialHomeomorph Plane Plane, a ∈ e.source ∧ ∀ x, (e x).1 = h x := by
    let f (x : Plane) := (h x, L x)
    have sf : ContDiff ℝ ∞ f := hs.prodMk L.contDiff
    let P := ContinuousLinearEquiv.ofBijective (A.prod L) ker (LinearMap.range_eq_top.mpr
      (LinearMap.injective_iff_surjective.mp (LinearMap.ker_eq_bot.mp ker)))
    have df : HasFDerivAt f (P : Plane →L[ℝ] Plane) a :=
      (hs.differentiable (by decide) a).hasFDerivAt.prodMk L.hasFDerivAt
    exact ⟨sf.contDiffAt.toOpenPartialHomeomorph f df (by decide),
      sf.contDiffAt.mem_toOpenPartialHomeomorph_source df (by decide), fun _ => rfl⟩
  by_cases fst : A (1,0) = 0
  · have snd : A (0,1) ≠ 0 := fun he => reg (ContinuousLinearMap.ext fun v => by
      change A v = 0
      simp [split v,fst,he])
    apply mk (ContinuousLinearMap.fst ℝ ℝ ℝ) (LinearMap.ker_eq_bot'.mpr ?_)
    intro v hv
    have v0 : v.1 = 0 := congrArg Prod.snd hv
    have h₁ : A v = 0 := congrArg Prod.fst hv
    rw [split,v0,zero_mul,zero_add] at h₁
    exact Prod.ext v0 ((mul_eq_zero.mp h₁).resolve_right snd)
  · apply mk (ContinuousLinearMap.snd ℝ ℝ ℝ) (LinearMap.ker_eq_bot'.mpr ?_)
    intro v hv
    have v0 : v.2 = 0 := congrArg Prod.snd hv
    have h₁ : A v = 0 := congrArg Prod.fst hv
    rw [split,v0,zero_mul,add_zero] at h₁
    exact Prod.ext ((mul_eq_zero.mp h₁).resolve_right fst) v0

/-- A regular height that is nonnegative on a regular closed domain and
zero on its frontier cuts out the whole domain locally at floor points. -/
theorem domain_near_regular_floor {D : Set Plane} {h : Plane → ℝ} (hc : IsClosed D)
    (dense : D ⊆ closure (interior D)) (hs : ContDiff ℝ ∞ h)
    (nonneg : ∀ x ∈ D, 0 ≤ h x) (boundary : ∀ x ∈ frontier D, h x = 0)
    {a : Plane} (ha : a ∈ D) (reg : fderiv ℝ h a ≠ 0) :
    ∀ᶠ x in 𝓝 a, x ∈ D ↔ 0 ≤ h x := by
  obtain ⟨e,ae,he⟩ := height_coordinate hs reg
  obtain ⟨r,hr,hball⟩ := Metric.isOpen_iff.mp e.open_target _ (e.map_source ae)
  let P := Ioi (0:ℝ) ×ˢ (univ : Set ℝ)
  let C := Ici (0:ℝ) ×ˢ (univ : Set ℝ)
  have cP : closure P = C := by simp [P,C,closure_prod_eq]
  have iC : interior C = P := by simp [P,C,interior_prod_eq]
  let V := ball (e a) r ∩ P
  have vt : V ⊆ e.target := inter_subset_left.trans hball
  have conn : IsPreconnected (e.symm '' V) :=
    ((convex_ball (e a) r).inter ((convex_Ioi (0:ℝ)).prod (convex_univ : Convex ℝ (univ : Set ℝ)))).isPreconnected.image
      e.symm (e.symm.continuousOn.mono vt)
  have away : e.symm '' V ⊆ interior D ∪ Dᶜ := by
    rintro _ ⟨y,hy,rfl⟩
    by_cases mem : e.symm y ∈ D
    · left
      by_contra nh
      have hz := boundary _ (show e.symm y ∈ frontier D from ⟨subset_closure mem,nh⟩)
      rw [← he, e.right_inv (vt hy)] at hz
      exact (show 0 < y.1 from hy.2.1).ne' hz
    · exact Or.inr mem
  have n : e.source ∩ e ⁻¹' ball (e a) r ∈ 𝓝 a :=
    inter_mem (e.open_source.mem_nhds ae) ((e.continuousAt ae) (ball_mem_nhds _ hr))
  obtain ⟨b,⟨be,bb⟩,bd⟩ := mem_closure_iff_nhds.mp (dense ha) _ n
  have maps : e '' (e.source ∩ interior D) ⊆ C := by
    rintro _ ⟨x,⟨_,dx⟩,rfl⟩
    exact ⟨he x ▸ nonneg _ (interior_subset dx),trivial⟩
  have into := interior_maximal maps (e.isOpen_image_of_subset_source
    (e.open_source.inter isOpen_interior) inter_subset_left) (mem_image_of_mem e ⟨be,bd⟩)
  have meets : (e.symm '' V ∩ interior D).Nonempty :=
    ⟨b,⟨e b,⟨bb,iC ▸ into⟩,e.left_inv be⟩,bd⟩
  have inside : MapsTo e.symm V D := mapsTo_iff_image_subset.mpr
    ((conn.subset_left_of_subset_union isOpen_interior hc.isOpen_compl
      (disjoint_compl_right.mono_left interior_subset) away meets).trans interior_subset)
  filter_upwards [n] with x hx
  refine ⟨nonneg x, fun pos => ?_⟩
  have hC : e x ∈ C := ⟨he x ▸ pos,trivial⟩
  have hV : e x ∈ closure V := isOpen_ball.inter_closure ⟨hx.2,cP ▸ hC⟩
  simpa only [e.left_inv hx.1] using hc.closure_subset
    ((e.symm.continuousAt (hball hx.2)).continuousWithinAt.mem_closure hV inside)

/-- At a regular floor, the entire zero fiber moves smoothly onto the
entire positive slice for all sufficiently small positive heights. -/
theorem transport_floor_slices {D : Set Plane} {h : Plane → ℝ} (compact : IsCompact D)
    (dense : D ⊆ closure (interior D)) (hs : ContDiff ℝ ∞ h)
    (nonneg : ∀ x ∈ D, 0 ≤ h x) (boundary : ∀ x ∈ frontier D, h x = 0)
    (regular : ∀ x ∈ D, h x = 0 → fderiv ℝ h x ≠ 0) :
    ∃ T : OpenPartialHomeomorph (ℝ × Plane) (ℝ × Plane),
      (∀ x ∈ D, h x = 0 → T (0,x) = (0,x)) ∧
      (∀ z ∈ T.source, (T z).1 = z.1 ∧ h (T z).2 = h z.2 + z.1) ∧
      (∀ z ∈ T.source, ContDiffAt ℝ ∞ T z) ∧ (∀ z ∈ T.target, ContDiffAt ℝ ∞ T.symm z) ∧
      ∀ᶠ t in 𝓝[≥] (0 : ℝ),
        (∀ x ∈ D, h x = 0 → (t,x) ∈ T.source) ∧
        (∀ y ∈ D, h y = t → (t,y) ∈ T.target) ∧
        BijOn (fun x => (T (t,x)).2) {x ∈ D | h x = 0} {y ∈ D | h y = t} := by
  let K := {x ∈ D | h x = 0}
  have hK : IsCompact K := compact.inter_right (isClosed_eq hs.continuous continuous_const)
  have floor (x : Plane) (hx : x ∈ K) : ∀ᶠ y in 𝓝 x, y ∈ D ↔ 0 ≤ h y :=
    domain_near_regular_floor compact.isClosed dense hs nonneg boundary hx.1 (regular x hx.1 hx.2)
  obtain ⟨T,fixT,shift,st,si⟩ := regular_level_transport hs hK (fun x hx => regular x hx.1 hx.2)
  have src : ∀ᶠ t in 𝓝 (0:ℝ), ∀ x ∈ K, (t,x) ∈ T.source ∧
      (0 ≤ h (T (t,x)).2 → (T (t,x)).2 ∈ D) := by
    apply hK.eventually_forall_of_forall_eventually
    intro x hx
    obtain ⟨mem,fix⟩ := fixT x hx
    have atx : Tendsto (fun z => (T z).2) (𝓝 (0,x)) (𝓝 x) := by
      simpa only [fix] using (T.continuousAt mem).snd.tendsto
    filter_upwards [T.open_source.mem_nhds mem,atx.eventually (floor x hx)] with z hz eq using ⟨hz,eq.mpr⟩
  have tgt : ∀ᶠ t in 𝓝 (0:ℝ), ∀ y ∈ D, h y = t → (t,y) ∈ T.target ∧ (T.symm (t,y)).2 ∈ D := by
    apply compact.eventually_forall_of_forall_eventually
    intro y hy
    by_cases eq : h y = 0
    · obtain ⟨mem,fix⟩ := fixT y ⟨hy,eq⟩
      have mt : (0,y) ∈ T.target := fix ▸ T.map_source mem
      have inv : T.symm (0,y) = (0,y) := (congrArg _ fix.symm).trans (T.left_inv mem)
      have aty : Tendsto (fun z => (T.symm z).2) (𝓝 (0,y)) (𝓝 y) := by
        simpa only [inv] using (T.symm.continuousAt mt).snd.tendsto
      filter_upwards [T.open_target.mem_nhds mt,aty.eventually (floor y ⟨hy,eq⟩)] with z hz hd he
      obtain ⟨time,height⟩ := shift _ (T.map_target hz)
      rw [T.right_inv hz] at time height
      exact ⟨hz,hd.mpr (by linarith)⟩
    · have opn : IsOpen {z : ℝ × Plane | h z.2 ≠ z.1} := isOpen_ne_fun
        (hs.continuous.comp continuous_snd) continuous_fst
      filter_upwards [opn.mem_nhds (x := (0,y)) eq] with z hne using fun he => (hne he).elim
  refine ⟨T,fun x hx eq => (fixT x ⟨hx,eq⟩).2,shift,st,si,?_⟩
  filter_upwards [src.filter_mono nhdsWithin_le_nhds,tgt.filter_mono nhdsWithin_le_nhds,
    self_mem_nhdsWithin] with t hsrc htgt (ht : 0 ≤ t)
  refine ⟨fun x hx he => (hsrc x ⟨hx,he⟩).1,fun y hy he => (htgt y hy he).1,?_,?_,?_⟩
  · intro x hx
    have he := (shift _ (hsrc x hx).1).2
    change h (T (t,x)).2 = h x + t at he
    rw [hx.2,zero_add] at he
    exact ⟨(hsrc x hx).2 (ht.trans_eq he.symm),he⟩
  · intro x hx y hy he
    exact congrArg Prod.snd (T.injOn (hsrc x hx).1 (hsrc y hy).1
      (Prod.ext ((shift _ (hsrc x hx).1).1.trans (shift _ (hsrc y hy).1).1.symm) he))
  · intro y hy
    obtain ⟨mem,yd⟩ := htgt y hy.1 hy.2
    let z := T.symm (t,y)
    have right : T z = (t,y) := T.right_inv mem
    have sh := shift z (T.map_target mem)
    have time : z.1 = t := sh.1.symm.trans (congrArg Prod.fst right)
    have value := sh.2
    rw [right,time] at value
    have ze : (t,z.2) = z := Prod.ext time.symm rfl
    exact ⟨z.2,⟨yd,by linarith [hy.2]⟩,congrArg Prod.snd ((congrArg T ze).trans right)⟩

end Submission.Lib.RibbonFloorTransport
