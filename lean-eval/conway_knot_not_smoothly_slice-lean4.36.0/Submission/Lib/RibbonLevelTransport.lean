import Submission.Lib.RibbonSurface

-- Adapted from: here:o046

namespace Submission.Lib.RibbonLevelTransport

open Submission.Lib.RibbonSurface Function Set Filter Topology
open scoped ContDiff Topology

/-- An invertible derivative along a compact set on which the map is
injective supplies one smooth coordinate chart around the whole set. -/
private theorem compact_chart {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [CompleteSpace E] {f : E → E} (hs : ContDiff ℝ ∞ f)
    {K : Set E} (compact : IsCompact K) (inj : InjOn f K)
    (reg : ∀ x ∈ K, Injective (fderiv ℝ f x)) :
    ∃ e : OpenPartialHomeomorph E E, (e : E → E) = f ∧ K ⊆ e.source ∧
      ∀ y ∈ e.target, ContDiffAt ℝ ∞ e.symm y := by
  let R := {x : E | Injective (fderiv ℝ f x)}
  have oR : IsOpen R := ContinuousLinearMap.isOpen_injective.preimage (hs.continuous_fderiv (by decide))
  have de (x : E) (hx : x ∈ R) : ∃ L : E ≃L[ℝ] E, HasFDerivAt f (L : E →L[ℝ] E) x :=
    ⟨ContinuousLinearEquiv.ofBijective (fderiv ℝ f x) (LinearMap.ker_eq_bot.mpr hx)
      (LinearMap.range_eq_top.mpr (LinearMap.injective_iff_surjective.mp hx)),
      (hs.differentiable (by decide) x).hasFDerivAt⟩
  have loc : IsLocalHomeomorphOn f R := by
    intro x hx
    obtain ⟨L, dL⟩ := de x hx
    exact ⟨hs.contDiffAt.toOpenPartialHomeomorph f dL (by decide),
      hs.contDiffAt.mem_toOpenPartialHomeomorph_source dL (by decide), rfl⟩
  obtain ⟨V,oV,kV,hV⟩ := inj.exists_isOpen_superset compact (fun x _ => hs.continuous.continuousAt)
    (fun x hx => by
      obtain ⟨e,he,rfl⟩ := loc x (reg x hx)
      exact ⟨e.source,e.open_source.mem_nhds he,e.injOn⟩)
  let U := V ∩ R
  have oU : IsOpen U := oV.inter oR
  have injU : InjOn f U := hV.mono inter_subset_left
  have om : IsOpenMap (U.domRestrict f) := by
    apply IsOpenMap.of_nhds_le
    rintro ⟨x,hx⟩
    change 𝓝 (f x) ≤ map (f ∘ Subtype.val) (𝓝 (⟨x,hx⟩ : U))
    rw [← map_map, oU.isOpenEmbedding_subtypeVal.map_nhds_eq, loc.map_nhds_eq hx.2]
  let e := OpenPartialHomeomorph.ofContinuousOpenRestrict (injU.toPartialEquiv f U)
    hs.continuous.continuousOn om oU
  refine ⟨e, rfl, fun x hx => ⟨kV hx,reg x hx⟩, fun y hy => ?_⟩
  obtain ⟨L,dL⟩ := de (e.symm y) (e.map_target hy).2
  exact e.contDiffAt_symm hy dL hs.contDiffAt

private noncomputable def levelDirection (h : Plane → ℝ) (x : Plane) : Plane :=
  (fderiv ℝ h x (1,0), fderiv ℝ h x (0,1))

private theorem levelDirection_regular {h : Plane → ℝ} {x : Plane} (hn : fderiv ℝ h x ≠ 0) :
    fderiv ℝ h x (levelDirection h x) ≠ 0 := by
  let A := fderiv ℝ h x
  have split (v : Plane) : A v = v.1 * A (1,0) + v.2 * A (0,1) := by
    have hv : v = v.1 • ((1,0) : Plane) + v.2 • ((0,1) : Plane) := by ext <;> simp
    calc
      A v = A (v.1 • (1,0) + v.2 • (0,1)) := congrArg A hv
      _ = _ := by simp only [map_add,map_smul,smul_eq_mul]
  intro hz
  have zero : A (1,0)*A (1,0) + A (0,1)*A (0,1) = 0 := (split (levelDirection h x)).symm.trans hz
  have z₁ : A (1,0) = 0 := by nlinarith only [zero, sq_nonneg (A (0,1))]
  have z₂ : A (0,1) = 0 := by nlinarith only [zero, sq_nonneg (A (1,0))]
  apply hn (ContinuousLinearMap.ext (fun v => ?_))
  change A v = 0
  simp [split v,z₁,z₂]

/-- Local smooth transport through a compact regular level. The chart
preserves time and shifts height by that time, on a neighborhood of the
whole compact set, keeping every point fixed at time zero. -/
theorem regular_level_transport {h : Plane → ℝ} (hs : ContDiff ℝ ∞ h) {K : Set Plane}
    (hK : IsCompact K) (reg : ∀ x ∈ K, fderiv ℝ h x ≠ 0) :
    ∃ T : OpenPartialHomeomorph (ℝ × Plane) (ℝ × Plane),
      (∀ x ∈ K, (0,x) ∈ T.source ∧ T (0,x) = (0,x)) ∧
      (∀ z ∈ T.source, (T z).1 = z.1 ∧ h (T z).2 = h z.2 + z.1) ∧
      (∀ z ∈ T.source, ContDiffAt ℝ ∞ T z) ∧
      ∀ z ∈ T.target, ContDiffAt ℝ ∞ T.symm z := by
  let v := levelDirection h
  have sA : ContDiff ℝ ∞ (fderiv ℝ h) := hs.fderiv_right (by simp)
  have sv : ContDiff ℝ ∞ v := (sA.clm_apply contDiff_const).prodMk (sA.clm_apply contDiff_const)
  let m (z : ℝ × Plane) := z.2 + z.1 • v z.2
  let k (z : ℝ × Plane) := h (m z) - h z.2
  let f (z : ℝ × Plane) := (k z,z.2)
  let g (z : ℝ × Plane) := (k z,m z)
  have sm : ContDiff ℝ ∞ m := contDiff_snd.add (contDiff_fst.smul (sv.comp contDiff_snd))
  have sk : ContDiff ℝ ∞ k := (hs.comp sm).sub (hs.comp contDiff_snd)
  have sf : ContDiff ℝ ∞ f := sk.prodMk contDiff_snd
  have sg : ContDiff ℝ ∞ g := sk.prodMk sm
  have m0 (x : Plane) : m (0,x) = x := by simp [m]
  have k0 (x : Plane) : k (0,x) = 0 := by simp [k,m0]
  have f0 (x : Plane) : f (0,x) = (0,x) := Prod.ext (k0 x) rfl
  have g0 (x : Plane) : g (0,x) = (0,x) := Prod.ext (k0 x) (m0 x)
  have dm (x : Plane) (y : ℝ × Plane) : fderiv ℝ m (0,x) y = y.2 + y.1 • v x := by
    have dv := ((sv.comp contDiff_snd).differentiable (by decide) ((0,x) : ℝ × Plane)).hasFDerivAt
    have deriv := (hasFDerivAt_snd (𝕜 := ℝ) (p := ((0,x) : ℝ × Plane))).add
      (hasFDerivAt_fst.smul dv)
    have hm : fderiv ℝ m (0,x) = _ := deriv.fderiv
    rw [hm]
    simp
  have dk (x : Plane) (y : ℝ × Plane) : fderiv ℝ k (0,x) y = y.1 * fderiv ℝ h x (v x) := by
    have da := (hs.differentiable (by decide) (m (0,x))).hasFDerivAt.comp (0,x)
      (sm.differentiable (by decide) (0,x)).hasFDerivAt
    have db := (hs.differentiable (by decide) x).hasFDerivAt.comp ((0,x) : ℝ × Plane)
      (hasFDerivAt_snd (𝕜 := ℝ) (p := ((0,x) : ℝ × Plane)))
    have der : fderiv ℝ k (0,x) = _ := (da.sub db).fderiv
    rw [der]
    simp [dm,m0]
  let A := ({0} : Set ℝ) ×ˢ K
  have compact : IsCompact A := isCompact_singleton.prod hK
  have fixf : EqOn f id A := by
    rintro ⟨t,x⟩ ⟨ht,_⟩
    obtain rfl : t = 0 := ht
    exact f0 x
  have fixg : EqOn g id A := by
    rintro ⟨t,x⟩ ⟨ht,_⟩
    obtain rfl : t = 0 := ht
    exact g0 x
  have kerF : ∀ z ∈ A, Injective (fderiv ℝ f z) := by
    rintro ⟨t,x⟩ ⟨ht,hx⟩
    obtain rfl : t = 0 := ht
    have der : fderiv ℝ f (0,x) = _ := ((sk.differentiable (by decide) (0,x)).hasFDerivAt.prodMk hasFDerivAt_snd).fderiv
    intro u w eq
    rw [der] at eq
    obtain ⟨e₁,e₂⟩ := Prod.mk.inj eq
    change fderiv ℝ k (0,x) u = fderiv ℝ k (0,x) w at e₁
    apply Prod.ext _ e₂
    exact mul_right_cancel₀ (levelDirection_regular (reg x hx)) (by simpa only [dk] using e₁)
  have kerG : ∀ z ∈ A, Injective (fderiv ℝ g z) := by
    rintro ⟨t,x⟩ ⟨ht,hx⟩
    obtain rfl : t = 0 := ht
    have der : fderiv ℝ g (0,x) = _ := ((sk.differentiable (by decide) (0,x)).hasFDerivAt.prodMk
      (sm.differentiable (by decide) (0,x)).hasFDerivAt).fderiv
    intro u w eq
    rw [der] at eq
    obtain ⟨e₁,e₂⟩ := Prod.mk.inj eq
    change fderiv ℝ k (0,x) u = fderiv ℝ k (0,x) w at e₁
    change fderiv ℝ m (0,x) u = fderiv ℝ m (0,x) w at e₂
    have fst : u.1 = w.1 := mul_right_cancel₀ (levelDirection_regular (reg x hx)) (by simpa only [dk] using e₁)
    exact Prod.ext fst (add_right_cancel (by simpa only [dm,fst] using e₂))
  obtain ⟨E, hE, hEA, hEs⟩ := compact_chart sf compact
    (fun _ hx _ hy he => (fixf hx).symm.trans (he.trans (fixf hy))) kerF
  obtain ⟨G, hG, hGA, hGs⟩ := compact_chart sg compact
    (fun _ hx _ hy he => (fixg hx).symm.trans (he.trans (fixg hy))) kerG
  let T := E.symm.trans G
  refine ⟨T, ?_, ?_, ?_, ?_⟩
  · intro x hx
    have ax : (0,x) ∈ A := ⟨rfl,hx⟩
    have ex : E (0,x) = (0,x) := hE ▸ f0 x
    have ie : E.symm (0,x) = (0,x) := (congrArg _ ex.symm).trans (E.left_inv (hEA ax))
    refine ⟨⟨ex ▸ E.map_source (hEA ax), show E.symm (0,x) ∈ G.source by rw [ie]; exact hGA ax⟩, ?_⟩
    change G (E.symm (0,x)) = (0,x)
    rw [ie,hG,g0]
  · intro z hz
    have eq : f (E.symm z) = z := hE ▸ E.right_inv hz.1
    change (G (E.symm z)).1 = z.1 ∧ h (G (E.symm z)).2 = h z.2 + z.1
    rw [hG, ← congrArg Prod.fst eq, ← congrArg Prod.snd eq]
    exact ⟨rfl,by dsimp [f,g,k]; abel⟩
  · intro z hz
    exact (show ContDiffAt ℝ ∞ G (E.symm z) from hG ▸ sg.contDiffAt).comp z (hEs z hz.1)
  · intro z hz
    exact (show ContDiffAt ℝ ∞ E (G.symm z) from hE ▸ sf.contDiffAt).comp z (hGs z hz.1)

/-- If the entire level in a compact domain is regular and interior, its
nearby levels are all obtained by the same smooth change of coordinates. -/
theorem transport_level_slices {h : Plane → ℝ} (hs : ContDiff ℝ ∞ h)
    {D : Set Plane} (compact : IsCompact D) (c : ℝ)
    (regular : ∀ x ∈ D, h x = c → x ∈ interior D ∧ fderiv ℝ h x ≠ 0) :
    ∃ T : OpenPartialHomeomorph (ℝ × Plane) (ℝ × Plane),
      (∀ x ∈ D, h x = c → T (0,x) = (0,x)) ∧
      (∀ z ∈ T.source, ContDiffAt ℝ ∞ T z) ∧
      (∀ z ∈ T.target, ContDiffAt ℝ ∞ T.symm z) ∧
      ∀ᶠ t in 𝓝 (0 : ℝ),
        (∀ x ∈ D, h x = c → (t,x) ∈ T.source) ∧
        (∀ y ∈ D, h y = c+t → (t,y) ∈ T.target) ∧
        BijOn (fun x => (T (t,x)).2) {x ∈ D | h x = c} {y ∈ D | h y = c+t} := by
  let K := {x ∈ D | h x = c}
  have hK : IsCompact K := compact.inter_right (isClosed_eq hs.continuous continuous_const)
  obtain ⟨T,fixT,shift,st,si⟩ := regular_level_transport hs hK (fun x hx => (regular x hx.1 hx.2).2)
  have src : ∀ᶠ t in 𝓝 (0:ℝ), ∀ x ∈ K, (t,x) ∈ T.source ∧ (T (t,x)).2 ∈ D := by
    apply hK.eventually_forall_of_forall_eventually
    intro x hx
    obtain ⟨mem,eq⟩ := fixT x hx
    have td : (T (0,x)).2 ∈ interior D := by rw [eq]; exact (regular x hx.1 hx.2).1
    filter_upwards [T.open_source.mem_nhds mem,
      (T.continuousAt mem).snd (mem_interior_iff_mem_nhds.mp td)] with z hz hd using ⟨hz,hd⟩
  have tgt : ∀ᶠ t in 𝓝 (0:ℝ), ∀ y ∈ D, h y = c+t → (t,y) ∈ T.target ∧ (T.symm (t,y)).2 ∈ D := by
    apply compact.eventually_forall_of_forall_eventually
    intro y hy
    by_cases eq : h y = c
    · obtain ⟨mem,fix⟩ := fixT y ⟨hy,eq⟩
      have mt : (0,y) ∈ T.target := fix ▸ T.map_source mem
      have inv : T.symm (0,y) = (0,y) := (congrArg _ fix.symm).trans (T.left_inv mem)
      have td : (T.symm (0,y)).2 ∈ interior D := by rw [inv]; exact (regular y hy eq).1
      filter_upwards [T.open_target.mem_nhds mt,
        (T.symm.continuousAt mt).snd (mem_interior_iff_mem_nhds.mp td)] with z hz hd using fun _ => ⟨hz,hd⟩
    · have ne : h y ≠ c+0 := by simpa
      have opn : IsOpen {z : ℝ × Plane | h z.2 ≠ c+z.1} :=
        isOpen_ne_fun (hs.continuous.comp continuous_snd) (continuous_const.add continuous_fst)
      filter_upwards [opn.mem_nhds (x := (0,y)) ne] with z hz using fun he => (hz he).elim
  refine ⟨T, fun x hx eq => (fixT x ⟨hx,eq⟩).2, st, si, ?_⟩
  filter_upwards [src,tgt] with t hsrc htgt
  refine ⟨fun x hx he => (hsrc x ⟨hx,he⟩).1, fun y hy he => (htgt y hy he).1, ?_⟩
  refine ⟨fun x hx => ⟨(hsrc x hx).2, (shift _ (hsrc x hx).1).2.trans (congrArg (· + t) hx.2)⟩, ?_, ?_⟩
  · intro x hx y hy eq
    exact congrArg Prod.snd (T.injOn (hsrc x hx).1 (hsrc y hy).1
      (Prod.ext ((shift _ (hsrc x hx).1).1.trans (shift _ (hsrc y hy).1).1.symm) eq))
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

end Submission.Lib.RibbonLevelTransport
