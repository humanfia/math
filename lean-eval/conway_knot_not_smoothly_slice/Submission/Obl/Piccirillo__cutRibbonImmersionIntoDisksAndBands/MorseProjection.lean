import Submission.Lib.MorseDisks
import Submission.Lib.RibbonSurface
import Submission.Lib.MarkedSuperlevels.Extension

namespace Submission.Obl.Piccirillo__cutRibbonImmersionIntoDisksAndBands

open Function Filter Set MeasureTheory Topology Metric
open Submission.Lib.RibbonSurface
open scoped ContDiff Manifold

noncomputable section

private abbrev I := Icc (0 : ℝ) 1

/-- Almost every linear combination of two heights is Morse along a regular
plane curve. Apply the one-dimensional Sard estimate to the slope. -/
theorem generic_tilt (h k : ℝ → ℝ) (sh : ContDiff ℝ ∞ h) (sk : ContDiff ℝ ∞ k)
    (velocity : ∀ t ∈ I, deriv h t = 0 → deriv k t ≠ 0) :
    ∀ᵐ a : ℝ, ∀ t ∈ I, deriv h t + a*deriv k t = 0 →
      deriv (deriv h) t + a*deriv (deriv k) t ≠ 0 := by
  let ratio (t : ℝ) := -deriv h t / deriv k t
  let B := {t : ℝ | deriv k t ≠ 0 ∧ deriv ratio t = 0}
  have dr (t : ℝ) (ht : deriv k t ≠ 0) : HasDerivAt ratio
      ((-deriv (deriv h) t * deriv k t - -deriv h t * deriv (deriv k) t) / (deriv k t)^2) t :=
    (((contDiff_infty_iff_deriv.mp sh).2.differentiable (by decide) t).hasDerivAt.neg).div
      ((contDiff_infty_iff_deriv.mp sk).2.differentiable (by decide) t).hasDerivAt ht
  have null : volume (ratio '' B) = 0 := by
    apply addHaar_image_eq_zero_of_det_fderivWithin_eq_zero volume (f' := fun _ => 0)
    · intro t ht
      have hd := (dr t ht.1).differentiableAt.hasDerivAt.hasFDerivAt
      simpa only [ht.2,ContinuousLinearMap.toSpanSingleton_zero] using hd.hasFDerivWithinAt (s := B)
    · intro _ _
      simp
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp null]
    with a ha t ht hc hz
  have kv : deriv k t ≠ 0 := by
    intro e
    exact velocity t ht (by simpa [e] using hc) e
  have ra : ratio t = a := (div_eq_iff kv).mpr (by linarith)
  apply ha ⟨t,⟨kv,?_⟩,ra⟩
  rw [(dr t kv).deriv]
  have eq : deriv h t = -(a*deriv k t) := by linarith
  have eq' : deriv (deriv h) t = -(a*deriv (deriv k) t) := by linarith
  rw [eq,eq']
  ring

/-- Simple critical parameters form a finite set on the compact clock interval. -/
theorem finite_turns (h : ℝ → ℝ) (sh : ContDiff ℝ ∞ h)
    (nd : ∀ t ∈ I, deriv h t = 0 → deriv (deriv h) t ≠ 0) :
    {t ∈ I | deriv h t = 0}.Finite := by
  let A := {t ∈ I | deriv h t = 0}
  have ca : IsCompact A := isCompact_Icc.inter_right (isClosed_eq (sh.continuous_deriv (by decide)) continuous_const)
  apply ca.finite
  apply isDiscrete_iff_forall_mem_exists_isOpen.mpr
  intro t ht
  have hd := (contDiff_infty_iff_deriv.mp sh).2.differentiable (by decide) t
  have hi : Injective (fderiv ℝ (deriv h) t) := by
    rw [hd.hasDerivAt.hasFDerivAt.fderiv]
    exact fun x y e => mul_right_cancel₀ (nd t ht.1 ht.2) (show x*_ = y*_ from e)
  obtain ⟨L,_,hL⟩ := Lib.TraceGluing.local_left_inverse (contDiff_infty_iff_deriv.mp sh).2.contDiffAt hi
  obtain ⟨U,hU,op,mem⟩ := _root_.mem_nhds_iff.mp hL
  refine ⟨U,op,eq_singleton_iff_unique_mem.mpr ⟨⟨mem,ht⟩,?_⟩⟩
  rintro u ⟨hu,hA⟩
  exact (hU hu).symm.trans ((congrArg L (hA.2.trans ht.2.symm)).trans hL.self_of_nhds)

abbrev clockX {ι : Type*} (r : ι → ℝ → Plane) (i : ι) := Prod.fst ∘ r i

def turnParams {ι : Type*} (r : ι → ℝ → Plane) (i : ι) : Set ℝ :=
  {t ∈ I | deriv (clockX r i) t = 0}

def turnSites {ι : Type*} (r : ι → ℝ → Plane) : Set Plane := ⋃ i, r i '' turnParams r i

def MorseClocks {ι : Type*} (r : ι → ℝ → Plane) : Prop :=
  ∀ i t, t ∈ turnParams r i → deriv (deriv (clockX r i)) t ≠ 0

theorem compact_turnSites {ι : Type*} [Finite ι] {r : ι → ℝ → Plane}
    (sr : ∀ i, ContDiff ℝ ∞ (r i)) : IsCompact (turnSites r) := by
  apply isCompact_iUnion
  intro i
  exact (isCompact_Icc.inter_right (isClosed_eq
    ((sr i).fst.continuous_deriv (by decide)) continuous_const)).image (sr i).continuous

theorem finite_turnSites {ι : Type*} [Finite ι] {r : ι → ℝ → Plane}
    (sr : ∀ i, ContDiff ℝ ∞ (r i)) (nd : MorseClocks r) : (turnSites r).Finite :=
  Set.finite_iUnion fun i => (finite_turns (clockX r i) (sr i).fst
    (fun t ht d => nd i t ⟨ht,d⟩)).image _

private def shear (w : Plane → ℝ) (p : ℝ × Plane) : Plane :=
  (p.2.1 + p.1*w p.2, p.2.2)

private theorem small_shear {w : Plane → ℝ} (sw : ContDiff ℝ ∞ w) (cw : HasCompactSupport w) :
    ∀ᶠ a : ℝ in 𝓝 0, ∃ e : Plane ≃ₘ[ℝ] Plane, ∀ p, e p = shear w (a,p) := by
  have sm : ContDiff ℝ ∞ (shear w) := by
    unfold shear
    fun_prop
  refine Lib.MarkedSuperlevels.eventually_diffeomorph sm ?_ cw ?_
  · intro x
    simp [shear]
  · intro a p hp
    simp [shear,image_eq_zero_of_notMem_tsupport hp]

private theorem shear_jet (w f : ℝ → ℝ) (sw : ContDiff ℝ ∞ w) (sf : ContDiff ℝ ∞ f)
    (a : ℝ) : deriv (fun t => f t+a*w t) = fun t => deriv f t+a*deriv w t := by
  ext t
  exact ((sf.differentiable (by decide) t).hasDerivAt.add
    ((sw.differentiable (by decide) t).hasDerivAt.const_mul a)).deriv

private theorem often_of_ae {P : ℝ → Prop} (h : ∀ᵐ a, P a) : ∃ᶠ a in 𝓝 (0 : ℝ), P a :=
  fun hn => (volume.measure_pos_of_mem_nhds hn).ne' (ae_iff.mp h)

/-- Put the rim clocks in Morse position without moving a closed mark set
on which the original clocks were already transverse to vertical lines. -/
theorem morse_projection {ι : Type*} [Finite ι] (r : ι → ℝ → Plane)
    (sr : ∀ i, ContDiff ℝ ∞ (r i)) (rr : ∀ i t, Injective (fderiv ℝ (r i) t))
    {M : Set Plane} (cm : IsClosed M) (clear : Disjoint (turnSites r) M) :
    ∃ e : Plane ≃ₘ[ℝ] Plane, (∀ p ∈ M, ⇑e =ᶠ[𝓝 p] id) ∧ MorseClocks (fun i => e ∘ r i) := by
  let C := turnSites r
  obtain ⟨w,sw,cw,supp,ew⟩ := Lib.MarkedSuperlevels.compact_germ_extension
    (f := Prod.snd) (compact_turnSites sr) cm.isOpen_compl (Set.disjoint_left.mp clear)
    contDiffOn_snd
  have vel (i : ι) (t : ℝ) (ht : t ∈ I) (hx : deriv (clockX r i) t = 0) :
      deriv (w ∘ r i) t ≠ 0 := by
    have hc : r i t ∈ C := mem_iUnion_of_mem i ⟨t,⟨ht,hx⟩,rfl⟩
    have eg := (ew _ hc).comp_tendsto ((sr i).continuous.continuousAt (x := t))
    rw [eg.deriv_eq]
    intro hz
    have hd := ((sr i).differentiable (by decide) t).hasFDerivAt
    have x0 : (fderiv ℝ (r i) t 1).1 = 0 := (hd.fst.hasDerivAt.deriv.symm).trans hx
    have y0 : (fderiv ℝ (r i) t 1).2 = 0 := (hd.snd.hasDerivAt.deriv.symm).trans hz
    exact one_ne_zero (rr i t ((Prod.ext x0 y0).trans (map_zero _).symm))
  have good := ae_all_iff.mpr (fun i => generic_tilt (clockX r i) (w ∘ r i) (sr i).fst
    (sw.comp (sr i)) (vel i))
  obtain ⟨a,⟨e,he⟩,ga⟩ := ((small_shear sw cw).and_frequently
    (often_of_ae good)).exists
  refine ⟨e,fun p hp => ?_,?_⟩
  · have out : p ∉ tsupport w := fun h => supp h hp
    filter_upwards [isClosed_tsupport w |>.isOpen_compl.mem_nhds out] with y hy
    rw [he]; simp [shear,image_eq_zero_of_notMem_tsupport hy]
  · intro i t ht
    let k := w ∘ r i
    let h := clockX r i
    have sk := sw.comp (sr i)
    have sh := (sr i).fst
    have jet : deriv (clockX (fun j => e ∘ r j) i) = fun t => deriv h t+a*deriv k t := by
      rw [show clockX (fun j => e ∘ r j) i = (fun t => h t+a*k t) by
        funext t; change (e (r i t)).1 = _; rw [he]; rfl]
      exact shear_jet k h sk sh a
    have z := ht.2
    change deriv (clockX (fun j => e ∘ r j) i) t = 0 at z
    rw [jet] at z ⊢
    rw [shear_jet (deriv k) (deriv h) (contDiff_infty_iff_deriv.mp sk).2
      (contDiff_infty_iff_deriv.mp sh).2]
    exact ga i t ht.1 z

private theorem stable_turns (h k : ℝ → ℝ) (sh : ContDiff ℝ ∞ h) (sk : ContDiff ℝ ∞ k)
    (flat : ∀ t ∈ I, deriv h t = 0 → k =ᶠ[𝓝 t] fun _ => k t) :
    ∀ᶠ a : ℝ in 𝓝 0, ∀ t ∈ I, deriv h t + a*deriv k t = 0 ↔ deriv h t = 0 := by
  apply isCompact_Icc.eventually_forall_of_forall_eventually
  intro t ht
  by_cases z : deriv h t = 0
  · have d := (flat t ht z).deriv
    filter_upwards [continuous_snd.continuousAt.preimage_mem_nhds d] with p hp
    have he : deriv k p.2 = 0 := by simpa using hp
    simp [he]
  · have ev : ∀ᶠ p : ℝ × ℝ in 𝓝 (0,t), deriv h p.2 + p.1*deriv k p.2 ≠ 0 := by
      apply (isOpen_ne_fun ((sh.continuous_deriv (by decide) |>.comp continuous_snd).add
        (continuous_fst.mul ((sk.continuous_deriv (by decide)).comp continuous_snd))) continuous_const).mem_nhds
      simpa using z
    filter_upwards [ev,continuous_snd.continuousAt.preimage_mem_nhds
      ((isOpen_ne_fun (sh.continuous_deriv (by decide)) continuous_const).mem_nhds z)] with p hp hp'
    exact iff_of_false hp hp'

theorem separate_turns {ι : Type*} [Finite ι] (r : ι → ℝ → Plane)
    (sr : ∀ i, ContDiff ℝ ∞ (r i)) (nd : MorseClocks r)
    {M : Set Plane} (cm : IsClosed M) (clear : Disjoint (turnSites r) M)
    (Z : Set ℝ) (fz : Z.Finite) :
    ∃ e : Plane ≃ₘ[ℝ] Plane, EqOn e id M ∧ MorseClocks (fun i => e ∘ r i) ∧
      InjOn Prod.fst (turnSites (fun i => e ∘ r i)) ∧
      Disjoint (Prod.fst '' turnSites (fun i => e ∘ r i)) Z := by
  classical
  let C := turnSites r
  have fc := finite_turnSites sr nd
  let : Fintype C := fc.fintype
  let v (p : C) : ℝ := ((Fintype.equivFin C p).val : ℝ) + 1
  have vi : Injective v := fun p q eq => (Fintype.equivFin C).injective
    (Fin.ext (Nat.cast_injective (R := ℝ) (add_right_cancel eq)))
  have vn (p : C) : v p ≠ 0 := by dsimp [v]; positivity
  obtain ⟨g,sg,hg⟩ := Lib.MorseDisks.smooth_finite_germs fc v
  obtain ⟨w,sw,cw,supp,hw⟩ := Lib.MarkedSuperlevels.compact_germ_extension
    fc.isCompact cm.isOpen_compl (Set.disjoint_left.mp clear) sg.contDiffOn
  have flat (p : C) : w =ᶠ[𝓝 (p : Plane)] fun _ => v p := (hw p p.2).trans (hg p)
  have site (i : ι) {t : ℝ} (z : t ∈ turnParams r i) : r i t ∈ C :=
    mem_iUnion_of_mem i (mem_image_of_mem _ z)
  have germ (i : ι) {t : ℝ} (z : t ∈ turnParams r i) :
      w ∘ r i =ᶠ[𝓝 t] fun _ => v ⟨r i t,site i z⟩ :=
    (flat _).comp_tendsto (sr i).continuous.continuousAt
  have st := Filter.eventually_all.mpr (fun i => stable_turns (clockX r i) (w ∘ r i)
    (sr i).fst (sw.comp (sr i)) (fun t ht h0 => by
      have eq := germ i (show t ∈ turnParams r i from ⟨ht,h0⟩)
      exact eq.trans (.of_forall fun _ => eq.self_of_nhds.symm)))
  let val (b : ℝ) (p : C) := p.val.1 + b*v p
  have neq {x y u l : ℝ} (ne : u ≠ l) : ∀ᶠ b : ℝ in 𝓝[≠] 0, x+b*u ≠ y+b*l := by
    by_cases eq : x = y
    · subst y
      filter_upwards [self_mem_nhdsWithin] with b (bn : b ≠ 0)
      exact fun h => ne (mul_left_cancel₀ bn (add_left_cancel h))
    · apply Filter.Eventually.filter_mono nhdsWithin_le_nhds
      apply (isOpen_ne_fun (continuous_const.add (continuous_id.mul continuous_const))
        (continuous_const.add (continuous_id.mul continuous_const))).mem_nhds
      simpa using eq
  have ins : ∀ᶠ b : ℝ in 𝓝[≠] 0, Injective (val b) := by
    change ∀ᶠ b : ℝ in 𝓝[≠] 0, ∀ p q : C, val b p = val b q → p = q
    apply Filter.eventually_all.mpr
    intro p
    apply Filter.eventually_all.mpr
    intro q
    by_cases eq : p = q
    · exact .of_forall fun _ _ => eq
    · exact (neq (x := p.val.1) (y := q.val.1) (vi.ne eq)).mono (fun _ h e => (h e).elim)
  let : Fintype Z := fz.fintype
  have avoid : ∀ᶠ b : ℝ in 𝓝[≠] 0, ∀ (p : C) (z : Z), val b p ≠ z.val := by
    exact Filter.eventually_all.mpr fun p => Filter.eventually_all.mpr fun z => by
      simpa [val] using neq (x := p.val.1) (y := z.val) (vn p)
  obtain ⟨a,⟨⟨⟨e,he⟩,sa⟩,ia⟩,az⟩ := (((((small_shear sw cw).and st).filter_mono
    nhdsWithin_le_nhds).and ins).and avoid).exists
  let R := fun i => e ∘ r i
  have eq (i : ι) : clockX R i = fun t => clockX r i t + a*(w ∘ r i) t := by
    funext t; change (e (r i t)).1 = _; rw [he]; rfl
  have de (i : ι) : deriv (clockX R i) = fun t => deriv (clockX r i) t+a*deriv (w ∘ r i) t := by
    rw [eq]
    exact shear_jet _ _ (sw.comp (sr i)) (sr i).fst a
  have same (i : ι) : turnParams R i = turnParams r i := by
    ext t
    change (_ ∧ deriv (clockX R i) t = 0) ↔ _
    rw [de]
    exact and_congr_right (fun ht => sa i t ht)
  have im : turnSites R = e '' C := by
    change (⋃ i, (e ∘ r i) '' turnParams R i) = e '' ⋃ i, r i '' turnParams r i
    simp only [image_iUnion,image_comp,same]
  have value (p : C) : (e p.val).1 = val a p := by rw [he]; change _+a*w _ = _; rw [(flat p).self_of_nhds]
  refine ⟨e,fun p hp => ?_,?_,?_,?_⟩
  · rw [he]; simp [shear,image_eq_zero_of_notMem_tsupport (fun h => supp h hp)]
  · intro i t ht
    have old := (same i) ▸ ht
    have dk := (germ i old).deriv
    have je : deriv (clockX R i) =ᶠ[𝓝 t] deriv (clockX r i) := by
      filter_upwards [dk] with u hu
      simp [de,hu]
    exact je.deriv_eq ▸ nd i t old
  · change InjOn Prod.fst (turnSites R)
    rw [im]
    rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩ eq
    have subeq := ia ((value ⟨x,hx⟩).symm.trans (eq.trans (value ⟨y,hy⟩)))
    exact congrArg e (congrArg Subtype.val subeq)
  · change Disjoint (Prod.fst '' turnSites R) Z
    rw [im]
    apply disjoint_left.mpr
    rintro _ ⟨_,⟨p,hp,rfl⟩,rfl⟩ hz
    exact az ⟨p,hp⟩ ⟨_,hz⟩ (value _).symm

end
end Submission.Obl.Piccirillo__cutRibbonImmersionIntoDisksAndBands
