import Submission.Lib.CliffordStripTrial.Cutoff
import Submission.Lib.CliffordStripSeed

/-! # Transport of a small prescription from an open triangle

Only local data are required of the trial. The scaled derivative bounds
are imposed before inverting the chart, including at the tip.
-/

open Set Filter
open scoped ContDiff Topology
open Submission.Lib.CliffordAngular.Angular (Function2 dr dt)
open Submission.Lib.CliffordTriangle.Triangle (chart time)
open Submission.Lib.CliffordStripSeed (mirror)
open Submission.Lib.CliffordStripTrials (domain)
set_option autoImplicit false
noncomputable section
namespace Submission.Lib.CliffordStripTrial

structure Coordinates (X : Plane → Plane) : Prop where
  smooth : ∀ p ∈ collar, ContDiffAt ℝ ∞ X p
  odd : ∀ p ∈ collar, X (mirror p) = mirror (X p)
  inj : InjOn X collar
  lower : ∀ p ∈ collar, ∀ v, ‖v‖ ≤ 2 * ‖fderiv ℝ X p v‖
  jets : ∀ p ∈ collar, ∀ j : ℕ, 1 ≤ j → j ≤ 8 →
    ‖iteratedFDeriv ℝ (j+1) X p‖ ≤ 1000^j

theorem collar_mirror {p : Plane} (h : p ∈ collar) : mirror p ∈ collar :=
  ⟨by change |-p.2| < _; rw [abs_neg]; exact h.1,h.2⟩

theorem mirror_twice (p : Plane) : mirror (mirror p) = p := by
  change (p.1,- -p.2) = p
  rw [neg_neg]

theorem collar_mem {p : Plane} (hp : p ∈ domain) : p ∈ collar :=
  ⟨lt_of_le_of_lt hp.1 (lt_add_of_pos_right _ (by norm_num)),
    lt_of_le_of_lt hp.2 (lt_add_of_pos_right _ (by norm_num))⟩

variable {X : Plane → Plane} {p : Plane}

theorem Coordinates.local_inv (h : Coordinates X) (hp : p ∈ collar) :
    ∃ Z : Plane → Plane, ContDiffAt ℝ ∞ Z (X p) ∧
      (Z ∘ X =ᶠ[𝓝 p] id) ∧ X ∘ Z =ᶠ[𝓝 (X p)] id := by
  have hin : Function.Injective (fderiv ℝ X p) := by
    intro v w e
    have hh := h.lower p hp (v-w)
    rw [map_sub,e,sub_self,norm_zero,mul_zero] at hh
    exact sub_eq_zero.mp (norm_le_zero_iff.mp hh)
  let C := (LinearEquiv.ofInjectiveEndo (fderiv ℝ X p).toLinearMap hin).toContinuousLinearEquiv
  have hf := h.smooth p hp
  have hh : HasFDerivAt X (C : Plane →L[ℝ] Plane) p :=
    (hf.differentiableAt (by simp)).hasFDerivAt
  exact ⟨_,hf.to_localInverse hh (by simp),
    (hf.hasStrictFDerivAt hh (by simp)).eventually_left_inverse,
    (hf.hasStrictFDerivAt hh (by simp)).eventually_right_inverse⟩

theorem Coordinates.transfer (h : Coordinates X) (hp : p ∈ collar)
    {f : Function2} (hf : ContDiff ℝ ∞ f)
    (hb : JBound 8 (1/10^28) 300000 (f ∘ X) p)
    (j : ℕ) (hj : j ≤ 8) :
    ‖iteratedFDeriv ℝ j f (X p)‖ < (100000:ℝ)^j/10^20 := by
  obtain ⟨Z,hZ,hl,hr⟩ := h.local_inv hp
  let Y := fderiv ℝ Z ∘ X
  have hx := h.smooth p hp
  have hd := hx.differentiableAt (by simp)
  have hy : ContDiffAt ℝ ∞ Y p :=
    (hZ.fderiv_right (m := ∞) (by simp)).comp p hx
  have hXs : ∀ᶠ y in 𝓝 p, DifferentiableAt ℝ X y := by
    filter_upwards [collar_open.mem_nhds hp] with y h'
    exact (h.smooth y h').differentiableAt (by simp)
  have hYX : (Y p).comp (fderiv ℝ X p) = ContinuousLinearMap.id ℝ Plane := by
    rw [← fderiv_id (x := p),← hl.fderiv_eq,fderiv_comp p (hZ.differentiableAt (by simp)) hd]
    rfl
  have hXY : ∀ᶠ y in 𝓝 p, (fderiv ℝ X y).comp (Y y) = ContinuousLinearMap.id ℝ Plane := by
    have hs : ∀ᶠ y in 𝓝 (X p), ContDiffAt ℝ 1 Z y :=
      (hZ.of_le (m := 1) (by simp)).eventually (by simp)
    filter_upwards [hXs,hx.continuousAt.tendsto.eventually hs,hl,
      hx.continuousAt.tendsto.eventually (hr.fderiv (𝕜 := ℝ))] with y h₁ h₂ h₃ h₄
    change Z (X y) = y at h₃
    change fderiv ℝ (X ∘ Z) (X y) = fderiv ℝ id (X y) at h₄
    rw [fderiv_comp (X y) (by rwa [h₃]) (h₂.differentiableAt one_ne_zero),h₃,fderiv_id] at h₄
    exact h₄
  have hy0 : ‖Y p‖ ≤ 2 := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun v => ?_
    have hh := h.lower p hp (Y p v)
    rw [← ContinuousLinearMap.comp_apply,hXY.self_of_nhds, ContinuousLinearMap.id_apply] at hh
    exact hh
  have hb' : JBound 8 2 20000 Y p := by
    apply inverse_bound (L := 1000) (hx.fderiv_right (by simp)) hy hXY hYX
      (by norm_num) (by norm_num) (by norm_num) _ hy0
    · intro i hi hi'
      interval_cases i <;> norm_num
    · intro i hi hi'
      rw [norm_iteratedFDeriv_fderiv]
      exact h.jets p hp i hi hi'
  refine (pull_bound (n := j) (A := 1/10^28) (B := 2) (L := 300000) (R := 20000)
    hx hy hXY hXs (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    hf (fun i hi => hb i (hi.trans hj)) (fun i hi => hb' i (hi.trans hj))).trans_lt ?_
  interval_cases j <;> norm_num


/-- No bounds or regularity required outside the open collar. -/
theorem Coordinates.extend (h : Coordinates X) (u : Function2)
    (hu : ∀ p ∈ collar, ContDiffAt ℝ ∞ u p)
    (ho : ∀ p ∈ collar, u (mirror p) = -u p)
    (hb : ∀ p ∈ collar, JBound 8 (1/10^28) 100000 u p) :
    ∃ f : Function2, ContDiff ℝ ∞ f ∧ (∀ r y, f (r,-y) = -f (r,y)) ∧
      (∀ j : ℕ, j ≤ 8 → ∀ p, ‖iteratedFDeriv ℝ j f p‖ < (100000:ℝ)^j/10^20) ∧
      ∀ p ∈ domain, u p = f (X p) := by
  classical
  obtain ⟨b,hs,he,h1,h0,hj⟩ := mask
  have ht : tsupport b ⊆ collar := by
    intro p hp
    by_contra hn
    exact (notMem_tsupport_iff_eventuallyEq.mpr (h0 p hn)) hp
  have hc : IsCompact (tsupport b) := by
    refine (isCompact_Icc.prod isCompact_Icc :
      IsCompact (Icc (-2:ℝ) 2 ×ˢ Icc (-2:ℝ) 2)).of_isClosed_subset (isClosed_tsupport b) ?_
    intro p hp
    obtain ⟨hr,hq⟩ : |p.2| < p.1 + 1/2000 ∧ p.1 < 1+1/2000 := ht hp
    obtain ⟨hp₁,hp₂⟩ := abs_lt.mp hr
    exact ⟨⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩⟩
  have him := hc.image_of_continuousOn (f := X)
    (fun p hp => (h.smooth p (ht hp)).continuousAt.continuousWithinAt)
  let f := (X '' collar).indicator ((b*u) ∘ Function.invFunOn X collar)
  have hf (x) (hx : x ∈ collar) : f (X x) = b x * u x := by
    dsimp only [f]
    rw [indicator_of_mem (mem_image_of_mem X hx),Function.comp_apply,h.inj.leftInvOn_invFunOn hx]
    rfl
  have hz (p) (hp : p ∉ X '' collar) : f p = 0 :=
    indicator_of_notMem hp _
  have hez (p) (hp : p ∉ X '' collar) : f =ᶠ[𝓝 p] fun _ => 0 := by
    have hh : p ∈ (X '' tsupport b)ᶜ := fun h' => hp (image_mono ht h')
    filter_upwards [him.isClosed.isOpen_compl.mem_nhds hh] with y hy
    by_cases hy' : y ∈ X '' collar
    · obtain ⟨x,hx,rfl⟩ := hy'
      have hh : x ∉ tsupport b := fun h' => hy (mem_image_of_mem X h')
      have hh' : b x = 0 := (notMem_tsupport_iff_eventuallyEq.mp hh).self_of_nhds
      rw [hf _ hx,hh',zero_mul]
    · exact hz _ hy'
  have hd : ContDiff ℝ ∞ f := by
    apply contDiff_iff_contDiffAt.mpr
    intro p
    by_cases hp : p ∈ X '' collar
    · obtain ⟨x,hx,rfl⟩ := hp
      obtain ⟨Z,hZ,hl,hr⟩ := h.local_inv hx
      have hzx : Z (X x) = x := hl.self_of_nhds
      have hu' : ContDiffAt ℝ ∞ u (Z (X x)) := hzx.symm ▸ hu x hx
      apply (((hs.contDiffAt.mul hu').comp (X x) hZ)).congr_of_eventuallyEq
      have hz' : ∀ᶠ y in 𝓝 (X x), Z y ∈ collar :=
        hZ.continuousAt.preimage_mem_nhds (collar_open.mem_nhds (by rwa [hzx]))
      filter_upwards [hz',hr] with y hy h'
      exact (congrArg f (show X (Z y) = y from h')).symm.trans (hf _ hy)
    exact contDiffAt_const.congr_of_eventuallyEq (hez p hp)
  refine ⟨f,hd,?_,?_,fun p hp => by rw [hf _ (collar_mem hp),h1 _ hp.1 hp.2,one_mul]⟩
  · intro r y
    generalize hp : ((r,y) : Plane) = p
    have e : (r,-y) = mirror p := by rw [← hp]; rfl
    rw [e]
    by_cases hh : p ∈ X '' collar
    · obtain ⟨x,hx,rfl⟩ := hh
      have be : b (mirror x) = b x := he x.1 x.2
      rw [← h.odd _ hx,hf _ (collar_mirror hx),hf _ hx,be,ho x hx,mul_neg]
    have hn : mirror p ∉ X '' collar := by
      rintro ⟨x,hx,hex⟩
      exact hh ⟨mirror x,collar_mirror hx,by rw [h.odd _ hx,hex,mirror_twice]⟩
    rw [hz _ hn,hz _ hh,neg_zero]
  · intro j hj' p
    by_cases hp : p ∈ X '' collar
    · obtain ⟨x,hx,rfl⟩ := hp
      apply h.transfer hx hd _ j hj'
      have h' := JBound.mul hs.contDiffAt (hu x hx) (hj x) (hb x hx)
      rw [one_mul,show (200000:ℝ)+100000 = 300000 by norm_num] at h'
      exact h'.congr (by
        filter_upwards [collar_open.mem_nhds hx] with y hy
        exact (hf _ hy).symm)
    rw [((hez p hp).iteratedFDeriv ℝ j).self_of_nhds]
    by_cases hh : j = 0
    · subst j; rw [norm_iteratedFDeriv_zero,norm_zero]; positivity
    rw [iteratedFDeriv_const_of_ne hh,Pi.zero_apply,norm_zero]
    positivity

end Submission.Lib.CliffordStripTrial
