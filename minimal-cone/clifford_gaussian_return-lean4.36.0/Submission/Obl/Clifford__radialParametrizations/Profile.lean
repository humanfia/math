import Submission.Obl.Clifford__radialParametrizations.Homotopy
import Submission.Obl.Clifford__radialParametrizations.Convergence

/-! Admissibility and transversality on the compact section. -/
open CliffordGaussianReturn Filter Set Submission.Lib.CliffordProfile
  Submission.Lib.CliffordLift Submission.Lib.CliffordChart Submission.Lib.CliffordReturn
open scoped ContDiff Topology
set_option autoImplicit false
noncomputable section
namespace Submission.Obl.Clifford__radialParametrizations

variable {H : Profile}

theorem secPoint (x : X) : (x,1-dot x x) ≠ (0 : X × ℝ) := by
  intro h
  have hx : x = 0 := congrArg Prod.fst h
  simp [hx,dot_def] at h

theorem secSmooth (h : Admissible H) : ContDiff ℝ ∞ (sec H) := by
  rw [contDiff_iff_contDiffAt]
  exact fun x => (away h.smooth (secPoint x)).comp (f := fun y => (y,1-dot y y)) x
    (contDiffAt_id.prodMk (contDiffAt_const.sub dotSmooth.contDiffAt))

theorem secDeriv (h : Admissible H) (x v : X) (hv : dot x v = 0) :
    fderiv ℝ (sec H) x v = fderiv ℝ H (x,1-dot x x) (v,0) := by
  have hd := (hasFDerivAt_id (𝕜 := ℝ) x).prodMk
    (((dotSmooth.differentiable (by simp) x).hasFDerivAt).const_sub (1:ℝ))
  have he := ((away h.smooth (secPoint x)).differentiableAt (by simp)).hasFDerivAt.comp
    (f := fun y => (y,1-dot y y)) x hd
  rw [show fderiv ℝ (sec H) x = _ from he.fderiv]
  simp [derivQ,hv]

theorem secRegular (h : Admissible H) (ht : Transverse H) :
    Regular (sec H) (ball 1) := by
  refine ⟨secSmooth h,by simpa [sec,dot_def] using zeroProfile h 1 zero_le_one,?_⟩
  intro x hx he
  have hs : 0 ≤ 1 - dot x x := sub_nonneg.mpr hx
  have hv : ∃ v : X, dot x v = 0 ∧ fderiv ℝ H (x,1-dot x x) (v,0) ≠ 0 := by
    by_cases hn : x = 0
    · have hr := h.regular _ hs (secPoint x) he
      exact ⟨gx H (x,1-dot x x),by simp [hn,dot_def],by rw [fderiv_dot]; exact hr.ne'⟩
    · exact ht x _ hs hn he
  obtain ⟨v,hv,hd⟩ := hv
  exact ⟨v,hv,by rwa [secDeriv h x v hv]⟩

theorem secCenter (h : Admissible H) (ht : Transverse H) (v : X) :
    fderiv ℝ (sec H) 0 v = 0 ↔ v 4 = 0 := by
  let L := fderiv ℝ (sec H) 0
  have hz (w : X) (hw : w 4 = 0) : L w = 0 := by
    have he : (fun t : ℝ => sec H (t • w)) =ᶠ[𝓝 0] (fun t : ℝ => sec H (t • (-w))) := by
      have hc : Continuous (fun t : ℝ => dot (t • w) (t • w)) := by unfold dot; fun_prop
      filter_upwards [(hc.tendsto 0).eventually (gt_mem_nhds (by simp [dot_def] : dot ((0:ℝ) • w) ((0:ℝ) • w) < 1))] with t ht
      have hm : dot (t • -w) (t • -w) = dot (t • w) (t • w) := by simp [dot_def]
      unfold sec
      rw [hm]
      apply h.blocks _ _ _ (sub_nonneg.mpr ht.le)
      simp [sameBlocks,hw]
    have hd (u : X) : HasDerivAt (fun t : ℝ => sec H (t • u)) (L u) 0 := by
      have d := ((secSmooth h).differentiable (by simp) ((0:ℝ) • u)).hasFDerivAt.comp_hasDerivAt
        (f := fun t : ℝ => t • u) 0 ((hasDerivAt_id' (0:ℝ)).smul_const u)
      simpa [L, Function.comp_def] using d
    have e := (hd w).unique ((hd (-w)).congr_of_eventuallyEq he)
    rw [map_neg] at e
    linarith
  refine ⟨fun hv => ?_,hz v⟩
  by_contra hn
  have hr := secRegular h ht
  obtain ⟨u,_,hu⟩ := hr.trans 0 (by simp [ball,dot_def]) hr.zero
  have he := hz (u - (u 4 / v 4) • v) (by simp [div_mul_cancel₀ _ hn])
  change L v = 0 at hv
  rw [map_sub,map_smul,hv,smul_zero,sub_zero] at he
  exact hu he

theorem wholeFlat (h : Admissible H) (ht : Transverse H) : ∃ F G, Flat 1 (sec H) F G :=
  initialChart (secRegular h ht) (secCenter h ht)


theorem nearFlat {P : ℕ → Profile} (hp : ∀ᶠ k in atTop, Admissible (P k) ∧ Transverse (P k))
    (hc : SliceConvergence P H) (hs : Admissible H) (ht : Transverse H)
    {F G : X → X} (h : Flat 1 (sec H) F G) {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) :
    ∃ B : ℕ → X → X, (∀ᶠ k in atTop, ∃ A, Flat 1 (sec (P k)) A (B k)) ∧
      ∀ x, dot x x < s → Near atTop B G x := by
  obtain ⟨r,hr,hr'⟩ := exists_between hs1
  have hreg := secRegular hs ht
  have hreg' : Regular (sec H) (ball r) :=
    ⟨hreg.smooth,hreg.zero,fun x hx => hreg.trans x (le_trans hx hr'.le)⟩
  obtain ⟨U,W,hW,huw⟩ := secApprox (hs0.trans hr).le hr' hc hs (hp.mono fun _ hi => hi.1) hreg'
  have hg : ∀ᶠ k in atTop, chartAt s (W k ∘ G) (sec (P k)) := by
    filter_upwards [hp,huw] with k hk hk'
    exact extendChart hs0 hr hr'.le (secRegular hk.1 hk.2)
      ((h.restrict hr'.le).pull hk'.1 hk'.2)
  obtain ⟨K,hK⟩ := hg.exists_forall_of_atTop
  choose! A B hB using hK
  refine ⟨B, (eventually_ge_atTop K).mono fun k hk => ⟨A k, (hB k hk).1⟩,?_⟩
  intro x hx
  have hx' : x ∈ ball 1 := (hx.trans hs1).le
  have hG := Near.const (atTop : Filter ℕ) ((h.pair.2 x hx').mono fun _ he => he.1)
  have hn := (hW (G x) (by rw [h.pair.2.rad hx']; exact hx.trans hr)).comp (f := G) hG
  have he : ∀ᶠ p in (atTop : Filter ℕ) ×ˢ 𝓝 x, B p.1 =ᶠ[𝓝 p.2] (W p.1 ∘ G) := by
    filter_upwards [(eventually_ge_atTop K).prod_mk
      ((show ∀ᶠ y in 𝓝 x, y ∈ ball s from ball_mem hx).eventually_nhds)] with p hp'
    exact hp'.2.mono fun _ hy => (hB _ hp'.1).2 hy
  exact ⟨(he.and hn.smooth).mono fun _ hp' => hp'.2.congr_of_eventuallyEq hp'.1,
    h.pair.2.smooth hx', hn.val.congr' (he.mono fun _ e => e.symm.eq_of_nhds),
    hn.der.congr' (he.mono fun _ e => e.symm.fderiv_eq)⟩

end Submission.Obl.Clifford__radialParametrizations
