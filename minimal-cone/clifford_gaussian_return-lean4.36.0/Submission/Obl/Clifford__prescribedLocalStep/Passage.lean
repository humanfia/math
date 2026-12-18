import Submission.Obl.Clifford__prescribedLocalStep.Exclusion

/-! # Continuation along the prescribed path and removal of regularization

Compact representatives allow one closedness argument with a varying
coefficient or a varying dimension scale. The Gaussian family uses the
same compact parameter set at every decrement.
-/
open Filter Set CliffordGaussianReturn
open scoped ContDiff Topology
open Submission.Lib Submission.Lib.CliffordProfile Submission.Lib.CliffordReturn
open Submission.Lib.CliffordGraph (Scalar SmoothOdd)
open Submission.Lib.CliffordGauge (Point InBall JetBounds)
open Submission.Lib.CliffordPrescribedPath
open Submission.Obl.Clifford__continueProfile

set_option autoImplicit false
noncomputable section
namespace Submission.Obl.Clifford__prescribedLocalStep
namespace Passage

variable {f : Scalar} {H : Profile} {t e δ : ℝ} {N k : ℕ}

variable {B : Type} [NormedAddCommGroup B] [NormedSpace ℝ B]
  {A : B → Profile} {K : Set B}

variable [CompleteSpace B]

/-- A failed equation stays failed by following a zero at its original height.
This adapts path_failure of o002 to include a first order term and variable scale. -/
theorem failure (hh : Admissible H) (hf : SmoothOdd f) (ha : Smooth A)
    {x : B} (hx : Admissible (A x)) {L D C : B → ℝ}
    (hl : ContDiffAt ℝ ∞ L x) (hu : ContDiffAt ℝ ∞ D x) (hb : ContDiffAt ℝ ∞ C x)
    (he : ¬ OnPath f t H (L x) (D x) (C x) (A x)) :
    ∀ᶠ y in 𝓝 x, ¬ OnPath f t H (L y) (D y) (C y) (A y) := by
  delta OnPath at he
  push Not at he
  obtain ⟨p,hs,hp,hz,hn⟩ := he
  let v := gx (A x) p
  have hd : fderiv ℝ (A x) p (v,0) ≠ 0 := by
    rw [fderiv_dot]
    exact (hx.regular p hs hp hz).ne'
  obtain ⟨r,hr,hc,heq⟩ := follow_zero ha hp hz hd
  let q (y : B) := p + r y • ((v,0) : Point)
  have hq : q x = p := by simp [q,hr]
  have cq : ContDiffAt ℝ ∞ q x :=
    contDiffAt_const.add (hc.smul contDiffAt_const)
  have hnq : q x ≠ 0 := hq ▸ hp
  have cn : ContinuousAt (fun y => residual f t H (L y) (D y) (C y) (A y) (q y)) x :=
    (path_smooth hf hh ha cq hnq (by rw [hq]; exact hx.regular p hs hp hz) hl hu hb).continuousAt
  have hn' : residual f t H (L x) (D x) (C x) (A x) (q x) ≠ 0 := by rw [hq]; exact hn
  filter_upwards [cn.eventually_ne hn',cq.continuousAt.eventually_ne hnq,heq] with y hy hy' hzero h
  exact hy (h _ (by simpa [q] using hs) hy' hzero)

theorem closed (hh : Admissible H) (hf : SmoothOdd f) (ha : Smooth A) (hk : IsCompact K)
    (had : ∀ a ∈ K, Admissible (A a)) {L D C : ℝ → ℝ}
    (hl : ContDiff ℝ ∞ L) (hu : ContDiff ℝ ∞ D) (hb : ContDiff ℝ ∞ C) :
    IsClosed {r : ℝ | ∃ a ∈ K, OnPath f t H (L r) (D r) (C r) (A a)} := by
  rw [← isOpen_compl_iff,isOpen_iff_mem_nhds]
  intro x hx
  have h : ∀ᶠ r in 𝓝 x, ∀ a ∈ K, ¬ OnPath f t H (L r) (D r) (C r) (A a) := by
    apply uniform hk
    intro a h₁
    exact failure hh hf (ha.reparam (f := @Prod.snd ℝ B) contDiff_snd) (had a h₁)
      (L := L ∘ Prod.fst) (D := D ∘ Prod.fst) (C := C ∘ Prod.fst)
      (hl.comp contDiff_fst).contDiffAt (hu.comp contDiff_fst).contDiffAt
      (hb.comp contDiff_fst).contDiffAt (fun h₂ => hx ⟨a,h₁,h₂⟩)
  filter_upwards [h] with r hr h₀
  obtain ⟨a,h₁,h₂⟩ := h₀
  exact hr a h₁ h₂

omit [CompleteSpace B] [NormedSpace ℝ B] [NormedAddCommGroup B] in
/-- For an allowed scale, the compact representation covers the entire path. -/
theorem represent (hh : Admissible H)
    (hball : ∀ a ∈ K, InBall H δ (A a))
    (hcover : ∀ V ∈ samples f t H δ N, ∃ a ∈ K, EqOn V (A a) {p | 0 ≤ p.2})
    (hke : Allowed N k e) {s θ : ℝ} (hs : s ∈ Icc 0 e) (hθ : θ ∈ Icc (0:ℝ) 1)
    (hr : Reach f t H δ (scale k) e s θ) :
    ∃ a ∈ K, OnPath f t H (scale k) (θ*s) (1-θ) (H + e • A a) := by
  obtain ⟨V,hv,hsol⟩ := hr
  have hshift : θ*s ∈ Icc 0 e :=
    ⟨mul_nonneg hθ.1 hs.1,(mul_le_of_le_one_left hs.1 hθ.2).trans hs.2⟩
  have hb : 1-θ ∈ Icc (0:ℝ) 1 := ⟨sub_nonneg.mpr hθ.2,sub_le_self _ hθ.1⟩
  obtain ⟨a,ha,heq⟩ := hcover V ⟨hv,k,e,hke,θ*s,hshift,1-θ,hb,Or.inl hsol⟩
  have v := variation_admissible hh
  refine ⟨a,ha,Tests.same_path (variation_add_smul v hv.1 e)
    (variation_add_smul v (hball a ha).1 e) ?_ hsol⟩
  exact add_eq (heq.mono inter_subset_left) H e

/-- Relative openness, together with compact representatives, reaches the endpoint. -/
theorem endpoint (hh : Admissible H) (hf : SmoothOdd f)
    (he : CliffordPrescribedPath.Forced f t H) (ha : Smooth A) (hk : IsCompact K)
    (hzero : ∃ a ∈ K, A a = 0) (hball : ∀ a ∈ K, InBall H δ (A a))
    (hcover : ∀ V ∈ samples f t H δ N, ∃ a ∈ K, EqOn V (A a) {p | 0 ≤ p.2})
    (had : ∀ a ∈ K, Admissible (H + e • A a))
    (hke : Allowed N k e) {s : ℝ} (hs : s ∈ Icc 0 e)
    (hop : ∀ θ ∈ Icc (0:ℝ) 1, Reach f t H δ (scale k) e s θ →
      ∀ᶠ r in 𝓝 θ, r ∈ Icc (0:ℝ) 1 → Reach f t H δ (scale k) e s r) :
    ∃ a ∈ K, OnPath f t H (scale k) s 0 (H + e • A a) := by
  let S : Set (Icc (0:ℝ) 1) :=
    {θ | ∃ a ∈ K, OnPath f t H (scale k) (θ.val*s) (1-θ.val) (H + e • A a)}
  have op : IsOpen S := by
    rw [isOpen_iff_mem_nhds]
    rintro θ ⟨a,h₁,h₂⟩
    have h := hop θ θ.property ⟨_,hball _ h₁,h₂⟩
    filter_upwards [continuous_subtype_val.continuousAt.tendsto.eventually h] with r hr
    exact represent hh hball hcover hke hs r.property (hr r.property)
  have sm : Smooth (fun a => H + e • A a) := (smooth_const hh).add (ha.smul contDiff_const)
  have cl : IsClosed S := (closed (t := t) hh hf sm hk had
    (L := fun _ => scale k) (D := fun r => r*s) (C := fun r => 1-r)
    contDiff_const (by fun_prop) (by fun_prop)).preimage continuous_subtype_val
  have ne : S.Nonempty := by
    obtain ⟨a,ha',hz⟩ := hzero
    refine ⟨⟨0,le_rfl,zero_le_one⟩,a,ha',?_⟩
    rw [hz,smul_zero,add_zero]
    intro p hp hn hu
    change equation (scale k) H p - (1-0)*(equation (scale k) H p-equation 0 H p)
      - (t-0*s)*CliffordPrescribedPath.force f H p = 0
    rw [he p hp hn hu]
    ring
  have full := (isClopen_iff.mp (show IsClopen S from ⟨cl,op⟩)).resolve_left ne.ne_empty
  have h₁ : (⟨1,zero_le_one,le_rfl⟩ : Icc (0:ℝ) 1) ∈ S := by rw [full]; trivial
  obtain ⟨a,ha',hs'⟩ := h₁
  exact ⟨a,ha',by simpa only [one_mul,sub_self] using hs'⟩

/-- The same closed set argument allows the coefficient of the second
height derivative to go to zero, while keeping the decrement fixed. -/
theorem limit (hh : Admissible H) (hf : SmoothOdd f)
    (he : CliffordPrescribedPath.Forced f t H) (ha : Smooth A) (hk : IsCompact K)
    (hzero : ∃ a ∈ K, A a = 0) (hball : ∀ a ∈ K, InBall H δ (A a))
    (hcover : ∀ V ∈ samples f t H δ N, ∃ a ∈ K, EqOn V (A a) {p | 0 ≤ p.2})
    (had : ∀ a ∈ K, Admissible (H + e • A a))
    (hepos : 0 < e) (heb : e ≤ Real.sqrt (scale N)) {s : ℝ} (hs : s ∈ Icc 0 e)
    (hop : ∀ k : ℕ, Allowed N k e → ∀ θ ∈ Icc (0:ℝ) 1, Reach f t H δ (scale k) e s θ →
      ∀ᶠ r in 𝓝 θ, r ∈ Icc (0:ℝ) 1 → Reach f t H δ (scale k) e s r) :
    ∃ a ∈ K, CliffordPrescribedPath.Forced f (t-s) (H + e • A a) := by
  have sm : Smooth (fun a => H + e • A a) := (smooth_const hh).add (ha.smul contDiff_const)
  have hc := closed (t := t) hh hf sm hk had (L := id) (D := fun _ => s) (C := fun _ => 0)
    contDiff_id contDiff_const contDiff_const
  have hlim := CliffordMean.scale_limit
  have h : ∀ᶠ k in atTop, ∃ a ∈ K, OnPath f t H (scale k) s 0 (H + e • A a) := by
    filter_upwards [eventually_ge_atTop N,eventually_ge_atTop 2,
      hlim.eventually_lt_const (sq_pos_of_pos hepos)] with k hN hk' he'
    have hke : Allowed N k e := ⟨hN,hk',hepos,heb,he'.le⟩
    exact endpoint hh hf he ha hk hzero hball hcover had hke hs (hop k hke)
  obtain ⟨a,ha',h₀⟩ := hc.mem_of_tendsto hlim h
  refine ⟨a,ha',fun p hp hn hz => ?_⟩
  have h₁ := h₀ p hp hn hz
  change equation 0 (H + e • A a) p - 0 * (equation 0 H p - equation 0 H p) -
    (t-s) * CliffordPrescribedPath.force f (H + e • A a) p = 0 at h₁
  simpa only [zero_mul,sub_zero,sub_eq_zero] using h₁

omit [CompleteSpace B] in
theorem compact_jets (ha : Smooth A) (hk : IsCompact K)
    {a : ℕ → B} (h : ∀ n, a n ∈ K) :
    JetBounds (range fun n => A (a n)) 0 := by
  intro j
  obtain ⟨C,hC⟩ := (hk.prod compact_section).exists_bound_of_continuousOn
    (f := fun z : B × Point => iteratedFDeriv ℝ j (A z.1) z.2)
    (fun z hz => (smooth_jets ha j _ _ (section_ne hz.2)).continuousAt.continuousWithinAt)
  refine ⟨C,?_⟩
  rintro _ ⟨n,rfl⟩ p hp _
  exact hC (a n,p) ⟨h n,hp⟩

end Passage

/-- Take the scale limit separately at each of the required decrements.
Compactness of one common parameter set gives uniform bounds on the
resulting normalized secants. -/
theorem passage (f : Scalar) (t : ℝ) (H : Profile)
    (hf : SmoothOdd f) (hh : Admissible H) (ht : Transverse H)
    (he : CliffordPrescribedPath.Forced f t H)
    (δ : ℝ) (N : ℕ) (hn : 2 ≤ N) (hb : JetBounds (samples f t H δ N) 0)
    (d : ℝ) (hd : d ∈ Ioc (0:ℝ) 1)
    (hop : ∀ᶠ e in 𝓝[>] (0:ℝ), ∀ k : ℕ, Allowed N k e →
      ∀ θ ∈ Icc (0:ℝ) 1, Reach f t H δ (scale k) e (e*d) θ →
        ∀ᶠ r in 𝓝 θ, r ∈ Icc (0:ℝ) 1 → Reach f t H δ (scale k) e (e*d) r) :
    ∃ V : ℕ → Profile, (∀ n, Variation (V n)) ∧ JetBounds (range V) 0 ∧
      ∀ᶠ n in atTop, CliffordPrescribedPath.Forced f (t - Real.sqrt (scale n))
        (H + Real.sqrt (scale n) • V n) := by
  obtain ⟨B,i,j,m,A,K,ha,hk,hzero,hball,hcover⟩ :=
    compactGraphs H δ (samples f t H δ N) (fun _ hv => hv.1) hb
  have hA : Smooth A := ha
  have hV : ∀ a ∈ K, Variation (A a) := fun a h => (hball a h).1
  let s n := Real.sqrt (scale n)
  let e n := s n / d
  have hs : Tendsto s atTop (𝓝 0) := by simpa [s] using CliffordMean.scale_limit.sqrt
  have hel : Tendsto e atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨by simpa [e] using hs.div_const d,?_⟩
    filter_upwards [eventually_ge_atTop 2] with n hn'
    exact div_pos (Real.sqrt_pos.mpr (scale_pos hn')) hd.1
  have he0 : Tendsto e atTop (𝓝 0) := hel.mono_right nhdsWithin_le_nhds
  have result : ∀ᶠ n in atTop, ∃ a ∈ K, CliffordPrescribedPath.Forced f (t-s n)
      (H + s n • (d⁻¹ • A a)) := by
    filter_upwards [hel.eventually hop,he0.eventually (stable_nearby hh ht hA hk hV),
      he0.eventually_lt_const (Real.sqrt_pos.mpr (scale_pos hn)),
      hel.eventually self_mem_nhdsWithin] with n hstep hst hsmall hpos
    have hne : 0 < e n := hpos
    have hs' : e n * d ∈ Icc 0 (e n) :=
      ⟨(mul_pos hne hd.1).le,mul_le_of_le_one_right hne.le hd.2⟩
    obtain ⟨a,ha',hsol⟩ := Passage.limit hh hf he hA hk hzero hball hcover
      (fun a h => (hst a h).1) hne hsmall.le hs' hstep
    refine ⟨a,ha',?_⟩
    rw [show e n * d = s n from div_mul_cancel₀ _ hd.1.ne'] at hsol
    rw [smul_smul,← div_eq_mul_inv]
    exact hsol
  obtain ⟨n₀,h₀⟩ := eventually_atTop.mp result
  have hsel (n : ℕ) : ∃ a ∈ K, n₀ ≤ n →
      CliffordPrescribedPath.Forced f (t-s n) (H + s n • (d⁻¹ • A a)) := by
    by_cases h : n₀ ≤ n
    · obtain ⟨a,h₁,h₂⟩ := h₀ n h
      exact ⟨a,h₁,fun _ => h₂⟩
    obtain ⟨a,h₁,_⟩ := hzero
    exact ⟨a,h₁,fun h' => False.elim (h h')⟩
  choose a ha' hg using hsel
  refine ⟨fun n => d⁻¹ • A (a n),fun n => ?_,?_,eventually_atTop.mpr ⟨n₀,hg⟩⟩
  · simpa only [zero_add] using
      variation_add_smul (zero_in_ball H δ).1 (hV _ (ha' n)) d⁻¹
  · exact Passage.compact_jets (hA.smul (contDiff_const (c := d⁻¹))) hk ha'

end Submission.Obl.Clifford__prescribedLocalStep
