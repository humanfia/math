-- Adapted from this LOT tree, o093/x0334-offer-o063 at 94d8b5d, Submission/Obl/Piccirillo__matchCollaredSolidTori/AngularWindow.lean.
import Submission.Obl.Piccirillo__matchProductTubesLocally.MarkedLift
import Submission.Obl.Piccirillo__concordanceOfTorusHomotopy.CyclicLift
import Submission.Lib.GermLocalization

/-! Projecting a compactly supported motion in the meridional cover through an
angular chart with a cut that varies over the longitude and radius. -/

noncomputable section

namespace Submission.Obl.Piccirillo__matchProductTubesLocally

open Set Function Metric Topology Filter
open Submission.Lib.ChartMotion (transport_compact_support)
open Submission.Lib.GermLocalization (squeeze_into_ball)
open Submission.Obl.Piccirillo__concordanceOfTorusHomotopy.CyclicLift (direction direction_exp)

variable {A : Type*} [MetricSpace A]

def longRadius : C(LogSpace A,A × ℝ) :=
  ContinuousMap.fst.prodMk (ContinuousMap.fst.comp ContinuousMap.snd)

private def angleDiff (w : C(A × ℝ,ℝ)) : C(LogSpace A,ℝ) :=
  (ContinuousMap.snd.comp ContinuousMap.snd) - w.comp longRadius

def angularWindow (w : C(A × ℝ,ℝ)) : Set (LogSpace A) :=
  {p | |angleDiff w p| < Real.pi}

private theorem window_open (w : C(A × ℝ,ℝ)) : IsOpen (angularWindow w) :=
  isOpen_lt (angleDiff w).continuous.abs continuous_const

private theorem normalExp_properties : Continuous (normalExp (A:=A)) ∧ IsOpenMap (normalExp (A:=A)) := by
  let P := (Homeomorph.refl A).prodCongr Complex.equivRealProdCLM.toHomeomorph.symm
  have he : normalExp = (Prod.map (id : A → A) Complex.exp) ∘ P := by
    funext p
    refine Prod.ext rfl (congrArg Complex.exp ?_)
    change Complex.mk p.2.1 p.2.2 = Complex.equivRealProdCLM.symm p.2
    rw [Complex.equivRealProdCLM_symm_apply]
    exact (Complex.re_add_im (Complex.mk p.2.1 p.2.2)).symm
  rw [he]
  exact ⟨(continuous_id.prodMap Complex.continuous_exp).comp P.continuous,
    (IsOpenMap.id.prodMap Complex.isOpenMap_exp).comp P.isOpenMap⟩

theorem normalExp_open : IsOpenMap (normalExp (A := A)) := normalExp_properties.2

theorem mem_zero_window (p : LogSpace A) :
    p ∈ angularWindow (ContinuousMap.const _ 0) ↔ |p.2.2| < Real.pi := by
  change |p.2.2-0| < Real.pi ↔ |p.2.2| < Real.pi
  rw [sub_zero]

private theorem window_inj (w : C(A × ℝ,ℝ)) : InjOn normalExp (angularWindow w) := by
  rintro ⟨a,s,v⟩ hp ⟨b,r,u⟩ hq he
  obtain rfl : a = b := congrArg Prod.fst he
  have ez := congrArg Prod.snd he
  change (Complex.mk s v).exp = (Complex.mk r u).exp at ez
  have en := congrArg norm ez
  simp only [Complex.norm_exp] at en
  obtain rfl : s = r := Real.exp_injective en
  have ea := congrArg direction ez
  simp only [direction_exp] at ea
  obtain ⟨n,hn⟩ := Circle.exp_eq_exp.mp ea
  change v = u + n*(2*Real.pi) at hn
  change |v-w (a,s)| < Real.pi at hp
  change |u-w (a,s)| < Real.pi at hq
  rcases abs_lt.mp hp with ⟨vp,vq⟩
  rcases abs_lt.mp hq with ⟨up,uq⟩
  have zero : n = 0 := by
    rcases lt_trichotomy n 0 with h|e|h
    · have h' : (n : ℝ) ≤ -1 := by exact_mod_cast (show n ≤ -1 by omega)
      nlinarith [mul_nonneg (show 0 ≤ -(n:ℝ)-1 by linarith) Real.pi_pos.le]
    · exact e
    · have h' : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
      nlinarith [mul_nonneg (sub_nonneg.mpr h') Real.pi_pos.le]
  subst n
  simp only [Int.cast_zero,zero_mul,add_zero] at hn
  subst v
  rfl

private def windowChart [Nonempty A] (w : C(A × ℝ,ℝ)) : OpenPartialHomeomorph (LogSpace A) (A × ℂ) :=
  OpenPartialHomeomorph.ofContinuousOpenRestrict (window_inj w).toPartialEquiv
    normalExp_properties.1.continuousOn
    (normalExp_properties.2.comp (window_open w).isOpenEmbedding_subtypeVal.isOpenMap) (window_open w)

private def adjustAngle (w : C(A × ℝ,ℝ)) (e : ℝ ≃ₜ ℝ) : LogSpace A ≃ₜ LogSpace A where
  toFun p := (p.1,p.2.1,e (angleDiff w p)+w (longRadius p))
  invFun p := (p.1,p.2.1,e.symm (angleDiff w p)+w (longRadius p))
  left_inv p := by
    change (p.1,p.2.1,e.symm ((e (p.2.2-w (p.1,p.2.1))+w (p.1,p.2.1))-w (p.1,p.2.1))+w (p.1,p.2.1)) = p
    rw [add_sub_cancel_right,e.symm_apply_apply,sub_add_cancel]
  right_inv p := by
    change (p.1,p.2.1,e ((e.symm (p.2.2-w (p.1,p.2.1))+w (p.1,p.2.1))-w (p.1,p.2.1))+w (p.1,p.2.1)) = p
    rw [add_sub_cancel_right,e.apply_symm_apply,sub_add_cancel]
  continuous_toFun := continuous_fst.prodMk (continuous_snd.fst.prodMk
    ((e.continuous.comp (angleDiff w).continuous).add (w.continuous.comp longRadius.continuous)))
  continuous_invFun := continuous_fst.prodMk (continuous_snd.fst.prodMk
    ((e.symm.continuous.comp (angleDiff w).continuous).add (w.continuous.comp longRadius.continuous)))

/-- A compact motion upstairs descends on a compact set whenever its source
and image fit between two continuous angular cuts one turn apart. The support
of the given lift may cross the cuts. -/
theorem descend_in_angular_window [Nonempty A] (f : LogSpace A ≃ₜ LogSpace A) {S K : Set (LogSpace A)}
    (hs : IsCompact S) (fixed : EqOn f id Sᶜ) (hk : IsCompact K) (w : C(A × ℝ,ℝ))
    (fits : K ∪ f '' K ⊆ angularWindow w) :
    ∃ (g : A × ℂ ≃ₜ A × ℂ) (L : Set (A × ℂ)), IsCompact L ∧ EqOn g id Lᶜ ∧
      ∀ p ∈ K, g (normalExp p) = normalExp (f p) := by
  classical
  rcases K.eq_empty_or_nonempty with rfl | hn
  · exact ⟨Homeomorph.refl _,∅,isCompact_empty,fun _ _ => rfl,by simp⟩
  let D := K ∪ f '' K
  have hd : IsCompact D := hk.union (hk.image f.continuous)
  obtain ⟨p,hp,hmax⟩ := hd.exists_isMaxOn (hn.mono subset_union_left) (angleDiff w).continuous.abs.continuousOn
  let r := |angleDiff w p|
  have hr : r < Real.pi := fits hp
  obtain ⟨u,_,_,_,uf,us⟩ := squeeze_into_ball (0:ℝ) (abs_nonneg (angleDiff w p)) hr
    (hs.image (angleDiff w).continuous)
  let j := adjustAngle w u
  have fixD (x : LogSpace A) (hx : x ∈ D) : j x = x := by
    have hzero := uf (mem_closedBall_zero_iff.mpr (hmax hx))
    change u (angleDiff w x) = angleDiff w x at hzero
    change (x.1,x.2.1,u (angleDiff w x)+w (longRadius x)) = x
    rw [hzero]
    exact Prod.ext rfl (Prod.ext rfl (sub_add_cancel ..))
  have jS : j '' S ⊆ angularWindow w := by
    rintro _ ⟨x,hx,rfl⟩
    have h := mem_ball_zero_iff.mp (us (mem_image_of_mem (angleDiff w) hx))
    change |u (angleDiff w x)+w (longRadius x)-w (longRadius x)| < Real.pi
    rwa [add_sub_cancel_right]
  let b := (j.symm.trans f).trans j
  have bf : EqOn b id (j '' S)ᶜ := by
    intro x hx
    have nx : j.symm x ∉ S := fun h => hx ⟨_,h,j.apply_symm_apply x⟩
    change j (f (j.symm x)) = x
    rw [fixed nx,id_eq,j.apply_symm_apply]
  let e := windowChart w
  obtain ⟨g,hg,hout⟩ := transport_compact_support e b (j '' S) (hs.image j.continuous) jS bf
  refine ⟨g,e '' (j '' S),(hs.image j.continuous).image_of_continuousOn (e.continuousOn.mono jS),hout,?_⟩
  intro x hx
  have he := hg x (fits (Or.inl hx))
  have same : b x = f x := by
    change j (f (j.symm x)) = f x
    rw [j.symm_apply_eq.mpr (fixD x (Or.inl hx)).symm,fixD _ (Or.inr (mem_image_of_mem f hx))]
  rw [same] at he
  exact he

/-- An angular cut varying continuously over longitude and radius exists if
the angles above each point of the compact set span less than one turn. -/
theorem exists_window_of_fiber_span {K : Set (LogSpace A)} (hk : IsCompact K)
    (span : ∀ p ∈ K, ∀ q ∈ K, longRadius p = longRadius q → |p.2.2-q.2.2| < 2*Real.pi) :
    ∃ w : C(A × ℝ,ℝ), K ⊆ angularWindow w := by
  let V (x : A × ℝ) := {c : ℝ | ∀ p ∈ K, longRadius p = x → |p.2.2-c| < Real.pi}
  have convex (x : A × ℝ) : Convex ℝ (V x) := by
    apply Set.OrdConnected.convex
    constructor
    intro a ha b hb t ht p hp hx
    have h₁ := abs_lt.mp (ha p hp hx)
    have h₂ := abs_lt.mp (hb p hp hx)
    exact abs_lt.mpr ⟨by linarith [ht.2],by linarith [ht.1]⟩
  have localWindow (x : A × ℝ) : ∃ c, ∀ᶠ y in 𝓝 x, c ∈ V y := by
    let F := K ∩ longRadius ⁻¹' {x}
    have hF : IsCompact F := hk.inter_right (isClosed_singleton.preimage longRadius.continuous)
    have seed : ∃ c, c ∈ V x := by
      rcases F.eq_empty_or_nonempty with hem | hn
      · exact ⟨0,fun p hp hx => (Set.notMem_empty p (hem ▸ (show p ∈ F from ⟨hp,hx⟩))).elim⟩
      obtain ⟨p,hp,low⟩ := hF.exists_isMinOn hn continuous_snd.snd.continuousOn
      obtain ⟨q,hq,high⟩ := hF.exists_isMaxOn hn continuous_snd.snd.continuousOn
      have eqp : longRadius p = x := hp.2
      have eqq : longRadius q = x := hq.2
      have hdiff := (abs_lt.mp (span q hq.1 p hp.1 (eqq.trans eqp.symm))).2
      refine ⟨(p.2.2+q.2.2)/2,fun v hv hx => ?_⟩
      have vl : p.2.2 ≤ v.2.2 := low (show v ∈ F from ⟨hv,hx⟩)
      have vh : v.2.2 ≤ q.2.2 := high (show v ∈ F from ⟨hv,hx⟩)
      exact abs_lt.mpr ⟨by linarith,by linarith⟩
    obtain ⟨c,hc⟩ := seed
    let bad := K ∩ {p : LogSpace A | Real.pi ≤ |p.2.2-c|}
    have hb : IsCompact bad := hk.inter_right
      (isClosed_le continuous_const (continuous_snd.snd.sub continuous_const).abs)
    have xn : x ∉ longRadius '' bad := by
      rintro ⟨p,hp,hx⟩
      exact (not_lt_of_ge hp.2) (hc p hp.1 hx)
    refine ⟨c,?_⟩
    filter_upwards [(hb.image longRadius.continuous).isClosed.isOpen_compl.mem_nhds xn] with y hy
    intro p hp hx
    by_contra! hn
    exact hy ⟨p,⟨hp,hn⟩,hx⟩
  obtain ⟨w,hw⟩ := exists_continuous_forall_mem_convex_of_local_const convex localWindow
  exact ⟨w,fun p hp => hw (longRadius p) p hp rfl⟩

theorem descend_of_fiber_span [Nonempty A] (f : LogSpace A ≃ₜ LogSpace A) {S K : Set (LogSpace A)}
    (hs : IsCompact S) (fixed : EqOn f id Sᶜ) (hk : IsCompact K)
    (span : ∀ p ∈ K ∪ f '' K, ∀ q ∈ K ∪ f '' K,
      longRadius p = longRadius q → |p.2.2-q.2.2| < 2*Real.pi) :
    ∃ (g : A × ℂ ≃ₜ A × ℂ) (L : Set (A × ℂ)), IsCompact L ∧ EqOn g id Lᶜ ∧
      ∀ p ∈ K, g (normalExp p) = normalExp (f p) := by
  obtain ⟨w,hw⟩ := exists_window_of_fiber_span (hk.union (hk.image f.continuous)) span
  exact descend_in_angular_window f hs fixed hk w hw

end Submission.Obl.Piccirillo__matchProductTubesLocally
