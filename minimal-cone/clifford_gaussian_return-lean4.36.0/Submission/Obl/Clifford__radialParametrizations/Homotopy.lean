import Submission.Obl.Clifford__radialParametrizations.Ball

/-!
# Flattening zero sets relative to a smaller ball

Contracting the radius to zero connects a defining function to its linear part.
Contracting only the outer annulus instead lets us keep an existing chart near
the center. Stability makes the existence of a chart locally constant.
-/
open CliffordGaussianReturn Filter Set Submission.Lib.CliffordProfile
  Submission.Lib.CliffordLift Submission.Lib.CliffordChart Submission.Lib.CliffordReturn
open scoped ContDiff Topology
set_option autoImplicit false
noncomputable section
namespace Submission.Obl.Clifford__radialParametrizations

structure Flat (r : ℝ) (f : X → ℝ) (F G : X → X) : Prop where
  pair : Pair r F G
  eq : ∀ x ∈ ball r, f x = 0 ↔ F x 4 = 0

variable {F G : X → X} {f : X → ℝ} {r : ℝ}

theorem Flat.restrict (h : Flat 1 f F G) (hr : r ≤ 1) : Flat r f F G := by
  have he : ball r ⊆ ball 1 := fun _ hx => le_trans hx hr
  exact ⟨⟨fun _ hx => h.pair.1 _ (he hx), fun _ hx => h.pair.2 _ (he hx)⟩,
    fun _ hx => h.eq _ (he hx)⟩

theorem Flat.pull {U W : X → X} {g : X → ℝ} (h : Flat r f F G) (hp : Pair r U W)
    (he : ∀ x ∈ ball r, f (U x) = 0 ↔ g x = 0) : Flat r g (F ∘ U) (W ∘ G) :=
  ⟨h.pair.comp hp, fun x hx => (he x hx).symm.trans (h.eq _ (hp.1.mem hx))⟩

def chartAt (s : ℝ) (G₀ : X → X) (f : X → ℝ) :=
  ∃ F G, Flat 1 f F G ∧ EqOn G G₀ (ball s)

theorem chartPull {s : ℝ} {G₀ U W : X → X} {g : X → ℝ}
    (hs : s ≤ 1) (hp : Pair 1 U W) (hi : EqOn U id (ball s))
    (he : ∀ x ∈ ball 1, f (U x) = 0 ↔ g x = 0) :
    chartAt s G₀ f ↔ chartAt s G₀ g := by
  have hsub : ball s ⊆ ball 1 := fun _ hx => le_trans hx hs
  have hw : EqOn W id (ball s) := by
    intro x hx
    have h := hp.1.left (hsub hx)
    rw [hi hx] at h
    exact h
  constructor
  · rintro ⟨F,G,h,hg⟩
    exact ⟨_,_,h.pull hp he,fun x hx =>
      (hw (show G x ∈ ball s from le_trans (h.pair.2.rad (hsub hx)).le hx)).trans (hg hx)⟩
  · rintro ⟨F,G,h,hg⟩
    have he' (x) (hx : x ∈ ball 1) : g (W x) = 0 ↔ f x = 0 := by
      rw [← he _ (hp.2.mem hx), hp.2.left hx]
    exact ⟨_,_,h.pull ⟨hp.2,hp.1⟩ he',fun x hx =>
      (hi (show G x ∈ ball s from le_trans (h.pair.2.rad (hsub hx)).le hx)).trans (hg hx)⟩

def form (b : X → X) (x : X) := dot x (b x)

theorem transport {s : ℝ} {G₀ : X → X} {b : ℝ → X → X}
    (hs : s ≤ 1)
    (hb : ContDiff ℝ ∞ (fun p : ℝ × X => b p.1 p.2))
    (hr : ∀ t ∈ Icc (0:ℝ) 1, Regular (form (b t)) (ball 1))
    (hi : ∀ a t x, x ∈ ball s → b a x = b t x)
    (h0 : chartAt s G₀ (form (b 0))) : chartAt s G₀ (form (b 1)) := by
  refine along (P := fun t => chartAt s G₀ (form (b t))) isPreconnected_Icc
    (left_mem_Icc.mpr zero_le_one) h0 ?_ 1 (right_mem_Icc.mpr zero_le_one)
  intro t ht
  let z (u : ℝ) (x : X) := b u x - b t x
  have hz : ContDiff ℝ ∞ (fun p : ℝ × X => z p.1 p.2) :=
    hb.sub (hb.comp (f := fun p : ℝ × X => (t,p.2)) (by fun_prop))
  have hn (x : X) : Near (𝓝 t) z (fun _ => 0) x :=
    (Near.section (P := z) (t := t) hz x).congr (Eventually.of_forall fun y => (sub_self _).symm)
  obtain ⟨U,W,_,hw⟩ := stable zero_le_one (hr t ht) (fun x _ => hn x)
  filter_upwards [hw.filter_mono nhdsWithin_le_nhds] with u hu
  refine (chartPull hs hu.1 ?_ ?_).symm
  · intro x hx
    exact (hu.2 x (le_trans hx hs)).1 (sub_eq_zero.mpr (hi _ _ x hx))
  · intro x hx
    rw [(hu.2 x hx).2]
    simp [form,z,dsub]

theorem derivQ (x v : X) :
    fderiv ℝ (fun y : X => dot y y) x v = 2 * dot x v := by
  have hd := (dual.hasFDerivAt (x := x)).clm_apply (hasFDerivAt_id x)
  rw [show fderiv ℝ (fun y : X => dot y y) x = _ from hd.fderiv]
  change dot x v + dot v x = _
  rw [comm v x,two_mul]

def shrink (f : X → ℝ) (a : ℝ → ℝ) (x : X) := factor f (a (dot x x) • x)

theorem shrinkSmooth {a : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (ha : ContDiff ℝ ∞ a) :
    ContDiff ℝ ∞ (shrink f a) := by
  exact (factorSmooth hf).comp (f := fun x : X => a (dot x x) • x)
    ((ha.comp dotSmooth).smul contDiff_id)

theorem shrinkEq {a : ℝ → ℝ} (hf : Regular f (ball 1)) (x : X) :
    a (dot x x) * form (shrink f a) x = f (a (dot x x) • x) := by
  rw [← factorEq hf.smooth hf.zero,dot_left]
  rfl

theorem shrinkReg {a : ℝ → ℝ} (hf : Regular f (ball 1))
    (ha : ContDiff ℝ ∞ a) (hp : ∀ q ∈ Icc (0:ℝ) 1, 0 < a q ∧ a q ≤ 1) :
    Regular (form (shrink f a)) (ball 1) := by
  have hs : ContDiff ℝ ∞ (form (shrink f a)) :=
    contDiff_iff_contDiffAt.mpr fun x => cdDot contDiffAt_id (shrinkSmooth hf.smooth ha).contDiffAt
  refine ⟨hs,by simp [form,dot_def],?_⟩
  intro x hx he
  let A := fun y : X => a (dot y y)
  have ha' : ContDiff ℝ ∞ A := ha.comp dotSmooth
  have hp' : 0 < A x ∧ A x ≤ 1 := hp _ ⟨dot_nonneg x,hx⟩
  have hm : A x • x ∈ ball 1 := by
    change dot _ _ ≤ _
    rw [dot_left,dot_right]
    exact le_trans (mul_le_of_le_one_left (mul_nonneg hp'.1.le (dot_nonneg x)) hp'.2)
      (le_trans (mul_le_of_le_one_left (dot_nonneg x) hp'.2) hx)
  have hz : f (A x • x) = 0 := (shrinkEq (a := a) hf x).symm.trans (by rw [he,mul_zero])
  obtain ⟨v,hv,hd⟩ := hf.trans _ hm hz
  rw [dot_left,mul_eq_zero,or_iff_right hp'.1.ne'] at hv
  refine ⟨v,hv,fun h => hd ?_⟩
  have da : fderiv ℝ A x v = 0 := by
    change fderiv ℝ (a ∘ fun y : X => dot y y) x v = 0
    rw [fderiv_comp (g := a) (f := fun y : X => dot y y) x
      (ha.differentiable (by simp) _) (dotSmooth.differentiable (by simp) _),
      ContinuousLinearMap.comp_apply,derivQ,hv,mul_zero,map_zero]
  have dt := (ha'.differentiable (by simp) x).hasFDerivAt
  have d₁ := dt.mul (hs.differentiable (by simp) x).hasFDerivAt
  have d₂ := (hf.smooth.differentiable (by simp) (A x • x)).hasFDerivAt.comp (f := A • id) x
    (dt.smul (hasFDerivAt_id x))
  have heq : A * form (shrink f a) = f ∘ (A • id) := funext (shrinkEq hf)
  rw [heq] at d₁
  have e := DFunLike.congr_fun (d₁.unique d₂) v
  simp only [add_apply,smul_apply,ContinuousLinearMap.smulRight_apply,ContinuousLinearMap.id_apply,
    ContinuousLinearMap.comp_apply,h,he,da,zero_smul,smul_zero,add_zero,map_smul] at e
  exact (smul_eq_zero.mp e.symm).resolve_left hp'.1.ne'


theorem linearReg (hf : Regular f (ball 1)) :
    Regular (form (shrink f (fun _ => 0))) (ball 1) := by
  have he : form (shrink f (fun _ => 0)) = dual (grad f 0) := by
    ext x
    simp only [form,shrink,zero_smul,factor,avgSelf]
    exact comm _ _
  rw [he]
  refine ⟨(dual _).contDiff,map_zero _,fun x _ hx => ?_⟩
  have hz : (0:X) ∈ ball 1 := by simp [ball,dot_def]
  obtain ⟨v,_,hv⟩ := hf.trans 0 hz hf.zero
  rw [grad_dot] at hv
  have hn : grad f 0 ≠ 0 := fun h => hv (by rw [h]; simp [dot_def])
  exact ⟨grad f 0,(comm _ _).trans hx, by
    rw [ContinuousLinearMap.fderiv]; exact mt (dot_eq_zero (grad f 0)).mp hn⟩

theorem contract {s : ℝ} {a : ℝ → ℝ} {G₀ : X → X} (hf : Regular f (ball 1))
    (hs : s ≤ 1) (ha : ContDiff ℝ ∞ a) (hi : ∀ x ∈ ball s, a (dot x x) = 1)
    (hp : a = (fun _ => 0) ∨ ∀ q ∈ Icc (0:ℝ) 1, 0 < a q ∧ a q ≤ 1)
    (h : chartAt s G₀ (form (shrink f a))) : chartAt s G₀ f := by
  let A := fun (t q : ℝ) => (1-t) * a q + t
  let b := fun t => shrink f (A t)
  have h0 : b 0 = shrink f a := by simp [b,A]
  have h1 : form (b 1) = f := by
    funext x
    simp [form,b,shrink,A,factorEq hf.smooth hf.zero]
  rw [← h1]
  apply transport (b := b) hs
  · apply (factorSmooth hf.smooth).comp (f := fun p : ℝ × X => A p.1 (dot p.2 p.2) • p.2)
    unfold A dot
    fun_prop
  · intro t ht
    by_cases he : t = 0 ∧ a = (fun _ => 0)
    · rw [he.1,h0,he.2]; exact linearReg hf
    apply shrinkReg hf (by unfold A; fun_prop)
    intro q hq
    dsimp [A]
    rcases hp with hp|hp
    · rw [hp,mul_zero,zero_add]
      exact ⟨lt_of_le_of_ne ht.1 (fun h' => he ⟨h'.symm,hp⟩),ht.2⟩
    · have hq' := hp q hq
      constructor
      · rcases lt_or_eq_of_le ht.2 with hlt|rfl
        · exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr hlt) hq'.1) ht.1
        · simp
      · linarith [mul_le_of_le_one_right (sub_nonneg.mpr ht.2) hq'.2]
  · intro u t x hx
    simp [b,shrink,A,hi x hx]
  · rwa [h0]

def rescale (a : ℝ → ℝ) (F : X → X) (x : X) :=
  (a (dot x x))⁻¹ • F (a (dot x x) • x)

theorem sqscale {n : ℕ} (a : ℝ) (x : E (Fin n)) : dot (a • x) (a • x) = a^2 * dot x x := by
  rw [dot_left,dot_right,sq,mul_assoc]

theorem rescaleHalf {a : ℝ → ℝ} (h : Half r F G) (ha : ContDiff ℝ ∞ a)
    (hp : ∀ x ∈ ball 1, 0 < a (dot x x) ∧ a (dot x x) • x ∈ ball r) :
    Half 1 (rescale a F) (rescale a G) := by
  intro x hx
  let A := fun y : X => a (dot y y)
  have hc : ContDiff ℝ ∞ A := ha.comp dotSmooth
  have hd : ContDiff ℝ ∞ (fun y => A y • y) := hc.smul contDiff_id
  filter_upwards [hd.continuous.continuousAt.eventually (h _ (hp x hx).2),
    hc.continuous.continuousAt.eventually_ne (hp x hx).1.ne'] with y hy hn
  change ContDiffAt ℝ ∞ F (A y • y) ∧ dot (F (A y • y)) (F (A y • y)) =
    dot (A y • y) (A y • y) ∧ G (F (A y • y)) = A y • y at hy
  have hr : dot (rescale a F y) (rescale a F y) = dot y y := by
    change dot ((A y)⁻¹ • F (A y • y)) ((A y)⁻¹ • F (A y • y)) = _
    rw [sqscale,hy.2.1,sqscale,← mul_assoc,← mul_pow,inv_mul_cancel₀ hn,one_pow,one_mul]
  refine ⟨(hc.contDiffAt.inv hn).smul (hy.1.comp (f := fun z => A z • z) y hd.contDiffAt),
    hr,?_⟩
  rw [rescale,hr]
  change (A y)⁻¹ • G (A y • (A y)⁻¹ • F (A y • y)) = y
  rw [smul_inv_smul₀ hn,hy.2.2,inv_smul_smul₀ hn]


theorem extendChart {s : ℝ} (hs : 0 < s) (hsr : s < r) (hr : r ≤ 1)
    (hf : Regular f (ball 1)) (h : Flat r f F G) : chartAt s G f := by
  let b : ContDiffBump (0:ℝ) := ⟨s,r,hs,hsr⟩
  let a := fun q : ℝ => r + (1-r)*b q
  have ha : ContDiff ℝ ∞ a := contDiff_const.add (contDiff_const.mul b.contDiff)
  have hi (x : X) (hx : x ∈ ball s) : a (dot x x) = 1 := by
    have he : b (dot x x) = 1 := b.one_of_mem_closedBall (by
      rw [Metric.mem_closedBall,Real.dist_eq,sub_zero,abs_of_nonneg (dot_nonneg x)]
      exact hx)
    simp [a,he]
  have hp (q : ℝ) (_ : q ∈ Icc (0:ℝ) 1) : 0 < a q ∧ a q ≤ 1 := by
    dsimp [a]
    exact ⟨add_pos_of_pos_of_nonneg (hs.trans hsr) (mul_nonneg (sub_nonneg.mpr hr) b.nonneg),
      by linarith [mul_le_of_le_one_right (sub_nonneg.mpr hr) (b.le_one (x := q))]⟩
  have hm (x) (hx : x ∈ ball 1) : 0 < a (dot x x) ∧ a (dot x x) • x ∈ ball r := by
    obtain ⟨h1,h2⟩ := hp _ ⟨dot_nonneg x,hx⟩
    refine ⟨h1,?_⟩
    change dot _ _ ≤ r
    rw [sqscale]
    have h3 : a (dot x x) ^ 2 ≤ a (dot x x) := pow_le_of_le_one h1.le h2 (by decide)
    by_cases hq : dot x x ≤ r
    · exact (mul_le_of_le_one_left (dot_nonneg x) (h3.trans h2)).trans hq
    · have he : b (dot x x) = 0 := b.zero_of_le_dist (by
        rw [Real.dist_eq,sub_zero,abs_of_nonneg (dot_nonneg x)]
        exact le_of_not_ge hq)
      exact (mul_le_of_le_one_right (sq_nonneg _) hx).trans (h3.trans (by simp [a,he]))
  refine contract hf (hsr.le.trans hr) ha hi (.inr hp) ⟨_,_,
    ⟨⟨rescaleHalf h.pair.1 ha hm,rescaleHalf h.pair.2 ha hm⟩,?_⟩,?_⟩
  · intro x hx
    have hn := (hm x hx).1.ne'
    have e := (h.eq _ (hm x hx).2)
    rw [← shrinkEq hf, mul_eq_zero,or_iff_right hn] at e
    rw [e,rescale,Pi.smul_apply,smul_eq_mul,mul_eq_zero,or_iff_right (inv_ne_zero hn)]
  · intro x hx
    simp [rescale,hi x hx]

theorem initialChart (hf : Regular f (ball 1)) (h : ∀ x : X, fderiv ℝ f 0 x = 0 ↔ x 4 = 0) :
    ∃ F G, Flat 1 f F G := by
  have h0 : Flat 1 (form (shrink f (fun _ => 0))) id id := by
    refine ⟨Pair.refl _,fun x _ => ?_⟩
    simpa [form,shrink,factor,avgSelf,grad_dot] using h x
  have hc := contract (s := -1) (G₀ := id) (a := fun _ => 0) hf (by norm_num) contDiff_const
    (fun x hx => by
      change dot x x ≤ -1 at hx
      linarith [dot_nonneg x]) (.inl rfl) ⟨_,_,h0,fun _ _ => rfl⟩
  obtain ⟨F,G,h',_⟩ := hc
  exact ⟨F,G,h'⟩

end Submission.Obl.Clifford__radialParametrizations
