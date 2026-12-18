import Submission.Obl.Clifford__continueProfile.Smooth

-- Adapted from x0007 on o002, 7016b46, Submission/Lib/CliffordContinuation/Detect.lean.
/-! # The signed linearization detects every nontrivial normalized direction

The same first derivative test along a moving zero serves both for loss of
injectivity and for excluding solutions at distance √λ from the origin.
-/
open CliffordGaussianReturn Filter Set
open scoped ContDiff Topology

set_option autoImplicit false
noncomputable section
namespace Submission.Obl.Clifford__continueProfile
open Submission.Lib.CliffordProfile Submission.Lib.CliffordReturn Submission.Lib.CliffordGauge

variable {H V : Profile} {p : Point}

def Moves (H V : Profile) : Prop :=
  ∃ p : Point, 0 ≤ p.2 ∧ p ≠ 0 ∧ H p = 0 ∧ V p ≠ 0

theorem deriv_three {F : (ℝ × ℝ × Point) → ℝ}
    (h : DifferentiableAt ℝ F (0,0,p)) {q : ℝ → Point} (hq : q 0 = p)
    {v : Point} (hd : HasDerivAt q v 0) :
    deriv (fun s : ℝ => F (s^2,s,q s)) 0 =
      deriv (fun s : ℝ => F (0,s,p)) 0 + fderiv ℝ (fun u => F (0,0,u)) p v := by
  have d₁ : HasDerivAt (fun s : ℝ => (s^2,s,q s)) (0,1,v) 0 := by
    have sq : HasDerivAt (fun s : ℝ => s^2) 0 0 := by
      simpa [pow_two] using (hasDerivAt_id' (0:ℝ)).fun_mul (hasDerivAt_id' (0:ℝ))
    exact sq.prodMk ((hasDerivAt_id' (0:ℝ)).prodMk hd)
  have d₂ : HasDerivAt (fun s : ℝ => ((0:ℝ),s,p)) (0,1,0) 0 :=
    (hasDerivAt_const _ _).prodMk ((hasDerivAt_id' _).prodMk (hasDerivAt_const _ _))
  have d₃ := (hasFDerivAt_const (𝕜 := ℝ) (0:ℝ) p).prodMk
      ((hasFDerivAt_const (0:ℝ) p).prodMk (hasFDerivAt_id (𝕜 := ℝ) p))
  have d : HasFDerivAt F (fderiv ℝ F (0,0,p)) ((0:ℝ)^2,0,q 0) := by
    simpa [hq] using h.hasFDerivAt
  have e₁ := (d.comp_hasDerivAt 0 d₁).deriv
  have e₂ := (h.hasFDerivAt.comp_hasDerivAt 0 d₂).deriv
  have e₃ := (h.hasFDerivAt.comp p d₃).fderiv
  change deriv (F ∘ fun s : ℝ => (s^2,s,q s)) 0 =
    deriv (F ∘ fun s : ℝ => (0,s,p)) 0 +
      fderiv ℝ (F ∘ fun u => ((0:ℝ),(0:ℝ),id u)) p v
  rw [e₁,e₂,e₃]
  change _ = _ + fderiv ℝ F (0,0,p) (0,0,v)
  rw [← map_add]
  simp

set_option maxHeartbeats 300000 in
theorem detects_at_zero (h : Admissible H) (hv : Variation V) (hp : p ≠ 0)
    (hd : dot (gx H p) (gx H p) * deriv (fun r : ℝ => equation 0 (H + r • V) p) 0 ≠
      V p * fderiv ℝ (equation 0 H) p (gx H p,0))
    {r : ℝ → ℝ} (hr : ContDiffAt ℝ ∞ r 0) (hr0 : r 0 = 0)
    (he : ∀ᶠ s in 𝓝 (0:ℝ), (H + s • V) (p + r s • (gx H p,0)) = 0) (t : ℝ) :
    deriv (fun s => residual H (0+s^2) t (H+s • V) (p + r s • (gx H p,0))) 0 ≠ 0 := by
  let v : Point := (gx H p,0)
  let q (s : ℝ) := p + r s • v
  have q0 : q 0 = p := by simp [q, hr0]
  have dq : HasDerivAt q (deriv r 0 • v) 0 :=
    ((hr.differentiableAt (by simp)).hasDerivAt.smul_const v).const_add p
  have fH : ContDiffAt ℝ ∞ H p := h.smooth.contDiffAt (isOpen_compl_singleton.mem_nhds hp)
  have fV : ContDiffAt ℝ ∞ V p := hv.1.contDiffAt (isOpen_compl_singleton.mem_nhds hp)
  have dH : HasFDerivAt H (fderiv ℝ H p) (q 0) := by
    rw [q0]; exact (fH.differentiableAt (by simp)).hasFDerivAt
  have dv : DifferentiableAt ℝ V (q 0) := by rw [q0]; exact fV.differentiableAt (by simp)
  have dV := dv.comp 0 dq.differentiableAt
  have hq := (dH.comp_hasDerivAt 0 dq).add ((hasDerivAt_id' (0:ℝ)).fun_mul dV.hasDerivAt)
  have he' : (fun s : ℝ => H (q s) + s * V (q s)) =ᶠ[𝓝 0] (fun _ => 0) := he
  have hh := hq.unique ((hasDerivAt_const (0:ℝ) (0:ℝ)).congr_of_eventuallyEq he')
  change fderiv ℝ H p (deriv r 0 • (gx H p,0)) + (1 * V (q 0) + 0 * _) = 0 at hh
  rw [q0,map_smul,smul_eq_mul,fderiv_dot] at hh
  let F (z : ℝ × ℝ × Point) := residual H z.1 t (H + z.2.1 • V) z.2.2
  have cV : Smooth (fun _ : ℝ × ℝ × Point => V) :=
    fun a u hu => (hv.1.contDiffAt (isOpen_compl_singleton.mem_nhds hu)).comp
      (a,u) contDiffAt_snd
  have c := (smooth_const h).add (cV.smul (f := fun z => z.2.1) (by fun_prop))
  have f := residual_smooth (l := Prod.fst) (t := fun _ => t) (x := ((0:ℝ),(0:ℝ),p)) h c
      (p := fun z => z.2.2) (by fun_prop) hp contDiffAt_fst contDiffAt_const
  have e := deriv_three (F := F) (f.differentiableAt (by simp)) q0 dq
  simp only [zero_add]
  change deriv (fun s => F (s^2,s,q s)) 0 ≠ 0
  intro hz
  rw [hz] at e
  simp only [F, residual_def, sub_self, mul_zero, sub_zero, zero_smul, add_zero, map_smul,
    smul_eq_mul] at e
  apply hd
  change 0 = _ + deriv r 0 * fderiv ℝ (equation 0 H) p (gx H p,0) at e
  simp only [one_mul,zero_mul,add_zero] at hh
  linear_combination -dot (gx H p) (gx H p) * e -
    (fderiv ℝ (equation 0 H) p (gx H p,0)) * hh


variable {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B] [CompleteSpace B]
  {x : B}

/-- A simple scalar test stays simple and has a unique nearby root. -/
theorem simple {F : B × ℝ → ℝ} (hf : ContDiffAt ℝ ∞ F (x,0))
    (hf0 : F (x,0) = 0) (hd : deriv (fun s => F (x,s)) 0 ≠ 0) :
    (∀ᶠ a in 𝓝 x, deriv (fun s => F (a,s)) 0 ≠ 0) ∧
    ∀ᶠ z in 𝓝 (x,(0:ℝ)), F (z.1,0) = 0 → F z = 0 → z.2 = 0 := by
  constructor
  · have hc : ContDiffAt ℝ ∞ (fun a => fderiv ℝ (fun s => F (a,s)) 0) x :=
      ContDiffAt.fderiv (f := fun a s => F (a,s)) (n := ∞) hf contDiffAt_const (by simp)
    exact (hc.clm_apply (contDiffAt_const (c := 1))).continuousAt.eventually_ne hd
  · obtain ⟨g,_,_,_,he⟩ := implicit_scalar hf hd
    have ht : Tendsto (fun z : B × ℝ => (z.1,(0:ℝ))) (𝓝 (x,0)) (𝓝 (x,0)) :=
      (continuous_fst.prodMk continuous_const).continuousAt
    filter_upwards [he, ht.eventually he] with z h₁ h₂ h₃ h₄
    exact (h₁.mp (h₄.trans hf0.symm)).symm.trans (h₂.mp (h₃.trans hf0.symm))

theorem local_test {U W : B → Profile} {l t : B → ℝ}
    (h : Admissible H) (hs : Solves 0 H) (hn : Nondegenerate H)
    (hu : Smooth U) (hw : Smooth W) (hl : ContDiff ℝ ∞ l) (ht : ContDiff ℝ ∞ t)
    (hx : U x = H) (hl0 : l x = 0) (hv : Variation (W x)) (hm : Moves H (W x)) :
    (∀ᶠ a in 𝓝 x, Detected H (l a) (t a) (U a) (W a)) ∧
    ∀ᶠ z : B × ℝ in 𝓝 (x,0), OnPath H (l z.1) (t z.1) (U z.1) →
      OnPath H (l z.1 + z.2^2) (t z.1) (U z.1 + z.2 • W z.1) → z.2 = 0 := by
  have bad : ¬ (∀ p : Point, 0 ≤ p.2 → p ≠ 0 → H p = 0 →
      dot (gx H p) (gx H p) * deriv (fun s : ℝ => equation 0 (H + s • W x) p) 0 =
        W x p * fderiv ℝ (equation 0 H) p (gx H p, 0)) := by
    intro ha
    obtain ⟨p,hp,hp',hz,hv'⟩ := hm
    exact hv' (hn _ hv ha p hp hp' hz)
  push Not at bad
  obtain ⟨p,hp,hp',hz,hd⟩ := bad
  let D (z : B × ℝ) := U z.1 + z.2 • W z.1
  have c : Smooth D := (hu.reparam contDiff_fst).add
    ((hw.reparam contDiff_fst).smul contDiff_snd)
  have d0 (a : B) : D (a,0) = U a := by simp [D]
  have dx := (d0 x).trans hx
  have dg : fderiv ℝ (D (x,0)) p (gx H p,0) ≠ 0 := by
    rw [dx,fderiv_dot]
    exact (h.regular p hp hp' hz).ne'
  obtain ⟨r,hr,cr,er⟩ := follow_zero c hp' (by rw [dx,hz]) dg
  let q (z : B × ℝ) := p + r z • ((gx H p,0) : Point)
  have q0 : q (x,0) = p := by simp [q,hr]
  have cq : ContDiffAt ℝ ∞ q (x,0) := by unfold q; fun_prop
  have eq : ∀ᶠ z in 𝓝 (x,(0:ℝ)), 0 ≤ (q z).2 ∧ q z ≠ 0 ∧ D z (q z) = 0 := by
    filter_upwards [er, cq.continuousAt.eventually_ne (by rw [q0]; exact hp')] with z h₁ h₂
    exact ⟨by simpa [q] using hp, h₂, h₁⟩
  let F (z : B × ℝ) := residual H (l z.1 + z.2^2) (t z.1) (D z) (q z)
  have cf := residual_smooth (l := fun z : B × ℝ => l z.1 + z.2^2)
    (t := fun z => t z.1) h c cq (q0 ▸ hp' : q (x,0) ≠ 0) (by fun_prop) (by fun_prop)
  have hf0 : F (x,0) = 0 := by simp [F,hl0,q0,dx,residual_def,hs p hp hp' hz]
  have df : deriv (fun s => F (x,s)) 0 ≠ 0 := by
    have cv : ContDiffAt ℝ ∞ (fun s => r (x,s)) 0 :=
      cr.comp (f := fun s => (x,s)) _ (by fun_prop)
    have te : Tendsto (fun s => (x,s)) (𝓝 0) (𝓝 (x,(0:ℝ))) :=
      (continuous_const.prodMk continuous_id).continuousAt
    have e := te.eventually er
    simp only [F,D,hx,hl0,q] at e ⊢
    exact detects_at_zero h hv hp' hd cv hr e (t x)
  obtain ⟨de,fe⟩ := simple (F := F) cf hf0 df
  have te : Tendsto (fun z : B × ℝ => (z.1,(0:ℝ))) (𝓝 (x,0)) (𝓝 (x,0)) :=
    (continuous_fst.prodMk continuous_const).continuousAt
  constructor
  · have cq' : ∀ᶠ a in 𝓝 x, ContDiffAt ℝ 1 (fun s => q (a,s)) 0 := by
      have ne : ∀ᶠ z in 𝓝 (x,(0:ℝ)), ContDiffAt ℝ 1 q z :=
        (cq.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)).eventually (by simp)
      filter_upwards [((continuous_id.prodMk (continuous_const (y := (0:ℝ)))).continuousAt
        (x := x)).tendsto.eventually ne] with a ha
      exact ha.comp (f := fun s => (a,s)) _ (by fun_prop)
    obtain ⟨S,hS,T,hT,hst⟩ := mem_nhds_prod_iff.mp eq
    filter_upwards [de,cq',hS] with a ha ca sa
    exact ⟨fun s => q (a,s),ca,Filter.mem_of_superset hT (fun s hs => hst
      (show (a,s) ∈ S ×ˢ T from ⟨sa,hs⟩)),ha⟩
  · filter_upwards [fe,eq,te.eventually eq] with z he he₁ he₂ hu₁ hu₂
    refine he ?_ (hu₂ _ he₁.1 he₁.2.1 he₁.2.2)
    rw [d0] at he₂
    simpa only [F,d0,ne_eq,zero_pow (by decide : 2 ≠ 0),add_zero] using
      hu₁ _ he₂.1 he₂.2.1 he₂.2.2


theorem onPath_start {l : ℝ} (hs : Solves 0 H) : OnPath H l 1 H := by
  intro p hp hp' hz
  simp [residual_def, hs p hp hp' hz]

theorem onPath_zero (t : ℝ) (hs : Solves 0 H) : OnPath H 0 t H := by
  intro p hp hp' hz
  simp [residual_def, hs p hp hp' hz]

variable {A : B → Profile} {K W : Set B}

/-- Uniform exclusion of kernels in a compact family of moving directions. -/
theorem detects_nearby (h : Admissible H) (hs : Solves 0 H) (hn : Nondegenerate H)
    (ha : Smooth A) (hk : IsCompact K) (hw : IsCompact W)
    (hv : ∀ b ∈ W, Variation (A b) ∧ Moves H (A b)) :
    ∀ᶠ e in 𝓝 (0:ℝ), ∀ t ∈ Icc (0:ℝ) 1, ∀ a ∈ K, ∀ b ∈ W,
      Detected H (e^2) t (H + e • A a) (A b) := by
  suffices ∀ᶠ e in 𝓝 (0:ℝ), ∀ z ∈ Icc (0:ℝ) 1 ×ˢ K ×ˢ W,
      Detected H (e^2) z.1 (H + e • A z.2.1) (A z.2.2) by
    filter_upwards [this] with e he t ht a ha' b hb
    exact he (t,a,b) ⟨ht,ha',hb⟩
  apply uniform (isCompact_Icc.prod (hk.prod hw))
  rintro ⟨t,a,b⟩ ⟨_,_,hb⟩
  let P := ℝ × ℝ × B × B
  have u : Smooth (fun z : P => H + z.1 • A z.2.2.1) :=
    (smooth_const h).add ((ha.reparam (f := fun z : P => z.2.2.1) (by fun_prop)).smul
      contDiff_fst)
  have v := ha.reparam (f := fun z : P => z.2.2.2) (by fun_prop)
  exact (local_test (x := ((0:ℝ),t,a,b)) (l := fun z => z.1^2) (t := fun z => z.2.1)
    h hs hn u v (by fun_prop) (by fun_prop) (by simp) (by simp) (hv _ hb).1 (hv _ hb).2).1

/-- For the entire right-hand-side homotopy a solution in a normalized
compact family of moving directions cannot occur at scale √λ. -/
theorem excludes_nearby (h : Admissible H) (hs : Solves 0 H) (hn : Nondegenerate H)
    (ha : Smooth A) (hw : IsCompact W) (hv : ∀ b ∈ W, Variation (A b) ∧ Moves H (A b)) :
    ∀ᶠ e in 𝓝 (0:ℝ), ∀ t ∈ Icc (0:ℝ) 1, ∀ b ∈ W,
      OnPath H (e^2) t (H + e • A b) → e = 0 := by
  suffices ∀ᶠ e in 𝓝 (0:ℝ), ∀ z ∈ Icc (0:ℝ) 1 ×ˢ W,
      OnPath H (e^2) z.1 (H + e • A z.2) → e = 0 by
    filter_upwards [this] with e he t ht b hb
    exact he (t,b) ⟨ht,hb⟩
  apply uniform (isCompact_Icc.prod hw)
  rintro ⟨t,b⟩ ⟨_,hb⟩
  have v := ha.reparam (f := @Prod.snd ℝ B) contDiff_snd
  have ex := (local_test (x := (t,b)) (l := fun _ => 0) (t := Prod.fst)
    h hs hn (smooth_const h) v contDiff_const contDiff_fst rfl rfl (hv _ hb).1 (hv _ hb).2).2
  filter_upwards [(continuous_swap.continuousAt (x := ((0:ℝ),t,b))).tendsto.eventually ex]
    with z hz hu
  apply hz (onPath_zero _ hs)
  simpa only [Prod.swap,zero_add] using hu

end Submission.Obl.Clifford__continueProfile
