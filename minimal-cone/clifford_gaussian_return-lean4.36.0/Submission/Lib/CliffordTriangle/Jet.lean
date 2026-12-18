import Submission.Lib.CliffordTriangle.Cylinder

/-! # Two-jet calculus for changing coordinates of the angular graph -/
open Filter Set CliffordGaussianReturn
open scoped ContDiff Topology
open Submission.Lib.CliffordAngular.Angular
set_option autoImplicit false
noncomputable section
namespace Submission.Lib.CliffordTriangle.Cylinder

variable {f g h : Function2} {z : ℝ × ℝ}

def D (f : Function2) (v z : ℝ × ℝ) := fderiv ℝ f z v

theorem D_split (f : Function2) (v z : ℝ × ℝ) :
    D f v z = v.1 * dr f z + v.2 * dt f z := by
  have hv : v = v.1 • ((1,0) : ℝ × ℝ) + v.2 • ((0,1) : ℝ × ℝ) := by
    simp
  delta D dr dt
  conv_lhs => rw [hv,map_add,map_smul,map_smul]
  rfl

def lin (J : Jet) (v : ℝ × ℝ) := J.a * v.1 + J.b * v.2
def quad (J : Jet) (v : ℝ × ℝ) := J.c * v.1^2 + J.d*v.1*v.2 + J.e*v.2^2

theorem D_lin (f : Function2) (v z : ℝ × ℝ) :
    D f v z = lin (jet f z) v := by
  rw [D_split]
  simp only [lin,jet]
  ring

theorem diff_D (hf : ContDiffAt ℝ ∞ f z) (v : ℝ × ℝ) :
    DifferentiableAt ℝ (D f v) z :=
  ((hf.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)).clm_apply
    (differentiableAt_const v)

theorem D_quad (hf : ContDiffAt ℝ ∞ f z) (v : ℝ × ℝ) :
    D (D f v) v z = quad (jet f z) v := by
  have hr : DifferentiableAt ℝ (dr f) z := diff_D hf (1,0)
  have ht : DifferentiableAt ℝ (dt f) z := diff_D hf (0,1)
  have e : D f v = fun x => v.1 * dr f x + v.2 * dt f x := funext (D_split _ _)
  rw [e]
  have d := ((hr.hasFDerivAt.const_mul v.1).fun_add (ht.hasFDerivAt.const_mul v.2))
  unfold D
  rw [d.fderiv]
  simp only [add_apply, smul_apply,smul_eq_mul]
  change v.1 * D (dr f) v z + v.2 * D (dt f) v z = _
  rw [D_split,D_split]
  simp only [quad,jet]
  ring

theorem jet_ext {P Q : Jet} (hy : P.y = Q.y)
    (hl : ∀ v, lin P v = lin Q v) (hq : ∀ v, quad P v = quad Q v) :
    P = Q := by
  have ha := hl (1,0)
  have hb := hl (0,1)
  have hc := hq (1,0)
  have he := hq (0,1)
  have hd := hq (1,1)
  simp [lin,quad] at ha hb hc hd he
  cases P
  cases Q
  simp only [Jet.mk.injEq]
  exact ⟨hy, ha, hb, hc, by dsimp at *; linarith, he⟩

theorem nearby (hf : ContDiffAt ℝ ∞ f z) :
    ∀ᶠ y in 𝓝 z, DifferentiableAt ℝ f y := by
  filter_upwards [(hf.of_le (m := 1) (by simp)).eventually (by simp)] with y hy
  exact hy.differentiableAt (by simp)


theorem D_comp (hf : DifferentiableAt ℝ f (g z,h z))
    (hg : DifferentiableAt ℝ g z) (hh : DifferentiableAt ℝ h z) (v : ℝ × ℝ) :
    D (fun x => f (g x,h x)) v z = D f (D g v z,D h v z) (g z,h z) := by
  unfold D
  exact congrArg (fun (u : ℝ × ℝ →L[ℝ] ℝ) => u v)
    (hf.hasFDerivAt.comp z (hg.hasFDerivAt.prodMk hh.hasFDerivAt)).fderiv

theorem D2_comp (hf : ContDiffAt ℝ ∞ f (g z,h z))
    (hg : ContDiffAt ℝ ∞ g z) (hh : ContDiffAt ℝ ∞ h z) (v : ℝ × ℝ) :
    let w := (D g v z,D h v z)
    let q := (D (D g v) v z,D (D h v) v z)
    D (D (fun x => f (g x,h x)) v) v z =
      D f q (g z,h z) + D (D f w) w (g z,h z) := by
  intro w q
  have hp := ((hg.differentiableAt (by simp)).hasFDerivAt).prodMk
    ((hh.differentiableAt (by simp)).hasFDerivAt)
  have e : D (fun x => f (g x,h x)) v =ᶠ[𝓝 z]
      fun x => fderiv ℝ f (g x,h x) (D g v x,D h v x) := by
    filter_upwards [nearby hg,nearby hh,hp.continuousAt (nearby hf)] with x hx hy hz
    exact D_comp hz hx hy v
  have df := ((hf.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)).hasFDerivAt
  have dx := (df.comp z hp).clm_apply
    ((diff_D hg v).hasFDerivAt.prodMk (diff_D hh v).hasFDerivAt)
  simp only [Function.comp_def] at dx
  have dy := df.clm_apply (hasFDerivAt_const (𝕜 := ℝ) w (g z,h z))
  change fderiv ℝ _ z v = fderiv ℝ f _ q + fderiv ℝ (D f w) _ w
  rw [e.fderiv_eq, dx.fderiv, show fderiv ℝ (D f w) _ = _ from dy.fderiv]
  simp only [add_apply,ContinuousLinearMap.comp_apply,ContinuousLinearMap.flip_apply,
    ContinuousLinearMap.prod_apply,zero_apply,map_zero, zero_add]
  rfl

def composite (F R S : Jet) : Jet :=
  ⟨F.y, lin F (R.a,S.a), lin F (R.b,S.b),
    lin F (R.c,S.c) + quad F (R.a,S.a),
    lin F (R.d,S.d) + 2*F.c*R.a*R.b + F.d*(R.a*S.b+R.b*S.a) + 2*F.e*S.a*S.b,
    lin F (R.e,S.e) + quad F (R.b,S.b)⟩

theorem jet_comp (hf : ContDiffAt ℝ ∞ f (g z,h z))
    (hg : ContDiffAt ℝ ∞ g z) (hh : ContDiffAt ℝ ∞ h z) :
    jet (fun x => f (g x,h x)) z = composite (jet f (g z,h z)) (jet g z) (jet h z) := by
  have hc : ContDiffAt ℝ ∞ (fun x => f (g x,h x)) z := hf.comp z (hg.prodMk hh)
  refine jet_ext rfl (fun v => ?_) (fun v => ?_)
  · rw [← D_lin,D_comp (hf.differentiableAt (by simp)) (hg.differentiableAt (by simp))
      (hh.differentiableAt (by simp)),D_lin,D_lin,D_lin]
    simp only [composite,lin]
    ring
  · rw [← D_quad hc,D2_comp hf hg hh]
    rw [D_quad hf,D_quad hg,D_quad hh]
    simp only [D_lin,composite,lin,quad]
    ring


theorem jet_fst (z : ℝ × ℝ) : jet Prod.fst z = ⟨z.1,1,0,0,0,0⟩ := by
  delta jet dr dt
  simp [fderiv_fst]

theorem jet_snd (z : ℝ × ℝ) : jet Prod.snd z = ⟨z.2,0,1,0,0,0⟩ := by
  delta jet dr dt
  simp [fderiv_snd]

theorem jet_pair_mul (z : ℝ × ℝ) :
    jet (fun x => x.1 * x.2) z = ⟨z.1*z.2,z.2,z.1,0,2,0⟩ := by
  have hr : dr (fun x => x.1 * x.2) = Prod.snd := by
    ext p
    delta dr
    rw [fderiv_fun_mul differentiableAt_fst differentiableAt_snd]
    simp [fderiv_snd,fderiv_fst]
  have ht : dt (fun x => x.1 * x.2) = Prod.fst := by
    ext p
    delta dt
    rw [fderiv_fun_mul differentiableAt_fst differentiableAt_snd]
    simp [fderiv_snd,fderiv_fst]
  simp only [jet,hr,ht]
  delta dr dt
  norm_num [fderiv_fst,fderiv_snd]

def prod (F G : Jet) : Jet :=
  ⟨F.y*G.y, F.a*G.y+F.y*G.a, F.b*G.y+F.y*G.b,
    F.c*G.y+2*F.a*G.a+F.y*G.c,
    F.d*G.y+2*F.a*G.b+2*F.b*G.a+F.y*G.d,
    F.e*G.y+2*F.b*G.b+F.y*G.e⟩

theorem jet_prod (hf : ContDiffAt ℝ ∞ f z) (hg : ContDiffAt ℝ ∞ g z) :
    jet (fun x => f x * g x) z = prod (jet f z) (jet g z) := by
  have H : ContDiffAt ℝ ∞ (fun x : ℝ × ℝ => x.1*x.2) (f z,g z) :=
    contDiffAt_fst.mul contDiffAt_snd
  have e := jet_comp H hf hg
  rw [jet_pair_mul] at e
  refine e.trans ?_
  simp only [jet,composite,lin,quad,prod,Jet.mk.injEq]
  refine ⟨trivial,?_,?_,?_,?_,?_⟩ <;> ring

theorem jet_congr (he : f =ᶠ[𝓝 z] g) : jet f z = jet g z := by
  have hd (v : ℝ × ℝ) : D f v =ᶠ[𝓝 z] D g v := by
    filter_upwards [he.fderiv (𝕜 := ℝ)] with x hx
    simp only [D,hx]
  have hr : dr f =ᶠ[𝓝 z] dr g := hd (1,0)
  have ht : dt f =ᶠ[𝓝 z] dt g := hd (0,1)
  simp only [jet,he.eq_of_nhds,hr.eq_of_nhds,ht.eq_of_nhds,Jet.mk.injEq]
  have d1 := hr.fderiv_eq (𝕜 := ℝ)
  have d2 := ht.fderiv_eq (𝕜 := ℝ)
  refine ⟨trivial,trivial,trivial,?_,?_,?_⟩
  · exact congrArg (fun w : ℝ × ℝ →L[ℝ] ℝ => w (1,0)) d1
  · exact congrArg₂ (· + ·) (congrArg (fun w : ℝ × ℝ →L[ℝ] ℝ => w (0,1)) d1)
      (congrArg (fun w : ℝ × ℝ →L[ℝ] ℝ => w (1,0)) d2)
  · exact congrArg (fun w : ℝ × ℝ →L[ℝ] ℝ => w (0,1)) d2

def rootCoord (p : ℝ × ℝ) := √p.1

theorem jet_root {a T : ℝ} (ha : 0 < a) :
    jet rootCoord (a^2,T) = ⟨a,1/(2*a),0,-1/(4*a^3),0,0⟩ := by
  have he : (fun x => rootCoord x * rootCoord x) =ᶠ[𝓝 (a^2,T)] Prod.fst := by
    filter_upwards [continuousAt_fst (p := (a^2,T)) (Ioi_mem_nhds (show 0 < a^2 by positivity))]
      with x hx
    exact Real.mul_self_sqrt (le_of_lt (show 0 < x.1 from hx))
  have hd : ContDiffAt ℝ ∞ rootCoord (a^2,T) :=
    contDiffAt_fst.sqrt (by dsimp; positivity)
  have hp := jet_congr he
  rw [jet_prod hd hd,jet_fst] at hp
  have hy : (jet rootCoord (a^2,T)).y = a := Real.sqrt_sq ha.le
  generalize jet rootCoord (a^2,T) = J at hp hy ⊢
  rcases J with ⟨y,b,c,d,e,f⟩
  dsimp only at hy
  subst y
  simp only [prod, Jet.mk.injEq] at hp ⊢
  rcases hp with ⟨_,hb,hc,hd,he,hf⟩
  have hb' : b=1/(2*a) := by rw [eq_div_iff (by positivity)]; linarith
  have hc' : c=0 := by apply (mul_eq_zero.mp (show a*c=0 by linarith)).resolve_left ha.ne'
  subst b c
  refine ⟨trivial,rfl,rfl,?_,?_,?_⟩
  · field_simp at hd ⊢
    linarith
  · apply (mul_eq_zero.mp (show a*e=0 by linarith)).resolve_left ha.ne'
  · apply (mul_eq_zero.mp (show a*f=0 by linarith)).resolve_left ha.ne'


def ac (a : ℝ) : Jet := ⟨a^2,1,0,0,0,0⟩
def tc (a T : ℝ) : Jet := ⟨a*T,T/(2*a),a,-T/(4*a^3),1/a,0⟩

theorem ac_tc (a T : ℝ) (ha : a ≠ 0) (P : Jet) :
    composite (toSection a T P) (ac a) (tc a T) = prod (ac a) P := by
  simp only [ac,tc,toSection,prod,composite,lin,quad,Jet.mk.injEq]
  refine ⟨trivial,?_,?_,?_,?_,?_⟩ <;> field_simp <;> ring

theorem composite_inj (a T : ℝ) (ha : a ≠ 0) :
    Function.Injective (fun U => composite U (ac a) (tc a T)) := by
  rintro ⟨y,b,c,d,e,f⟩ ⟨y',b',c',d',e',f'⟩ h
  dsimp only [composite,ac,tc,lin,quad] at h
  simp only [Jet.mk.injEq] at h
  rcases h with ⟨rfl,hb,hc,hd,he,hf⟩
  have : c = c' := mul_right_cancel₀ ha (by linarith)
  subst c'
  have : b = b' := by linarith
  subst b'
  have : f = f' := mul_right_cancel₀ (pow_ne_zero 2 ha) (by linarith)
  subst f'
  have : e = e' := mul_right_cancel₀ ha (by linarith)
  subst e'
  have : d = d' := by linarith
  subst d'
  rfl

def normal (G : Function2) (x : ℝ × ℝ) := G (x.1,√x.1*x.2) / x.1

theorem normal_smooth {G : Function2} (hG : ContDiff ℝ ∞ G) (hz : 0 < z.1) :
    ContDiffAt ℝ ∞ (normal G) z :=
  (hG.contDiffAt.comp z (contDiffAt_fst.prodMk
    ((contDiffAt_fst.sqrt hz.ne').mul contDiffAt_snd))).div contDiffAt_fst hz.ne'

theorem jet_normal {G : Function2} (hg : ContDiff ℝ ∞ G) {a : ℝ} (ha : 0 < a) (T : ℝ) :
    jet G (a^2,a*T) = toSection a T (jet (normal G) (a^2,T)) := by
  have hz : 0 < (a^2,T).1 := by dsimp; positivity
  have hs : ContDiffAt ℝ ∞ rootCoord (a^2,T) := contDiffAt_fst.sqrt hz.ne'
  have hm : ContDiffAt ℝ ∞ (fun x => rootCoord x * x.2) (a^2,T) :=
    hs.mul contDiffAt_snd
  have e : (fun x : ℝ × ℝ => G (x.1,rootCoord x*x.2)) =ᶠ[𝓝 (a^2,T)]
      fun x => x.1 * normal G x := by
    filter_upwards [continuousAt_fst (p := (a^2,T)) (Ioi_mem_nhds hz)] with x hx
    exact (mul_div_cancel₀ _ (ne_of_gt (show 0 < x.1 from hx))).symm
  have h := jet_congr e
  have ht : jet (fun x => rootCoord x * x.2) (a^2,T) = tc a T := by
    rw [jet_prod hs contDiffAt_snd,jet_root ha,jet_snd]
    simp only [prod,tc,Jet.mk.injEq]
    refine ⟨trivial,?_,?_,?_,?_,?_⟩ <;> ring
  rw [jet_comp hg.contDiffAt contDiffAt_fst hm, jet_fst, ht,
    jet_prod contDiffAt_fst (normal_smooth hg hz),jet_fst] at h
  have hh : rootCoord (a^2,T) = a := Real.sqrt_sq ha.le
  rw [hh] at h
  apply composite_inj a T ha.ne'
  exact h.trans (ac_tc a T ha.ne' _).symm

theorem normal_eq {G : Function2} (hg : ContDiff ℝ ∞ G) (l : ℝ) {a : ℝ}
    (ha : 0 < a) (T : ℝ) :
    value l (jet G (a^2,a*T)) (a^2) (a*T) (G (a^2,a*T)) =
      a^2 * compact l (a^2) T (jet (normal G) (a^2,T)) := by
  change value l (jet G _) _ _ (jet G (a^2,a*T)).y = _
  rw [jet_normal hg ha,section_eq ha.ne']


theorem scaled_test (G : Function2) {a : ℝ} (ha : 0 < a) (T : ℝ) :
    |normal G (a^2,T)| ≤ 1-T^2 ↔ |G (a^2,a*T)| ≤ a^2-(a*T)^2 := by
  have h2 : 0 < a^2 := by positivity
  simp only [normal,Real.sqrt_sq ha.le,abs_div,abs_of_pos h2,div_le_iff₀ h2]
  rw [show (1-T^2)*a^2 = a^2-(a*T)^2 by ring]

theorem center {G : Function2} (hg : ContDiff ℝ ∞ G) (ho : ∀ r, G (r,0) = 0)
    (l : ℝ) : value l (jet G (0,0)) 0 0 (G (0,0)) = 0 := by
  have h : (fun x : ℝ × ℝ => G (x.1,0)) = fun _ => 0 := funext fun x => ho x.1
  have hd := D_comp (f := G) (g := Prod.fst) (h := fun _ => 0) (z := (0,0))
    (hg.differentiable (by simp) _) differentiableAt_fst (differentiableAt_const _) (1,0)
  rw [h] at hd
  simp [D,fderiv_fst] at hd
  have hr : dr G (0,0) = 0 := hd.symm
  delta value speed drift axial
  simp only [jet,laplace,square,quadratic,difference,hr,ho]
  ring

theorem normal_iff {G : Function2} (hg : ContDiff ℝ ∞ G) (ho : ∀ r, G (r,0) = 0)
    (l : ℝ) :
    (∀ r t, r ≤ 1 → |G (r,t)| ≤ r-t^2 → value l (jet G (r,t)) r t (G (r,t)) = 0) ↔
    ∀ r T, 0 < r → r ≤ 1 → |normal G (r,T)| ≤ 1-T^2 →
      compact l r T (jet (normal G) (r,T)) = 0 := by
  constructor
  · intro h r T hr hr1 ht
    obtain ⟨a,ha,rfl⟩ : ∃ a : ℝ, 0 < a ∧ r = a^2 :=
      ⟨√r,Real.sqrt_pos.mpr hr,(Real.sq_sqrt hr.le).symm⟩
    have hz := h _ _ hr1 ((scaled_test G ha T).mp ht)
    rw [normal_eq hg l ha] at hz
    exact (mul_eq_zero.mp hz).resolve_left hr.ne'
  · intro h r t hr1 ht
    by_cases hr : 0 < r
    · obtain ⟨a,ha,rfl⟩ : ∃ a : ℝ, 0 < a ∧ r = a^2 :=
        ⟨√r,Real.sqrt_pos.mpr hr,(Real.sq_sqrt hr.le).symm⟩
      obtain ⟨T,rfl⟩ : ∃ T, t = a*T := ⟨t/a,(mul_div_cancel₀ _ ha.ne').symm⟩
      rw [normal_eq hg l ha,h _ _ hr hr1 ((scaled_test G ha T).mpr ht),mul_zero]
    · have hz := (abs_nonneg _).trans ht
      have e : r = 0 := by nlinarith
      have d : t = 0 := by nlinarith
      subst r t
      exact center hg ho l

end Submission.Lib.CliffordTriangle.Cylinder
