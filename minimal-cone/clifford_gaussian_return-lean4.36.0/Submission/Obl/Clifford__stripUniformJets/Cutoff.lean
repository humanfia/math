import Submission.Obl.Clifford__stripUniformJets.Energy

/-! # A polynomial cutoff at the degenerate face

The term D s F³ uses the inward drift at s = 0. After the substitution
R² = F² + s and u = F/R, compactness first gives D at u = 1 and then gives
a multiple of s⁴ that controls the remaining error.
-/

open CliffordGaussianReturn Filter Set
open scoped Topology ContDiff
open Submission.Lib Submission.Lib.CliffordProfile Submission.Lib.CliffordGauge
open Submission.Lib.CliffordSamples (Word partials basis coord)
open Submission.Lib.CliffordJacobi (space timeDir dir dir_dir)
open Submission.Lib.CliffordRim Submission.Lib.CliffordRimJets Submission.Lib.CliffordCollarForm
open Submission.Obl.Clifford__collarJetBounds
set_option autoImplicit false
noncomputable section
namespace Submission.Obl.Clifford__stripUniformJets

namespace Bernstein
open CollarMax
variable {p : Point} {F : Profile} {A : Form} {b D : ℝ}

def barrier (D : ℝ) (F : Profile) : Profile :=
  (fun y => F y ^ 5) + D • (height * (fun y => F y ^ 3))

theorem barrier_sm (D : ℝ) (hf : ContDiffAt ℝ ∞ F p) : ContDiffAt ℝ ∞ (barrier D F) p :=
  (hf.pow 5).add (contDiffAt_const.smul (contDiffAt_snd.mul (hf.pow 3)))

theorem dir_pow (hf : ContDiffAt ℝ ∞ F p) (j : ℕ) (v : Point) :
    dir v (fun y => F y ^ j) p = j * F p ^ (j-1) * dir v F p := by
  unfold dir
  rw [((hf.differentiableAt (by simp)).hasFDerivAt.pow j).fderiv]
  rw [nsmul_eq_mul]; rfl

theorem op_pow (hf : ContDiffAt ℝ ∞ F p) (j : ℕ) :
    op A b (fun y => F y ^ (j+2)) p =
      ((j:ℝ)+2)*F p^(j+1)*op A b F p + ((j:ℝ)+2)*((j:ℝ)+1)*F p^j*gradSq A F p := by
  induction j with
  | zero =>
    rw [op_sq hf]
    push_cast
    ring
  | succ j ih =>
    have he : (fun y => F y ^ (j.succ+2)) = F * (fun y => F y ^ (j+2)) := by
      ext y
      exact pow_succ' (F y) (j+2)
    have hc : cross A F (fun y => F y ^ (j+2)) p =
        2*((j:ℝ)+2)*F p^(j+1)*gradSq A F p := by
      simp only [cross,gradSq,quad,dir_pow hf,Finset.mul_sum]
      refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
      push_cast
      ring
    rw [he,op_mul hf (hf.pow _),ih,hc]
    push_cast
    ring

def opVal (D x s a g c b : ℝ) :=
  5*x^4*a + 20*x^3*g + D*(s*(3*x^2*a + 6*x*g) + x^3*b + 3*x^2*c)

def gradVal (D x s g c t : ℝ) :=
  (5*x^4 + 3*D*s*x^2)^2*g + (5*x^4 + 3*D*s*x^2)*(D*x^3)*c + (D*x^3)^2*t

theorem op_barrier (hf : ContDiffAt ℝ ∞ F p) :
    op A b (barrier D F) p =
      opVal D (F p) p.2 (op A b F p) (gradSq A F p) (cross A height F p) b := by
  have ht : ContDiffAt ℝ ∞ height p := contDiffAt_snd
  have hc : cross A height (fun y => F y ^ 3) p = 3*F p^2*cross A height F p := by
    simp only [cross,dir_pow hf,Finset.mul_sum]
    refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
    norm_num
    ring
  have hm : ContDiffAt ℝ ∞ (height * fun y => F y ^ 3) p := ht.mul (hf.pow 3)
  rw [barrier,op_add_smul (hf.pow 5) hm,op_mul ht (hf.pow _),op_height,hc,
    show (5:ℕ) = 3+2 by rfl,op_pow hf 3,show (3:ℕ) = 1+2 by rfl,op_pow hf 1]
  norm_num [opVal,height]

theorem grad_barrier (hf : ContDiffAt ℝ ∞ F p) :
    gradSq A (barrier D F) p =
      gradVal D (F p) p.2 (gradSq A F p) (cross A height F p) (A none none) := by
  have ht : ContDiffAt ℝ ∞ height p := contDiffAt_snd
  have hm : ContDiffAt ℝ ∞ (height * fun y => F y ^ 3) p := ht.mul (hf.pow 3)
  have hd (v : Point) : dir v (barrier D F) p =
      (5*F p^4 + 3*D*p.2*F p^2)*dir v F p + (D*F p^3)*dir v height p := by
    rw [barrier,CliffordJacobi.dir_add_smul ((hf.pow 5).differentiableAt (by simp))
      (hm.differentiableAt (by simp)),dir_mul ht (hf.pow _),dir_pow hf,dir_pow hf]
    norm_num [height]
    ring
  rw [← grad_height A p]
  simp only [gradVal,gradSq,quad,cross,hd,Finset.mul_sum,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem barrier_apply (D : ℝ) (F : Profile) (p : Point) :
    barrier D F p = F p ^ 5 + D * (p.2 * F p ^ 3) := rfl

theorem eventually_pay {X : Type} [TopologicalSpace X] {T : Set X} (ht : IsCompact T)
    {f g : X → ℝ} (hf : Continuous f) (hg : Continuous g)
    (h : ∀ x ∈ T, 0 < g x ∨ 0 < f x ∧ ∀ y, 0 ≤ g y) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ x ∈ T, 0 ≤ f x + K*g x := by
  suffices ∀ᶠ K in atTop, ∀ x ∈ T, 0 ≤ f x + K*g x from
    ((eventually_ge_atTop 1).and this).exists
  apply RimWeight.all_compact ht
  intro x hx
  have ht := (hf.tendsto x).comp (tendsto_snd (f := (atTop : Filter ℝ)))
  have hs := (hg.tendsto x).comp (tendsto_snd (f := (atTop : Filter ℝ)))
  rcases h x hx with h|h
  · have hl := tendsto_fst.atTop_mul_pos h hs
    filter_upwards [ht.eventually (lt_mem_nhds (sub_one_lt (f x))),
      hl.eventually_ge_atTop (1-f x)] with y h₁ h₂
    change f x - 1 < f y.2 at h₁
    change 1 - f x ≤ y.1 * g y.2 at h₂
    linarith
  · filter_upwards [ht.eventually (lt_mem_nhds h.1),tendsto_fst.eventually_ge_atTop 0]
      with y h₁ h₂ using add_nonneg (le_of_lt h₁) (mul_nonneg h₂ (h.2 _))

/-- Dividing by the eighth power of R = √(χ²+s) makes the cutoff inequality
a continuous test on compact data, including at R = 0. -/
abbrev Numbers := ℝ × ℝ × ℝ × ℝ × ℝ
def score (C D R u : ℝ) (z : Numbers) :=
  let b := z.1
  let d := z.2.1
  let a := z.2.2.1
  let g := z.2.2.2.1
  let c := z.2.2.2.2
  let v := 1-u^2
  let t := u^5+D*v*u^3
  let j := 5*u^4+3*D*v*u^2
  let l := 5*R*u^4*a + 20*u^3*g + D*(v*(3*R*u^2*a+6*u*g)+u^3*b+3*R*u^2*v*c)
  let h := j^2*g+j*(D*u^3)*R*v*c+(D*u^3)^2*v*d
  2*t*l-14*h-C*R^2*t^2

set_option maxHeartbeats 600000 in
theorem score_eq (hf : ContDiffAt ℝ ∞ F p) (C D K R u d c : ℝ)
    (hx : F p = R*u) (hs : p.2 = R^2*(1-u^2))
    (hc : cross A height F p = p.2 * c) (hd : A none none = p.2 * d) :
    loss A b (barrier D F) p - C*(barrier D F p)^2 + K*p.2^4 =
      R^8 * (score C D R u (b,d,op A b F p,gradSq A F p,c) + K*(1-u^2)^4) := by
  rw [loss,op_barrier hf,grad_barrier hf,barrier_apply,hc,hd,hx,hs]
  simp only [score,opVal,gradVal]
  ring

theorem constants {T : Set Numbers} (ht : IsCompact T) (hb : ∀ z ∈ T, 0 < z.1)
    (C M : ℝ) :
    ∃ D K : ℝ, 1 ≤ D ∧ 1 ≤ K ∧ ∀ R ∈ Icc 0 M, ∀ u ∈ Icc (0:ℝ) 1,
      ∀ z ∈ T, 0 ≤ score C D R u z + K*(1-u^2)^4 := by
  have hc : IsCompact (Icc 0 M ×ˢ T) := isCompact_Icc.prod ht
  let Y := ℝ × Numbers
  obtain ⟨D,hD,h⟩ := eventually_pay hc
    (f := fun x : Y => score C 0 x.1 1 x.2 - 1)
    (g := fun x : Y => 2*x.2.1)
    (by unfold score; fun_prop) (by fun_prop) (fun x hx =>
      Or.inl (mul_pos (by norm_num) (hb _ hx.2)))
  have hc' : IsCompact (Icc 0 M ×ˢ Icc (0:ℝ) 1 ×ˢ T) :=
    isCompact_Icc.prod (isCompact_Icc.prod ht)

  suffices hh : ∀ x ∈ (Icc 0 M ×ˢ Icc (0:ℝ) 1 ×ˢ T), 0 < (1-x.2.1^2)^4 ∨
      0 < score C D x.1 x.2.1 x.2.2 ∧ ∀ y : ℝ × ℝ × Numbers, 0 ≤ (1-y.2.1^2)^4 by
    obtain ⟨K,hK,hk⟩ := eventually_pay hc'
      (f := fun x : ℝ × ℝ × Numbers => score C D x.1 x.2.1 x.2.2)
      (g := fun x : ℝ × ℝ × Numbers => (1-x.2.1^2)^4)
      (by unfold score; fun_prop) (by fun_prop) hh
    exact ⟨D,K,hD,hK,fun R hr u hu z hz => hk (R,u,z) ⟨hr,hu,hz⟩⟩
  rintro ⟨R,u,z⟩ ⟨hr,⟨hl,hu⟩,hz⟩
  change 0 ≤ u at hl
  change u ≤ 1 at hu
  rcases hu.eq_or_lt with rfl|hu
  · right
    refine ⟨?_,fun _ => by positivity⟩
    have hh := h (R,z) ⟨hr,hz⟩
    change 0 < score C D R 1 z
    have he : score C D R 1 z = score C 0 R 1 z + D*(2*z.1) := by
      unfold score
      ring
    rw [he]
    dsimp only at hh
    linarith
  · left
    exact pow_pos (show 0 < 1-u^2 by nlinarith) _

theorem pay {T : Set Numbers} (ht : IsCompact T) (hb : ∀ z ∈ T, 0 < z.1) (C M : ℝ) :
    ∃ D K : ℝ, 1 ≤ D ∧ 1 ≤ K ∧ ∀ {p : Point} {F : Profile} {A : Form} {b d c : ℝ},
      (b,d,op A b F p,gradSq A F p,c) ∈ T →
      ContDiffAt ℝ ∞ F p → 0 ≤ p.2 → 0 < F p → √((F p)^2+p.2) ≤ M →
      cross A height F p = p.2*c → A none none = p.2*d →
      0 ≤ loss A b (barrier D F) p - C*(barrier D F p)^2 + K*p.2^4 := by
  obtain ⟨D,K,hD,hK,h⟩ := constants ht hb C M
  refine ⟨D,K,hD,hK,?_⟩
  intro p F A b d c hz hf hp hx hr hc hd
  let R := √((F p)^2+p.2)
  have hR : 0 < R := by unfold R; positivity
  have he : R^2 = (F p)^2+p.2 := Real.sq_sqrt (by positivity)
  let u := F p/R
  have hu : u ∈ Icc (0:ℝ) 1 := ⟨(div_pos hx hR).le,(div_le_one hR).mpr
    (Real.le_sqrt_of_sq_le (le_add_of_nonneg_right hp))⟩
  have hx' : F p = R*u := (mul_div_cancel₀ _ hR.ne').symm
  have hs : p.2 = R^2*(1-u^2) := by rw [mul_sub,mul_one,← mul_pow,← hx',he]; ring
  rw [score_eq hf C D K R u d c hx' hs hc hd]
  exact mul_nonneg (by positivity) (h R ⟨hR.le,hr⟩ u hu _ hz)

end Bernstein
end Submission.Obl.Clifford__stripUniformJets
