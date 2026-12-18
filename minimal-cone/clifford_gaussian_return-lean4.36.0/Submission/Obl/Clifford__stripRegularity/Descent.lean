import Submission.Lib.CliffordEven.Square
import Submission.Lib.CliffordStripTrials

/-! Smooth extension from normalized triples, and independence of the Low
conditions from the chosen even extension. -/
open Set Filter
open scoped ContDiff Topology
open Submission.Lib.CliffordAngular.Angular
open Submission.Lib.CliffordTriangle.Triangle hiding domain
open Submission.Lib.CliffordStripTrials
open Submission.Lib.CliffordEven.Seeley (evenFactorization)
set_option autoImplicit false
noncomputable section
namespace Submission.Obl.Clifford__stripRegularity

def S (t : ℝ × ℝ × ℝ) : ℝ := t.1^2 + t.2.1^2 + t.2.2^2

namespace Descent

abbrev Triple := ℝ × ℝ × ℝ

def pull (A : Function2) (t : Triple) :=
  A ((t.1^2 + t.2.1^2) / S t, (t.1^2 - t.2.1^2) / S t)

def normalize (t : Triple) : Triple :=
  (t.1 / √(S t), t.2.1 / √(S t), t.2.2 / √(S t))

theorem norm_one {t : Triple} (h : 0 < S t) : S (normalize t) = 1 := by
  change (t.1 / √(S t))^2 + (t.2.1 / √(S t))^2 + (t.2.2 / √(S t))^2 = 1
  rw [div_pow,div_pow,div_pow,Real.sq_sqrt h.le,← add_div,← add_div]
  exact div_self h.ne'

variable {A B : Function2}

theorem pull_normalize {t : Triple} (h : 0 < S t) : pull A (normalize t) = pull A t := by
  rw [pull,pull,norm_one h]
  simp only [normalize,div_one,div_pow,Real.sq_sqrt h.le,add_div,sub_div]

def cut (A : Function2) (t : Triple) := Real.smoothTransition (2 * S t - 1) * pull A t

theorem cut_smooth (h : ∀ p, S p = 1 → ContDiffAt ℝ ∞ (pull A) p) :
    ContDiff ℝ ∞ (cut A) := by
  have hs : ContDiff ℝ ∞ S := by unfold S; fun_prop
  apply contDiff_iff_contDiffAt.mpr
  intro p
  by_cases hp : 0 < S p
  · have hn : ContDiffAt ℝ ∞ normalize p := by
      have hr := hs.contDiffAt.sqrt hp.ne'
      have hz := (Real.sqrt_pos.mpr hp).ne'
      exact (contDiffAt_fst.div hr hz).prodMk
        ((contDiffAt_snd.fst.div hr hz).prodMk (contDiffAt_snd.snd.div hr hz))
    have hu : ContDiffAt ℝ ∞ (pull A) p := by
      apply ((h _ (norm_one hp)).comp p hn).congr_of_eventuallyEq
      filter_upwards [hs.continuous.continuousAt.eventually (lt_mem_nhds hp)]
        with t ht using (pull_normalize ht).symm
    exact (Real.smoothTransition.contDiffAt.comp p
      ((contDiffAt_const.mul hs.contDiffAt).sub contDiffAt_const)).mul hu
  · apply (contDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq
    filter_upwards [hs.continuous.continuousAt.eventually
      (gt_mem_nhds (show S p < 1/2 by linarith))] with t ht
    rw [cut, Real.smoothTransition.zero_of_nonpos (by linarith),zero_mul]

theorem factor (h : ContDiff ℝ ∞ (cut A)) :
    ∃ W : Triple → ℝ, ContDiff ℝ ∞ W ∧
      ∀ x y z : ℝ, cut A (x,y,z) = W (z^2,x^2,y^2) := by
  obtain ⟨U,hu,eu⟩ := evenFactorization _ h (by intros; simp [cut,pull,S])
  let f (p : Triple) := (U (p.2.2,p.1,p.2.1) + U (p.2.2,-p.1,p.2.1))/2
  have hf : ContDiff ℝ ∞ f := by unfold f; fun_prop
  obtain ⟨V,hv,ev⟩ := evenFactorization _ hf (by intros; simp [f,add_comm])
  have e (x y z : ℝ) : cut A (x,y,z) = V (y^2,z,x^2) := by
    rw [← ev y z (x^2)]
    dsimp only [f]
    rw [← eu x y z,← eu x (-y) z]
    simp only [cut,pull,S,neg_sq]
    ring
  let g (p : Triple) := (V (p.2.2,p.1,p.2.1) + V (p.2.2,-p.1,p.2.1))/2
  have hg : ContDiff ℝ ∞ g := by unfold g; fun_prop
  obtain ⟨W,hw,ew⟩ := evenFactorization _ hg (by intros; simp [g,add_comm])
  refine ⟨W,hw,fun x y z => ?_⟩
  rw [← ew z (x^2) (y^2)]
  dsimp only [g]
  rw [← e x y z,← e x y (-z)]
  simp only [cut,pull,S,neg_sq]
  ring

theorem extension (h : ∀ p, S p = 1 → ContDiffAt ℝ ∞ (pull A) p) :
    ∃ B : Function2, ContDiff ℝ ∞ B ∧ EqOn B A domain := by
  obtain ⟨W,hw,e⟩ := factor (cut_smooth h)
  refine ⟨fun p => W (1-p.1,(p.1+p.2)/2,(p.1-p.2)/2), by fun_prop, ?_⟩
  rintro ⟨r,q⟩ ⟨h1,h2⟩
  change |q| ≤ r at h1
  change r ≤ 1 at h2
  let x := √((r+q)/2)
  let y := √((r-q)/2)
  let z := √(1-r)
  have hx : x^2 = (r+q)/2 := Real.sq_sqrt (by linarith [abs_le.mp h1])
  have hy : y^2 = (r-q)/2 := Real.sq_sqrt (by linarith [abs_le.mp h1])
  have hz : z^2 = 1-r := Real.sq_sqrt (by linarith)
  have hs : S (x,y,z) = 1 := by simp only [S,hx,hy,hz]; ring
  have he := e x y z
  simp only [cut,pull,hs,hx,hy,hz,div_one] at he
  rw [Real.smoothTransition.one_of_one_le (by norm_num),one_mul,
    show (r+q)/2+(r-q)/2=r by ring,show (r+q)/2-(r-q)/2=q by ring] at he
  exact he.symm

theorem domain_unique : UniqueDiffOn ℝ domain := by
  apply uniqueDiffOn_convex
  · rintro ⟨x,y⟩ ⟨h,h'⟩ ⟨u,v⟩ ⟨k,k'⟩ a b ha hb hab
    change |y| ≤ x at h
    change |v| ≤ u at k
    change x ≤ 1 at h'
    change u ≤ 1 at k'
    change |a*y+b*v| ≤ a*x+b*u ∧ a*x+b*u ≤ 1
    constructor
    · refine (abs_add_le ..).trans ?_
      rw [abs_mul,abs_mul,abs_of_nonneg ha,abs_of_nonneg hb]
      exact add_le_add (mul_le_mul_of_nonneg_left h ha) (mul_le_mul_of_nonneg_left k hb)
    · nlinarith
  · refine ⟨(1/2,0),mem_interior_iff_mem_nhds.mpr ?_⟩
    filter_upwards [((continuous_snd.abs.continuousAt).eventually_lt
      continuous_fst.continuousAt (by norm_num : |(0:ℝ)| < 1/2)),
      continuous_fst.continuousAt.eventually (gt_mem_nhds (show (1:ℝ)/2 < 1 by norm_num))]
      with t ht ht' using ⟨ht.le,ht'.le⟩

theorem deriv_congr {U : Set (ℝ × ℝ)} (hU : UniqueDiffOn ℝ U) (he : EqOn B A U)
    (ha : ∀ p ∈ U, DifferentiableAt ℝ A p) (hb : ∀ p ∈ U, DifferentiableAt ℝ B p) :
    EqOn (fderiv ℝ B) (fderiv ℝ A) U := by
  intro p hp
  rw [← (hb p hp).fderivWithin (hU p hp), ← (ha p hp).fderivWithin (hU p hp)]
  exact fderivWithin_congr he (he hp)

def strip : Set (ℝ × ℝ) := Ioc 0 1 ×ˢ Icc (-1) 1

theorem strip_unique : UniqueDiffOn ℝ strip :=
  (uniqueDiffOn_Ioc 0 1).prod (uniqueDiffOn_Icc (by norm_num))

theorem shape_eq (he : EqOn B A domain) : EqOn (shape B) (shape A) strip := by
  rintro ⟨r,z⟩ ⟨⟨hr,hr'⟩,hz⟩
  change 0 < r at hr
  change r ≤ 1 at hr'
  have hp : (r,r*z) ∈ domain := by
    refine ⟨?_,hr'⟩
    change |r*z| ≤ r
    rw [abs_mul,abs_of_pos hr]
    exact mul_le_of_le_one_right hr.le (abs_le.mpr hz)
  rw [shape,shape,he hp]

theorem shape_cd (ha : ContDiff ℝ 3 A) (p : ℝ × ℝ) (hp : p ∈ strip) :
    ContDiffAt ℝ 2 (shape A) p := by
  have hr : 0 < p.1 := hp.1.1
  exact (contDiffAt_fst.sqrt hr.ne').mul
    ((ha.of_le (by decide : (2 : WithTop ENat) ≤ 3)).contDiffAt.comp
      (f := fun t : ℝ × ℝ => (t.1,t.1*t.2)) p
      (contDiffAt_fst.prodMk (contDiffAt_fst.mul contDiffAt_snd)))

theorem eq_jet (ha : ContDiff ℝ 3 A) (hb : ContDiff ℝ 3 B) (he : EqOn B A domain) :
    EqOn (jet (shape B)) (jet (shape A)) strip := by
  have hd := deriv_congr strip_unique (shape_eq he)
    (fun p hp => (shape_cd ha p hp).differentiableAt (by decide))
    (fun p hp => (shape_cd hb p hp).differentiableAt (by decide))
  have hh (v : ℝ × ℝ) := deriv_congr (A := fun t => fderiv ℝ (shape A) t v)
    (B := fun t => fderiv ℝ (shape B) t v) strip_unique (fun p hp => DFunLike.congr_fun (hd hp) v)
    (fun p hp => (((shape_cd ha p hp).fderiv_right (m := 1) le_rfl).clm_apply
      contDiffAt_const).differentiableAt one_ne_zero)
    (fun p hp => (((shape_cd hb p hp).fderiv_right (m := 1) le_rfl).clm_apply
      contDiffAt_const).differentiableAt one_ne_zero)
  intro p hp
  have er : fderiv ℝ (dr (shape B)) p = fderiv ℝ (dr (shape A)) p := hh (1,0) hp
  have et : fderiv ℝ (dt (shape B)) p = fderiv ℝ (dt (shape A)) p := hh (0,1) hp
  simp only [jet,dr,dt,shape_eq he hp,hd hp,er,et]

theorem transfer {c M l : ℝ} (ha : Low c M l A) (hb : ContDiff ℝ 3 B)
    (he : EqOn B A domain) (hs : ∀ r q : ℝ, B (r,-q) = B (r,q)) :
    Low c M l B := by
  have ht : EqOn (time B) (time A) domain := by
    intro p hp
    rw [time,time,he hp]
  have hj := eq_jet ha.regular hb he
  refine ⟨hb, ⟨hs, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · intro p hp
    rw [he hp]
    exact ha.margins.lower p hp
  · have h1 : ContDiff ℝ 3 (time A) := contDiff_snd.mul ha.regular
    have h2 : ContDiff ℝ 3 (time B) := contDiff_snd.mul hb
    have h3 := deriv_congr domain_unique ht
      (fun p _ => h1.differentiable (by decide) p)
      (fun p _ => h2.differentiable (by decide) p)
    intro p hp
    rw [dt,h3 hp]
    exact ha.margins.slope p hp
  · intro p hp
    rw [he hp]
    exact ha.margins.upper p hp
  · intro r z hr hr' hz
    have hd := hj (show (r,z) ∈ strip from ⟨⟨hr,hr'⟩,abs_le.mp hz⟩)
    have h0 : shape B (r,z) = shape A (r,z) := congrArg Jet.y hd
    have h1 : dr (shape B) (r,z) = dr (shape A) (r,z) := congrArg Jet.a hd
    have h2 : dt (shape B) (r,z) = dt (shape A) (r,z) := congrArg Jet.b hd
    rw [h0,h1,h2]
    exact ha.margins.window r z hr hr' hz
  · intro j hj' p hp
    have h : (j : WithTop ENat) ≤ 3 := by exact_mod_cast hj'
    have ej : iteratedFDeriv ℝ j B p = iteratedFDeriv ℝ j A p := by
      rw [← iteratedFDerivWithin_eq_iteratedFDeriv domain_unique (hb.of_le h).contDiffAt hp,
        ← iteratedFDerivWithin_eq_iteratedFDeriv domain_unique (ha.regular.of_le h).contDiffAt hp]
      exact he.iteratedFDerivWithin j hp
    rw [ej]
    exact ha.bounds j hj' p hp
  · intro r z hr hr' hz
    rw [hj (show (r,z) ∈ strip from ⟨⟨hr,hr'⟩,abs_le.mp hz⟩)]
    exact ha.equation r z hr hr' hz

end Descent

theorem smooth_replacement {c M l : ℝ} {A : Function2} (ha : Low c M l A)
    (h : ∀ p : ℝ × ℝ × ℝ, S p = 1 → ContDiffAt ℝ ∞
      (fun t : ℝ × ℝ × ℝ => A ((t.1^2+t.2.1^2)/S t, (t.1^2-t.2.1^2)/S t)) p) :
    ∃ B : Function2, EqOn B A domain ∧ ContDiff ℝ ∞ B ∧ Low c M l B := by
  obtain ⟨U,hu,he⟩ := Descent.extension (A := A) h
  let B (p : ℝ × ℝ) := (U p + U (p.1,-p.2))/2
  have hb : ContDiff ℝ ∞ B := by unfold B; unfold Function2 at U; fun_prop
  have eq : EqOn B A domain := by
    rintro ⟨r,q⟩ hp
    have hm : (r,-q) ∈ domain := ⟨by simpa using hp.1,hp.2⟩
    dsimp only [B]
    rw [he hp,he hm,ha.margins.even]
    ring
  exact ⟨B,eq,hb,Descent.transfer ha (hb.of_le (by simp)) eq
    (fun r q => by simp [B,add_comm])⟩

end Submission.Obl.Clifford__stripRegularity
