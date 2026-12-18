import Submission.Obl.Clifford__stripUniformJets.Angular

/-! # Derivatives of a smooth quotient across the axis

Maximize the square of each coordinate partial on a segment from the axis.
The derivative towards the axis is nonpositive there, so the product rule
bounds the partial by a derivative of the numerator of one higher order.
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
open CliffordAngular.Angular CliffordTriangle.Triangle
open CliffordStripTrials (Low)
open CliffordStationary (mass)
open CliffordPolynomial (lift)
open CliffordPolynomial (embed)
variable {c M l : ℝ} {ι : Type}

namespace Divide
open Words CollarMax
variable {n : ℕ} {B : ℝ} {F : Profile}

def proj (p : Point) : Plane := (p.1 1,p.1 0)
def line (w : Plane) (t : ℝ) : Point := w.1 • space 1 + (t*w.2) • space 0
def sect (w : Plane) := line w 1

theorem proj_sm : ContDiff ℝ ∞ proj := by unfold proj; fun_prop
theorem sect_sm : ContDiff ℝ ∞ sect := by unfold sect line; fun_prop

theorem proj_line (w : Plane) (t : ℝ) : proj (line w t) = (w.1,t*w.2) := by
  simp [proj,line,space,axis]

theorem line_sm (w : Plane) : ContDiff ℝ ∞ (line w) := by unfold line; fun_prop

theorem increasing (w : Plane) (t : ℝ) (hs : t ∈ Icc (0:ℝ) 1)
    (hf : ContDiffAt ℝ ∞ F (line w t))
    (hm : IsMaxOn (fun x => F (line w x)^2) (Icc (0:ℝ) 1) t) :
    0 ≤ F (line w t) * ((line w t).1 0 * dir (space 0) F (line w t)) := by
  have h : HasDerivAt (line w) (w.2 • space 0) t := by
    have hl := (((hasDerivAt_id' t).mul_const w.2).smul_const (space 0)).const_add
      (w.1 • space 1)
    rw [one_mul] at hl
    exact hl
  have hd := ((hf.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t h).pow 2
  have ht : 0 - t ∈ posTangentConeAt (Icc (0:ℝ) 1) t :=
    sub_mem_posTangentConeAt_of_segment_subset
      ((convex_Icc (0:ℝ) 1).segment_subset hs (left_mem_Icc.mpr zero_le_one))
  have he := hm.isLocalMaxOn.hasFDerivWithinAt_nonpos hd.hasFDerivAt.hasFDerivWithinAt ht
  change (0-t)*(↑(2:ℕ)*(F (line w t))^(2-1)*(fderiv ℝ F (line w t) (w.2 • space 0))) ≤ 0 at he
  rw [map_smul,smul_eq_mul] at he
  have hc : (line w t).1 0 = t*w.2 := congrArg Prod.snd (proj_line w t)
  rw [hc,dir]
  norm_num at he
  linarith

theorem compare {x y b : ℝ} (hb : 1 ≤ b) (hh : 0 ≤ x*y) : |x| ≤ |y + b*x| := by
  apply sq_le_sq.mp
  have ht : x^2 ≤ x * (y + b*x) := by
    nlinarith [mul_le_mul_of_nonneg_right hb (sq_nonneg x)]
  nlinarith only [ht,sq_nonneg (x-(y+b*x))]

theorem line_bound (w : Plane) (hf : ContDiff ℝ ∞ F)
    (hb : ∀ t ∈ Icc (0:ℝ) 1, Bound (n+1) (times 0 1 F) (line w t) B) :
    Bound n F (sect w) B := by
  intro v hv
  let V := partials F v
  have hh : ContDiff ℝ ∞ V :=
    contDiff_iff_contDiffAt.mpr fun _ => smooth_word hf.contDiffAt v
  obtain ⟨t,ht,hm⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr (zero_le_one' ℝ))
    (((hh.continuous.comp (line_sm w).continuous).pow 2).continuousOn)
  have hi := increasing w t ht hh.contDiffAt hm
  have h1 : |V (sect w)| ≤ |V (line w t)| := sq_le_sq.mp (hm (right_mem_Icc.mpr zero_le_one))
  obtain ⟨b,hl,he⟩ := product_word (p := line w t)
    (Eventually.of_forall fun _ => hf.contDiffAt) 0 le_rfl v
  have h2 : |partials (dir (space 0) (times 0 1 F)) v (line w t)| ≤ B :=
    (hb t ht).derivative (some 0) EventuallyEq.rfl v hv
  rw [he.eq_of_nhds] at h2
  change |1 * (line w t).1 0 * dir (space 0) V (line w t) + b * V (line w t)| ≤ B at h2
  rw [one_mul] at h2
  exact h1.trans ((compare hl hi).trans h2)

theorem divide {w : ι → Plane} {g f : ι → Function2}
    (hf : ∀ i, ContDiff ℝ ∞ (f i)) (hz : ∀ i y, y.2 * f i y = g i y)
    (hw : ∀ i, ‖w i‖ ≤ 1)
    (hb : JB (n+1) (fun a : ι × Icc (0:ℝ) 1 => ((w a.1).1,a.2.val * (w a.1).2))
      (fun a => g a.1)) : JB n w f := by
  let T := Icc (0:ℝ) 1
  let q := fun a : ι × T => line (w a.1) a.2.val
  have hp : JB (n+1) q (fun _ => proj) := by
    let z := fun a : ι × T => (w a.1,a.2.val)
    have he : ∃ C : ℝ, ∀ a, ‖z a‖ ≤ C := by
      refine ⟨1,fun a => ?_⟩
      rw [Prod.norm_def,max_le_iff,Real.norm_eq_abs,abs_of_nonneg a.2.property.1]
      exact ⟨hw _,a.2.property.2⟩
    have hq := (JB.ident (n+1) he).post (u := fun a : Plane × ℝ => line a.1 a.2)
      (by unfold line; fun_prop)
    exact (JB.ident _ hq.val).post proj_sm
  have hg : JB (n+1) q (fun a => times 0 1 (f a.1 ∘ proj)) := by
    have hu : JB (n+1) q (fun a => g a.1 ∘ proj) := by
      apply hp.thenJ
      simp only [q,proj_line]
      exact hb
    apply hu.congr
    intro a
    refine Eventually.of_forall fun p => ?_
    change g a.1 (proj p) = 1 * p.1 0 * f a.1 (proj p)
    rw [one_mul,← hz]
    rfl
  obtain ⟨C,_,hc⟩ := hg.together
  have hF : JB n (fun i => sect (w i)) (fun i => f i ∘ proj) := by
    refine ⟨fun i => ((hf i).comp proj_sm).contDiffAt,fun j hj => ⟨6^j*C,fun i => ?_⟩⟩
    apply to_jets ((hf i).comp proj_sm).contDiffAt _ hj
    apply line_bound (w i) ((hf i).comp proj_sm)
    intro t ht
    exact of_jets (hg.sm (i,⟨t,ht⟩)) (fun k hk => hc k hk (i,⟨t,ht⟩))
  have hs : JB n w (fun _ => sect) := (JB.ident n ⟨1,hw⟩).post sect_sm
  exact (hs.thenJ hF).congr fun i => Eventually.of_forall fun p => by
    simp [sect,proj_line]

end Divide

namespace Sol

theorem contracted (s : Sol c M) {p : Plane} (hp : p ∈ Tri) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    Phys s.G (p.1,t * time s.A p) := by
  let w := (p.1,t * time s.A p)
  have hy : s.Y w ∈ Tri := by
    have hr : (s.Y w).1 = p.1 := s.first w
    have hh : time s.A (p.1,(s.Y w).2) = t * time s.A p := s.timeY w
    have hm := time_mono s.data p.1
    have hl : time s.A (p.1,-p.1) ≤ time s.A p := hm.monotone (abs_le.mp hp.1).1
    have hu : time s.A p ≤ time s.A (p.1,p.1) := hm.monotone (abs_le.mp hp.1).2
    have h0 : time s.A (p.1,0) = 0 := by simp [time]
    have h1 : 0 ≤ p.1 := (abs_nonneg _).trans hp.1
    have h2 : time s.A (p.1,-p.1) ≤ 0 :=
      (hm.monotone (neg_nonpos.mpr h1)).trans h0.le
    have h3 : 0 ≤ time s.A (p.1,p.1) := h0.ge.trans (hm.monotone h1)
    refine ⟨?_,hr.trans_le hp.2⟩
    rw [hr,abs_le]
    constructor
    · apply hm.le_iff_le.mp
      rw [hh]
      exact (show time s.A (p.1,-p.1) ≤ t * time s.A (p.1,-p.1) by
        nlinarith [ht.2]).trans (mul_le_mul_of_nonneg_left hl ht.1)
    · apply hm.le_iff_le.mp
      rw [hh]
      exact (mul_le_mul_of_nonneg_left hu ht.1).trans (mul_le_of_le_one_left h3 ht.2)
  have he := s.phys hy
  rwa [s.right] at he

theorem after_division (M : ℝ) (hc : 0 < c) (n : ℕ) :
    ∃ N : ℕ, ∀ {ι : Type} (s : ι → Sol c M) (p : ι → Plane) (f : ι → Function2),
      (∀ i, Large N (s i)) → (∀ i, p i ∈ Tri) → (∀ i, ContDiff ℝ ∞ (f i)) →
      (∀ i w, w.2 * f i w = (s i).G w) → JB n (fun i => chart (s i).A (p i)) f := by
  obtain ⟨N,hN⟩ := high M hc (n+1)
  refine ⟨N,fun {ι} s p f hk hp hf he => ?_⟩
  let J := ι × Icc (0:ℝ) 1
  let w := fun a : J => ((p a.1).1,a.2.val * time (s a.1).A (p a.1))
  have hy : ∀ a : J, Phys (s a.1).G (w a) :=
    fun a => (s a.1).contracted (hp a.1) a.2.property
  have hh := hN (fun a : J => s a.1) w (fun a => hk a.1) hy
  exact Divide.divide (g := fun i : ι => (s i).G) (w := fun i => chart (s i).A (p i))
    hf he (fun i => norm_phys ((s i).phys (hp i))) hh
end Sol
end Submission.Obl.Clifford__stripUniformJets
