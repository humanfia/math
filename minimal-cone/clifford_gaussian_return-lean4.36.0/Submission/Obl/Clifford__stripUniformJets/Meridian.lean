import Submission.Obl.Clifford__stripUniformJets.Scale

/-! # Uniform regularity at a meridian

Represent each angular point with coordinates 1 and 3 equal to zero.
The Gram determinant controls the spatial gradient at positive radius.
At the tip the slope identity gives the bound directly.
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
open CliffordAngular.BlockGraph CliffordAngular
open CliffordJacobi (rescale rescale_snd)
open Submission.Obl.Clifford__gaussianGeometryLimit (lift_rescale)
open CliffordJets (radius normalize radius_smooth normalize_smooth lift_embed)

namespace Sol
variable (s : Sol c M) {p w : Plane} {B : ℝ}

def mid (w : Plane) : X :=
  ![√((w.1-w.2^2+s.G w)/2),0,√((w.1-w.2^2-s.G w)/2),0,w.2]

theorem spare (w : Plane) : s.mid w 1 = 0 ∧ s.mid w 3 = 0 := ⟨rfl,rfl⟩

theorem mid_eq (hw : Phys s.G w) :
    coordinates (s.mid w) = w ∧ bX (s.mid w) = s.G w := by
  have hu : 0 ≤ (w.1-w.2^2+s.G w)/2 := by linarith [(abs_le.mp hw.2).1]
  have hv : 0 ≤ (w.1-w.2^2-s.G w)/2 := by linarith [(abs_le.mp hw.2).2]
  have h₁ : (s.mid w 0)^2 = _ := Real.sq_sqrt hu
  have h₂ : (s.mid w 2)^2 = _ := Real.sq_sqrt hv
  have h₃ : s.mid w 4 = w.2 := rfl
  refine ⟨Prod.ext ?_ rfl,?_⟩ <;>
    simp only [coordinates,Mode.radius,normX,bX,h₁,h₂,h₃,(s.spare w).1,(s.spare w).2] <;> ring

theorem mid_mem (hw : Phys s.G w) : embed (s.mid w) ∈ unitSection ∧ s.H (embed (s.mid w)) = 0 := by
  obtain ⟨ha,hb⟩ := s.mid_eq hw
  have hr : dot (s.mid w) (s.mid w) = w.1 := congrArg Prod.fst ha
  refine ⟨⟨sub_nonneg.mpr (hr.trans_le hw.1),?_⟩,?_⟩
  · simp [embed]
  · rw [H,lift_embed,surface,ha,hb,sub_self]

theorem gram_lb (hp : p ∈ Tri) (hc : 0 < c) :
    p.1*c ≤ dt (time s.A) p ^ 2 *
      gram (dt s.G (chart s.A p)) p.1 (time s.A p) (s.G (chart s.A p)) := by
  rw [gram_eq s.data s.he s.sg p.1 p.2]
  have hr := (abs_nonneg _).trans hp.1
  have hq : 0 ≤ p.1^2-p.2^2 := sub_nonneg.mpr (by
    simpa using pow_le_pow_left₀ (abs_nonneg _) hp.1 2)
  have hu := s.upper p hp
  have he : c ≤ 1 - (p.2 * s.A p ^ 2)^2 := by
    rw [← sq_abs (p.2 * s.A p^2),abs_mul,abs_of_nonneg (sq_nonneg (s.A p))]
    have ht := mul_nonneg (abs_nonneg p.2) (sq_nonneg (s.A p))
    nlinarith [mul_le_of_le_one_right ht (hu.trans (by linarith))]
  refine le_trans (le_mul_of_one_le_left (mul_nonneg hr hc.le)
    (show 1 ≤ 1+p.1*s.A p^2 from le_add_of_nonneg_right (mul_nonneg hr (sq_nonneg _)))) ?_
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact (mul_le_mul_of_nonneg_left he hr).trans (le_add_of_nonneg_left (mul_nonneg hq (sq_nonneg _)))

theorem gradient_lb (hw : Phys s.G w) (hc : 0 < c) (hb : dt (time s.A) (s.Y w) ≤ B) :
    let g := gx s.H (embed (s.mid w))
    c ≤ B^2 * dot g g := by
  let g := gx s.H (embed (s.mid w))
  obtain ⟨ha,hb'⟩ := s.mid_eq hw
  have hr : Mode.radius (s.mid w) = w.1 := congrArg Prod.fst ha
  have ht : s.mid w 4 = w.2 := rfl
  have hg := fields s.sg (s.mid w)
  dsimp only at hg
  rw [ha,hr,hb',ht] at hg
  let d := dt (time s.A) (s.Y w)
  have hd : 0 < d := s.data.slope _
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hd.le hb 2) (dot_nonneg g))
  have hp := s.pre hw
  have hr' : 0 ≤ w.1 := by linarith [hw.2,abs_nonneg (s.G w),sq_nonneg w.2]
  rcases hr'.eq_or_lt with hx|hx
  · have ht' : w.2 = 0 := by nlinarith [hw.2,abs_nonneg (s.G w)]
    have hq : s.G w = 0 := by
      apply abs_eq_zero.mp; apply le_antisymm _ (abs_nonneg _)
      linarith [hw.2,sq_nonneg w.2]
    have hs := slope_eq s.data s.he s.sg (s.Y w).1 (s.Y w).2
    rw [Prod.mk.eta,s.right,s.first,← hx] at hs
    have hd' : dt s.G w * d = 1 := by simpa [d] using hs
    have he : dot g g = (dt s.G w)^2 := by
      have h := hg.1
      rw [← hx,ht',hq,square] at h
      simpa [g,H,jet] using h
    have hu := s.upper _ hp
    have hc' : c ≤ 1 := by linarith [mul_nonneg (abs_nonneg (s.Y w).2) (sq_nonneg (s.A (s.Y w)))]
    rw [he,mul_comm,← mul_pow,hd']
    simpa using hc'
  · have hl := s.gram_lb hp hc
    rw [s.right,s.first,show time s.A (s.Y w) = w.2 from congrArg Prod.snd (s.right w)] at hl
    have he : w.1 * dot g g - dot (s.mid w) g ^ 2 =
        gram (dt s.G w) w.1 w.2 (s.G w) := hg.2
    rw [← he] at hl
    apply le_of_mul_le_mul_left _ hx
    rw [mul_left_comm w.1]
    exact hl.trans (mul_le_mul_of_nonneg_left (sub_le_self _ (sq_nonneg _)) (sq_nonneg _))

theorem normal (M : ℝ) (hc : 0 < c) :
    ∃ η : ℝ, 0 < η ∧ ∀ s : Sol c M, ∀ w, Phys s.G w →
      ∃ i : Fin 5, i ≠ 1 ∧ i ≠ 3 ∧ η ≤ |gx s.H (embed (s.mid w)) i| := by
  obtain ⟨B,hB,hb⟩ := slope_bound c M
  have hB' : 0 < B := by linarith
  let η := √(c/(B^2*5))
  have he : 0 < η := by unfold η; positivity
  refine ⟨η,he,fun s w hw => ?_⟩
  let x := s.mid w
  let g := gx s.H (embed x)
  have h : ∃ i, η ≤ |g i| := by
    by_contra! hn
    have ht : dot g g < 5*η^2 := by
      calc
        _ < ∑ _i : Fin 5, η^2 := by
          rw [dot_def]
          refine Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun j _ => ?_
          rw [← pow_two,← sq_abs]
          exact pow_lt_pow_left₀ (hn j) (abs_nonneg _) (by decide)
        _ = _ := by simp
    have hv : B^2 * (5*η^2) = c := by
      rw [show η^2 = c/(B^2*5) by exact Real.sq_sqrt (by positivity)]
      field_simp
    have hl := s.gradient_lb hw hc (hb _ _ (s.pre hw))
    exact (hl.trans_lt (mul_lt_mul_of_pos_left ht (by positivity))).ne hv.symm
  obtain ⟨i,hi⟩ := h
  have hn : g i ≠ 0 := abs_pos.mp (he.trans_le hi)
  have hg : g = vector x (speed (jet s.G (coordinates x)) (Mode.radius x) (x 4) (bX x))
      (dt s.G (coordinates x)) :=
    (SectionPDE.section_fields (smooth s.sg) x).1.trans (field_eq s.sg x)
  rw [hg] at hn
  refine ⟨i,?_,?_,hi⟩ <;> rintro rfl <;>
    simp [vector,Mode.refl_apply,Mode.topVec,x,s.spare w] at hn
end Sol
end Submission.Obl.Clifford__stripUniformJets
