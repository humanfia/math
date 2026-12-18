import Submission.Obl.Clifford__triangleKernelEnergy.Amplitude

/-! # Kernel displacements are null vectors for the triangle energy -/

open Submission.Lib.CliffordAngular.Angular
open Submission.Lib.CliffordWindow
open Submission.Lib.CliffordTriangle.Cylinder hiding strip
open Submission.Lib.CliffordTriangle.Triangle
open Submission.Lib.CliffordEnergy (Point)
open Submission.Obl.Clifford__triangleKernelEnergy.Euler (bend)
open Filter
open scoped ContDiff Topology
set_option autoImplicit false
noncomputable section
namespace Submission.Obl.Clifford__triangleKernelEnergy.Motion

variable {A D V F : ℝ × ℝ → ℝ} {p : Point}

def lat (A F : Function2) : Path ℝ := fun s x => x.2 * bend A F s x
def blk (A F : Function2) : Path ℝ := fun s x => x.2 * (1-bend A F s x * bend A F s x)

theorem bend_smooth (ha : Data A) (hf : ContDiff ℝ ∞ F) : Smooth (bend A F) := by
  intro p hp
  have hb := (shape_smooth ha _ _ hp.1.1).comp ((0:ℝ),p) (f := Prod.snd) contDiffAt_snd
  have hv := (Euler.var_smooth hf hp).comp ((0:ℝ),p) (f := Prod.snd) contDiffAt_snd
  exact hb.add (contDiffAt_fst.mul hv)

theorem bend_eq (ha : Data A) (hf : ContDiff ℝ ∞ F) (hp : p ∈ strip) (s : ℝ) :
    residual (lat A F) (blk A F) s p = op 0 p.1 p.2 (jet (bend A F s) p) := by
  have h : ContDiffAt ℝ ∞ (bend A F s) p :=
    (shape_smooth ha _ _ hp.1.1).add (contDiffAt_const.smul (Euler.var_smooth hf hp))
  have hm : ContDiffAt ℝ ∞ (fun q => 1-bend A F s q * bend A F s q) p :=
    contDiffAt_const.sub (h.mul h)
  unfold residual lat blk
  rw [jet_prod contDiffAt_snd h,jet_prod contDiffAt_snd hm,jet_diff,jet_prod h h,jet_snd]
  rfl

theorem bend_d (A F : Function2) (p : Point) :
    HasDerivAt (fun s => bend A F s p) (variation F p) 0 := by
  simpa only [bend,Pi.add_apply,Pi.smul_apply,smul_eq_mul,one_mul] using
    ((hasDerivAt_id' (0:ℝ)).mul_const (variation F p)).const_add (shape A p)

theorem move_d (η : Function2) {g : ℝ × ℝ → ℝ} (hg : ContDiffAt ℝ ∞ g p) :
    HasDerivAt (fun s => g (move η s p)) (dt g p * η p) 0 := by
  have hs : HasDerivAt (fun s => shift η s p) (η p) 0 := by
    simpa only [one_mul,shift] using
      ((hasDerivAt_id' (0:ℝ)).mul_const (η p)).const_add p.2
  have hh := (Euler.dZ (hg.differentiableAt (by simp)))
  have he : shift η 0 p = p.2 := by simp [shift]
  rw [← he] at hh
  have h := hh.comp (0:ℝ) hs
  rw [he] at h
  exact h

theorem lat_contact (ha : Data A) (hv : ContDiff ℝ ∞ V) :
    Contact (lat A (amplitude A V)) (pull (velocity A V) (held A)) := by
  have hb := bend_smooth ha (amp_regular ha hv)
  refine ⟨fun p hp => contDiffAt_snd.snd.mul (hb p hp),
    pull_smooth (vel_regular ha hv) (held_smooth ha),fun p _ => ?_,fun p hp => ?_⟩
  · simp [lat,bend,pull,held,T]
  exact ⟨_,(bend_d A (amplitude A V) p).const_mul p.2,
    (move_d (velocity A V) (T_smooth ha _ _ hp.1.1)).congr_deriv
      (first_component ha V hp).symm⟩

theorem blk_contact (ha : Data A) (hd : ContDiff ℝ ∞ D) (hv : ContDiff ℝ ∞ V)
    (he : ∀ r z, D (r,z) = r*z*V (r,z)) :
    Contact (blk A (amplitude A V)) (pull (velocity A V) (shifted A D)) := by
  have hb := bend_smooth ha (amp_regular ha hv)
  refine ⟨fun p hp => contDiffAt_snd.snd.mul
    (contDiffAt_const.sub ((hb p hp).mul (hb p hp))),
    pull_smooth (vel_regular ha hv) (shifted_smooth ha hd),fun p _ => ?_,fun p hp => ?_⟩
  · simp [blk,bend,pull,shifted,Q]
  have hdv := bend_d A (amplitude A V) p
  have hq := move_d (velocity A V) (q_smooth ha hp.1.1)
  have hu := move_d (velocity A V) (hd.contDiffAt (x := p))
  have hh := hq.fun_add ((hasDerivAt_id' (0:ℝ)).fun_mul (hu.div_const p.1))
  refine ⟨_,(((hdv.fun_mul hdv).const_sub 1).const_mul p.2),hh.congr_deriv ?_⟩
  simp only [move_zero,bend,zero_smul,add_zero,zero_mul,one_mul]
  linear_combination -(second_component ha he hp)

theorem equation_variation (ha : Data A) (he : Equation 0 A)
    (hd : ContDiff ℝ ∞ D) (hv : ContDiff ℝ ∞ V)
    (h : ∀ r z, D (r,z) = r*z*V (r,z)) (hp : p ∈ strip)
    (hs : deriv (fixedOp 0 A D p.1 p.2) 0 = 0) :
    HasDerivAt (fun s => op 0 p.1 p.2 (jet (bend A (amplitude A V) s) p)) 0 0 := by
  have hc := (lat_contact ha hv).residuals (blk_contact ha hd hv h)
  obtain ⟨a,hl,hr⟩ := hc.speed p hp
  rw [hr.unique (pull_zero ha he hd (vel_regular ha hv) hp hs)] at hl
  simp_rw [bend_eq ha (amp_regular ha hv) hp] at hl
  exact hl

theorem triangleKernelEnergy (A : Function2) (ha : Data A) (he : Equation 0 A)
    (D : Function2) (hd : ContDiff ℝ ∞ D) (ho : ∀ r z, D (r,-z) = -D (r,z))
    (h0 : ∀ z, D (0,z) = 0)
    (hs : ∀ r z, 0 < r → r ≤ 1 → |z| ≤ 1 → deriv (fixedOp 0 A D r z) 0 = 0) :
    ∃ F : Function2, ContDiff ℝ ∞ F ∧ (∀ r z, F (r,-z) = F (r,z)) ∧
      (∀ Y : Function2, ContDiff ℝ ∞ Y → (∀ r z, Y (r,-z) = Y (r,z)) →
        energy A (F + Y) = energy A Y) ∧
      ((∀ x ∈ strip, F x = 0) → ∀ r z, 0 < r → r ≤ 1 → |z| ≤ 1 → D (r,z) = 0) := by
  obtain ⟨V,hv,hvo,h⟩ := divide_both hd ho h0
  refine ⟨amplitude A V,amp_regular ha hv,amp_even ha hvo,
    fun Y hy _ => Euler.energy_null ha he (amp_regular ha hv) ?_ hy,detect ha hd h⟩
  intro p hp
  exact equation_variation ha he hd hv h hp
    (hs p.1 p.2 hp.1.1 hp.1.2.le (abs_le.mpr ⟨hp.2.1.le,hp.2.2.le⟩))

end Submission.Obl.Clifford__triangleKernelEnergy.Motion
