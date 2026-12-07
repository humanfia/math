import Submission.Obl.Surgery__localizedTetrahedronTori.PagePaths

/-! The meridian of the recharted page is homotopic on the entire drilled
body to its ordinary physical circle phase or two-sphere direction. -/

namespace Submission.Obl.Surgery__localizedTetrahedronTori
namespace PhysicalNormals

open Submission.Lib.TetrahedronIntegral LinkedSpines PageRadial PageHeights PageLimits CoreSpheres
open PageRetraction DrilledPages NormedSpace Filter Metric
open scoped ContDiff Topology

noncomputable section

def orientation (i : Fin 4) : ℝ := if i = 2 then -1 else 1

def original (i : Fin 4) (j : Fin 3) (x : E) : E :=
  long (orientation i) (normal (leaf i j).1 (physical i j) x)
def prepared (i : Fin 4) (j : Fin 3) (x : E) : E :=
  normal (leaf i j).1 (centers i j) (rechart i x)
def intermediate (i : Fin 4) (j : Fin 3) (t : ℝ) (x : E) : E :=
  mix t (prepared i j x) (original i j x)

private theorem first_sign (i : Fin 4) (z : ℝ) : 0 < orientation i * factor i z := by
  have hh := Real.smoothTransition.nonneg (2*z-1/2)
  have hh' := Real.smoothTransition.le_one (2*z-1/2)
  fin_cases i <;> norm_num [orientation,factor] <;> linarith

private theorem coeff_ne (i : Fin 4) (z : ℝ) {t : ℝ} (ht : t ∈ Set.Icc 0 1) :
    (1-t)*factor i z+t*orientation i ≠ 0 := by
  have ha : orientation i*orientation i = 1 := by unfold orientation; split <;> norm_num
  have hp : 0 < (1-t)*(orientation i*factor i z)+t := by
    rcases ht.1.eq_or_lt with h | h
    · simpa [← h] using first_sign i z
    · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr ht.2) (first_sign i z).le) h
  intro h
  have hh := congrArg (orientation i * ·) h
  rw [mul_zero] at hh
  rw [show orientation i*((1-t)*factor i z+t*orientation i) =
    (1-t)*(orientation i*factor i z)+t*(orientation i*orientation i) by ring,ha,mul_one] at hh
  exact hp.ne' hh

theorem intermediate_ne {i : Fin 4} {j : Fin 3} {t : ℝ} (ht : t ∈ Set.Icc 0 1) {x : E}
    (h : normal (leaf i j).1 (physical i j) x ≠ 0) : intermediate i j t x ≠ 0 := by
  intro he
  have hh (k : Fin 4) := congrArg (fun u : E ↦ u k) he
  have h1 : x 1 = physical i j 1 := by
    have H := hh 1
    simp [intermediate,prepared,original,mix,normal,keep,rechart,centers,long,pt,PiLp.add_apply,PiLp.smul_apply,
      PiLp.sub_apply] at H
    linarith
  have h2 (hb : (leaf i j).1 = false) : x 2 = physical i j 2 := by
    have H := hh 2
    simp [intermediate,prepared,original,mix,normal,keep,rechart,centers,long,pt,hb,PiLp.add_apply,PiLp.smul_apply,
      PiLp.sub_apply] at H
    linarith
  have hc : factor i (x 2)*physical i j 0 = factor i (physical i j 2)*physical i j 0 := by
    cases hb : (leaf i j).1
    · rw [h2 hb]
    · by_cases hi : i.val ≤ 1
      · simp [factor,hi]
      · simp [tunnel_axial hi hb]
  have hz : x 0 = physical i j 0 := by
    have H := hh 0
    simp [intermediate,prepared,original,mix,normal,keep,rechart,centers,long,pt,
      PiLp.add_apply,PiLp.smul_apply,PiLp.sub_apply] at H
    apply sub_eq_zero.mp
    apply (mul_eq_zero.mp (show ((1-t)*factor i (x 2)+t*orientation i)*(x 0-physical i j 0) = 0 by
      rw [← hc] at H
      linarith)).resolve_left (coeff_ne i _ ht)
  apply h
  ext k
  fin_cases k <;> cases hb : (leaf i j).1 <;> simp [normal,keep,pt,PiLp.sub_apply,hb,hz,h1,h2]

theorem intermediate_plane (i : Fin 4) (j : Fin 3) (t : ℝ) (x : E) :
    keep (leaf i j).1 (intermediate i j t x) = intermediate i j t x := by
  change proj (leaf i j).1 (mix t (prepared i j x) (original i j x)) = _
  rw [mix,map_add,map_smul,map_smul]
  have ha : proj (leaf i j).1 (prepared i j x) = prepared i j x := keep_normal .. 
  have hb : proj (leaf i j).1 (original i j x) = original i j x := by
    change keep _ (long _ _) = long _ _
    rw [keep_long,keep_normal]
  rw [ha,hb]
  rfl

def unitAt (i : Fin 4) (j : Fin 3) (t : ℝ) (x : E) : E := NormedSpace.normalize (intermediate i j t x)

theorem unitAt_shell {i : Fin 4} {j : Fin 3} {t : ℝ} (ht : t ∈ Set.Icc 0 1) {x : E}
    (h : normal (leaf i j).1 (physical i j) x ≠ 0) : unitAt i j t x ∈ shell (leaf i j).1 :=
  ⟨by rw [unitAt,NormedSpace.normalize,keep_smul,intermediate_plane],norm_normalize (intermediate_ne ht h)⟩

theorem smooth_unitAt {i : Fin 4} {j : Fin 3} {z : ℝ × E} (ht : z.1 ∈ Set.Icc 0 1)
    (h : normal (leaf i j).1 (physical i j) z.2 ≠ 0) : ContDiffAt ℝ ∞ (unitAt i j).uncurry z := by
  have hu : ContDiff ℝ ∞ (original i j) :=
    (smooth_long _).comp (smooth_normal _ _)
  have hv : ContDiff ℝ ∞ (prepared i j) :=
    (smooth_normal _ _).comp (smooth_rechart i)
  have hi : ContDiff ℝ ∞ (intermediate i j).uncurry :=
    ((contDiff_const.sub contDiff_fst).smul (hv.comp contDiff_snd)).add (contDiff_fst.smul (hu.comp contDiff_snd))
  exact (Submission.Obl.Configuration__existsClutchingPropagator.smooth_normalize (intermediate_ne ht h)).comp z hi.contDiffAt

theorem unitAt_zero (i : Fin 4) (j : Fin 3) (x : E) :
    unitAt i j 0 x = direction (leaf i j).1 (centers i j) (rechart i x) := by
  simp [unitAt,intermediate,mix,prepared,direction]

theorem unitAt_one (i : Fin 4) (j : Fin 3) (x : E) : unitAt i j 1 x = NormedSpace.normalize (original i j x) := by
  simp [unitAt,intermediate,mix]

end
end PhysicalNormals
end Submission.Obl.Surgery__localizedTetrahedronTori
