import Submission.Obl.Surgery__stationaryMeridianMoment.Readouts

namespace Submission.Obl.Surgery__stationaryMeridianMoment.PrismFaces

open Submission.Lib.SurgeryVertex Coordinates MeridianForm MeasureTheory Set Filter
open scoped ContDiff Topology
noncomputable section

def input (z : Local 5) : Page := pagePoint (Fin.tail z)

theorem smooth_tail {n : ℕ} : ContDiff ℝ ∞ (Fin.tail : Local (n+1) → Local n) :=
  contDiff_pi.mpr fun i ↦ (projection i.succ).contDiff

theorem smooth_input : ContDiff ℝ ∞ input := smooth_page.comp smooth_tail

def erase (x : Local 4) : Local 4 := ![x 0,x 1,x 2,0]

theorem integral_of_erase (lo hi : Local 4) {f : Local 4 → Target} (hf : ContDiff ℝ ∞ f)
    (he : ∀ x, f x = f (erase x)) : Box.integral lo hi f = 0 := by
  have hz (x : Local 4) : Box.value f x = 0 := by
    let cut (z : Local 4) : Local 3 := fun i ↦ z i.castSucc
    let pad (z : Local 3) : Local 4 := ![z 0,z 1,z 2,0]
    have hcut : ContDiff ℝ ∞ cut := contDiff_pi.mpr fun i ↦ (projection i.castSucc).contDiff
    have hpad : ContDiff ℝ ∞ pad := by
      apply contDiff_pi.mpr
      intro i
      fin_cases i
      · exact (projection (0 : Fin 3)).contDiff
      · exact (projection (1 : Fin 3)).contDiff
      · exact (projection (2 : Fin 3)).contDiff
      · exact contDiff_const
    exact Box.value_zero (Y := Local 3) (by simp [Local,Module.finrank_pi_fintype])
      (hcut.differentiable (by simp) x) ((hf.comp hpad).differentiable (by simp) _)
      (Eventually.of_forall he)
  simp [Box.integral,hz]

theorem far_face {R c : ℝ} (hc : |c| = R) (i : Fin 3) (x : Local 4) :
    R ≤ ‖(input (Box.face i.castSucc.succ c x)).2‖ := by
  have h := coord_bound (Fin.tail (Box.face i.castSucc.succ c x)) i
  change |i.castSucc.succ.insertNth (α := fun _ ↦ ℝ) c x i.castSucc.succ| ≤ _ at h
  rwa [Fin.insertNth_apply_same,hc] at h

theorem erase_face (i : Fin 3) (c : ℝ) (x : Local 4) :
    Box.face i.castSucc.succ c x 0 = Box.face i.castSucc.succ c (erase x) 0 ∧
    (input (Box.face i.castSucc.succ c x)).2 = (input (Box.face i.castSucc.succ c (erase x))).2 := by
  fin_cases i <;> exact ⟨rfl,rfl⟩

variable {S : Stationary} {H : Local 5 → Target}

theorem far_vanish (hH : ContDiff ℝ ∞ H) (g : ℝ → V → Target)
    (hfar : ∀ z, bound S ≤ ‖(input z).2‖ → H z = g (z 0) (input z).2)
    (i : Fin 3) {c : ℝ} (hc : |c| = bound S) (lo hi : Local 4) :
    Box.integral lo hi (Box.slice H i.castSucc.succ c) = 0 := by
  apply integral_of_erase lo hi (hH.comp (Box.smooth_face _ _))
  intro x
  dsimp only [Function.comp_apply]
  rw [hfar _ (far_face hc i x),hfar _ (far_face hc i (erase x))]
  rw [(erase_face i c x).1,(erase_face i c x).2]

def baseLow (S : Stationary) := Fin.tail (low (bound S))
def baseHigh (S : Stationary) (t : ℝ) := Fin.tail (high (bound S) t)

/-- Common readings on the three spatial walls remove all spatial face
terms from cubical Stokes. Only the two page-height faces remain. -/
theorem transport {T : ℝ} (hT : 0 ≤ T) (hH : ContDiff ℝ ∞ H)
    (hclosed : ∀ z ∈ Icc (low (bound S)) (high (bound S) T), extDeriv
      (Submission.Obl.Configuration__tetrahedronIntegralProduct.Comparison.Prism.pull H form) z = 0)
    (g : ℝ → V → Target) (hfar : ∀ z, bound S ≤ ‖(input z).2‖ → H z = g (z 0) (input z).2)
    (hheight : ∀ lo hi, Box.integral lo hi (Box.slice H 4 T) =
      Box.integral lo hi (Box.slice H 4 0)) :
    Box.integral (baseLow S) (baseHigh S T) (Box.slice H 0 1) =
      Box.integral (baseLow S) (baseHigh S T) (Box.slice H 0 0) := by
  have hzero {i : Fin 3} {lo hi : Local 4} {c : ℝ} (hc : |c| = bound S) :=
    far_vanish hH g hfar i hc lo hi
  apply Box.transport (a := low (bound S)) (b := high (bound S) T) (ordered (bound_pos S).le hT) H hH hclosed
  intro i
  refine Fin.lastCases ?_ (fun j ↦ ?_) i
  · exact hheight _ _
  · have lowj : low (bound S) j.castSucc.succ = -bound S := by fin_cases j <;> rfl
    have highj : high (bound S) T j.castSucc.succ = bound S := by fin_cases j <;> rfl
    rw [hzero (by rw [highj,abs_of_pos (bound_pos S)]),
      hzero (by rw [lowj,abs_neg,abs_of_pos (bound_pos S)])]

theorem restrict {S : Stationary} {T : ℝ} (hT : 1 ≤ T) (f : Local 4 → Target)
    (hout : ∀ x, (pagePoint x).1 ∈ Icc 0 T → x ∉ domain S → Box.value f x = 0) :
    Box.integral (baseLow S) (baseHigh S T) f = ∫ x in domain S, Box.value f x := by
  apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Icc (domain_subset S hT)
  exact fun x hx ↦ hout x ⟨hx.1.1 3,hx.1.2 3⟩ hx.2

end
end Submission.Obl.Surgery__stationaryMeridianMoment.PrismFaces
