import Submission.Obl.Clifford__continueProfile.Moments
import Submission.Obl.Clifford__continueProfile.Weights

-- From x0007 on o002, 024df54, Submission/Obl/Clifford__continueProfile/Seam.lean.
/-! # Gluing finite reflection formulas and their jet fields -/
open CliffordGaussianReturn Filter Set
open scoped ContDiff Topology
set_option autoImplicit false
noncomputable section
namespace Submission.Obl.Clifford__continueProfile
open Submission.Lib.CliffordProfile

abbrev Jet (j : ℕ) := Pt [×j]→L[ℝ] ℝ

def sumNodes (N : ℕ) (f : ℝ → ℝ) : ℝ :=
  ∑ n ∈ Finset.range N, ∑ i, (row n).w i * f ((row n).t i)

theorem sumNodes_add (N : ℕ) (f g : ℝ → ℝ) :
    sumNodes N (fun t => f t + g t) = sumNodes N f + sumNodes N g := by
  simp [sumNodes,mul_add,Finset.sum_add_distrib]

theorem sumNodes_pow {N k : ℕ} (hk : k < N) (x : ℝ) :
    sumNodes N (fun t => t^k * x) = x := by
  have h := congrArg (fun r : ℝ => r * x) (moments N k hk)
  simpa only [sumNodes,Row.moment,Finset.sum_mul,mul_assoc,one_mul] using h

theorem sumNodes_jet {N j k : ℕ} (h : j + k < N) (F : Jet j) (v : Fin j → Pt) :
    sumNodes N (fun t => t^k * F (fun a => diag 1 t (v a))) = F v := by
  induction j generalizing k with
  | zero =>
    have he (t : ℝ) : (fun a => diag 1 t (v a)) = v := by funext i; exact Fin.elim0 i
    simp_rw [he]
    exact sumNodes_pow (by omega) _
  | succ j ih =>
    let a : Pt := ((v 0).1,0)
    let b : Pt := (0,(v 0).2)
    have he (t : ℝ) : diag 1 t (v 0) = a + t • b := by
      simp [a,b,diag_apply,Prod.smul_mk,Prod.mk_add_mk]
    let f (t : ℝ) := (F.curryLeft a) (fun i => diag 1 t (Fin.tail v i))
    let g (t : ℝ) := (F.curryLeft b) (fun i => diag 1 t (Fin.tail v i))
    have hs (t : ℝ) : t^k * F (fun a => diag 1 t (v a)) =
        t^k * f t + t^(k+1) * g t := by
      have e : (fun a => diag 1 t (v a)) = Fin.cons (diag 1 t (v 0))
          (fun a => diag 1 t (Fin.tail v a)) := (Fin.cons_self_tail _).symm
      rw [e,← ContinuousMultilinearMap.curryLeft_apply,he,map_add,map_smul,add_apply,
        smul_apply,smul_eq_mul]
      unfold f g
      ring
    simp_rw [hs]
    rw [sumNodes_add, ih (k := k) (by omega) (F.curryLeft a) (Fin.tail v),
      ih (k := k+1) (by omega) (F.curryLeft b) (Fin.tail v)]
    rw [← add_apply,← map_add,show a + b = v 0 by simp [a,b,Prod.mk_add_mk],
      ContinuousMultilinearMap.curryLeft_apply,Fin.cons_self_tail]

def reflectedRow (V : Profile) (j n : ℕ) (p : Pt) : Jet j :=
  ∑ i, (row n).w i • iteratedFDeriv ℝ j (V ∘ diag 1 ((row n).t i)) p

def reflectedJet (V : Profile) (j N : ℕ) (p : Pt) : Jet j :=
  ∑ n ∈ Finset.range N, reflectedRow V j n p

def patch (V : Profile) (j N : ℕ) (p : Pt) : Jet j :=
  if 0 ≤ p.2 then iteratedFDeriv ℝ j V p else reflectedJet V j N p

variable {V : Profile} {p : Pt} {j N : ℕ}

theorem at_seam (hc : ContDiffOn ℝ ∞ V {0}ᶜ) (hp : p ≠ 0) (hs : p.2 = 0)
    (hj : j < N) : reflectedJet V j N p = iteratedFDeriv ℝ j V p := by
  have he (t : ℝ) : diag 1 t p = p := by
    exact Prod.ext (one_smul ℝ p.1) (show t*p.2 = p.2 by rw [hs,mul_zero])
  ext v
  have e := sumNodes_jet (N := N) (k := 0) (by simpa using hj)
    (iteratedFDeriv ℝ j V p) v
  simp only [pow_zero,one_mul,sumNodes] at e
  simp only [reflectedJet,reflectedRow,sum_apply, smul_apply,smul_eq_mul]
  rw [← e]
  refine Finset.sum_congr rfl fun n _ => Finset.sum_congr rfl fun i _ => ?_
  rw [jet_comp hc (show diag 1 ((row n).t i) p ≠ 0 by rw [he]; exact hp),
    ContinuousMultilinearMap.compContinuousLinearMap_apply,he]

def splitJet (j : ℕ) : Jet (j+1) →L[ℝ] (Pt →L[ℝ] Jet j) :=
  (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (j+1) => Pt) ℝ).toContinuousLinearEquiv

theorem jet_diff (hc : ContDiffAt ℝ ∞ V p) (j : ℕ) :
    HasFDerivAt (iteratedFDeriv ℝ j V) (splitJet j (iteratedFDeriv ℝ (j+1) V p)) p := by
  have d := ((hc.iteratedFDeriv_right (i := j) (m := ∞) (by simp)).differentiableAt
    (by simp)).hasFDerivAt
  rw [fderiv_iteratedFDeriv] at d
  exact d

theorem reflected_diff (hc : ContDiffOn ℝ ∞ V {0}ᶜ) (hp : p ≠ 0) (j N : ℕ) :
    HasFDerivAt (reflectedJet V j N) (splitJet j (reflectedJet V (j+1) N p)) p := by
  delta reflectedJet reflectedRow
  rw [map_sum]
  apply HasFDerivAt.fun_sum
  intro n _
  rw [map_sum]
  apply HasFDerivAt.fun_sum
  intro i _
  rw [map_smul]
  have hi : (row n).t i ≠ 0 := by linarith [(row n).ht i]
  have hu := hc.contDiffAt (isOpen_compl_singleton.mem_nhds
    (diag_away one_ne_zero hi hp))
  have hd := jet_diff (hu.comp p (diag 1 ((row n).t i)).contDiff.contDiffAt) j
  exact hd.const_smul ((row n).w i)


theorem patch_diff (hc : ContDiffOn ℝ ∞ V {0}ᶜ) (hp : p ≠ 0) (h : j+1 < N) :
    HasFDerivAt (patch V j N) (splitJet j (patch V (j+1) N p)) p := by
  have h₁ := jet_diff (hc.contDiffAt (isOpen_compl_singleton.mem_nhds hp)) j
  have h₂ := reflected_diff hc hp j N
  rcases lt_trichotomy 0 p.2 with hs|hs|hs
  · rw [show patch V (j+1) N p = _ from ite_eq_left hs.le]
    refine h₁.congr_of_eventuallyEq ?_
    filter_upwards [continuous_snd.continuousAt (lt_mem_nhds hs)] with y hy
    exact ite_eq_left (le_of_lt hy)
  · rw [show patch V (j+1) N p = _ from ite_eq_left hs.le]
    rw [at_seam hc hp hs.symm h] at h₂
    rw [← hasFDerivWithinAt_univ,show (univ : Set Pt) = {q | 0 ≤ q.2} ∪ {q | q.2 < 0} from
      Set.ext fun q => iff_of_true (mem_univ _) (le_or_gt 0 q.2)]
    refine HasFDerivWithinAt.union
      (h₁.hasFDerivWithinAt.congr (fun _ hx => ite_eq_left hx) (ite_eq_left hs.le))
      (h₂.hasFDerivWithinAt.congr (fun _ hx => ite_eq_right (not_le.mpr hx)) ?_)
    exact (at_seam hc hp hs.symm (by omega : j < N)).symm ▸ ite_eq_left hs.le
  · rw [show patch V (j+1) N p = _ from ite_eq_right (not_le.mpr hs)]
    refine h₂.congr_of_eventuallyEq ?_
    filter_upwards [continuous_snd.continuousAt (gt_mem_nhds hs)] with y hy
    exact ite_eq_right (not_le.mpr hy)

end Submission.Obl.Clifford__continueProfile
