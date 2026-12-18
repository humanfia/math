import Submission.Obl.Clifford__continueProfile.Congruence

/-! # Compactness of the parameters at the edge of the graph ball -/
open CliffordGaussianReturn Set Filter
open scoped ContDiff Topology
set_option autoImplicit false
noncomputable section
namespace Submission.Obl.Clifford__continueProfile
open Submission.Lib.CliffordProfile Submission.Lib.CliffordGauge

theorem compact_section : IsCompact unitSection := by
  apply ((isCompact_closedBall (0 : X) 1).prod (isCompact_Icc (a := (0 : ℝ)) (b := 1))).of_isClosed_subset
  · have hc : Continuous (fun p : Point => dot p.1 p.1 + p.2) := by delta dot; fun_prop
    exact (isClosed_le continuous_const continuous_snd).inter (isClosed_eq hc continuous_const)
  · rintro ⟨x,s⟩ ⟨hs,hx⟩
    change dot x x + s = 1 at hx
    change 0 ≤ s at hs
    refine ⟨?_, hs, show s ≤ 1 by linarith [dot_nonneg x]⟩
    change x ∈ Metric.closedBall (0:X) 1
    rw [Metric.mem_closedBall,dist_zero_right]
    apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
    intro i
    have hi : x i * x i ≤ dot x x := Finset.single_le_sum
      (f := fun j => x j * x j) (fun j _ => mul_self_nonneg _) (Finset.mem_univ i)
    rw [Real.norm_eq_abs, abs_le]
    constructor <;> nlinarith

variable {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
  {A : B → Profile} {K : Set B}

theorem smooth_jets (ha : Smooth A) (j : ℕ) (a : B) (p : Point) (hp : p ≠ 0) :
    ContDiffAt ℝ ∞ (fun z : B × Point => iteratedFDeriv ℝ j (A z.1) z.2) (a,p) := by
  induction j with
  | zero =>
    simp only [iteratedFDeriv_zero_eq_comp,Function.comp_apply]
    exact (continuousMultilinearCurryFin0 ℝ Point ℝ).symm.contDiff.contDiffAt.comp _ (ha a p hp)
  | succ j ih =>
    simp only [iteratedFDeriv_succ_eq_comp_left,Function.comp_apply]
    have h := ContDiffAt.fderiv (f := fun z : B × Point => iteratedFDeriv ℝ j (A z.1))
      (g := Prod.snd) (x₀ := (a,p)) (n := ∞) (m := ∞)
      (ih.comp (f := fun w : (B × Point) × Point => (w.1.1,w.2)) ((a,p),p)
        (by fun_prop)) contDiffAt_snd (by simp)
    exact (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (j+1) => Point) ℝ).symm.contDiff
      |>.contDiffAt.comp _ h

theorem compact_edge (ha : Smooth A) (hk : IsCompact K) :
    IsCompact (K ∩ {a | ¬ StrictBall (A a)}) := by
  have ho : IsOpen {a | StrictBall (A a)} := by
    rw [isOpen_iff_mem_nhds]
    intro a ha'
    change ∀ᶠ b in 𝓝 a, ∀ j ∈ Iic (3:ℕ), ∀ p ∈ unitSection,
      ‖iteratedFDeriv ℝ j (A b) p‖ < 1
    apply (eventually_all_finite (Set.finite_Iic 3)).mpr
    intro j hj
    apply uniform compact_section
    intro p hp
    exact (smooth_jets ha j a p (section_ne hp)).continuousAt.norm.eventually
      (gt_mem_nhds (ha' j hj p hp))
  exact hk.inter_right ho.isClosed_compl

end Submission.Obl.Clifford__continueProfile
