import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Submission.Obl.Clifford__rimDirectionRows.Direction.Linear

/-! # Bounds on derivatives of scalar functions of the second jet -/

open CliffordGaussianReturn Submission.Lib.CliffordProfile Submission.Lib.CliffordGauge
open Submission.Lib.CliffordRim Submission.Lib.CliffordRimJets Submission.Lib.CliffordSamples
open Submission.Lib.CliffordJacobi (dir dir_dir dir_smooth commute)
open Set Filter
open scoped Topology ContDiff
set_option autoImplicit false
noncomputable section
namespace Submission.Obl.Clifford__rimDirectionRows.Direction
open Submission.Lib
variable {L : Law} {V W f g : Profile} {o p : Point} {l t e B M K : ℝ}
  {n : ℕ} {w : Word}

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {D : ℝ} {j : ℕ}

structure Bound (f : Point → E) (p : Point) (j : ℕ) (D : ℝ) : Prop where
  sm : ContDiffAt ℝ ∞ f p
  le : ‖iteratedFDeriv ℝ j f p‖ ≤ D

theorem Bound.pair {f : Point → E} {g : Point → F} (hf : Bound f p j D)
    (hg : Bound g p j D) : Bound (fun x => (f x,g x)) p j D := by
  refine ⟨hf.sm.prodMk hg.sm,?_⟩
  rw [iteratedFDeriv_prodMk hf.sm hg.sm (by simp), ContinuousMultilinearMap.opNorm_prod]
  exact max_le hf.le hg.le

theorem const_bound (hj : 1 ≤ j) (hD : 1 ≤ D) (c : ℝ) :
    Bound (fun _ => c) p j D := by
  refine ⟨contDiffAt_const,?_⟩
  rw [iteratedFDeriv_const_of_ne (show j ≠ 0 by omega), Pi.zero_apply,norm_zero]
  exact zero_le_one.trans hD

theorem id_bound (hj : 1 ≤ j) (hD : 1 ≤ D) : Bound (@id Point) p j D := by
  refine ⟨contDiffAt_id, le_trans ?_ hD⟩
  rcases j with _|j
  · omega
  rw [← norm_iteratedFDeriv_fderiv]
  have he : fderiv ℝ (@id Point) = fun _ => ContinuousLinearMap.id ℝ Point :=
    funext fun _ => fderiv_id
  rw [he]
  by_cases h : j = 0
  · rw [h,norm_iteratedFDeriv_zero]
    exact ContinuousLinearMap.norm_id_le
  rw [iteratedFDeriv_const_of_ne h,Pi.zero_apply,norm_zero]
  exact zero_le_one

theorem jet_sm (hv : ContDiffAt ℝ ∞ V p) : ContDiffAt ℝ ∞ (jet l t V) p :=
  (contDiffAt_id.prodMk (contDiffAt_const.prodMk
    (contDiffAt_const.prodMk (hv.prodMk (deriv_smooth hv))))).prodMk
    (deriv_smooth (deriv_smooth hv))

theorem jet_bound (hv : ContDiffAt ℝ ∞ V p) (he : |e| ≤ 1)
    (hk : Size (n+2) V p K) (hj : 1 ≤ j) (hn : j ≤ n) :
    ‖iteratedFDeriv ℝ j (jet l t (e • V)) p‖ ≤ (1+Real.sqrt K)^j := by
  let D := 1 + Real.sqrt K
  have hd : 1 ≤ D := le_add_of_nonneg_right (Real.sqrt_nonneg _)
  have h (k : ℕ) (hk' : k ≤ n+2) : ‖iteratedFDeriv ℝ k (e • V) p‖ ≤ D := by
    rw [iteratedFDeriv_const_smul_apply (hv.of_le (by simp)),norm_smul,Real.norm_eq_abs]
    exact (mul_le_of_le_one_left (norm_nonneg _) he).trans
      ((Real.le_sqrt_of_sq_le (hk.2 k hk')).trans (le_add_of_nonneg_left zero_le_one))
  have hu : ContDiffAt ℝ ∞ (e • V) p := hv.const_smul e
  have h₀ : Bound (e • V) p j D := ⟨hu,h _ (by omega)⟩
  have h₁ : Bound (fderiv ℝ (e • V)) p j D :=
    ⟨deriv_smooth hu,by rw [norm_iteratedFDeriv_fderiv]; exact h _ (by omega)⟩
  have h₂ : Bound (fderiv ℝ (fderiv ℝ (e • V))) p j D :=
    ⟨deriv_smooth h₁.sm,by
      rw [norm_iteratedFDeriv_fderiv,norm_iteratedFDeriv_fderiv]
      exact h _ (by omega)⟩
  have hjet : Bound (jet l t (e • V)) p j D :=
    ((id_bound hj hd).pair ((const_bound hj hd l).pair
      ((const_bound hj hd t).pair (h₀.pair h₁)))).pair h₂
  exact hjet.le.trans (le_self_pow₀ hd (by omega))

theorem diff_open {f : E → F} {p : E}
    (h : ContDiffAt ℝ ∞ f p) (n : ℕ) :
    ∃ u, IsOpen u ∧ p ∈ u ∧ ContDiffOn ℝ n f u := by
  obtain ⟨s,hs,h'⟩ := h.contDiffOn (show (n : ℕ∞ω) ≤ ∞ by simp) (by simp)
  exact ⟨interior s,isOpen_interior,mem_interior_iff_mem_nhds.mpr hs,h'.mono interior_subset⟩

theorem norm_comp {g : E → ℝ} {f : Point → E} (hg : ContDiffAt ℝ ∞ g (f p))
    (hf : ContDiffAt ℝ ∞ f p) {n : ℕ} {C D : ℝ}
    (hc : ∀ i ≤ n, ‖iteratedFDeriv ℝ i g (f p)‖ ≤ C)
    (hd : ∀ i : ℕ, 1 ≤ i → i ≤ n → ‖iteratedFDeriv ℝ i f p‖ ≤ D ^ i) :
    ‖iteratedFDeriv ℝ n (g ∘ f) p‖ ≤ (n.factorial : ℝ) * C * D ^ n := by
  obtain ⟨t,ht,hpt,hgt⟩ := diff_open hg n
  obtain ⟨u,hu,hpu,hfu⟩ := diff_open hf n
  obtain ⟨s,hs,hps,hsub⟩ := _root_.mem_nhds_iff.mp
    (inter_mem (hu.mem_nhds hpu) (hf.continuousAt (ht.mem_nhds hpt)))
  have hu' := hfu.mono (hs.trans inter_subset_left)
  rw [← iteratedFDerivWithin_of_isOpen n hps hsub]
  refine norm_iteratedFDerivWithin_comp_le hgt hu' le_rfl ht.uniqueDiffOn
    hps.uniqueDiffOn (fun _ h => (hs h).2) hsub ?_ ?_
  · intro i hi
    rw [iteratedFDerivWithin_of_isOpen i ht hpt]
    exact hc _ hi
  · intro i h₁ h₂
    rw [iteratedFDerivWithin_of_isOpen i hps hsub]
    exact hd i h₁ h₂

theorem smooth_word (h : ContDiffAt ℝ ∞ V p) (w : Word) :
    ContDiffAt ℝ ∞ (partials V w) p := by
  induction w with
  | nil => exact h
  | cons i w ih => exact dir_smooth ih _

theorem unit_basis (i : Index) : ‖basis i‖ ≤ 1 := by
  cases i with
  | none =>
    change ‖((0,1) : Point)‖ ≤ 1
    simp [Prod.norm_def]
  | some i =>
    change ‖((axis i,0) : Point)‖ ≤ 1
    rw [Prod.norm_def,max_le_iff]
    refine ⟨(pi_norm_le_iff_of_nonneg zero_le_one).mpr ?_, by simp⟩
    intro j
    delta axis
    simp only [Pi.single_apply]
    split <;> simp

theorem norm_word (h : ContDiffAt ℝ ∞ V p) (w : Word) (j : ℕ) :
    ‖iteratedFDeriv ℝ j (partials V w) p‖ ≤ ‖iteratedFDeriv ℝ (j+w.length) V p‖ := by
  induction w generalizing j with
  | nil => exact le_rfl
  | cons i w ih =>
    apply (norm_iteratedFDeriv_clm_apply_const (n := j) (c := basis i)
      (deriv_smooth (smooth_word h w)) (by simp)).trans
    rw [norm_iteratedFDeriv_fderiv]
    apply (mul_le_of_le_one_left (norm_nonneg _) (unit_basis _)).trans
    rw [show j + (i :: w).length = j+1+w.length by simp; omega]
    exact ih (j+1)


theorem Good.congr (hg : Good g p n B) (he : f =ᶠ[𝓝 p] g) : Good f p n B := by
  constructor
  · exact ((eventually_eventually_nhds.mpr he).and hg.sm).mono
      fun _ h => h.2.congr_of_eventuallyEq h.1
  · intro w hw
    rw [(equiv_word he w).eq_of_nhds]
    exact hg.bd w hw

theorem compact_coeff {ι : Type} [Finite ι] {S : Set E} (hS : IsCompact S)
    {G : ι → E → ℝ} (hg : ∀ i, ∀ x ∈ S, ContDiffAt ℝ ∞ (G i) x) (n : ℕ) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ i, ∀ x ∈ S, ∀ j ≤ n, ‖iteratedFDeriv ℝ j (G i) x‖ ≤ A := by
  have h (u : ι × Fin (n+1)) :
      ∃ A : ℝ, ∀ x ∈ S, ‖iteratedFDeriv ℝ u.2.val (G u.1) x‖ ≤ A :=
    hS.exists_bound_of_continuousOn (fun x hx =>
      ((hg u.1 x hx).continuousAt_iteratedFDeriv (by simp)).continuousWithinAt)
  choose A ha using h
  obtain ⟨B,hb⟩ := (finite_range A).bddAbove
  refine ⟨max 1 B,le_max_left _ _,?_⟩
  intro i x hx j hj
  let u : ι × Fin (n+1) := (i,⟨j,by omega⟩)
  exact (ha u x hx).trans ((hb (mem_range_self u)).trans (le_max_right _ _))

theorem composite_bound {g : E → ℝ} {f : Point → E} {A D : ℝ}
    (hs : ∀ᶠ y in 𝓝 p, ContDiffAt ℝ ∞ f y)
    (hg : ∀ᶠ y in 𝓝 (f p), ContDiffAt ℝ ∞ g y)
    (hA : 1 ≤ A) (hD : 1 ≤ D)
    (hc : ∀ j ≤ n, ‖iteratedFDeriv ℝ j g (f p)‖ ≤ A)
    (hd : ∀ j : ℕ, 1 ≤ j → j ≤ n → ‖iteratedFDeriv ℝ j f p‖ ≤ D ^ j) :
    Good (g ∘ f) p n (n.factorial * A * D ^ n) := by
  have hf := hs.self_of_nhds
  have hu : Smooth (g ∘ f) p :=
    (hs.and (hf.continuousAt.eventually hg)).mono fun y h => h.2.comp y h.1
  refine ⟨hu,?_⟩
  intro w hw
  have hw' : w.length ≤ n := hw
  have ha := norm_word hu.self_of_nhds w 0
  rw [norm_iteratedFDeriv_zero,Real.norm_eq_abs,zero_add] at ha
  refine ha.trans ((norm_comp (n := w.length) (C := A) (D := D) hg.self_of_nhds hf
    (fun i hi => hc i (hi.trans hw')) (fun i h₁ h₂ => hd i h₁ (h₂.trans hw'))).trans ?_)
  have h₁ : (w.length.factorial : ℝ) ≤ n.factorial := by exact_mod_cast Nat.factorial_le hw'
  have h₂ := pow_le_pow_right₀ hD hw'
  gcongr

end Submission.Obl.Clifford__rimDirectionRows.Direction
