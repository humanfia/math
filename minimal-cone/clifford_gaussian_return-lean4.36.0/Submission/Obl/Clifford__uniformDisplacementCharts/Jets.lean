import Mathlib
import Submission.Lib.CliffordDisplacement

/-! Pointwise bounds on finite jets. The base point can depend on the functions.
This allows the derivatives of the outer function to be controlled only at
the image of the given point. -/
open CliffordGaussianReturn Filter Set Metric
open Submission.Lib.CliffordProfile Submission.Lib.CliffordJacobi
open Submission.Lib.CliffordStationary Submission.Lib.CliffordGraph
open Submission.Lib.CliffordDisplacement (cylinder shift)
open scoped Topology ContDiff
set_option autoImplicit false
noncomputable section
namespace Submission.Obl.Clifford__uniformDisplacementCharts

section
variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

structure Jets (n : ℕ) (C : ℝ) (f : E → F) (x : E) : Prop where
  sm : ContDiffAt ℝ ∞ f x
  bd : ∀ j : ℕ, j ≤ n → ‖iteratedFDeriv ℝ j f x‖ ≤ C

variable {n m : ℕ} {C D : ℝ} {f : E → F} {g : E → G} {x : E}

theorem Jets.value (h : Jets n C f x) : ‖f x‖ ≤ C := by
  simpa only [norm_iteratedFDeriv_zero] using h.bd 0 (Nat.zero_le _)

theorem Jets.pair (h : Jets n C f x) (h' : Jets n D g x) :
    Jets n (max C D) (fun y => (f y,g y)) x := by
  refine ⟨h.sm.prodMk h'.sm,fun j hj => ?_⟩
  rw [iteratedFDeriv_prodMk h.sm h'.sm (by simp),ContinuousMultilinearMap.opNorm_prod]
  exact max_le_max (h.bd j hj) (h'.bd j hj)

theorem Jets.const (n : ℕ) (x : E) {v : F} (hv : ‖v‖ ≤ C) : Jets n C (fun _ => v) x := by
  refine ⟨contDiffAt_const, fun j _ => ?_⟩
  by_cases hj : j = 0
  · rwa [hj,norm_iteratedFDeriv_zero]
  · rw [iteratedFDeriv_const_of_ne hj,Pi.zero_apply,norm_zero]
    exact (norm_nonneg _).trans hv

theorem Jets.fixed (n : ℕ) {K : Set E} (hk : IsCompact K) (hf : ∀ y ∈ K, ContDiffAt ℝ ∞ f y) :
    ∃ C : ℝ, ∀ x ∈ K, Jets n C f x := by
  have h (j : ℕ) := hk.exists_bound_of_continuousOn (f := iteratedFDeriv ℝ j f)
    (fun y hy => ((hf y hy).continuousAt_iteratedFDeriv (by simp)).continuousWithinAt)
  choose D hD using h
  obtain ⟨C,hC⟩ := ((finite_Iic n).image D).bddAbove
  exact ⟨C, fun y hy => ⟨hf y hy, fun j hj =>
    (hD j y hy).trans (hC (mem_image_of_mem D hj))⟩⟩

def cost (n : ℕ) (C D : ℝ) : ℝ := n.factorial * C * (max 1 D)^n

theorem Jets.comp {u : F → G} (hu : Jets n C u (f x)) (h : Jets n D f x) :
    Jets n (cost n C D) (u ∘ f) x := by
  refine ⟨hu.sm.comp x h.sm, fun j hj => ?_⟩
  obtain ⟨t,ht,hu'⟩ := hu.sm.contDiffOn (m := j) (by simp) (by simp)
  obtain ⟨s,hs,hf⟩ := h.sm.contDiffOn (m := j) (by simp) (by simp)
  have htx := mem_interior_iff_mem_nhds.mpr ht
  obtain ⟨v,hv,hvo,hx⟩ := _root_.mem_nhds_iff.mp
    (inter_mem hs (h.sm.continuousAt (isOpen_interior.mem_nhds htx)))
  have hD := le_max_left (1:ℝ) D
  have hC := (norm_nonneg _).trans hu.value
  rw [← iteratedFDerivWithin_of_isOpen j hvo hx]
  apply le_trans (b := cost j C D)
  · refine norm_iteratedFDerivWithin_comp_le (hu'.mono interior_subset)
      (hf.mono (hv.trans inter_subset_left)) le_rfl isOpen_interior.uniqueDiffOn
      hvo.uniqueDiffOn (fun _ hy => (hv hy).2) hx ?_ ?_
    · intro i hi
      rw [iteratedFDerivWithin_of_isOpen i isOpen_interior htx]
      exact hu.bd _ (hi.trans hj)
    · intro i h₁ h₂
      rw [iteratedFDerivWithin_of_isOpen i hvo hx]
      exact (h.bd i (h₂.trans hj)).trans ((le_max_right _ _).trans
        (by simpa using pow_le_pow_right₀ hD h₁))
  · unfold cost
    gcongr

theorem Jets.deriv (h : Jets n C f x) (hm : m+1 ≤ n) :
    Jets m C (fderiv ℝ f) x := by
  refine ⟨deriv_smooth h.sm, fun j hj => ?_⟩
  rw [norm_iteratedFDeriv_fderiv]
  exact h.bd _ (by omega)

end

abbrev Covector := Point →L[ℝ] ℝ

def lifted (e : Point) (U : Profile) (p : Point) : Point := p + U p • e

def solve (z : Covector × Point) : Covector := (-(z.1 z.2)⁻¹) • z.1

variable {U H : Profile} {e p : Point} {d C M : ℝ}

theorem lifted_jets (n : ℕ) (M : ℝ) :
    ∃ D : ℝ, ∀ (U : Profile) (p e : Point), ‖p‖ ≤ 5 → ‖e‖ ≤ 1 →
      Jets n M U p → Jets n D (lifted e U) p := by
  let a (z : Point × ℝ × Point) := z.1 + z.2.1 • z.2.2
  obtain ⟨A,hA⟩ := Jets.fixed n (f := a) ((isCompact_closedBall 0 5).prod
    ((isCompact_closedBall 0 M).prod (isCompact_closedBall 0 1)))
    (by intro x _; unfold a; fun_prop)
  obtain ⟨B,hB⟩ := Jets.fixed n (f := id) (isCompact_closedBall (0 : Point) 5)
    (fun _ _ => contDiffAt_id)
  refine ⟨cost n A (max B (max M 1)),fun U p e hp he hu => ?_⟩
  have hp' : p ∈ closedBall 0 5 := by simpa [mem_closedBall] using hp
  have h := (hB p hp').pair (hu.pair (Jets.const n p he))
  exact Jets.comp (f := fun x => (x,U x,e))
    (hA (p,U p,e) ⟨hp',by simpa [mem_closedBall] using hu.value,
      by simpa [mem_closedBall] using he⟩) h

theorem implicit_d (hU : DifferentiableAt ℝ U p)
    (hH : DifferentiableAt ℝ H (lifted e U p))
    (hz : ∀ᶠ x in 𝓝 p, H (lifted e U x) = 0)
    (ht : fderiv ℝ H (lifted e U p) e ≠ 0) :
    fderiv ℝ U p = solve (fderiv ℝ H (lifted e U p),e) := by
  have hl := (hasFDerivAt_id p).fun_add (hU.hasFDerivAt.smul_const e)
  have h := (hH.hasFDerivAt.comp p hl).unique
    ((hasFDerivAt_const (0 : ℝ) p).congr_of_eventuallyEq hz)
  apply ContinuousLinearMap.ext
  intro v
  have hv := DFunLike.congr_fun h v
  simp only [ContinuousLinearMap.comp_apply,_root_.add_apply,
    ContinuousLinearMap.id_apply,ContinuousLinearMap.smulRight_apply,map_add,map_smul,
    smul_eq_mul,_root_.zero_apply] at hv
  simp only [solve,_root_.smul_apply,smul_eq_mul]
  field_simp
  linarith

theorem implicit_germ (hU : ContDiffAt ℝ ∞ U p)
    (hH : ContDiffAt ℝ ∞ H (lifted e U p))
    (hz : ∀ᶠ x in 𝓝 p, H (lifted e U x) = 0)
    (ht : fderiv ℝ H (lifted e U p) e ≠ 0) :
    fderiv ℝ U =ᶠ[𝓝 p] fun x => solve (fderiv ℝ H (lifted e U x),e) := by
  have h : ContinuousAt (lifted e U) p := continuousAt_id.add
    (hU.continuousAt.smul continuousAt_const)
  have hd : ContinuousAt (fun x => fderiv ℝ H (lifted e U x) e) p :=
    ((deriv_smooth hH).continuousAt.comp h).clm_apply continuousAt_const
  filter_upwards [near_diff hU,h.eventually (near_diff hH),hz.eventually_nhds,
    hd.eventually_ne ht] with x hx h' hz' ht' using implicit_d hx h' hz' ht'

/-- Differentiate the implicit equation once to express the derivative through
a smooth map of a covector and a direction. Repeated composition only needs
bounds at the point of evaluation. -/
theorem implicit_jets (hd : 0 < d) (C : ℝ) (n : ℕ) (hn : n ≤ 3) :
    ∃ M : ℝ, ∀ (U H : Profile) (p e : Point), ‖p‖ ≤ 5 → ‖e‖ ≤ 1 →
      ContDiffAt ℝ ∞ U p → ‖U p‖ ≤ 1 → Jets 3 C H (lifted e U p) →
      (∀ᶠ x in 𝓝 p, H (lifted e U x) = 0) →
      d ≤ |fderiv ℝ H (lifted e U p) e| → Jets n M U p := by
  induction n with
  | zero =>
    refine ⟨1,fun U H p e _ _ hu hv _ _ _ => ⟨hu,fun j hj => ?_⟩⟩
    rwa [Nat.eq_zero_of_le_zero hj,norm_iteratedFDeriv_zero]
  | succ m ih =>
    obtain ⟨M,hM⟩ := ih (by omega)
    obtain ⟨D,hD⟩ := lifted_jets m M
    let K := (closedBall (0 : Covector) C ×ˢ closedBall (0 : Point) 1) ∩
      {z : Covector × Point | d ≤ |z.1 z.2|}
    have hk : IsCompact K := ((isCompact_closedBall ..).prod (isCompact_closedBall ..)).inter_right
      (isClosed_le continuous_const (continuous_fst.clm_apply continuous_snd).abs)
    obtain ⟨A,hA⟩ := Jets.fixed m (f := solve) hk (fun z hz =>
      (((contDiffAt_fst.clm_apply contDiffAt_snd).fun_inv
        (abs_pos.mp (hd.trans_le hz.2))).neg).fun_smul contDiffAt_fst)
    refine ⟨max 1 (cost m A (max (cost m C D) 1)),fun U H p e hp he hu hv hh hz ht =>
      ⟨hu,fun j hj => ?_⟩⟩
    cases j with
    | zero =>
      rw [norm_iteratedFDeriv_zero]
      exact hv.trans (le_max_left _ _)
    | succ j =>
      have hl := hD U p e hp he (hM U H p e hp he hu hv hh hz ht)
      have hdh := hh.deriv hn
      have hf := (hdh.comp hl).pair (Jets.const m p he)
      have hK : (fderiv ℝ H (lifted e U p),e) ∈ K :=
        ⟨⟨by simpa [mem_closedBall] using hdh.value,by simpa [mem_closedBall] using he⟩,ht⟩
      have hb := Jets.comp (f := fun x => (fderiv ℝ H (lifted e U x),e)) (hA _ hK) hf
      have hg := implicit_germ hu hh.sm hz (abs_pos.mp (hd.trans_le ht))
      rw [← norm_iteratedFDeriv_fderiv,(hg.iteratedFDeriv ℝ j).self_of_nhds]
      exact (hb.bd j (by omega)).trans (le_max_right _ _)

end Submission.Obl.Clifford__uniformDisplacementCharts
