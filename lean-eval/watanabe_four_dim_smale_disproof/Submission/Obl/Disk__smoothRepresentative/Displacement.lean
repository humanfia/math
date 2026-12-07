import Submission.Lib.FixedDisk
import Submission.Lib.SmoothPerturbations
import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Geometry.Manifold.LocalDiffeomorph
import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
import Mathlib.Tactic

/-!
# Small changes to disk diffeomorphisms

For the fixed-support smooth topology, the displacements of diffeomorphisms
form an open set. A small first derivative of the change, measured after
composition with the old inverse, suffices for this assertion.
-/

namespace Submission.Obl.Disk__smoothRepresentative

open Set Filter Topology
open scoped ContDiff Distributions Manifold
open Submission.Lib.FixedDisk
open Submission.Lib.SmoothPerturbations

noncomputable section

local notation "E" => V 4
local notation "D" => 𝓓_{ball 4}(E, E)

private theorem diffeo_of_small_derivative (u : E → E) (hu : ContDiff ℝ ∞ u)
    (hd : ∀ x, ‖fderiv ℝ u x‖ ≤ 1/2) :
    ∃ e : E ≃ₘ[ℝ] E, ∀ x, e x = x + u x := by
  let f (z : ℝ × E) := u z.2
  have hf : ContDiff ℝ ∞ f := hu.comp contDiff_snd
  have hsmall (z : ℝ × E) :
      ‖fderivWithin ℝ f ((univ : Set ℝ) ×ˢ univ) z‖ ≤ 1/2 := by
    rw [univ_prod_univ, fderivWithin_univ]
    have hz := (hu.differentiable (by simp) z.2).hasFDerivAt.comp z hasFDerivAt_snd
    change ‖fderiv ℝ (u ∘ Prod.snd) z‖ ≤ _
    rw [hz.fderiv]
    calc
      _ ≤ ‖fderiv ℝ u z.2‖ * ‖ContinuousLinearMap.snd ℝ ℝ E‖ := ContinuousLinearMap.opNorm_comp_le ..
      _ ≤ (1/2 : ℝ) * 1 := mul_le_mul (hd _) (ContinuousLinearMap.norm_snd_le ..) (norm_nonneg _) (by norm_num)
      _ = _ := mul_one _
  obtain ⟨g, hg, hi⟩ := exists_smoothPerturbation convex_univ uniqueDiffOn_univ f hf.contDiffOn
    (fun z _ ↦ hsmall z)
  have hgi := (contDiffOn_univ.mp (univ_prod_univ ▸ hi)).comp
    (contDiff_const (c := (0 : ℝ)) |>.prodMk contDiff_id)
  have hgf : ContDiff ℝ ∞ (g 0) := by
    rw [show (g 0 : E → E) = (fun x ↦ x + u x) from funext (hg 0 trivial)]
    exact contDiff_id.add hu
  exact ⟨⟨g 0, hgf.contMDiff, hgi.contMDiff⟩, hg 0 trivial⟩

/-- The image of the fixed-disk diffeomorphisms in the displacement space is open. -/
theorem isOpen_diffeomorphismDisplacements : IsOpen (range (Subtype.val : Space 4 → D)) := by
  rw [isOpen_iff_mem_nhds]
  rintro _ ⟨⟨u, e, he⟩, rfl⟩
  have hi : ContDiff ℝ ∞ e.symm := e.symm.contMDiff.contDiff
  have hfix (y : E) (hy : y ∉ ball 4) : e.symm y = y := by
    apply e.injective
    change e (e.symm y) = e y
    rw [e.apply_symm_apply, he, u.zero_on_compl hy]
    simp
  obtain ⟨B, hB⟩ := (ball 4).isCompact.exists_bound_of_continuousOn
    (hi.continuous_fderiv (by simp)).continuousOn
  let C := max 1 B
  have hC : 0 < C := zero_lt_one.trans_le (le_max_left _ _)
  have hbound (y : E) : ‖fderiv ℝ e.symm y‖ ≤ C := by
    by_cases hy : y ∈ ball 4
    · exact (hB y hy).trans (le_max_right _ _)
    · have heq : (e.symm : E → E) =ᶠ[𝓝 y] id := by
        filter_upwards [(ball 4).isCompact.isClosed.isOpen_compl.mem_nhds hy] with z hz
        exact hfix z hz
      rw [heq.fderiv_eq, fderiv_id, ContinuousLinearMap.norm_id]
      exact le_max_left _ _
  let L : D →L[ℝ] _ := ContDiffMapSupportedIn.structureMapCLM ℝ ⊤ 1
  have hN : ∀ᶠ v : D in 𝓝 u, ‖L (v - u)‖ < (1/2) / C := by
    have h : Continuous (fun v : D ↦ ‖L (v - u)‖) := by
      have hc : Continuous (fun v : D ↦ L (v - u)) := L.continuous.comp (continuous_id.sub continuous_const)
      exact Continuous.norm («E» := BoundedContinuousFunction E (E [×1]→L[ℝ] E)) hc
    exact h.continuousAt.eventually_lt continuousAt_const (by
      change ‖L (u - u)‖ < (1/2) / C
      rw [sub_self, map_zero, norm_zero («E» := BoundedContinuousFunction E (E [×1]→L[ℝ] E))]
      exact div_pos (by norm_num) hC)
  filter_upwards [hN] with v hv
  let q := v - u
  let w (x : E) := q (e.symm x)
  have hw : ContDiff ℝ ∞ w := q.contDiff.comp hi
  have hwsmall (x : E) : ‖fderiv ℝ w x‖ ≤ 1/2 := by
    have hD := (q.contDiff.differentiable (by simp) (e.symm x)).hasFDerivAt.comp x
      (hi.differentiable (by simp) x).hasFDerivAt
    change ‖fderiv ℝ (q ∘ e.symm) x‖ ≤ _
    rw [hD.fderiv]
    have hq : ‖fderiv ℝ q (e.symm x)‖ ≤ ‖L q‖ := by
      simpa only [L, ContDiffMapSupportedIn.structureMapCLM_top_apply, norm_iteratedFDeriv_one]
        using BoundedContinuousFunction.norm_coe_le_norm (L q) (e.symm x)
    calc
      _ ≤ ‖fderiv ℝ q (e.symm x)‖ * ‖fderiv ℝ e.symm x‖ := ContinuousLinearMap.opNorm_comp_le ..
      _ ≤ ‖L q‖ * C := mul_le_mul hq (hbound x) (norm_nonneg _) (norm_nonneg (L q))
      _ ≤ 1/2 := (le_div_iff₀ hC).mp hv.le
  obtain ⟨a, ha⟩ := diffeo_of_small_derivative w hw hwsmall
  refine ⟨⟨v, e.trans a, fun x ↦ ?_⟩, rfl⟩
  change a (e x) = x + v x
  rw [ha]
  change e x + q (e.symm (e x)) = _
  rw [e.symm_apply_apply, he]
  change (x + u x) + (v x - u x) = x + v x
  abel

/-- In a jointly smooth family of Euclidean diffeomorphisms, inverse evaluation
is jointly smooth. Apply the implicit function theorem to the equation
`e p y - x = 0` at its unique solution. -/
theorem smooth_inverse_evaluation {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [CompleteSpace P] (e : P → E ≃ₘ[ℝ] E)
    (he : ContDiff ℝ ∞ (fun z : P × E ↦ e z.1 z.2)) :
    ContDiff ℝ ∞ (fun z : P × E ↦ (e z.1).symm z.2) := by
  let F (z : (P × E) × E) := e z.1.1 z.2 - z.1.2
  have hF : ContDiff ℝ ∞ F :=
    (he.comp ((contDiff_fst.comp contDiff_fst).prodMk contDiff_snd)).sub
      (contDiff_snd.comp contDiff_fst)
  apply contDiff_iff_contDiffAt.mpr
  intro p
  let a := p.1
  let x := p.2
  let y := (e a).symm x
  have hpartial : (fderiv ℝ F (p, y) ∘L ContinuousLinearMap.inr ℝ (P × E) E) =
      fderiv ℝ (e a) y := by
    have h := (hF.differentiable (by simp) (p, y)).hasFDerivAt.comp y (hasFDerivAt_prodMk_right p y)
    calc
      _ = fderiv ℝ (fun v ↦ e a v - x) y := h.fderiv.symm
      _ = _ := fderiv_sub_const (𝕜 := ℝ) x
  have hinv : (fderiv ℝ F (p, y) ∘L ContinuousLinearMap.inr ℝ (P × E) E).IsInvertible := by
    rw [hpartial, ← show mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (e a) y = fderiv ℝ (e a) y from mfderiv_eq_fderiv]
    exact (e a).isInvertible_mfderiv (by simp)
  have h0 : F (p,y) = 0 := by simp [F, a, x, y]
  have hlocal := hF.contDiffAt.contDiffAt_implicitFunction (by simp) hinv
  apply hlocal.congr_of_eventuallyEq
  filter_upwards [hF.contDiffAt.eventually_apply_implicitFunction (by simp) hinv] with b hb
  apply (e b.1).injective
  change e b.1 ((e b.1).symm b.2) = _
  rw [Diffeomorph.apply_symm_apply]
  exact (sub_eq_zero.mp (hb.trans h0)).symm

end
end Submission.Obl.Disk__smoothRepresentative
