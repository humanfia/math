-- Adapted from: here:o069
import Submission.Lib.AffineApproximation.Envelopes
import Submission.Lib.CubicalNeighborhood.Cuts

namespace Submission.Lib.AffineApproximation

open Set LeanEval.KnotTheory Submission.Lib.CubicalNeighborhood
open scoped ContDiff

private noncomputable def comparisons (S : Finset Cut) : Finset Cut := by
  classical
  exact (S ×ˢ S).image (fun p => p.1 - p.2)

private def envelope (S : Finset Cut) (hS : S.Nonempty) (x : R3) := S.sup' hS (fun a => a x)

private theorem active_formula (S : Finset Cut) (hS : S.Nonempty) (x : R3) :
    ∃ a ∈ S, ∀ y, KeepsSigns (comparisons S) x y →
      envelope S hS y = a y ∧ ∀ b ∈ S, b y ≤ a y := by
  classical
  obtain ⟨a, ha, hmax⟩ := S.exists_max_image (fun s => s x) hS
  refine ⟨a, ha, fun y hy => ?_⟩
  have h (b : Cut) (hb : b ∈ S) : b y ≤ a y := by
    have hab : a - b ∈ comparisons S :=
      Finset.mem_image.mpr ⟨(a,b), Finset.mem_product.mpr ⟨ha,hb⟩, rfl⟩
    exact sub_nonneg.mp (hy _ hab (sub_nonneg.mpr (hmax b hb)))
  exact ⟨le_antisymm (Finset.sup'_le _ _ h) (Finset.le_sup' (fun a : Cut => a y) ha), h⟩

private theorem continuous_envelope (S : Finset Cut) (hS : S.Nonempty) : Continuous (envelope S hS) :=
  Continuous.finset_sup'_apply (f := fun a : Cut => ⇑a) hS (fun a _ => a.continuous_of_finiteDimensional)

/-- A continuous piecewise affine approximation on all of three-space, with
control of its values and of each active affine derivative on K. The cells
are specified by finitely many weak affine inequalities. -/
theorem approximate_on_cells {K : Set R3} (hK : IsCompact K) (hne : K.Nonempty)
    (hcv : Convex ℝ K) {f : R3 → R3} (hf : ContDiff ℝ ∞ f) {ε : ℝ} (hε : 0 < ε) :
    ∃ (q : R3 → R3) (F : Finset Cut), Continuous q ∧
      ∀ x, ∃ A : R3 →ᵃ[ℝ] R3, (∀ y, KeepsSigns F x y → q y = A y) ∧
        ∀ y ∈ K, KeepsSigns F x y → dist (q y) (f y) < ε ∧
          dist A.linear.toContinuousLinearMap (fderiv ℝ f y) < ε := by
  classical
  let e := EuclideanSpace.equiv (Fin 3) ℝ
  let M := ‖e.symm.toContinuousLinearMap‖
  have hM : 0 ≤ M := norm_nonneg _
  let δ := ε / (M+1)
  have hδ : 0 < δ := div_pos hε (by linarith)
  have hsmall : M * δ < ε := by
    have h := (div_mul_cancel₀ ε (show M+1 ≠ 0 by linarith))
    change δ * (M+1) = ε at h
    linarith
  let proj (i : Fin 3) := PiLp.proj 2 (𝕜 := ℝ) (fun _ : Fin 3 => ℝ) i
  choose S T hS hT herr using fun i =>
    approximate_by_affine_envelopes hK hne hcv ((proj i).contDiff.comp hf) hδ
  let v (i : Fin 3) := envelope (S i) (hS i) - envelope (T i) (hT i)
  let q (x : R3) := e.symm (fun i => v i x)
  let F := Finset.univ.biUnion (fun i => comparisons (S i) ∪ comparisons (T i))
  refine ⟨q, F, e.symm.continuous.comp (continuous_pi (fun i =>
    (continuous_envelope _ _).sub (continuous_envelope _ _))), ?_⟩
  intro x
  choose a ha hma using fun i => active_formula (S i) (hS i) x
  choose b hb hmb using fun i => active_formula (T i) (hT i) x
  let A := e.symm.toLinearEquiv.toLinearMap.toAffineMap.comp (AffineMap.pi fun i => a i - b i)
  have hcell (y : R3) (hy : KeepsSigns F x y) (i : Fin 3) :
      envelope (S i) (hS i) y = a i y ∧ (∀ s ∈ S i, s y ≤ a i y) ∧
      envelope (T i) (hT i) y = b i y ∧ (∀ t ∈ T i, t y ≤ b i y) := by
    have subi : comparisons (S i) ∪ comparisons (T i) ⊆ F := Finset.subset_biUnion_of_mem (fun j => comparisons (S j) ∪ comparisons (T j)) (Finset.mem_univ i)
    have hs := hma i y (hy.mono (Finset.subset_union_left.trans subi))
    have ht := hmb i y (hy.mono (Finset.subset_union_right.trans subi))
    exact ⟨hs.1, hs.2, ht⟩
  refine ⟨A, ?_, ?_⟩
  · intro y hy
    apply e.symm.injective.eq_iff.mpr
    funext i
    change envelope _ _ y - envelope _ _ y = a i y - b i y
    rw [(hcell y hy i).1, (hcell y hy i).2.2.1]
  · intro y hy hc
    have hcomp (i : Fin 3) : fderiv ℝ (⇑(proj i) ∘ f) y = (proj i).comp (fderiv ℝ f y) := by
      exact ((proj i).hasFDerivAt.comp y (hf.differentiable (by simp) y).hasFDerivAt).fderiv
    have hv (i : Fin 3) : ‖v i y - proj i (f y)‖ ≤ δ ∧
        ‖((a i).linear.toContinuousLinearMap - (b i).linear.toContinuousLinearMap) -
          (proj i).comp (fderiv ℝ f y)‖ ≤ δ := by
      obtain ⟨h₁, ha', h₂, hb'⟩ := hcell y hc i
      obtain ⟨h₃, h₄⟩ := herr i y hy _ (ha i) _ (hb i) ha' hb'
      rw [hcomp] at h₄
      constructor
      · change ‖(envelope _ _ y - envelope _ _ y) - _‖ ≤ δ
        rw [h₁, h₂]
        simpa only [dist_eq_norm, Function.comp_apply] using h₃.le
      · simpa only [dist_eq_norm] using h₄.le
    have norm_bound (z : R3) (c : ℝ) (hc : 0 ≤ c) (hz : ∀ i, ‖proj i z‖ ≤ c) : ‖z‖ ≤ M*c := by
      have he : ‖e z‖ ≤ c := (pi_norm_le_iff_of_nonneg hc).mpr hz
      have hh := e.symm.toContinuousLinearMap.le_opNorm (e z)
      exact (show ‖z‖ ≤ M * ‖e z‖ by simpa [M] using hh).trans
        (mul_le_mul_of_nonneg_left he hM)
    constructor
    · rw [dist_eq_norm]
      exact (norm_bound _ δ hδ.le (fun i => (hv i).1)).trans_lt hsmall
    · rw [dist_eq_norm]
      apply lt_of_le_of_lt _ hsmall
      apply ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hM hδ.le)
      intro z
      rw [mul_assoc]
      apply norm_bound _ _ (mul_nonneg hδ.le (norm_nonneg _))
      intro i
      exact ((ContinuousLinearMap.le_opNorm _ z).trans
        (mul_le_mul_of_nonneg_right (hv i).2 (norm_nonneg z)))

end Submission.Lib.AffineApproximation
