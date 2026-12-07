-- Adapted from this LOT tree, o058/x0145 at 045cb13, HilbertBall.lean.
-- Adapted from this LOT tree, o008/x0024 at 4f740b0, HilbertBall.lean.
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.Normed.Module.WeakDual
import Mathlib.Analysis.LocallyConvex.WeakSpace
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Analysis.Normed.Operator.Compact.Basic
import Mathlib.Analysis.SpecificLimits.Basic

/-! # Lifting limits of graph-bounded sections to the closed Hilbert ball -/

noncomputable section

namespace Submission.Obl.Weinstein__perturbedRampUpperLimit.ReferenceFlow.HilbertBall

open Set Metric InnerProductSpace Filter
open scoped Topology

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]

/-- Riesz representation transports weak-star compactness of the dual ball to
the weak topology of the real Hilbert space. -/
theorem weak_ball_compact (R : ℝ) :
    IsCompact ((toWeakSpace ℝ X) '' closedBall 0 R) := by
  let U := InnerProductSpace.toDual ℝ X
  let W (f : WeakDual ℝ X) := toWeakSpace ℝ X (U.symm f.toStrongDual)
  have hc : Continuous W := by
    apply WeakBilin.continuous_of_continuous_eval (topDualPairing ℝ X).flip
    intro ℓ
    change Continuous (fun f : WeakDual ℝ X => ℓ (U.symm f.toStrongDual))
    have he (f : WeakDual ℝ X) : ℓ (U.symm f.toStrongDual) = f (U.symm ℓ) := by
      calc
        _ = inner ℝ (U.symm ℓ) (U.symm f.toStrongDual) := InnerProductSpace.toDual_symm_apply.symm
        _ = inner ℝ (U.symm f.toStrongDual) (U.symm ℓ) := real_inner_comm ..
        _ = _ := InnerProductSpace.toDual_symm_apply
    simp only [he]
    exact WeakDual.eval_continuous _
  have h := (WeakDual.isCompact_closedBall (0 : StrongDual ℝ X) R).image hc
  convert h using 1
  ext y
  constructor
  · rintro ⟨x,hx,rfl⟩
    refine ⟨StrongDual.toWeakDual (U x),?_,?_⟩
    · change U x ∈ closedBall 0 R
      simpa only [mem_closedBall_zero_iff,U.norm_map] using hx
    · change toWeakSpace ℝ X (U.symm (U x)) = _
      rw [U.symm_apply_apply]
  · rintro ⟨f,hf,rfl⟩
    refine ⟨U.symm f.toStrongDual,?_,rfl⟩
    change f.toStrongDual ∈ closedBall 0 R at hf
    simpa only [mem_closedBall_zero_iff,U.symm.norm_map] using hf

/-- A bounded sequence in a Hilbert domain whose linear images converge in
norm has its limit in the image of the same closed ball. -/
theorem closed_image_ball {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (T : X →L[ℝ] Z) (R : ℝ) : IsClosed (T '' closedBall 0 R) := by
  have hc := ((weak_ball_compact (X := X) R).image (WeakSpace.map T).continuous).isClosed
  have h := hc.preimage (toWeakSpaceCLM ℝ Z).continuous
  convert h using 1
  ext z
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact ⟨toWeakSpace ℝ X x,⟨x,hx,rfl⟩,rfl⟩
  · rintro ⟨_,⟨x,hx,rfl⟩,hz⟩
    exact ⟨x,hx,(toWeakSpace ℝ Z).injective hz⟩

/-- On a graph ball the weak value of an injective physical embedding
controls each compact observation uniformly. -/
theorem observable_modulus {Y Z : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] (J : X →L[ℝ] Y) (hJ : Function.Injective J)
    (D : X →L[ℝ] Z) (hD : IsCompactOperator D) (R : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > (0:ℝ), ∀ x, ‖x‖ ≤ R → ‖J x‖ < δ → ‖D x‖ < ε := by
  by_contra! h
  choose v hv hj hd using fun n : ℕ => h ((n:ℝ)+1)⁻¹ (by positivity)
  obtain ⟨K,hK,hsub⟩ := IsCompactOperator.image_closedBall_subset_compact (f := D.toLinearMap) hD R
  obtain ⟨z,_,k,hk,hz⟩ := hK.tendsto_subseq (x := fun n => D (v n))
    (fun n => hsub ⟨_,mem_closedBall_zero_iff.mpr (hv n),rfl⟩)
  have hj0 : Tendsto (fun n => J (v n)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    exact squeeze_zero (fun _ => norm_nonneg _) (fun n => (hj n).le)
      (by simpa only [one_div] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)))
  have hm : (0,z) ∈ (J.prod D) '' closedBall 0 R :=
    (closed_image_ball (J.prod D) R).mem_of_tendsto ((hj0.comp hk.tendsto_atTop).prodMk_nhds hz)
      (.of_forall fun n => ⟨v (k n),mem_closedBall_zero_iff.mpr (hv _),rfl⟩)
  obtain ⟨w,_,hw⟩ := hm
  have j0 : J w = 0 := congrArg Prod.fst hw
  have d0 : D w = z := congrArg Prod.snd hw
  have hw0 := hJ (j0.trans J.map_zero.symm)
  have bound : ε ≤ ‖z‖ := le_of_tendsto_of_tendsto' tendsto_const_nhds hz.norm (fun n => hd (k n))
  rw [← d0,hw0,map_zero,norm_zero] at bound
  exact (not_le_of_gt hε) bound

end Submission.Obl.Weinstein__perturbedRampUpperLimit.ReferenceFlow.HilbertBall
