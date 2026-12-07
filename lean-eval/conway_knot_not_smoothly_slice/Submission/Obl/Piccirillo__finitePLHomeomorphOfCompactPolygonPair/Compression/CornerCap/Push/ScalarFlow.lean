-- Adapted from this LOT tree, o014 (x0096, x0043), f1bea47, Submission/Obl/Piccirillo__vertexMovesOfTopEquivalence/CornerCap/Push/ScalarFlow.lean.
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression.CornerCap.Push.FieldCoordinates

noncomputable section

namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression.CornerCap.Push
section

open Set Filter Topology Manifold
open scoped ContDiff

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_corner_boundary_disk_relative_neat_pushin.exists_compact_scalar_field, obligation o363, Submission/Obl/hs_corner_boundary_disk_relative_neat_pushin/ScalarFlow.lean:18-72, lib 73afa41051ce.
--   where it stands there: section | section | namespace Submission.Obl.hs_corner_boundary_disk_relative_neat_pushin | open Set Filter Topology Manifold Mathoverflow1973 | open scoped ContDiff
/-- A compact regular set admits a compactly supported unit-speed field nearby.
The local derivative-field construction is from pinned `LeanPool.HopfProblem`,
`Recognition/Smale1.lean`, `exists_prescribedDerivativeField`; a second cutoff
makes the field itself compactly supported. -/
theorem exists_compact_scalar_field
    {F M : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [TopologicalSpace M] [ChartedSpace F M] [IsManifold (𝓘(ℝ, F)) ∞ M]
    [T2Space M] [SigmaCompactSpace M]
    {f : M → ℝ} (hf : ContMDiff (𝓘(ℝ, F)) (𝓘(ℝ, ℝ)) ∞ f)
    {K U : Set M} (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U)
    (hreg : ∀ x ∈ K, mvfderiv (𝓘(ℝ, F)) f x ≠ 0) :
    ∃ (V : (x : M) → TangentSpace (𝓘(ℝ, F)) x) (χ : M → ℝ) (W : Set M),
      ContMDiff (𝓘(ℝ, F)) (𝓘(ℝ, F).tangent) ∞
        (fun x => (⟨x, V x⟩ : TangentBundle (𝓘(ℝ, F)) M)) ∧
      ContMDiff (𝓘(ℝ, F)) (𝓘(ℝ, ℝ)) ∞ χ ∧
      IsCompact (closure {x | V x ≠ 0}) ∧ IsOpen W ∧ K ⊆ W ∧ W ⊆ U ∧
      (∀ x ∈ W, χ x = 1) ∧
      (∀ x, mvfderiv (𝓘(ℝ, F)) f x (V x) = χ x ^ 2) ∧
      (∀ x ∉ U, V x = 0) := by
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace F M
  let R := (Smale.ManifoldMorse.criticalPoints F f)ᶜ
  have hR : IsOpen R := (Smale.ManifoldMorse.criticalPoints_isClosed hf).isOpen_compl
  have hKR : K ⊆ R := by
    intro x hx hcrit
    apply hreg x hx
    change mfderiv (𝓘(ℝ, F)) (𝓘(ℝ, ℝ)) f x = 0 at hcrit
    simp only [mvfderiv, hcrit, ContinuousLinearMap.comp_zero]
  obtain ⟨L, hL, hKL, hLU⟩ := exists_compact_between hK (hU.inter hR) (subset_inter hKU hKR)
  obtain ⟨N, hN, hLN, hNU⟩ := exists_compact_between hL (hU.inter hR) hLU
  obtain ⟨χ, hχ, -, hsupp, hone⟩ := exists_contMDiff_support_eq_eq_one_iff
    (I := 𝓘(ℝ, F)) (n := ⊤) isOpen_interior hL.isClosed hLN
  have hχN : tsupport χ ⊆ N := by
    rw [tsupport, hsupp]
    exact closure_minimal interior_subset hN.isClosed
  obtain ⟨V₀, hV₀, hder⟩ := Smale.FlowConstruction.exists_prescribedDerivativeField hf hχ
    (hχN.trans (fun x hx => (hNU hx).2))
  let V : (x : M) → TangentSpace (𝓘(ℝ, F)) x := fun x => χ x • V₀ x
  have hVN : closure {x | V x ≠ 0} ⊆ N := by
    apply closure_minimal ?_ hN.isClosed
    intro x hx
    apply hχN
    apply subset_closure
    intro hz
    apply hx
    simp only [V, hz, zero_smul]
  refine ⟨V, χ, interior L, hχ.smul_section hV₀, hχ,
    hN.of_isClosed_subset isClosed_closure hVN, isOpen_interior, hKL,
    fun x hx => (hLU (interior_subset hx)).1,
    fun x hx => (hone x).mp (interior_subset hx), ?_, ?_⟩
  · intro x
    simp only [V, map_smul, hder, smul_eq_mul, pow_two]
  · intro x hx
    have hz : χ x = 0 := image_eq_zero_of_notMem_tsupport
      (fun hs => hx (hNU (hχN hs)).1)
    simp only [V, hz, zero_smul]

end
end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression.CornerCap.Push
