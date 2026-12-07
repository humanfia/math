-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Topology/Attachment/GluingSigmaCompactness.lean, DifferentialGeometry/Topology/Manifold/PartitionOfUnity/Concentrated.lean, DifferentialGeometry/Topology/Manifold/Gluing/PartitionOfUnity.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Mathlib.Topology.Gluing
import Mathlib.Topology.Compactness.SigmaCompact
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.SplitIfs

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Topology/Attachment/GluingSigmaCompactness.lean ======
section


open Set

namespace TopCat.GlueData

universe u
variable (D : TopCat.GlueData.{u})

theorem sigmaCompactSpace [Countable D.J] [∀ i, SigmaCompactSpace (D.U i)] :
    SigmaCompactSpace D.toGlueData.glued := by
  apply isSigmaCompact_univ_iff.mp
  have hcover : (⋃ i, Set.range (D.toGlueData.ι i)) = Set.univ := by
    apply Set.eq_univ_of_forall
    intro x
    obtain ⟨i, z, rfl⟩ := D.ι_jointly_surjective x
    exact Set.mem_iUnion.mpr ⟨i, Set.mem_range_self z⟩
  rw [← hcover]
  exact isSigmaCompact_iUnion _ fun i => isSigmaCompact_range (D.toGlueData.ι i).hom.continuous

end TopCat.GlueData
end
-- ====== end DifferentialGeometry/Topology/Attachment/GluingSigmaCompactness.lean ======

-- ====== begin DifferentialGeometry/Topology/Manifold/PartitionOfUnity/Concentrated.lean ======
section


section

open Function Set
open scoped Manifold ContDiff Topology BigOperators

noncomputable section

namespace SmoothPartitionOfUnity

universe uI uE uH uM

variable {ι : Type uI} [Finite ι] {E : Type uE} [NormedAddCommGroup E]
  [NormedSpace ℝ E] {H : Type uH} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type uM} [TopologicalSpace M]
  [ChartedSpace H M] {s : Set M}

def concentrate (f : SmoothPartitionOfUnity ι I M s) (i₀ : ι)
    (β : C^∞⟮I, M; 𝓘(ℝ), ℝ⟯) (hβ : ∀ x, β x ∈ Icc (0 : ℝ) 1) :
    SmoothPartitionOfUnity ι I M s := by
  classical
  letI := Fintype.ofFinite ι
  refine {
    toFun := fun i => ⟨fun x => (1 - β x) * f i x + if i = i₀ then β x else 0, ?_⟩
    locallyFinite' := locallyFinite_of_finite _
    nonneg' := ?_
    sum_eq_one' := ?_
    sum_le_one' := ?_ }
  · apply ContMDiff.add
    · exact (contMDiff_const.sub β.contMDiff).mul (f i).contMDiff
    · show ContMDiff I 𝓘(ℝ, ℝ) _ (fun x : M => if i = i₀ then β x else 0)
      split_ifs
      · exact β.contMDiff
      · exact contMDiff_const
  · intro i x
    apply add_nonneg (mul_nonneg (sub_nonneg.mpr (hβ x).2) (f.nonneg i x))
    split_ifs
    · exact (hβ x).1
    · exact le_rfl
  · intro x hx
    rw [finsum_eq_sum_of_fintype]
    change ∑ i, ((1 - β x) * f i x + if i = i₀ then β x else 0) = 1
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true,
      show ∑ i, f i x = 1 by simpa only [finsum_eq_sum_of_fintype] using f.sum_eq_one hx,
      mul_one, sub_add_cancel]
  · intro x
    rw [finsum_eq_sum_of_fintype]
    change ∑ i, ((1 - β x) * f i x + if i = i₀ then β x else 0) ≤ 1
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    have hf : ∑ i, f i x ≤ 1 := by simpa only [finsum_eq_sum_of_fintype] using f.sum_le_one x
    nlinarith [mul_le_mul_of_nonneg_left hf (sub_nonneg.mpr (hβ x).2)]

theorem concentrate_apply (f : SmoothPartitionOfUnity ι I M s) (i₀ : ι)
    (β : C^∞⟮I, M; 𝓘(ℝ), ℝ⟯) (hβ : ∀ x, β x ∈ Icc (0 : ℝ) 1) (i : ι) (x : M) :
    letI := Classical.decEq ι
    f.concentrate i₀ β hβ i x = (1 - β x) * f i x + if i = i₀ then β x else 0 := rfl

theorem concentrate_apply_of_eq_one (f : SmoothPartitionOfUnity ι I M s) (i₀ : ι)
    (β : C^∞⟮I, M; 𝓘(ℝ), ℝ⟯) (hβ : ∀ x, β x ∈ Icc (0 : ℝ) 1)
    {x : M} (hx : β x = 1) (i : ι) :
    letI := Classical.decEq ι
    f.concentrate i₀ β hβ i x = if i = i₀ then 1 else 0 := by
  classical
  simp only [concentrate_apply, hx, sub_self, zero_mul, zero_add]

theorem isSubordinate_concentrate (f : SmoothPartitionOfUnity ι I M s) (i₀ : ι)
    (β : C^∞⟮I, M; 𝓘(ℝ), ℝ⟯) (hβ : ∀ x, β x ∈ Icc (0 : ℝ) 1)
    {U : ι → Set M} (hf : f.IsSubordinate U) (hs : tsupport β ⊆ U i₀) :
    (f.concentrate i₀ β hβ).IsSubordinate U := by
  classical
  intro i
  change tsupport (fun x => (1 - β x) * f i x + if i = i₀ then β x else 0) ⊆ U i
  apply Set.Subset.trans (tsupport_add _ _)
  apply Set.union_subset
  · exact (tsupport_mul_subset_right).trans (hf i)
  · by_cases hi : i = i₀
    · simpa only [hi, ite_true] using hs
    · simp only [hi, ↓reduceIte]
      change tsupport (0 : M → ℝ) ⊆ U i
      rw [tsupport_zero]
      exact empty_subset _

end SmoothPartitionOfUnity

end

end

section

set_option autoImplicit false

open Set Filter Topology
open scoped ContDiff Manifold

namespace SmoothPartitionOfUnity

variable {ι E H M : Type*} [Finite ι]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]

theorem exists_isSubordinate_eq_single_near
    {K : Set M} (hK : IsClosed K) (U : ι → Set M) (hU : ∀ i, IsOpen (U i))
    (hcover : K ⊆ ⋃ i, U i) (i₀ : ι) {x₀ : M} (hx₀ : x₀ ∈ U i₀) :
    letI := Classical.decEq ι
    ∃ ρ : SmoothPartitionOfUnity ι I M K, ρ.IsSubordinate U ∧
      ∃ W : Set M, IsOpen W ∧ x₀ ∈ W ∧
        ∀ x ∈ W, ∀ i, ρ i x = if i = i₀ then 1 else 0 := by
  classical
  obtain ⟨ρ, hρ⟩ := exists_isSubordinate I hK U hU hcover
  obtain ⟨f, _, hf⟩ := (SmoothBumpFunction.nhds_basis_tsupport (I := I) x₀).mem_iff.mp
    ((hU i₀).mem_nhds hx₀)
  let β : C^∞⟮I, M; 𝓘(ℝ), ℝ⟯ := ⟨f, f.contMDiff⟩
  have hβ : ∀ x, β x ∈ Icc (0 : ℝ) 1 := fun _ => f.mem_Icc
  have hβsupp : tsupport β ⊆ U i₀ := hf
  have hβone : ∀ᶠ x in 𝓝 x₀, β x = 1 := f.eventuallyEq_one
  obtain ⟨W, hWsub, hWopen, hxW⟩ := mem_nhds_iff.mp hβone
  refine ⟨ρ.concentrate i₀ β hβ, ρ.isSubordinate_concentrate i₀ β hβ hρ hβsupp,
    W, hWopen, hxW, ?_⟩
  intro x hx i
  exact ρ.concentrate_apply_of_eq_one i₀ β hβ (hWsub hx) i

end SmoothPartitionOfUnity

end
end
-- ====== end DifferentialGeometry/Topology/Manifold/PartitionOfUnity/Concentrated.lean ======

-- ====== begin DifferentialGeometry/Topology/Manifold/Gluing/PartitionOfUnity.lean ======
section


section

noncomputable section
open Set
open scoped Manifold ContDiff Topology

namespace TopCat.GlueData

universe u
variable (D : TopCat.GlueData.{u})

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [ChartedSpace H D.toGlueData.glued] [IsManifold I ∞ D.toGlueData.glued]
  [T2Space D.toGlueData.glued]

theorem exists_smoothPartitionOfUnity_chartRange_eq_single_near
    [Finite D.J] [∀ i, SigmaCompactSpace (D.U i)]
    {K : Set D.toGlueData.glued} (hK : IsClosed K) (i₀ : D.J) (z₀ : D.U i₀) :
    letI := Classical.decEq D.J
    ∃ mu : SmoothPartitionOfUnity D.J I D.toGlueData.glued K,
      mu.IsSubordinate (fun i => Set.range (D.toGlueData.ι i)) ∧
      ∃ W : Set D.toGlueData.glued, IsOpen W ∧ D.toGlueData.ι i₀ z₀ ∈ W ∧
        ∀ x ∈ W, ∀ i, mu i x = if i = i₀ then 1 else 0 := by
  let : SigmaCompactSpace D.toGlueData.glued := D.sigmaCompactSpace
  exact SmoothPartitionOfUnity.exists_isSubordinate_eq_single_near hK
    (fun i => Set.range (D.toGlueData.ι i))
    (fun i => (D.ι_isOpenEmbedding i).isOpen_range)
    (fun x _ => by
      obtain ⟨i, z, rfl⟩ := D.ι_jointly_surjective x
      exact Set.mem_iUnion.mpr ⟨i, Set.mem_range_self z⟩)
    i₀ (Set.mem_range_self z₀)

end TopCat.GlueData

end

end
end
-- ====== end DifferentialGeometry/Topology/Manifold/Gluing/PartitionOfUnity.lean ======
