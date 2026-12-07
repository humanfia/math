import Submission.Obl.Weinstein__contactTangentFraming.NonzeroSection

namespace Submission.Obl.Weinstein__contactTangentFraming

open Bundle Set Filter Function Module
open scoped Manifold ContDiff Topology Quaternion

noncomputable section

variable {E H M ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M] {I : ModelWithCorners ℝ E H}
  [IsManifold I ∞ M] [CompactSpace M] [T2Space M]

/-- A quaternion-valued left multiplication cocycle on a three-manifold has a nowhere-zero
smooth family of local sections transforming by that cocycle. -/
theorem trivialize_quaternion_cocycle (hdim : finrank ℝ E < 4)
    {U : ι → Set M} (ho : ∀ i, IsOpen (U i)) (hcover : ∀ x, ∃ i, x ∈ U i)
    (q : ι → ι → M → ℍ)
    (hq : ∀ i j, ContMDiffOn I 𝓘(ℝ, ℍ) ∞ (q i j) (U i ∩ U j))
    (hid : ∀ i, ∀ x ∈ U i, q i i x = 1)
    (hmul : ∀ i j k, ∀ x ∈ U i ∩ U j ∩ U k, q j k x * q i j x = q i k x) :
    ∃ z : ι → M → ℍ,
      (∀ i, ContMDiffOn I 𝓘(ℝ, ℍ) ∞ (z i) (U i)) ∧
      (∀ i, ∀ x ∈ U i, z i x ≠ 0) ∧
      ∀ i j, ∀ x ∈ U i ∩ U j, z j x = q i j x * z i x := by
  choose ind hInd using hcover
  let L := ContinuousLinearMap.mul ℝ ℍ
  have hL (i j : ι) : ContMDiffOn I 𝓘(ℝ, ℍ →L[ℝ] ℍ) ∞
      (fun x => L (q i j x)) (U i ∩ U j) :=
    L.contMDiff.comp_contMDiffOn (hq i j)
  let Z : VectorBundleCore ℝ M ℍ ι := {
    baseSet := U
    isOpen_baseSet := ho
    indexAt := ind
    mem_baseSet_at := hInd
    coordChange := fun i j x => L (q i j x)
    coordChange_self := fun i x hx v => by change q i i x * v = v; rw [hid i x hx, one_mul]
    continuousOn_coordChange := fun i j => (hL i j).continuousOn
    coordChange_comp := fun i j k x hx v => by
      change q j k x * (q i j x * v) = q i k x * v
      rw [← mul_assoc, hmul i j k x hx] }
  let : Z.IsContMDiff I ∞ := ⟨hL⟩
  obtain ⟨s, hs⟩ := exists_nowhere_zero_section (I := I) (F := ℍ) (V := Z.Fiber)
    (by simpa only [Quaternion.finrank_eq_four] using hdim)
  let (i : ι) : MemTrivializationAtlas (Z.localTriv i) := ⟨⟨i, rfl⟩⟩
  let z (i : ι) (x : M) := ((Z.localTriv i) ⟨x, s x⟩).2
  refine ⟨z, fun i => (Z.localTriv i).contMDiffOn_section_baseSet_iff.mp s.contMDiff.contMDiffOn,
    fun i x hx => ?_, fun i j x hx => ?_⟩
  · change (Z.localTriv i).linearEquivAt ℝ x hx (s x) ≠ 0
    simpa only [ne_eq, EmbeddingLike.map_eq_zero_iff] using hs x
  · change Z.coordChange (Z.indexAt x) j x (s x) =
      Z.coordChange i j x (Z.coordChange (Z.indexAt x) i x (s x))
    exact (Z.coordChange_comp _ _ _ x ⟨⟨hInd x, hx.1⟩, hx.2⟩ (s x)).symm

end

end Submission.Obl.Weinstein__contactTangentFraming
