import Mathlib
import ChallengeDeps
import Submission.Lib.HS304LocalInterfaces

/-!
# Compactification of a compact additive action

Developed on parent o004 by x0003. The action fixes infinity and is jointly
continuous there by compactness of saturations of compact subsets. A compact
exhaustion of X supplies a countable basis at infinity, hence metrizability.
-/

namespace Submission.Obl.hs304_compactification

open Set Filter Topology TopologicalSpace

theorem onePoint_secondCountable (X : Type*) [TopologicalSpace X]
    [LocallyCompactSpace X] [T2Space X] [SecondCountableTopology X] :
    SecondCountableTopology (OnePoint X) := by
  let K := CompactExhaustion.choice X
  let B : Set (Set (OnePoint X)) :=
    (fun s : Set X => OnePoint.some '' s) '' countableBasis X ∪
      range (fun n : ℕ => (OnePoint.some '' K n)ᶜ)
  have hBcount : B.Countable :=
    ((countable_countableBasis X).image _).union (countable_range _)
  have hBopen : ∀ U ∈ B, IsOpen U := by
    rintro U (⟨s, hs, rfl⟩ | ⟨n, rfl⟩)
    · exact OnePoint.isOpen_image_coe.mpr (isOpen_of_mem_countableBasis hs)
    · exact (OnePoint.isClosed_image_coe.mpr
        ⟨(K.isCompact n).isClosed, K.isCompact n⟩).isOpen_compl
  apply (isTopologicalBasis_of_isOpen_of_nhds hBopen ?_).secondCountableTopology hBcount
  intro x U hx hU
  induction x using OnePoint.rec with
  | infty =>
      obtain ⟨s, hs, hsU⟩ := OnePoint.hasBasis_nhds_infty.mem_iff.mp (hU.mem_nhds hx)
      obtain ⟨n, hn⟩ := K.exists_superset_of_isCompact hs.2
      refine ⟨(OnePoint.some '' K n)ᶜ, Or.inr ⟨n, rfl⟩,
        OnePoint.infty_notMem_image_coe, ?_⟩
      rw [OnePoint.compl_image_coe]
      exact (union_subset_union (image_mono (compl_subset_compl.mpr hn)) (Subset.refl _)).trans hsU
  | coe x =>
      obtain ⟨s, hs, hxs, hsU⟩ := (isBasis_countableBasis X).exists_subset_of_mem_open hx
        (hU.preimage OnePoint.continuous_coe)
      exact ⟨OnePoint.some '' s, Or.inl ⟨s, hs, rfl⟩,
        mem_image_of_mem _ hxs, image_subset_iff.mpr hsU⟩

theorem onePoint_metrizable (X : Type*) [TopologicalSpace X]
    [LocallyCompactSpace X] [T2Space X] [SecondCountableTopology X] :
    MetrizableSpace (OnePoint X) := by
  have := onePoint_secondCountable X
  infer_instance

open Set Filter Topology

/-- Extend an additive action by fixing the point at infinity. -/
def onePointAddAction (K X : Type*) [AddMonoid K] [AddAction K X] :
    AddAction K (OnePoint X) where
  vadd a := OnePoint.map (a +ᵥ ·)
  zero_vadd x := by
    induction x using OnePoint.rec with
    | infty => rfl
    | coe x => exact congrArg OnePoint.some (zero_vadd K x)
  add_vadd a b x := by
    induction x using OnePoint.rec with
    | infty => rfl
    | coe x => exact congrArg OnePoint.some (add_vadd a b x)

section Extension

variable (K X : Type*) [AddGroup K] [TopologicalSpace K] [CompactSpace K]
variable [TopologicalSpace X] [T2Space X] [AddAction K X] [ContinuousVAdd K X]

/-- The extended action is jointly continuous, including at infinity.
The proof uses compactness of the saturation of each compact subset of `X`. -/
theorem continuousVAdd_onePointAddAction :
    @ContinuousVAdd K (OnePoint X) (onePointAddAction K X).toVAdd _ _ := by
  letI := onePointAddAction K X
  constructor
  apply continuous_iff_continuousAt.mpr
  intro q
  rcases q with ⟨a, x⟩
  induction x using OnePoint.rec with
  | infty =>
      change Tendsto (fun q : K × OnePoint X =>
        OnePoint.map (q.1 +ᵥ ·) q.2) (𝓝 (a, OnePoint.infty))
          (𝓝 (OnePoint.infty : OnePoint X))
      rw [OnePoint.hasBasis_nhds_infty.tendsto_right_iff]
      intro s hs
      let C : Set X := (fun q : K × X => q.1 +ᵥ q.2) '' (univ ×ˢ s)
      have hC : IsCompact C := (isCompact_univ.prod hs.2).image continuous_vadd
      have hCclosed : IsClosed (OnePoint.some '' C) :=
        OnePoint.isClosed_image_coe.mpr ⟨hC.isClosed, hC⟩
      have hCnhds : (OnePoint.some '' C)ᶜ ∈ 𝓝 (OnePoint.infty : OnePoint X) :=
        hCclosed.isOpen_compl.mem_nhds OnePoint.infty_notMem_image_coe
      filter_upwards [continuous_snd.continuousAt.eventually hCnhds] with q hq
      rcases q with ⟨b, y⟩
      induction y using OnePoint.rec with
      | infty => exact Or.inr rfl
      | coe y =>
          left
          refine ⟨b +ᵥ y, ?_, rfl⟩
          intro hy
          apply hq
          refine ⟨y, ?_, rfl⟩
          exact ⟨(-b, b +ᵥ y), ⟨mem_univ _, hy⟩, neg_vadd_vadd b y⟩
  | coe x =>
      have he : IsOpenEmbedding (fun q : K × X => (q.1, (q.2 : OnePoint X))) :=
        IsOpenEmbedding.id.prodMap OnePoint.isOpenEmbedding_coe
      apply (he.continuousAt_iff (x := (a, x))).mp
      change ContinuousAt (fun q : K × X => (↑(q.1 +ᵥ q.2) : OnePoint X)) (a, x)
      exact (OnePoint.continuous_coe.comp continuous_vadd).continuousAt

/-- Faithfulness is preserved because the finite part embeds injectively. -/
theorem faithfulVAdd_onePointAddAction [FaithfulVAdd K X] :
    @FaithfulVAdd K (OnePoint X) (onePointAddAction K X).toVAdd := by
  letI := onePointAddAction K X
  refine ⟨fun {a b} h => ?_⟩
  apply FaithfulVAdd.eq_of_vadd_eq_vadd (P := X)
  intro x
  exact OnePoint.coe_injective (h (x : OnePoint X))

end Extension

end Submission.Obl.hs304_compactification

theorem Submission.hs304_compactification :
    Submission.Lib.HS304LocalInterfaces.Compactification := by
  intro K X _ _ _ _ _ _ _ _ _ _ _
  exact ⟨Submission.Obl.hs304_compactification.onePointAddAction K X,
    Submission.Obl.hs304_compactification.continuousVAdd_onePointAddAction K X,
    fun _ _ => rfl, fun _ => rfl,
    Submission.Obl.hs304_compactification.onePoint_metrizable X⟩
