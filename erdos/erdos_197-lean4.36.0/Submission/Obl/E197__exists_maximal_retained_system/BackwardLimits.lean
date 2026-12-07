import Submission.Lib.RankedDilation

open Filter Function MeasureTheory Set TopologicalSpace
open scoped Topology

namespace Submission.Obl.E197__exists_maximal_retained_system

open Submission.Lib.RankedDilation

private noncomputable local instance : MetricSpace Entry := metrizableSpaceMetric Entry

def backwardLimits (P : Law) : Set Law := {Q | Accumulates P Q}

/-- The cluster set of a backward orbit is closed and invariant in both directions.
Its image in the ambient space of laws represents the subsequences in `Accumulates`. -/
theorem backwardLimits_of_action {S : Set Law} (hS : IsCompact S) (T : S ≃ₜ S)
    (forward : ∀ P : S, ((T P).val : Measure Entry) = dilate 2 P.val)
    (backward : ∀ (n : ℕ) (P : S),
      (((T.symm^[n]) P).val : Measure Entry) = dilate ((2 : ℝ)⁻¹ ^ n) P.val) (a : S) :
    IsCompact (backwardLimits a.val) ∧ (backwardLimits a.val).Nonempty ∧
    (∃ R : backwardLimits a.val ≃ₜ backwardLimits a.val,
      ∀ P, ((R P).val : Measure Entry) = dilate 2 P.val) ∧
    ∀ P ∈ backwardLimits a.val, ∀ Q, Accumulates P Q → Q ∈ backwardLimits a.val := by
  have : MetrizableSpace Law := instMetrizableSpaceProbabilityMeasure Entry
  have : CompactSpace S := isCompact_iff_compactSpace.mp hS
  let orbit (n : ℕ) := (T.symm^[n]) a
  let F := Filter.map orbit atTop
  let K := {y : S | ClusterPt y F}
  have hclosed : IsClosed K := isClosed_setOfPred_clusterPt
  have hne : K.Nonempty := exists_clusterPt_of_compactSpace F
  have hshift : Filter.map T.symm F = F := by
    have step : T.symm ∘ orbit = orbit ∘ (fun n : ℕ ↦ n + 1) := by
      funext n
      exact (iterate_succ_apply' _ _ _).symm
    change Filter.map T.symm (Filter.map orbit atTop) = _
    rw [Filter.map_map, step, ← Filter.map_map, Filter.map_add_atTop_eq_nat]
  have hshift' : Filter.map T F = F := by
    calc
      _ = Filter.map T (Filter.map T.symm F) := congrArg _ hshift.symm
      _ = F := by simp [Filter.map_map, Function.comp_def]
  have hback : MapsTo T.symm K K := fun y hy ↦
    (show ClusterPt y F from hy).map T.symm.continuous.continuousAt hshift.le
  have hinv (y : S) : y ∈ K ↔ T y ∈ K := by
    refine ⟨fun hy ↦ (show ClusterPt y F from hy).map T.continuous.continuousAt hshift'.le, ?_⟩
    intro hy
    simpa using hback hy
  let Y := Subtype.val '' K
  have hY : IsCompact Y := hclosed.isCompact.image continuous_subtype_val
  have repr : backwardLimits a.val = Y := by
    ext Q
    constructor
    · rintro ⟨seq, k, hk, hs, hrows⟩
      have heq (n : ℕ) : (orbit (k n)).val = seq n :=
        ProbabilityMeasure.toMeasure_injective ((backward (k n) a).trans (hrows n).symm)
      have hQ : Q ∈ S := hS.isClosed.mem_of_tendsto hs
        (.of_forall fun n ↦ heq n ▸ (orbit (k n)).property)
      refine ⟨⟨Q, hQ⟩, ?_, rfl⟩
      have hsub : Tendsto (orbit ∘ k) atTop (𝓝 (⟨Q, hQ⟩ : S)) :=
        tendsto_subtype_rng.mpr (by simpa only [Function.comp_apply, heq] using hs)
      exact MapClusterPt.of_comp hk.tendsto_atTop hsub.mapClusterPt
    · rintro ⟨y, hy, rfl⟩
      obtain ⟨k, hk, hs⟩ := (show MapClusterPt y atTop orbit from hy).tendsto_subseq
      exact ⟨fun n ↦ (orbit (k n)).val, k, hk, continuous_subtype_val.continuousAt.tendsto.comp hs,
        fun n ↦ backward (k n) a⟩
  rw [repr]
  let incl : K ≃ₜ Y := Topology.IsEmbedding.subtypeVal.homeomorphImage K
  let restricted := T.subtype hinv
  let R := (incl.symm.trans restricted).trans incl
  refine ⟨hY, hne.image _, ⟨R, ?_⟩, ?_⟩
  · intro P
    obtain ⟨y, rfl⟩ := incl.surjective P
    have eq : R (incl y) = incl (restricted y) := by simp [R]
    rw [eq]
    exact forward y.val
  · rintro _ ⟨y, hy, rfl⟩ Q ⟨seq, k, _, hs, hrows⟩
    apply hY.isClosed.mem_of_tendsto hs
    apply Eventually.of_forall
    intro n
    refine ⟨(T.symm^[k n]) y, hback.iterate (k n) hy, ?_⟩
    exact ProbabilityMeasure.toMeasure_injective ((backward (k n) y).trans (hrows n).symm)

end Submission.Obl.E197__exists_maximal_retained_system
