import Submission.LoopPartition

open LeanEval.Combinatorics.HoneycombConnectiveConstant

namespace Submission.LocalConfiguration

open Submission.Helpers Submission.MidEdge Submission.Geometry Submission.Observable
  Submission.WalkOperations Submission.LocalCancellation

abbrev LocalWalkConfiguration (domain : FiniteDomain) (startEdge : HoneycombEdge)
    (vertex : HoneycombVertex) :=
  Σ target : Fin 3, Σ length : Fin domain.vertices.card,
    {walk : MidEdgeWalkData length.1 //
      walk ∈ domainMidEdgeWalksTo domain startEdge (incidentEdge vertex target) length.1}

abbrev LocalTrivialConfiguration (startEdge : HoneycombEdge) (vertex : HoneycombVertex) :=
  {target : Fin 3 // incidentEdge vertex target = startEdge}

abbrev AugmentedLocalConfiguration (domain : FiniteDomain) (startEdge : HoneycombEdge)
    (vertex : HoneycombVertex) :=
  LocalTrivialConfiguration startEdge vertex ⊕ LocalWalkConfiguration domain startEdge vertex

noncomputable def localWalkContribution (domain : FiniteDomain) (startEdge : HoneycombEdge)
    (vertex : HoneycombVertex) (configuration : LocalWalkConfiguration domain startEdge vertex) : ℂ :=
  localDisplacement vertex configuration.1 * walkWeight startEdge configuration.2.2.1

noncomputable def localConfigurationContribution (domain : FiniteDomain)
    (startEdge : HoneycombEdge) (vertex : HoneycombVertex)
    (configuration : AugmentedLocalConfiguration domain startEdge vertex) : ℂ :=
  match configuration with
  | .inl trivial => localDisplacement vertex trivial.1
  | .inr walk => localWalkContribution domain startEdge vertex walk

lemma localTrivialConfiguration_sum (startEdge : HoneycombEdge) (vertex : HoneycombVertex) :
    (∑ direction : Fin 3, localDisplacement vertex direction *
      (if incidentEdge vertex direction = startEdge then 1 else 0)) =
    ∑ trivial : LocalTrivialConfiguration startEdge vertex,
      localDisplacement vertex trivial.1 := by
  calc
    _ = ∑ direction : Fin 3, if incidentEdge vertex direction = startEdge then
          localDisplacement vertex direction else 0 := by
        apply Finset.sum_congr rfl
        intro direction _
        split <;> simp_all
    _ = ∑ direction ∈ (Finset.univ.filter fun direction : Fin 3 =>
          incidentEdge vertex direction = startEdge), localDisplacement vertex direction := by
        rw [Finset.sum_filter]
    _ = _ := Finset.sum_subtype _ (by simp) _

lemma localWalkConfiguration_sum (domain : FiniteDomain) (startEdge : HoneycombEdge)
    (vertex : HoneycombVertex) :
    (∑ configuration : LocalWalkConfiguration domain startEdge vertex,
      localWalkContribution domain startEdge vertex configuration) =
    ∑ direction : Fin 3, localDisplacement vertex direction *
      nontrivialObservable domain startEdge (incidentEdge vertex direction) := by
  rw [Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro direction _
  rw [Fintype.sum_sigma]
  calc
    (∑ length : Fin domain.vertices.card,
        ∑ walk : {walk : MidEdgeWalkData length.1 //
          walk ∈ domainMidEdgeWalksTo domain startEdge
            (incidentEdge vertex direction) length.1},
          localWalkContribution domain startEdge vertex ⟨direction, length, walk⟩) =
      ∑ length : Fin domain.vertices.card,
        ∑ walk ∈ domainMidEdgeWalksTo domain startEdge
          (incidentEdge vertex direction) length.1,
          localDisplacement vertex direction * walkWeight startEdge walk := by
      apply Finset.sum_congr rfl
      intro length _
      exact (Finset.sum_subtype (M := ℂ) _ (fun walk => Iff.rfl)
        (fun walk => localDisplacement vertex direction * walkWeight startEdge walk)).symm
    _ = ∑ length ∈ Finset.range domain.vertices.card,
        ∑ walk ∈ domainMidEdgeWalksTo domain startEdge
          (incidentEdge vertex direction) length,
          localDisplacement vertex direction * walkWeight startEdge walk := by
      exact Fin.sum_univ_eq_sum_range (fun length =>
        ∑ walk ∈ domainMidEdgeWalksTo domain startEdge
          (incidentEdge vertex direction) length,
          localDisplacement vertex direction * walkWeight startEdge walk)
        domain.vertices.card
    _ = localDisplacement vertex direction *
        nontrivialObservable domain startEdge (incidentEdge vertex direction) := by
      simp only [nontrivialObservable]
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro length length_mem
      rw [Finset.mul_sum]

theorem localObservableSum_eq_configuration_sum (domain : FiniteDomain)
    (startEdge : HoneycombEdge) (vertex : HoneycombVertex) :
    localObservableSum domain startEdge vertex =
      ∑ configuration : AugmentedLocalConfiguration domain startEdge vertex,
        localConfigurationContribution domain startEdge vertex configuration := by
  rw [localObservableSum]
  change (∑ direction : Fin 3, localDisplacement vertex direction *
    parafermionicObservable domain startEdge (incidentEdge vertex direction)) = _
  simp_rw [parafermionicObservable]
  rw [show (∑ direction : Fin 3,
      localDisplacement vertex direction *
        ((if incidentEdge vertex direction = startEdge then 1 else 0) +
          nontrivialObservable domain startEdge (incidentEdge vertex direction))) =
      (∑ direction : Fin 3, localDisplacement vertex direction *
        (if incidentEdge vertex direction = startEdge then 1 else 0)) +
      ∑ direction : Fin 3, localDisplacement vertex direction *
        nontrivialObservable domain startEdge (incidentEdge vertex direction) by
    simp_rw [mul_add]
    exact Finset.sum_add_distrib]
  rw [localTrivialConfiguration_sum, ← localWalkConfiguration_sum]
  rw [Fintype.sum_sum_type]
  rfl

end Submission.LocalConfiguration
