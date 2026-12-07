import Submission.E8OrbitSemanticsReachable
import Submission.E8OrbitCertificateEntries

namespace Submission.E8OrbitSemantics

open Submission.E8OrbitData
open Submission.E8WeightLabels Submission.E8WeylReduce

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem validIndex_of_lt (i : Nat) (hi : i < orbitNodes.size) :
    validIndex orbitMap orbitNodes i = true := by
  exact E8OrbitCertificate.valid_index i hi

private theorem validIndex_facts_of_true
    (map : OrbitMap) (nodes : Array OrbitNode)
    (index : Nat) (hi : index < nodes.size)
    (h : validIndex map nodes index = true) :
    map.getD (packedKey nodes[index]!.label) nodes.size = index ∧
      match nodes[index]!.parent with
      | none => nodes[index]!.label = seedLabel nodes[index]!.seed
      | some (parent, j) =>
          parent < index ∧ parent < nodes.size ∧
            map.getD (packedKey nodes[parent]!.label) nodes.size = parent ∧
            nodes[index]!.label = nodes[parent]!.label.reflect j ∧
            nodes[index]!.seed = nodes[parent]!.seed := by
  unfold validIndex validIndexCore at h
  rw [if_pos hi] at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  refine ⟨h.1, ?_⟩
  cases hp : nodes[index]!.parent with
  | none =>
      rw [hp] at h
      exact of_decide_eq_true h.2
  | some p =>
      rcases p with ⟨parent, j⟩
      rw [hp] at h
      simp only [Bool.and_eq_true, beq_iff_eq] at h
      rcases h.2 with
        ⟨⟨⟨⟨hparent, hparentSize⟩, hmap⟩, hlabel⟩, hseed⟩
      exact ⟨of_decide_eq_true hparent,
        of_decide_eq_true hparentSize, hmap,
        of_decide_eq_true hlabel, of_decide_eq_true hseed⟩

theorem validIndex_facts (i : Nat) (hi : i < orbitNodes.size) :
    orbitMap.getD (packedKey orbitNodes[i]!.label) orbitNodes.size = i ∧
      match orbitNodes[i]!.parent with
      | none => orbitNodes[i]!.label = seedLabel orbitNodes[i]!.seed
      | some (parent, j) =>
          parent < i ∧ parent < orbitNodes.size ∧
            orbitMap.getD (packedKey orbitNodes[parent]!.label)
                orbitNodes.size = parent ∧
            orbitNodes[i]!.label = orbitNodes[parent]!.label.reflect j ∧
            orbitNodes[i]!.seed = orbitNodes[parent]!.seed := by
  exact validIndex_facts_of_true orbitMap orbitNodes i hi
    (validIndex_of_lt i hi)

end Submission.E8OrbitSemantics
