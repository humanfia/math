import Submission.Observable

open LeanEval.Combinatorics.HoneycombConnectiveConstant

namespace Submission.LocalCancellation

open Submission.Helpers Submission.MidEdge Submission.Phase Submission.Geometry
  Submission.WalkOperations Submission.Observable


noncomputable def tripletMultiplier (incoming target : Fin 3) : ℂ :=
  if target.1 = incoming.1 then 1
  else criticalFugacity * cis (-(5 / 8 : ℝ) * turnAngle incoming target)


private theorem triplet_phase_expanded :
    1 + criticalFugacity * hexRotation * cis (5 * Real.pi / 24) +
      criticalFugacity * starRingEnd ℂ hexRotation * cis (-(5 * Real.pi / 24)) = 0 := by
  simpa [parafermionPhase, cis_neg] using triplet_phase_cancellation


private theorem cis_add_two_pi (angle : ℝ) :
    cis (angle + 2 * Real.pi) = cis angle := by
  unfold cis
  rw [show ((angle + 2 * Real.pi : ℝ) : ℂ) * Complex.I =
      (angle : ℂ) * Complex.I + 2 * Real.pi * Complex.I by push_cast; ring]
  rw [Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]


private theorem hexRotation_sq : hexRotation ^ 2 = starRingEnd ℂ hexRotation := by
  unfold hexRotation
  rw [cis_pow, cis_neg]
  norm_num only [Nat.cast_ofNat]
  rw [show (2 : ℝ) * (2 * Real.pi / 3) =
    -(2 * Real.pi / 3) + 2 * Real.pi by ring, cis_add_two_pi]


private theorem conj_hexRotation_sq :
    (starRingEnd ℂ hexRotation) ^ 2 = hexRotation := by
  have conjugated := congrArg (starRingEnd ℂ) hexRotation_sq
  simpa using conjugated


private theorem hexRotation_mul_conj :
    hexRotation * starRingEnd ℂ hexRotation = 1 := by
  unfold hexRotation
  rw [cis_neg, ← cis_add]
  simp [cis]


private theorem edgeVector_triplet_cancellation (incoming : Fin 3) :
    ∑ target : Fin 3, edgeVector target * tripletMultiplier incoming target = 0 := by
  fin_cases incoming
  · norm_num [Fin.sum_univ_succ, tripletMultiplier, edgeVector, turnAngle, turnSign]
    rw [show 5 / 8 * (Real.pi / 3) = 5 * Real.pi / 24 by ring]
    convert triplet_phase_expanded using 1; ring
  · norm_num [Fin.sum_univ_succ, tripletMultiplier, edgeVector, turnAngle, turnSign]
    rw [show 5 / 8 * (Real.pi / 3) = 5 * Real.pi / 24 by ring]
    calc
      _ = hexRotation *
          (1 + criticalFugacity * hexRotation * cis (5 * Real.pi / 24) +
            criticalFugacity * starRingEnd ℂ hexRotation *
              cis (-(5 * Real.pi / 24))) := by
        rw [mul_add, mul_add, mul_one]
        rw [show hexRotation *
            (criticalFugacity * hexRotation * cis (5 * Real.pi / 24)) =
          criticalFugacity * hexRotation ^ 2 * cis (5 * Real.pi / 24) by ring]
        rw [hexRotation_sq]
        rw [show hexRotation *
            (criticalFugacity * starRingEnd ℂ hexRotation *
              cis (-(5 * Real.pi / 24))) =
          criticalFugacity * (hexRotation * starRingEnd ℂ hexRotation) *
            cis (-(5 * Real.pi / 24)) by ring]
        rw [hexRotation_mul_conj]
        ring
      _ = 0 := by rw [triplet_phase_expanded]; ring
  · norm_num [Fin.sum_univ_succ, tripletMultiplier, edgeVector, turnAngle, turnSign]
    rw [show 5 / 8 * (Real.pi / 3) = 5 * Real.pi / 24 by ring]
    calc
      _ = starRingEnd ℂ hexRotation *
          (1 + criticalFugacity * hexRotation * cis (5 * Real.pi / 24) +
            criticalFugacity * starRingEnd ℂ hexRotation *
              cis (-(5 * Real.pi / 24))) := by
        rw [mul_add, mul_add, mul_one]
        rw [show starRingEnd ℂ hexRotation *
            (criticalFugacity * hexRotation * cis (5 * Real.pi / 24)) =
          criticalFugacity * (hexRotation * starRingEnd ℂ hexRotation) *
            cis (5 * Real.pi / 24) by ring]
        rw [hexRotation_mul_conj]
        rw [show starRingEnd ℂ hexRotation *
            (criticalFugacity * starRingEnd ℂ hexRotation *
              cis (-(5 * Real.pi / 24))) =
          criticalFugacity * (starRingEnd ℂ hexRotation) ^ 2 *
            cis (-(5 * Real.pi / 24)) by ring]
        rw [conj_hexRotation_sq]
        ring
      _ = 0 := by rw [triplet_phase_expanded]; ring


noncomputable def localDisplacement (vertex : HoneycombVertex) (direction : Fin 3) : ℂ :=
  edgeEmbedding (incidentEdge vertex direction) - vertexEmbedding vertex


private theorem localDisplacement_eq (vertex : HoneycombVertex) (direction : Fin 3) :
    localDisplacement vertex direction =
      (if vertex.side then -edgeVector direction else edgeVector direction) / 2 := by
  rw [localDisplacement, edgeEmbedding_incident]
  ring


theorem local_triplet_cancellation (vertex : HoneycombVertex) (incoming : Fin 3) :
    ∑ target : Fin 3,
      localDisplacement vertex target * tripletMultiplier incoming target = 0 := by
  rw [show (∑ target : Fin 3,
      localDisplacement vertex target * tripletMultiplier incoming target) =
      (if vertex.side then (-1 : ℂ) / 2 else 1 / 2) *
        ∑ target : Fin 3, edgeVector target * tripletMultiplier incoming target by
    simp_rw [localDisplacement_eq]
    split <;> simp only [Finset.mul_sum] <;> apply Finset.sum_congr rfl <;>
      intro direction _ <;> ring]
  rw [edgeVector_triplet_cancellation]
  simp


theorem walkWeight_extendWalk {n : ℕ} (startEdge : HoneycombEdge)
    (walk : MidEdgeWalkData n) (newEndDirection : Fin 3) :
    walkWeight startEdge (extendWalk walk newEndDirection) =
      walkWeight startEdge walk * criticalFugacity *
        cis (-(5 / 8 : ℝ) * turnAngle walk.endDirection newEndDirection) := by
  unfold walkWeight
  rw [extendWalk_winding, pow_succ]
  rw [show -(5 / 8 : ℝ) *
      (midEdgeWinding startEdge walk + turnAngle walk.endDirection newEndDirection) =
    -(5 / 8 : ℝ) * midEdgeWinding startEdge walk +
      -(5 / 8 : ℝ) * turnAngle walk.endDirection newEndDirection by ring]
  rw [cis_add]
  push_cast
  ring


noncomputable def walkTripletContribution {n : ℕ} (vertex : HoneycombVertex)
    (startEdge : HoneycombEdge) (walk : MidEdgeWalkData n) (incoming target : Fin 3) : ℂ :=
  if target.1 = incoming.1 then
    localDisplacement vertex target * walkWeight startEdge walk
  else
    localDisplacement vertex target * walkWeight startEdge (extendWalk walk target)


theorem walk_triplet_cancellation {n : ℕ} (vertex : HoneycombVertex)
    (startEdge : HoneycombEdge) (walk : MidEdgeWalkData n) (incoming : Fin 3)
    (walkIncoming : walk.endDirection = incoming) :
    ∑ target : Fin 3, walkTripletContribution vertex startEdge walk incoming target = 0 := by
  rw [show (∑ target : Fin 3,
      walkTripletContribution vertex startEdge walk incoming target) =
      walkWeight startEdge walk *
        ∑ target : Fin 3, localDisplacement vertex target *
          tripletMultiplier incoming target by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro target _
    unfold walkTripletContribution tripletMultiplier
    split
    · ring
    · rw [walkWeight_extendWalk, walkIncoming]
      ring]
  rw [local_triplet_cancellation]
  ring


def nextDirection (direction : Fin 3) : Fin 3 :=
  ⟨(direction.1 + 1) % 3, Nat.mod_lt _ (by omega)⟩


def previousDirection (direction : Fin 3) : Fin 3 :=
  ⟨(direction.1 + 2) % 3, Nat.mod_lt _ (by omega)⟩


private theorem edgeVector_pair_cancellation (omitted : Fin 3) :
    edgeVector (nextDirection omitted) * (starRingEnd ℂ parafermionPhase) ^ 4 +
      edgeVector (previousDirection omitted) * parafermionPhase ^ 4 = 0 := by
  fin_cases omitted
  · simpa [nextDirection, previousDirection, edgeVector] using pair_phase_cancellation
  · calc
      _ = hexRotation *
          (hexRotation * (starRingEnd ℂ parafermionPhase) ^ 4 +
            starRingEnd ℂ hexRotation * parafermionPhase ^ 4) := by
        norm_num [nextDirection, previousDirection, edgeVector]
        rw [mul_add]
        rw [show hexRotation *
            (hexRotation * (starRingEnd ℂ parafermionPhase) ^ 4) =
          hexRotation ^ 2 * (starRingEnd ℂ parafermionPhase) ^ 4 by ring]
        rw [hexRotation_sq]
        rw [show hexRotation *
            (starRingEnd ℂ hexRotation * parafermionPhase ^ 4) =
          (hexRotation * starRingEnd ℂ hexRotation) * parafermionPhase ^ 4 by ring]
        rw [hexRotation_mul_conj]
        ring
      _ = 0 := by rw [pair_phase_cancellation]; ring
  · calc
      _ = starRingEnd ℂ hexRotation *
          (hexRotation * (starRingEnd ℂ parafermionPhase) ^ 4 +
            starRingEnd ℂ hexRotation * parafermionPhase ^ 4) := by
        norm_num [nextDirection, previousDirection, edgeVector]
        rw [mul_add]
        rw [show starRingEnd ℂ hexRotation *
            (hexRotation * (starRingEnd ℂ parafermionPhase) ^ 4) =
          (hexRotation * starRingEnd ℂ hexRotation) *
            (starRingEnd ℂ parafermionPhase) ^ 4 by ring]
        rw [hexRotation_mul_conj]
        rw [show starRingEnd ℂ hexRotation *
            (starRingEnd ℂ hexRotation * parafermionPhase ^ 4) =
          (starRingEnd ℂ hexRotation) ^ 2 * parafermionPhase ^ 4 by ring]
        rw [conj_hexRotation_sq]
        ring
      _ = 0 := by rw [pair_phase_cancellation]; ring


private theorem localDisplacement_pair_cancellation (vertex : HoneycombVertex)
    (omitted : Fin 3) :
    localDisplacement vertex (nextDirection omitted) *
        (starRingEnd ℂ parafermionPhase) ^ 4 +
      localDisplacement vertex (previousDirection omitted) *
        parafermionPhase ^ 4 = 0 := by
  rw [localDisplacement_eq, localDisplacement_eq]
  split
  · calc
      _ = (-1 / 2 : ℂ) *
          (edgeVector (nextDirection omitted) *
              (starRingEnd ℂ parafermionPhase) ^ 4 +
            edgeVector (previousDirection omitted) * parafermionPhase ^ 4) := by ring
      _ = 0 := by rw [edgeVector_pair_cancellation]; ring
  · calc
      _ = (1 / 2 : ℂ) *
          (edgeVector (nextDirection omitted) *
              (starRingEnd ℂ parafermionPhase) ^ 4 +
            edgeVector (previousDirection omitted) * parafermionPhase ^ 4) := by ring
      _ = 0 := by rw [edgeVector_pair_cancellation]; ring


private theorem phase_of_winding_sub_four_pi_div_three (baseWinding : ℝ) :
    cis (-(5 / 8 : ℝ) * (baseWinding - 4 * Real.pi / 3)) =
      cis (-(5 / 8 : ℝ) * baseWinding) *
        (starRingEnd ℂ parafermionPhase) ^ 4 := by
  rw [show -(5 / 8 : ℝ) * (baseWinding - 4 * Real.pi / 3) =
    -(5 / 8 : ℝ) * baseWinding + 4 * (5 * Real.pi / 24) by ring]
  rw [cis_add]
  rw [show cis (4 * (5 * Real.pi / 24)) = cis (5 * Real.pi / 24) ^ 4 by
    symm
    simpa using cis_pow (5 * Real.pi / 24) 4]
  unfold parafermionPhase
  rw [cis_neg]
  simp


private theorem phase_of_winding_add_four_pi_div_three (baseWinding : ℝ) :
    cis (-(5 / 8 : ℝ) * (baseWinding + 4 * Real.pi / 3)) =
      cis (-(5 / 8 : ℝ) * baseWinding) * parafermionPhase ^ 4 := by
  rw [show -(5 / 8 : ℝ) * (baseWinding + 4 * Real.pi / 3) =
    -(5 / 8 : ℝ) * baseWinding + 4 * (-(5 * Real.pi / 24)) by ring]
  rw [cis_add]
  rw [show cis (4 * (-(5 * Real.pi / 24))) = cis (-(5 * Real.pi / 24)) ^ 4 by
    symm
    simpa using cis_pow (-(5 * Real.pi / 24)) 4]
  rfl


theorem local_pair_cancellation (vertex : HoneycombVertex) (omitted : Fin 3)
    (baseWinding commonWeight : ℝ) :
    localDisplacement vertex (nextDirection omitted) *
        (commonWeight * cis (-(5 / 8 : ℝ) *
          (baseWinding - 4 * Real.pi / 3))) +
      localDisplacement vertex (previousDirection omitted) *
        (commonWeight * cis (-(5 / 8 : ℝ) *
          (baseWinding + 4 * Real.pi / 3))) = 0 := by
  rw [phase_of_winding_sub_four_pi_div_three,
    phase_of_winding_add_four_pi_div_three]
  calc
    _ = (commonWeight : ℂ) * cis (-(5 / 8 : ℝ) * baseWinding) *
        (localDisplacement vertex (nextDirection omitted) *
            (starRingEnd ℂ parafermionPhase) ^ 4 +
          localDisplacement vertex (previousDirection omitted) *
            parafermionPhase ^ 4) := by ring
    _ = 0 := by rw [localDisplacement_pair_cancellation]; ring

end Submission.LocalCancellation
