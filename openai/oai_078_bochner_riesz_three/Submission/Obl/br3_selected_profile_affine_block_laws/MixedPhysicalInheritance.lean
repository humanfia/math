/-
Adapted from this LOT tree, obligation o134, branch x0483, commit 816af6ce246dc5efa8c94c79dbfa5a54fcc08539.
Source: Submission/Obl/br3_selected_critical_information_profile/MixedPhysicalInheritance.lean.
Relocated to o210 by x0837; all earlier attributions are retained below.
-/

import Submission.Obl.br3_selected_profile_affine_block_laws.MixedCriticalSelection
import Submission.Obl.br3_selected_profile_affine_block_laws.HomogeneousRecovery
import Submission.Obl.br3_selected_profile_affine_block_laws.RealPhysicalHomogeneity
import Submission.Obl.br3_selected_profile_affine_block_laws.HomogeneousCongruence
import Submission.Obl.br3_selected_profile_affine_block_laws.GridObservationPartitions

namespace Submission.Obl.br3_selected_profile_affine_block_laws.PhysicalProfile

open Finset Filter Topology
open Submission.Obl.br3_isotropic_uniform_rate_gap
open Submission.Lib.BR3DepthProfiles Submission.Lib.BR3Homogenization.ProfileSelection
open scoped Classical

noncomputable def mixedPhysicalProfile (profile : ℕ → ℝ) (j : ℕ) : ℝ :=
  profile (Encodable.encode ((densePhysicalTest j, false, 0) : MixedDenseTest))

variable {γ β m : ℝ} (S : CriticalSequence γ β m)
  (normal : ∀ l, Fin (S.data l).m → ℝ)
  (D : ℕ → {z : Fin 5 → ℝ // z ∈ matchedProfileDomain m}) (E : ℕ → ℝ) (hE0 : E 0 = 0)
  (H : HomogeneousCriticalSelection S (mixedTestCapacity D E)
    (mixedParentObservation S normal D) (mixedChildObservation S normal D E))

private theorem parentDepth_eta (j : ℕ) (i : Fin (denseParentSize j)) :
    denseParentDepth D j i = fun c => testPoint D (densePhysicalTest j).parent i c.castSucc := rfl

private theorem childDepth_eta (j : ℕ) (i : Fin (denseChildSize j)) :
    denseChildDepth D j i = fun c => testPoint D (densePhysicalTest j).child i c.castSucc := rfl

include hE0

/-- The single mixed selector retains all physical dense exponents on
EVERY later dominated law. Its harmless depth-zero scalar is forgotten,
without taking another subsequence or choosing another profile. -/
theorem mixedPhysical_inherited (ψ : ℕ → ℕ) (hψ : StrictMono ψ)
    (K : ℕ → ℝ) (q : ∀ l, Fin (S.data (H.index (ψ l))).n × Fin (S.data (H.index (ψ l))).m → ℝ)
    (hK : ∀ l, 0 < K l) (hq : ∀ l ω, 0 ≤ q l ω) (hq1 : ∀ l, ∑ ω, q l ω = 1)
    (hcost : Tendsto (fun l => Real.log (K l) / Real.log (1 / S.ρ (H.index (ψ l)))) atTop (𝓝 0))
    (hdom : ∀ l ω, q l ω ≤ K l * (H.partition.parts (H.index (ψ l)) (H.tag (ψ l))).law ω) :
    DensePhysicalHomogeneity (fun l => S.ρ (H.index (ψ l))) D q
      (fun _ => Prod.fst) (fun l => (S.data (H.index (ψ l))).V)
      (fun l => (S.data (H.index (ψ l))).A₀)
      (fun l ω => (S.data (H.index (ψ l))).c ω.2)
      (fun l ω => normal (H.index (ψ l)) ω.2) (mixedPhysicalProfile H.profile) := by
  letI : ∀ l, Nonempty (Fin (S.data l).n × Fin (S.data l).m) := criticalSource_nonempty S
  intro T
  let j := Encodable.encode ((T, false, 0) : MixedDenseTest)
  have hh := H.inherited_reindex ψ hψ K q hK hq hq1 hcost hdom j
  have htime (l : ℕ) (ω : Fin (S.data (H.index (ψ l))).n × Fin (S.data (H.index (ψ l))).m) :
      |(S.data (H.index (ψ l))).c ω.2| ≤ 1 := by
    obtain ⟨h0, h1⟩ := ((S.data (H.index (ψ l))).time ω.2).1
    exact abs_le.mpr ⟨by linarith only [h0], h1⟩
  have hZ0 := scalarGrid_zero_entropy_tendsto_zero
    (fun l => S.precision_pos _) (fun l => S.precision_lt_one _)
    (S.precision_tendsto.comp (H.index_mono.comp hψ).tendsto_atTop) q hq hq1
    (fun l ω => (S.data (H.index (ψ l))).c ω.2) htime
  have heq (l : ℕ) : Obs.ent (q l)
      (scalarGridObservation (S.ρ (H.index (ψ l))) (mixedScalarDepth E j)
        (mixedScalarValue S normal (H.index (ψ l)) j)) =
      Obs.ent (q l) (scalarGridObservation (S.ρ (H.index (ψ l))) 0
        (fun ω => (S.data (H.index (ψ l))).c ω.2)) := by
    apply Obs.ent_congr
    intro ω ω'
    simp only [scalarGridObservation_eq_iff, mixedScalarDepth, mixedScalarValue,
      j, mixedDenseTest_encode, hE0, Bool.false_eq_true, ite_false]
  have hZ : Tendsto (fun l => Obs.ent (q l)
      (scalarGridObservation (S.ρ (H.index (ψ l))) (mixedScalarDepth E j)
        (mixedScalarValue S normal (H.index (ψ l)) j)) /
      Real.log (1 / S.ρ (H.index (ψ l)))) atTop (𝓝 0) := by
    simp only [heq]
    simpa only [obs_ent_canonical, Function.comp_def] using hZ0
  have hpure := homogeneous_forget_extra_child
    (fun l => S.ρ (H.index (ψ l))) q
    (fun l => mixedParentObservation S normal D (H.index (ψ l)) j)
    (fun l => criticalTupleObservation S normal denseChildSize (denseChildTime D) (denseChildDepth D)
      (H.index (ψ l)) (mixedPhysicalIndex j))
    (fun l => scalarGridObservation (S.ρ (H.index (ψ l))) (mixedScalarDepth E j)
      (mixedScalarValue S normal (H.index (ψ l)) j))
    hq hq1 (fun l => S.precision_pos _) (fun l => S.precision_lt_one _) hh (by simpa only [obs_ent_canonical] using hZ)
  have hprofile : mixedPhysicalProfile H.profile (Encodable.encode T) =
      H.profile (Encodable.encode ((T, false, 0) : MixedDenseTest)) := by
    simp only [mixedPhysicalProfile, densePhysicalTest_encode]
  rw [hprofile]
  refine homogeneous_congr_partitions _ _ _ _ _ _ ?_ ?_ hpure
  · intro l ω ω'
    dsimp only [testParentAt, mixedParentObservation, denseParentObservation,
      criticalTupleObservation, physicalParentAt]
    simp only [Prod.mk.injEq, physicalTupleObservation_eq_iff_raw, physicalTupleAt_eq_iff_raw]
    simp only [parentDepth_eta, denseParentTime, denseParentSize, testPoint,
      mixedPhysicalIndex, j, mixedDenseTest_encode, densePhysicalTest_encode]
    rw [mixedDenseTest_encode ((T, false, 0) : MixedDenseTest), densePhysicalTest_encode T]
  · intro l ω ω'
    dsimp only [testChildAt, criticalTupleObservation]
    simp only [physicalTupleObservation_eq_iff_raw, physicalTupleAt_eq_iff_raw]
    simp only [childDepth_eta, denseChildTime, denseChildSize, testPoint,
      mixedPhysicalIndex, j, mixedDenseTest_encode, densePhysicalTest_encode]
    rw [mixedDenseTest_encode ((T, false, 0) : MixedDenseTest), densePhysicalTest_encode T]

theorem mixedPhysical_initial :
    DensePhysicalHomogeneity (fun l => S.ρ (H.index l)) D
      (fun l => Function.uncurry (H.seq.data l).p)
      (fun _ => Prod.fst) (fun l => (S.data (H.index l)).V) (fun l => (S.data (H.index l)).A₀)
      (fun l ω => (S.data (H.index l)).c ω.2) (fun l ω => normal (H.index l) ω.2)
      (mixedPhysicalProfile H.profile) := by
  apply mixedPhysical_inherited S normal D E hE0 H id strictMono_id (fun _ => 1)
    (fun l => Function.uncurry (H.seq.data l).p) (fun _ => zero_lt_one)
    (fun l ω => (H.seq.data l).nonneg ω.1 ω.2)
    (fun l => by rw [Fintype.sum_prod_type]; exact (H.seq.data l).prob)
  · simpa only [Real.log_one, zero_div] using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0))
  · intro l ω
    rw [← H.seq_law]
    simp only [one_mul]
    exact le_rfl

end Submission.Obl.br3_selected_profile_affine_block_laws.PhysicalProfile
