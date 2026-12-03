/-
Adapted from this LOT tree, obligation o134, branch x0483, commit 816af6ce246dc5efa8c94c79dbfa5a54fcc08539.
Source: Submission/Obl/br3_selected_critical_information_profile/MixedInitialRealHomogeneity.lean.
Relocated to o210 by x0837; all earlier attributions are retained below.
-/

import Submission.Obl.br3_selected_profile_affine_block_laws.MixedPhysicalInheritance

namespace Submission.Obl.br3_selected_profile_affine_block_laws.PhysicalProfile

open Finset Filter Topology
open Submission.Lib.BR3DepthProfiles Submission.Lib.BR3Homogenization.ProfileSelection
open Submission.Lib.BR3Homogenization.ObservationHomogenization
open scoped Classical

/-- Select the homogeneous exponent of each fixed REAL parent/child test
once. Every later subpower-dominated source law inherits that same entropy
and sampled-surprise limit, after any strict precision subsequence. -/
theorem exists_initial_real_mixed_physical_profiles {γ β m : ℝ}
    (S : CriticalSequence γ β m) (normal : ∀ l, Fin (S.data l).m → ℝ)
    (D : ℕ → {z : Fin 5 → ℝ // z ∈ matchedProfileDomain m}) (hD : DenseRange D)
    (E : ℕ → ℝ) (hE0 : E 0 = 0)
    (H : HomogeneousCriticalSelection S (mixedTestCapacity D E)
      (mixedParentObservation S normal D) (mixedChildObservation S normal D E))
    (hm : 0 ≤ m) {kp kc : ℕ} (flag : Bool)
    (Qp : Fin kp → {z : Fin 5 → ℝ // z ∈ matchedProfileDomain m})
    (Qc : Fin kc → {z : Fin 5 → ℝ // z ∈ matchedProfileDomain m}) :
    ∃ a : ℝ, Tendsto (realTestCenters D hD (mixedPhysicalProfile H.profile) flag Qp Qc) atTop (𝓝 a) ∧
      ∀ (ψ : ℕ → ℕ), StrictMono ψ →
      ∀ (K : ℕ → ℝ) (q : ∀ l, Fin (S.data (H.index (ψ l))).n × Fin (S.data (H.index (ψ l))).m → ℝ),
        (∀ l, 0 < K l) → (∀ l ω, 0 ≤ q l ω) → (∀ l, ∑ ω, q l ω = 1) →
        Tendsto (fun l => Real.log (K l) / Real.log (1 / S.ρ (H.index (ψ l)))) atTop (𝓝 0) →
        (∀ l ω, q l ω ≤ K l * (H.partition.parts (H.index (ψ l)) (H.tag (ψ l))).law ω) →
        Homogeneous (fun l => S.ρ (H.index (ψ l))) q
          (fun l => physicalParentAt (Ω := Fin (S.data (H.index (ψ l))).n × Fin (S.data (H.index (ψ l))).m)
            (n := (S.data (H.index (ψ l))).n) (S.ρ (H.index (ψ l))) m flag (fun j => (Qp j).val)
            (fun ω => (S.data (H.index (ψ l))).c ω.2) (fun ω => normal (H.index (ψ l)) ω.2)
            Prod.fst (S.data (H.index (ψ l))).V (S.data (H.index (ψ l))).A₀)
          (fun l => physicalTupleAt (Ω := Fin (S.data (H.index (ψ l))).n × Fin (S.data (H.index (ψ l))).m)
            (n := (S.data (H.index (ψ l))).n) (S.ρ (H.index (ψ l))) m (fun j => (Qc j).val)
            (fun ω => (S.data (H.index (ψ l))).c ω.2) (fun ω => normal (H.index (ψ l)) ω.2)
            Prod.fst (S.data (H.index (ψ l))).V (S.data (H.index (ψ l))).A₀) a := by
  letI := criticalSource_nonempty S
  let ρ := fun l => S.ρ (H.index l)
  let p : (l : ℕ) → Fin (S.data (H.index l)).n × Fin (S.data (H.index l)).m → ℝ :=
    fun l => Function.uncurry (H.seq.data l).p
  have hp (l : ℕ) (ω) : 0 ≤ p l ω := (H.seq.data l).nonneg ω.1 ω.2
  have hp1 (l : ℕ) : ∑ ω, p l ω = 1 := by
    simpa only [p, Fintype.sum_prod_type, Function.uncurry_apply_pair] using! (H.seq.data l).prob
  have hρlim : Tendsto ρ atTop (𝓝 0) := S.precision_tendsto.comp H.index_mono.tendsto_atTop
  obtain ⟨a, ha, _⟩ := exists_physical_real_dense_limit hm D hD ρ
    (fun l => S.precision_pos _) (fun l => S.precision_lt_one _) hρlim
    p hp hp1 (fun _ => Prod.fst) (fun l => (S.data (H.index l)).V) (fun l => (S.data (H.index l)).A₀)
    (fun l ω => (S.data (H.index l)).c ω.2) (fun l ω => normal (H.index l) ω.2)
    (mixedPhysicalProfile H.profile) (mixedPhysical_initial S normal D E hE0 H) flag Qp Qc
  refine ⟨a, ha, ?_⟩
  intro ψ hψ K q hK hq hq1 hcost hdom
  exact physical_real_of_dense_centers hm D hD (fun l => S.ρ (H.index (ψ l)))
    (fun l => S.precision_pos _) (fun l => S.precision_lt_one _)
    (S.precision_tendsto.comp (H.index_mono.comp hψ).tendsto_atTop)
    q hq hq1 (fun _ => Prod.fst) (fun l => (S.data (H.index (ψ l))).V)
    (fun l => (S.data (H.index (ψ l))).A₀)
    (fun l ω => (S.data (H.index (ψ l))).c ω.2) (fun l ω => normal (H.index (ψ l)) ω.2)
    (mixedPhysicalProfile H.profile) (mixedPhysical_inherited S normal D E hE0 H ψ hψ K q hK hq hq1 hcost hdom)
    flag Qp Qc ha

end Submission.Obl.br3_selected_profile_affine_block_laws.PhysicalProfile
