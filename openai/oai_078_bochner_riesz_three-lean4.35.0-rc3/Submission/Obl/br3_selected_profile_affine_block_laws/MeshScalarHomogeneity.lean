/-
Adapted from this LOT tree, obligation o134, branch x0483, commit 816af6ce246dc5efa8c94c79dbfa5a54fcc08539.
Source: Submission/Obl/br3_selected_critical_information_profile/MeshScalarHomogeneity.lean.
Relocated to o210 by x0837; all earlier attributions are retained below.
-/

import Submission.Obl.br3_selected_profile_affine_block_laws.InitialScalarHomogeneity
import Submission.Obl.br3_selected_profile_affine_block_laws.HomogeneousScalarPullback

namespace Submission.Obl.br3_selected_profile_affine_block_laws.PhysicalProfile

open Finset Filter Topology
open Submission.Lib.BR3Homogenization.ProfileSelection
open Submission.Obl.br3_isotropic_uniform_rate_gap
open scoped Classical FiniteApertureMesh

set_option maxHeartbeats 400000 in
/-- Every initially selected real test has ONE exponent on ALL actual
retained mesh processes and every later whole-sample subpower restriction.
The mesh, its scalar subsequence and the current law are chosen afterwards. -/
theorem exists_mesh_real_scalar_profiles {γ β m : ℝ}
    (F : CriticalInput γ β m) (normal : ∀ l, Fin (F.seq.data l).m → ℝ)
    (D : ℕ → {z : Fin 5 → ℝ // z ∈ matchedProfileDomain m}) (hD : DenseRange D)
    (E : ℕ → ℝ) (hE : DenseRange E)
    (H : HomogeneousCriticalSelection F.seq (mixedTestCapacity D E)
      (mixedParentObservation F.seq normal D) (mixedChildObservation F.seq normal D E))
    (hm : 0 ≤ m) {kp : ℕ} (flag kind : Bool)
    (Qp : Fin kp → {z : Fin 5 → ℝ // z ∈ matchedProfileDomain m})
    (d : ℝ) :
    ∃ a : ℝ, Tendsto (realScalarCenters D hD E hE H.profile flag kind Qp d) atTop (𝓝 a) ∧
      ∀ (S : CriticalDyadicMeshes (homogeneousCriticalInput F H)) (ψ : ℕ → ℕ), StrictMono ψ →
      ∀ (K : ℕ → ℝ) (q : ∀ l, (S.mesh (ψ l)).Ω → ℝ),
        (∀ l, 0 < K l) → (∀ l ω, 0 ≤ q l ω) → (∀ l, ∑ ω, q l ω = 1) →
        Tendsto (fun l => Real.log (K l) / Real.log (1 / F.seq.ρ (H.index (S.index (ψ l))))) atTop (𝓝 0) →
        (∀ l ω, q l ω ≤ K l * (S.mesh (ψ l)).p ω) →
        Homogeneous (fun l => F.seq.ρ (H.index (S.index (ψ l)))) q
          (fun l => physicalParentAt (Ω := (S.mesh (ψ l)).Ω)
            (n := (F.seq.data (H.index (S.index (ψ l)))).n)
            (F.seq.ρ (H.index (S.index (ψ l)))) m flag (fun j => (Qp j).val)
            (fun ω => (F.seq.data (H.index (S.index (ψ l)))).c ((S.mesh (ψ l)).source ω).2)
            (fun ω => normal (H.index (S.index (ψ l))) ((S.mesh (ψ l)).source ω).2)
            (fun ω => ((S.mesh (ψ l)).source ω).1)
            (F.seq.data (H.index (S.index (ψ l)))).V (F.seq.data (H.index (S.index (ψ l)))).A₀)
          (fun l => scalarGridObservation (Ω := (S.mesh (ψ l)).Ω)
            (F.seq.ρ (H.index (S.index (ψ l)))) d
            ((if kind then
                (fun z : Fin (F.seq.data (H.index (S.index (ψ l)))).n ×
                  Fin (F.seq.data (H.index (S.index (ψ l)))).m =>
                  normal (H.index (S.index (ψ l))) z.2)
              else
                (fun z : Fin (F.seq.data (H.index (S.index (ψ l)))).n ×
                  Fin (F.seq.data (H.index (S.index (ψ l)))).m =>
                  (F.seq.data (H.index (S.index (ψ l)))).c z.2)) ∘ (S.mesh (ψ l)).source)) a := by
  have hinit := exists_initial_real_scalar_profiles (γ := γ) (β := β) (m := m)
    (kp := kp) F.seq normal D hD E hE H hm flag kind Qp d
  obtain ⟨a, ha, Hreal⟩ := hinit
  refine ⟨a, ha, ?_⟩
  intro S ψ hψ K q hK hq hq1 hcost hdom
  let M := fun l => S.mesh (ψ l)
  let ρ := fun l => F.seq.ρ (H.index (S.index (ψ l)))
  let qsrc : (l : ℕ) → Fin (F.seq.data (H.index (S.index (ψ l)))).n ×
      Fin (F.seq.data (H.index (S.index (ψ l)))).m → ℝ :=
    fun l => Obs.push (q l) (M l).source
  let Ksrc := fun l => K l * (M l).densityBound
  have hMD (l : ℕ) : 0 < (M l).densityBound := zero_lt_one.trans_le (M l).one_le_density
  have hKsrc (l : ℕ) : 0 < Ksrc l := mul_pos (hK l) (hMD l)
  have hqsrc (l : ℕ) (z) : 0 ≤ qsrc l z := Obs.push_nonneg (hq l) (M l).source z
  have hqsrc1 (l : ℕ) : ∑ z, qsrc l z = 1 := (Obs.sum_push (q l) (M l).source).trans (hq1 l)
  have hDcost : Tendsto (fun l => Real.log (M l).densityBound / Real.log (1 / ρ l)) atTop (𝓝 0) :=
    S.density_cost_tendsto.comp hψ.tendsto_atTop
  have hKcost : Tendsto (fun l => Real.log (Ksrc l) / Real.log (1 / ρ l)) atTop (𝓝 0) := by
    have hh := hcost.add hDcost
    simp only [add_zero] at hh
    apply hh.congr'
    apply Eventually.of_forall
    intro l
    dsimp only [Ksrc]
    rw [Real.log_mul (hK l).ne' (hMD l).ne', add_div]
  have hsrcdom (l : ℕ) (z) : qsrc l z ≤ Ksrc l *
      (H.partition.parts (H.index (S.index (ψ l))) (H.tag (S.index (ψ l)))).law z := by
    have hM : Obs.push (M l).p (M l).source z ≤ (M l).densityBound *
        (H.partition.parts (H.index (S.index (ψ l))) (H.tag (S.index (ψ l)))).law z := by
      rw [← H.seq_law]
      exact (M l).original_domination z
    have hpush := Obs.fiberMass_le_mul_of_le (hdom l) (M l).source z
    change qsrc l z ≤ K l * Obs.push (M l).p (M l).source z at hpush
    have hmultiply := mul_le_mul_of_nonneg_left hM (hK l).le
    calc
      _ ≤ _ := hpush
      _ ≤ _ := hmultiply
      _ = _ := by dsimp only [Ksrc]; ring
  have hh := Hreal (S.index ∘ ψ) (S.index_strict.comp hψ) Ksrc qsrc hKsrc hqsrc hqsrc1 hKcost hsrcdom
  apply physical_scalar_homogeneous_of_push
    (Ω := fun l => (M l).Ω)
    (Ψ := fun l => Fin (F.seq.data (H.index (S.index (ψ l)))).n ×
      Fin (F.seq.data (H.index (S.index (ψ l)))).m)
    (N := fun l => (F.seq.data (H.index (S.index (ψ l)))).n)
    (m := m) (kp := kp) (a := a)
    ρ (fun _ => d) q (fun l => (M l).source) (fun _ => Prod.fst)
    (fun l => (F.seq.data (H.index (S.index (ψ l)))).V)
    (fun l => (F.seq.data (H.index (S.index (ψ l)))).A₀)
    (fun l ω => (F.seq.data (H.index (S.index (ψ l)))).c ω.2)
    (fun l ω => normal (H.index (S.index (ψ l))) ω.2)
    (fun l => if kind then (fun z => normal (H.index (S.index (ψ l))) z.2)
      else (fun z => (F.seq.data (H.index (S.index (ψ l)))).c z.2))
    flag (fun j => (Qp j).val)
  convert hh using 1 <;> try rfl
  funext l z
  dsimp only [qsrc, Obs.push]
  unfold Submission.Lib.BR3Transport.fiberMass
  apply sum_congr rfl
  intro ω _
  split_ifs <;> rfl

end Submission.Obl.br3_selected_profile_affine_block_laws.PhysicalProfile
