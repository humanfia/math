import ChallengeDeps
import Submission.AdjointHighestWeight
import Submission.E8Killing
import Submission.FreudenthalTrace
import Submission.SerreAction
import Submission.GeckTargetEndpoint
import Submission.HighestWeightQuotient
import Submission.HighestWeightCyclic
import Submission.IsotypicCertificate
import Submission.LieIsotypicCertificate
import Submission.SurjectivePullback
import Submission.TensorSquareData
import Submission.TargetCharacterData
import Submission.TargetTensorKlimykData
import Submission.TensorLie

namespace Submission.Helpers

open LeanEval.RepresentationTheory
open scoped TensorProduct

noncomputable abbrev CandidateV : Type :=
  Fin 779247 → ℂ

theorem candidateV_finrank : Module.finrank ℂ CandidateV = 779247 := by
  simp [CandidateV]

theorem candidateV_tensor_finrank :
    Module.finrank ℂ (CandidateV ⊗[ℂ] CandidateV) = 779247 * 779247 := by
  simp [CandidateV]

noncomputable def coordinateKernel : Submodule ℂ CandidateV :=
  LinearMap.ker (LinearMap.proj 0)

noncomputable def coordinateOne : CandidateV :=
  Pi.single 1 1

noncomputable def coordinateZero : CandidateV :=
  Pi.single 0 1

theorem coordinateOne_ne_zero : coordinateOne ≠ 0 := by
  intro h
  have h1 := congrFun h (1 : Fin 779247)
  simp [coordinateOne] at h1

theorem coordinateOne_mem_kernel : coordinateOne ∈ coordinateKernel := by
  simp [coordinateKernel, coordinateOne, CandidateV]

theorem coordinateZero_not_mem_kernel : coordinateZero ∉ coordinateKernel := by
  simp [coordinateKernel, coordinateZero, CandidateV]

noncomputable def coordinateKernelLie
    (L : Type*) [LieRing L] [LieAlgebra ℂ L]
    [LieRingModule L CandidateV] [LieModule ℂ L CandidateV]
    [LieModule.IsTrivial L CandidateV] : LieSubmodule ℂ L CandidateV where
  __ := coordinateKernel
  lie_mem := by
    intro x m hm
    rw [trivial_lie_zero]
    exact coordinateKernel.zero_mem

theorem coordinateKernelLie_ne_bot
    (L : Type*) [LieRing L] [LieAlgebra ℂ L]
    [LieRingModule L CandidateV] [LieModule ℂ L CandidateV]
    [LieModule.IsTrivial L CandidateV] : coordinateKernelLie L ≠ ⊥ := by
  intro h
  have hm : coordinateOne ∈ (⊥ : LieSubmodule ℂ L CandidateV) := by
    rw [← h]
    exact coordinateOne_mem_kernel
  change coordinateOne = 0 at hm
  exact coordinateOne_ne_zero hm

theorem coordinateKernelLie_ne_top
    (L : Type*) [LieRing L] [LieAlgebra ℂ L]
    [LieRingModule L CandidateV] [LieModule ℂ L CandidateV]
    [LieModule.IsTrivial L CandidateV] : coordinateKernelLie L ≠ ⊤ := by
  intro h
  apply coordinateZero_not_mem_kernel
  change coordinateZero ∈ coordinateKernelLie L
  rw [h]
  simp

theorem not_irreducible_of_trivial
    (L : Type*) [LieRing L] [LieAlgebra ℂ L]
    [LieRingModule L CandidateV] [LieModule ℂ L CandidateV]
    [LieModule.IsTrivial L CandidateV] :
    ¬ LieModule.IsIrreducible ℂ L CandidateV := by
  intro h
  letI : LieModule.IsIrreducible ℂ L CandidateV := h
  rcases IsSimpleOrder.eq_bot_or_eq_top (coordinateKernelLie L) with hbot | htop
  · exact coordinateKernelLie_ne_bot L hbot
  · exact coordinateKernelLie_ne_top L htop

/-- A concrete certificate for the remaining representation-theoretic data.
The Serre action determines the module instances, enveloping surjectivity gives
irreducibility, and the final equivalence records the 40 tensor-square
isotypic classes. -/
structure CandidateCertificate where
  action : SerreAction.Certificate CandidateV
  enveloping_surjective : Function.Surjective
    (UniversalEnvelopingAlgebra.lift ℂ action.toLieHom)
  tensorComponents :
    letI := action.lieRingModule
    letI := action.lieModule
    (isotypicComponents (UniversalEnvelopingAlgebra ℂ (LieAlgebra.e₈ ℂ))
      (CandidateV ⊗[ℂ] CandidateV)) ≃ Fin 40

/-- A non-circular version of the candidate certificate: the representation is
certified by a cyclic highest vector, and the tensor count is derived from
actual simple summands indexed by the checked multiplicities. -/
structure CandidateSummandCertificate where
  action : SerreAction.Certificate CandidateV
  highest : CandidateV
  cyclic : Function.Surjective (action.orbitMap highest)
  reachable : ∀ v : CandidateV, v ≠ 0 → ∃ u, action.orbitMap v u = highest
  summand :
    letI := action.lieRingModule
    letI := action.lieModule
    TensorSquareData.CopyIndex →
      Submodule (UniversalEnvelopingAlgebra ℂ (LieAlgebra.e₈ ℂ))
        (CandidateV ⊗[ℂ] CandidateV)
  simple :
    letI := action.lieRingModule
    letI := action.lieModule
    ∀ j, IsSimpleModule (UniversalEnvelopingAlgebra ℂ (LieAlgebra.e₈ ℂ)) (summand j)
  span :
    letI := action.lieRingModule
    letI := action.lieModule
    sSup (Set.range summand) = ⊤
  classify :
    letI := action.lieRingModule
    letI := action.lieModule
    ∀ j k, Nonempty
      (summand j ≃ₗ[UniversalEnvelopingAlgebra ℂ (LieAlgebra.e₈ ℂ)] summand k) ↔
        TensorSquareData.copyLabel j = TensorSquareData.copyLabel k

/-- A Lie-level decomposition certificate for the candidate representation. -/
structure CandidateLieSummandCertificate where
  action : SerreAction.Certificate CandidateV
  highest : CandidateV
  cyclic : Function.Surjective (action.orbitMap highest)
  reachable : ∀ v : CandidateV, v ≠ 0 → ∃ u, action.orbitMap v u = highest
  summand :
    letI := action.lieRingModule
    letI := action.lieModule
    TensorSquareData.CopyIndex →
      LieSubmodule ℂ (LieAlgebra.e₈ ℂ) (CandidateV ⊗[ℂ] CandidateV)
  irreducible :
    letI := action.lieRingModule
    letI := action.lieModule
    ∀ j, LieModule.IsIrreducible ℂ (LieAlgebra.e₈ ℂ) (summand j)
  span :
    letI := action.lieRingModule
    letI := action.lieModule
    sSup (Set.range summand) = ⊤
  classify :
    letI := action.lieRingModule
    letI := action.lieModule
    ∀ j k, Nonempty (summand j ≃ₗ⁅ℂ,LieAlgebra.e₈ ℂ⁆ summand k) ↔
      TensorSquareData.copyLabel j = TensorSquareData.copyLabel k

theorem exists_of_candidate
    [LieRingModule (LieAlgebra.e₈ ℂ) CandidateV]
    [LieModule ℂ (LieAlgebra.e₈ ℂ) CandidateV]
    (irreducible : LieModule.IsIrreducible ℂ (LieAlgebra.e₈ ℂ) CandidateV)
    (components :
      (isotypicComponents (UniversalEnvelopingAlgebra ℂ (LieAlgebra.e₈ ℂ))
        (CandidateV ⊗[ℂ] CandidateV)).ncard = 40) :
    ∃ (V : Type) (_ : AddCommGroup V) (_ : Module ℂ V)
      (_ : LieRingModule (LieAlgebra.e₈ ℂ) V) (_ : LieModule ℂ (LieAlgebra.e₈ ℂ) V),
      Module.finrank ℂ V = 779247 ∧
      LieModule.IsIrreducible ℂ (LieAlgebra.e₈ ℂ) V ∧
      (isotypicComponents (UniversalEnvelopingAlgebra ℂ (LieAlgebra.e₈ ℂ))
        (V ⊗[ℂ] V)).ncard = 40 := by
  exact ⟨CandidateV, inferInstance, inferInstance, inferInstance, inferInstance,
    candidateV_finrank, irreducible, components⟩

theorem exists_of_serre_data {V : Type} [AddCommGroup V] [Module ℂ V]
    (finrank : Module.finrank ℂ V = 779247)
    (action : SerreAction.Certificate V)
    (enveloping_surjective : Function.Surjective
      (UniversalEnvelopingAlgebra.lift ℂ action.toLieHom))
    (tensorComponents :
      letI := action.lieRingModule
      letI := action.lieModule
      (isotypicComponents (UniversalEnvelopingAlgebra ℂ (LieAlgebra.e₈ ℂ))
        (V ⊗[ℂ] V)) ≃ Fin 40) :
    ∃ (W : Type) (_ : AddCommGroup W) (_ : Module ℂ W)
      (_ : LieRingModule (LieAlgebra.e₈ ℂ) W) (_ : LieModule ℂ (LieAlgebra.e₈ ℂ) W),
      Module.finrank ℂ W = 779247 ∧
      LieModule.IsIrreducible ℂ (LieAlgebra.e₈ ℂ) W ∧
      (isotypicComponents (UniversalEnvelopingAlgebra ℂ (LieAlgebra.e₈ ℂ))
        (W ⊗[ℂ] W)).ncard = 40 := by
  letI : Nontrivial V := Module.nontrivial_of_finrank_pos (by
    rw [finrank]
    norm_num)
  letI := action.lieRingModule
  letI := action.lieModule
  refine ⟨V, inferInstance, inferInstance, inferInstance, inferInstance,
    finrank, action.isIrreducible_of_enveloping_surjective enveloping_surjective, ?_⟩
  calc
    (isotypicComponents (UniversalEnvelopingAlgebra ℂ (LieAlgebra.e₈ ℂ))
        (V ⊗[ℂ] V)).ncard = (Set.univ : Set (Fin 40)).ncard :=
      Set.ncard_congr' (tensorComponents.trans (Equiv.Set.univ (Fin 40)).symm)
    _ = 40 := by simp

/-- Turn the checked 155-copy tensor decomposition into the benchmark's
40-isotypic-component statement. -/
theorem tensor_ncard_of_checked_summands {V : Type} [AddCommGroup V] [Module ℂ V]
    (action : SerreAction.Certificate V) :
    letI := action.lieRingModule
    letI := action.lieModule
    ∀ (S : TensorSquareData.CopyIndex →
        Submodule (UniversalEnvelopingAlgebra ℂ (LieAlgebra.e₈ ℂ)) (V ⊗[ℂ] V)),
      (∀ j, IsSimpleModule (UniversalEnvelopingAlgebra ℂ (LieAlgebra.e₈ ℂ)) (S j)) →
      sSup (Set.range S) = ⊤ →
      (∀ j k, Nonempty
        (S j ≃ₗ[UniversalEnvelopingAlgebra ℂ (LieAlgebra.e₈ ℂ)] S k) ↔
          TensorSquareData.copyLabel j = TensorSquareData.copyLabel k) →
      (isotypicComponents (UniversalEnvelopingAlgebra ℂ (LieAlgebra.e₈ ℂ))
        (V ⊗[ℂ] V)).ncard = 40 := by
  letI := action.lieRingModule
  letI := action.lieModule
  intro S simple span classify
  exact IsotypicCertificate.ncard_eq_fin 40 S simple span TensorSquareData.copyLabel
    TensorSquareData.copyRepresentative TensorSquareData.copyLabel_representative classify

theorem exists_of_serre_summands {V : Type} [AddCommGroup V] [Module ℂ V]
    (finrank : Module.finrank ℂ V = 779247)
    (action : SerreAction.Certificate V)
    (enveloping_surjective : Function.Surjective
      (UniversalEnvelopingAlgebra.lift ℂ action.toLieHom)) :
    letI := action.lieRingModule
    letI := action.lieModule
    ∀ (S : TensorSquareData.CopyIndex →
        Submodule (UniversalEnvelopingAlgebra ℂ (LieAlgebra.e₈ ℂ)) (V ⊗[ℂ] V)),
      (∀ j, IsSimpleModule (UniversalEnvelopingAlgebra ℂ (LieAlgebra.e₈ ℂ)) (S j)) →
      sSup (Set.range S) = ⊤ →
      (∀ j k, Nonempty
        (S j ≃ₗ[UniversalEnvelopingAlgebra ℂ (LieAlgebra.e₈ ℂ)] S k) ↔
          TensorSquareData.copyLabel j = TensorSquareData.copyLabel k) →
      ∃ (W : Type) (_ : AddCommGroup W) (_ : Module ℂ W)
        (_ : LieRingModule (LieAlgebra.e₈ ℂ) W) (_ : LieModule ℂ (LieAlgebra.e₈ ℂ) W),
        Module.finrank ℂ W = 779247 ∧
        LieModule.IsIrreducible ℂ (LieAlgebra.e₈ ℂ) W ∧
        (isotypicComponents (UniversalEnvelopingAlgebra ℂ (LieAlgebra.e₈ ℂ))
          (W ⊗[ℂ] W)).ncard = 40 := by
  letI : Nontrivial V := Module.nontrivial_of_finrank_pos (by
    rw [finrank]
    norm_num)
  letI := action.lieRingModule
  letI := action.lieModule
  intro S simple span classify
  exact ⟨V, inferInstance, inferInstance, inferInstance, inferInstance, finrank,
    action.isIrreducible_of_enveloping_surjective enveloping_surjective,
    tensor_ncard_of_checked_summands action S simple span classify⟩

theorem exists_of_cyclic_summands {V : Type} [AddCommGroup V] [Module ℂ V]
    (finrank : Module.finrank ℂ V = 779247)
    (action : SerreAction.Certificate V) (v₀ : V)
    (cyclic : Function.Surjective (action.orbitMap v₀))
    (reachable : ∀ v : V, v ≠ 0 → ∃ u, action.orbitMap v u = v₀) :
    letI := action.lieRingModule
    letI := action.lieModule
    ∀ (S : TensorSquareData.CopyIndex →
        Submodule (UniversalEnvelopingAlgebra ℂ (LieAlgebra.e₈ ℂ)) (V ⊗[ℂ] V)),
      (∀ j, IsSimpleModule (UniversalEnvelopingAlgebra ℂ (LieAlgebra.e₈ ℂ)) (S j)) →
      sSup (Set.range S) = ⊤ →
      (∀ j k, Nonempty
        (S j ≃ₗ[UniversalEnvelopingAlgebra ℂ (LieAlgebra.e₈ ℂ)] S k) ↔
          TensorSquareData.copyLabel j = TensorSquareData.copyLabel k) →
      ∃ (W : Type) (_ : AddCommGroup W) (_ : Module ℂ W)
        (_ : LieRingModule (LieAlgebra.e₈ ℂ) W) (_ : LieModule ℂ (LieAlgebra.e₈ ℂ) W),
        Module.finrank ℂ W = 779247 ∧
        LieModule.IsIrreducible ℂ (LieAlgebra.e₈ ℂ) W ∧
        (isotypicComponents (UniversalEnvelopingAlgebra ℂ (LieAlgebra.e₈ ℂ))
          (W ⊗[ℂ] W)).ncard = 40 := by
  letI : Nontrivial V := Module.nontrivial_of_finrank_pos (by
    rw [finrank]
    norm_num)
  letI := action.lieRingModule
  letI := action.lieModule
  intro S simple span classify
  exact ⟨V, inferInstance, inferInstance, inferInstance, inferInstance, finrank,
    action.isIrreducible_of_cyclic_reachable v₀ cyclic reachable,
    tensor_ncard_of_checked_summands action S simple span classify⟩

theorem exists_of_summand_certificate (c : CandidateSummandCertificate) :
    ∃ (V : Type) (_ : AddCommGroup V) (_ : Module ℂ V)
      (_ : LieRingModule (LieAlgebra.e₈ ℂ) V) (_ : LieModule ℂ (LieAlgebra.e₈ ℂ) V),
      Module.finrank ℂ V = 779247 ∧
      LieModule.IsIrreducible ℂ (LieAlgebra.e₈ ℂ) V ∧
      (isotypicComponents (UniversalEnvelopingAlgebra ℂ (LieAlgebra.e₈ ℂ))
        (V ⊗[ℂ] V)).ncard = 40 := by
  exact exists_of_cyclic_summands candidateV_finrank c.action c.highest c.cyclic c.reachable
    c.summand c.simple c.span c.classify

theorem exists_of_lie_summand_certificate (c : CandidateLieSummandCertificate) :
    ∃ (V : Type) (_ : AddCommGroup V) (_ : Module ℂ V)
      (_ : LieRingModule (LieAlgebra.e₈ ℂ) V) (_ : LieModule ℂ (LieAlgebra.e₈ ℂ) V),
      Module.finrank ℂ V = 779247 ∧
      LieModule.IsIrreducible ℂ (LieAlgebra.e₈ ℂ) V ∧
      (isotypicComponents (UniversalEnvelopingAlgebra ℂ (LieAlgebra.e₈ ℂ))
        (V ⊗[ℂ] V)).ncard = 40 := by
  letI : Nontrivial CandidateV := Module.nontrivial_of_finrank_pos (by
    rw [candidateV_finrank]
    norm_num)
  letI := c.action.lieRingModule
  letI := c.action.lieModule
  exact ⟨CandidateV, inferInstance, inferInstance, inferInstance, inferInstance,
    candidateV_finrank,
    c.action.isIrreducible_of_cyclic_reachable c.highest c.cyclic c.reachable,
    LieIsotypicCertificate.ncard_eq_fin 40 c.summand c.irreducible c.span
      TensorSquareData.copyLabel TensorSquareData.copyRepresentative
      TensorSquareData.copyLabel_representative c.classify⟩

theorem exists_of_certificate (c : CandidateCertificate) :
    ∃ (V : Type) (_ : AddCommGroup V) (_ : Module ℂ V)
      (_ : LieRingModule (LieAlgebra.e₈ ℂ) V) (_ : LieModule ℂ (LieAlgebra.e₈ ℂ) V),
      Module.finrank ℂ V = 779247 ∧
      LieModule.IsIrreducible ℂ (LieAlgebra.e₈ ℂ) V ∧
      (isotypicComponents (UniversalEnvelopingAlgebra ℂ (LieAlgebra.e₈ ℂ))
        (V ⊗[ℂ] V)).ncard = 40 := by
  exact exists_of_serre_data candidateV_finrank c.action c.enveloping_surjective
    c.tensorComponents

end Submission.Helpers
