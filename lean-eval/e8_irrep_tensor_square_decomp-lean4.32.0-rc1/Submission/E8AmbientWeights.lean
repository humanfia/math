import Submission.AdjointHighestWeight
import Submission.AmbientTriple
import Submission.E8WeightCombinatorics
import Mathlib.LinearAlgebra.TensorProduct.Basis

namespace Submission.E8AmbientWeights

open LieModule Module
open Submission.E8Complex Submission.E8HighestWeight
open Submission.AdjointHighestWeight Submission.AmbientTriple
open Submission.E8WeightCombinatorics
open scoped TensorProduct

noncomputable section

set_option maxHeartbeats 0
set_option maxRecDepth 100000

attribute [local instance 100] LieRing.ofAssociativeRing

abbrev L := E8HighestWeight.E8Lie
abbrev H := E8HighestWeight.e8Basis.cartan
abbrev AdjointIndex :=
  E8Complex.simpleBase.support ⊕ E8RootSystem.Index

abbrev MatrixLie := Matrix AdjointIndex AdjointIndex ℂ

theorem lieSubalgebra_action_eq_matrix_action (x : L)
    (m : AdjointHighestWeight.TargetAmbient) :
    LieModule.toEnd ℂ L AdjointHighestWeight.TargetAmbient x m =
      LieModule.toEnd ℂ MatrixLie AdjointHighestWeight.TargetAmbient
        (x : MatrixLie) m := by
  rfl

def indexWeight : AdjointIndex → AmbientTriple.AdjointWeight
  | Sum.inl _ => none
  | Sum.inr a => some a

def indexWeightLinear : AdjointIndex → Module.Dual ℂ H
  | Sum.inl _ => 0
  | Sum.inr a => AdjointHighestWeight.rootWeight a

theorem indexWeightLinear_dynkin (p : AdjointIndex) (i : Fin 8) :
    dynkinValue (indexWeightLinear p) i =
      (AmbientTriple.weightLabel (indexWeight p) i : ℂ) := by
  rcases p with p | a
  · simp [indexWeightLinear, indexWeight, dynkinValue,
      AmbientTriple.weightLabel]
  · rw [indexWeightLinear, indexWeight, dynkinValue,
      AdjointHighestWeight.rootWeight_h']
    change (E8Complex.e8Pairing.pairingIn ℤ a
      (E8RootSystem.simple i) : ℂ) =
        (E8Killing.pairingInt a (E8RootSystem.simple i) : ℂ)
    exact (E8Complex.e8Pairing.algebraMap_pairingIn ℤ a
      (E8RootSystem.simple i)).trans
        (E8Killing.pairing_eq_int a (E8RootSystem.simple i))

theorem cartanBasis_weight_zero (p : E8Complex.simpleBase.support)
    (x : H) :
    ⁅(x : L),
      (Pi.single (Sum.inl p) (1 : ℂ) : E8Complex.AdjointSpace)⁆ = 0 := by
  have hxspan : (x : L) ∈ Submodule.span ℂ
      (Set.range E8HighestWeight.e8Basis.h) := by
    rw [← E8HighestWeight.e8Basis.coe_cartan_eq_span]
    exact x.property
  refine Submodule.span_induction
    (p := fun y _ => ⁅y,
      (Pi.single (Sum.inl p) (1 : ℂ) : E8Complex.AdjointSpace)⁆ = 0)
      ?_ ?_ ?_ ?_ hxspan
  · intro y hy
    obtain ⟨j, rfl⟩ := hy
    ext k
    rcases k with k | a <;>
      simp [E8HighestWeight.e8Basis,
        RootPairing.GeckConstruction.basis,
        RootPairing.GeckConstruction.h, Matrix.mulVec,
        dotProduct, Pi.single_apply]
  · simp
  · intro y z _ _ hy hz
    rw [add_lie, hy, hz, add_zero]
  · intro c y _ hy
    rw [smul_lie, hy, smul_zero]

theorem adjointBasis_weight (p : AdjointIndex) (x : H) :
    ⁅(x : L), (Pi.single p (1 : ℂ) : E8Complex.AdjointSpace)⁆ =
      indexWeightLinear p x •
        (Pi.single p (1 : ℂ) : E8Complex.AdjointSpace) := by
  rcases p with p | a
  · simpa [indexWeightLinear] using cartanBasis_weight_zero p x
  · exact AdjointHighestWeight.rootVector_weight a x

def tripleWeightLinear (p q r : AdjointIndex) : Module.Dual ℂ H :=
  indexWeightLinear p + indexWeightLinear q + indexWeightLinear r

theorem tripleWeightLinear_dynkin (p q r : AdjointIndex) (i : Fin 8) :
    dynkinValue (tripleWeightLinear p q r) i =
      (AmbientTriple.tripleLabel (indexWeight p) (indexWeight q)
        (indexWeight r) i : ℂ) := by
  change dynkinValue (indexWeightLinear p) i +
      dynkinValue (indexWeightLinear q) i +
        dynkinValue (indexWeightLinear r) i = _
  simp only [AmbientTriple.tripleLabel, Pi.add_apply, Int.cast_add]
  rw [indexWeightLinear_dynkin, indexWeightLinear_dynkin,
    indexWeightLinear_dynkin]

def adjointBasis : Module.Basis AdjointIndex ℂ E8Complex.AdjointSpace :=
  Pi.basisFun ℂ AdjointIndex

def tripleBasis : Module.Basis ((AdjointIndex × AdjointIndex) × AdjointIndex) ℂ
    AdjointHighestWeight.TargetAmbient :=
  (adjointBasis.tensorProduct adjointBasis).tensorProduct adjointBasis

@[simp]
theorem adjointBasis_apply (p : AdjointIndex) :
    adjointBasis p =
      (Pi.single p (1 : ℂ) : E8Complex.AdjointSpace) := by
  simp [adjointBasis]

@[simp]
theorem tripleBasis_apply (p q r : AdjointIndex) :
    tripleBasis ((p, q), r) =
      ((Pi.single p (1 : ℂ) : E8Complex.AdjointSpace) ⊗ₜ[ℂ]
        (Pi.single q (1 : ℂ) : E8Complex.AdjointSpace)) ⊗ₜ[ℂ]
          (Pi.single r (1 : ℂ) : E8Complex.AdjointSpace) := by
  simp [tripleBasis, adjointBasis, Module.Basis.tensorProduct_apply]

theorem tripleBasis_weight (p q r : AdjointIndex) (x : H) :
    ⁅(x : L), tripleBasis ((p, q), r)⁆ =
      tripleWeightLinear p q r x • tripleBasis ((p, q), r) := by
  rw [tripleBasis_apply]
  have houter :
      ⁅(x : L),
        ((Pi.single p (1 : ℂ) : E8Complex.AdjointSpace) ⊗ₜ[ℂ]
          (Pi.single q (1 : ℂ) : E8Complex.AdjointSpace)) ⊗ₜ[ℂ]
            (Pi.single r (1 : ℂ) : E8Complex.AdjointSpace)⁆ =
        ⁅(x : L),
          (Pi.single p (1 : ℂ) : E8Complex.AdjointSpace) ⊗ₜ[ℂ]
            (Pi.single q (1 : ℂ) : E8Complex.AdjointSpace)⁆ ⊗ₜ[ℂ]
              (Pi.single r (1 : ℂ) : E8Complex.AdjointSpace) +
          ((Pi.single p (1 : ℂ) : E8Complex.AdjointSpace) ⊗ₜ[ℂ]
            (Pi.single q (1 : ℂ) : E8Complex.AdjointSpace)) ⊗ₜ[ℂ]
              ⁅(x : L),
                (Pi.single r (1 : ℂ) : E8Complex.AdjointSpace)⁆ :=
    TensorProduct.LieModule.lie_tmul_right (R := ℂ) _ _ _
  have hinner :
      ⁅(x : L),
        (Pi.single p (1 : ℂ) : E8Complex.AdjointSpace) ⊗ₜ[ℂ]
          (Pi.single q (1 : ℂ) : E8Complex.AdjointSpace)⁆ =
        ⁅(x : L),
          (Pi.single p (1 : ℂ) : E8Complex.AdjointSpace)⁆ ⊗ₜ[ℂ]
            (Pi.single q (1 : ℂ) : E8Complex.AdjointSpace) +
          (Pi.single p (1 : ℂ) : E8Complex.AdjointSpace) ⊗ₜ[ℂ]
            ⁅(x : L),
              (Pi.single q (1 : ℂ) : E8Complex.AdjointSpace)⁆ :=
    TensorProduct.LieModule.lie_tmul_right (R := ℂ) _ _ _
  rw [houter, hinner]
  rw [adjointBasis_weight, adjointBasis_weight,
    adjointBasis_weight]
  simp only [TensorProduct.smul_tmul, TensorProduct.tmul_smul]
  simp only [TensorProduct.add_tmul, TensorProduct.smul_tmul,
    TensorProduct.tmul_smul]
  let t : AdjointHighestWeight.TargetAmbient :=
    ((Pi.single p (1 : ℂ) : E8Complex.AdjointSpace) ⊗ₜ[ℂ]
      (Pi.single q (1 : ℂ) : E8Complex.AdjointSpace)) ⊗ₜ[ℂ]
        (Pi.single r (1 : ℂ) : E8Complex.AdjointSpace)
  change
    indexWeightLinear p x • t + indexWeightLinear q x • t +
      indexWeightLinear r x • t =
        (indexWeightLinear p x + indexWeightLinear q x +
          indexWeightLinear r x) • t
  module

theorem tripleBasis_repr_simpleCartan (p q r : AdjointIndex)
    (i : Fin 8) (m : AdjointHighestWeight.TargetAmbient) :
    tripleBasis.repr
        ⁅(E8HighestWeight.e8Basis.h' (E8Complex.simpleEquiv i) : L), m⁆
          ((p, q), r) =
      (AmbientTriple.tripleLabel (indexWeight p) (indexWeight q)
          (indexWeight r) i : ℂ) *
        tripleBasis.repr m ((p, q), r) := by
  classical
  let h : L := E8HighestWeight.e8Basis.h'
    (E8Complex.simpleEquiv i)
  have hsum :
      ⁅h, ∑ s, tripleBasis.repr m s • tripleBasis s⁆ =
        ∑ s, ⁅h, tripleBasis.repr m s • tripleBasis s⁆ := by
    exact map_sum (LieModule.toEnd ℂ L
      AdjointHighestWeight.TargetAmbient h) _ _
  have hsmul (s : ((AdjointIndex × AdjointIndex) × AdjointIndex)) :
      ⁅h, tripleBasis.repr m s • tripleBasis s⁆ =
        tripleBasis.repr m s • ⁅h, tripleBasis s⁆ :=
    (LieModule.toEnd ℂ L
      AdjointHighestWeight.TargetAmbient h).map_smul
        (tripleBasis.repr m s) (tripleBasis s)
  calc
    tripleBasis.repr ⁅h, m⁆ ((p, q), r) =
        tripleBasis.repr
          ⁅h, ∑ s, tripleBasis.repr m s • tripleBasis s⁆
            ((p, q), r) := by rw [tripleBasis.sum_repr]
    _ = tripleBasis.repr
          (∑ s, ⁅h, tripleBasis.repr m s • tripleBasis s⁆)
            ((p, q), r) := by rw [hsum]
    _ = _ := by
      simp_rw [hsmul]
      simp_rw [show ∀ s : ((AdjointIndex × AdjointIndex) × AdjointIndex),
          ⁅h, tripleBasis s⁆ =
            tripleWeightLinear s.1.1 s.1.2 s.2
              (E8HighestWeight.e8Basis.h'
                (E8Complex.simpleEquiv i)) • tripleBasis s by
        rintro ⟨⟨a, b⟩, c⟩
        simpa [h] using tripleBasis_weight a b c
          (E8HighestWeight.e8Basis.h'
            (E8Complex.simpleEquiv i))
      ]
      simp only [map_sum, map_smul, Finsupp.finsetSum_apply,
        Finsupp.smul_apply, smul_eq_mul]
      rw [Finset.sum_eq_single ((p, q), r)]
      · rw [tripleBasis.repr_self_apply, if_pos rfl]
        rw [show tripleWeightLinear p q r
            (E8HighestWeight.e8Basis.h'
              (E8Complex.simpleEquiv i)) =
            (AmbientTriple.tripleLabel (indexWeight p) (indexWeight q)
              (indexWeight r) i : ℂ) by
          exact tripleWeightLinear_dynkin p q r i]
        ring
      · rintro ⟨⟨a, b⟩, c⟩ _ hs
        rw [tripleBasis.repr_self_apply]
        simp [hs]
      · simp

theorem exists_triple_of_eigenvector
    (m : AdjointHighestWeight.TargetAmbient) (hm : m ≠ 0)
    (χ : Module.Dual ℂ H)
    (hEigen : ∀ i : Fin 8,
      ⁅(E8HighestWeight.e8Basis.h' (E8Complex.simpleEquiv i) : L), m⁆ =
        dynkinValue χ i • m) :
    ∃ p q r : AdjointIndex, ∀ i : Fin 8,
      dynkinValue χ i =
        (AmbientTriple.tripleLabel (indexWeight p) (indexWeight q)
          (indexWeight r) i : ℂ) := by
  classical
  have hre : tripleBasis.repr m ≠ 0 := by
    intro hzero
    apply hm
    apply tripleBasis.repr.injective
    exact hzero
  rw [Finsupp.ne_iff] at hre
  obtain ⟨⟨⟨p, q⟩, r⟩, hpqr⟩ := hre
  refine ⟨p, q, r, fun i => ?_⟩
  have hcoord := congrArg
    (fun z : AdjointHighestWeight.TargetAmbient =>
      tripleBasis.repr z ((p, q), r)) (hEigen i)
  rw [tripleBasis_repr_simpleCartan] at hcoord
  simp only [map_smul, Finsupp.smul_apply, smul_eq_mul] at hcoord
  exact (mul_right_cancel₀ hpqr hcoord).symm

end

end Submission.E8AmbientWeights
