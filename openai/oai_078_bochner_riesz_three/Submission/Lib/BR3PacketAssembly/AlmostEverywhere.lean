/-
Adapted from: here:o033
Finite packet assembly developed by session x0111.
-/

import Submission.Lib.BR3PacketFinite.InformationRepayment
import Submission.Lib.BR3PacketFinite.CoarseLabels

/-!
Almost-everywhere versions of the information identities, so augmented finite
tables need not satisfy deterministic relations on their zero-mass samples.
The time identity is obtained from the accepted pointwise theorem by repairing
only that null part of the sample space.
-/

open MeasureTheory ProbabilityTheory
open Submission.Lib.BR3PacketFinite.Information

namespace Submission.Lib.BR3PacketAssembly.Information

variable {Ω S T U : Type*} [MeasurableSpace Ω]
  [MeasurableSpace S] [MeasurableSpace T] [MeasurableSpace U]

theorem information_congr_ae (μ : Measure Ω)
    {X X' : Ω → S} {Y Y' : Ω → T} {Z Z' : Ω → U}
    (hX : X =ᵐ[μ] X') (hY : Y =ᵐ[μ] Y') (hZ : Z =ᵐ[μ] Z') :
    information μ X Y Z = information μ X' Y' Z' := by
  unfold information
  rw [entropy_congr_ae μ (hX.prodMk hZ), entropy_congr_ae μ (hY.prodMk hZ),
    entropy_congr_ae μ hZ, entropy_congr_ae μ (hX.prodMk (hY.prodMk hZ))]

theorem information_precomp_ae_id (μ : Measure Ω) (r : Ω → Ω)
    (hr : r =ᵐ[μ] id) (X : Ω → S) (Y : Ω → T) (Z : Ω → U) :
    information μ (fun ω => X (r ω)) (fun ω => Y (r ω)) (fun ω => Z (r ω)) =
      information μ X Y Z :=
  information_congr_ae μ (hr.fun_comp X) (hr.fun_comp Y) (hr.fun_comp Z)

variable {CType FType JType : Type*}
  [MeasurableSpace CType] [MeasurableSpace FType] [MeasurableSpace JType]
  [Fintype Ω] [Fintype S] [Fintype T] [Fintype U]
  [Fintype CType] [Fintype FType] [Fintype JType]
  [MeasurableSingletonClass Ω] [MeasurableSingletonClass S]
  [MeasurableSingletonClass T] [MeasurableSingletonClass U]
  [MeasurableSingletonClass CType] [MeasurableSingletonClass FType]
  [MeasurableSingletonClass JType]

/-- Zero entries of a nonnegative finite table form a null set. -/
theorem tableMeasure_ae_positive (p : Ω → ℝ) (hp : ∀ ω, 0 ≤ p ω) :
    ∀ᵐ ω ∂tableMeasure p, 0 < p ω := by
  classical
  rw [ae_iff, tableMeasure_apply p hp]
  apply ENNReal.ofReal_eq_zero.mpr
  apply Finset.sum_nonpos
  intro ω _
  split_ifs with hω
  · exact le_of_not_gt hω
  · exact le_rfl

/-- The accepted time-correct splitting only needs its deterministic
relations on the positive part of the current law. -/
theorem time_correct_information_splitting_ae (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : Ω → S) (D : Ω → T) (G : Ω → U) (C : Ω → CType)
    (F : Ω → FType) (J : Ω → JType)
    (cD : T → CType) (cG : U → CType) (f : S × CType × JType → FType)
    (hCD : C =ᵐ[μ] cD ∘ D) (hCG : C =ᵐ[μ] cG ∘ G)
    (hF : F =ᵐ[μ] fun ω => f (X ω, C ω, J ω)) :
    information μ X D J - information μ X G J =
      information μ F D (fun ω => (C ω, J ω)) -
        information μ F G (fun ω => (C ω, J ω)) +
      information μ X D (fun ω => (F ω, J ω)) -
        information μ X G (fun ω => (F ω, J ω)) := by
  classical
  let good (ω : Ω) := C ω = cD (D ω) ∧ C ω = cG (G ω) ∧ F ω = f (X ω, C ω, J ω)
  have hgood : ∀ᵐ ω ∂μ, good ω := hCD.and (hCG.and hF)
  obtain ⟨ω₀, hω₀⟩ := hgood.exists
  let r (ω : Ω) := if good ω then ω else ω₀
  have hr : r =ᵐ[μ] id := by
    filter_upwards [hgood] with ω hω
    simp only [r, ite_eq_left hω, id_eq]
  have hrGood (ω : Ω) : good (r ω) := by
    dsimp only [r]
    split_ifs with h
    · exact h
    · exact hω₀
  have ht := time_correct_information_splitting μ
    (X ∘ r) (D ∘ r) (G ∘ r) (C ∘ r) (F ∘ r) (J ∘ r)
    Measurable.of_discrete Measurable.of_discrete Measurable.of_discrete Measurable.of_discrete
    cD cG f (fun ω => (hrGood ω).1) (fun ω => (hrGood ω).2.1)
      (fun ω => (hrGood ω).2.2)
  have h₁ := information_precomp_ae_id μ r hr X D J
  have h₂ := information_precomp_ae_id μ r hr X G J
  have h₃ := information_precomp_ae_id μ r hr F D (fun ω => (C ω, J ω))
  have h₄ := information_precomp_ae_id μ r hr F G (fun ω => (C ω, J ω))
  have h₅ := information_precomp_ae_id μ r hr X D (fun ω => (F ω, J ω))
  have h₆ := information_precomp_ae_id μ r hr X G (fun ω => (F ω, J ω))
  simpa only [Function.comp_def, h₁, h₂, h₃, h₄, h₅, h₆] using ht

/-- Faithful information comparison on an actual augmented finite law,
requiring time recovery and the particle label only almost everywhere. -/
theorem information_before_credit_ae (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : Ω → S) (D : Ω → T) (G : Ω → U) (Y : Ω → U)
    (C : Ω → CType) (F : Ω → FType) (J : Ω → JType)
    (cD : T → CType) (cG : U → CType) (f : S × CType × JType → FType)
    (hCD : C =ᵐ[μ] cD ∘ D) (hCG : C =ᵐ[μ] cG ∘ G)
    (hF : F =ᵐ[μ] fun ω => f (X ω, C ω, J ω))
    (hlaw : μ.map (fun ω => (F ω, G ω, C ω, J ω)) =
      μ.map (fun ω => (F ω, Y ω, C ω, J ω)))
    (hindep : information μ X G (fun ω => (F ω, J ω)) = 0) :
    information μ X D (fun ω => (F ω, J ω)) -
        conditional μ Y (fun ω => (D ω, C ω, J ω)) ≤
      information μ X D J - information μ X G J := by
  have hpres := information_eq_of_joint_map_eq μ μ
    (X := F) (Y := G) (Z := fun ω => (C ω, J ω))
    (X' := F) (Y' := Y) (Z' := fun ω => (C ω, J ω))
    Measurable.of_discrete Measurable.of_discrete Measurable.of_discrete
    Measurable.of_discrete Measurable.of_discrete Measurable.of_discrete hlaw
  have hcmp := information_comparison μ (X := F) (Y := Y) (D := D)
    (Z := fun ω => (C ω, J ω))
    Measurable.of_discrete Measurable.of_discrete Measurable.of_discrete Measurable.of_discrete
  have hsplit := time_correct_information_splitting_ae μ X D G C F J cD cG f hCD hCG hF
  rw [hindep, hpres] at hsplit
  linarith

end Submission.Lib.BR3PacketAssembly.Information
