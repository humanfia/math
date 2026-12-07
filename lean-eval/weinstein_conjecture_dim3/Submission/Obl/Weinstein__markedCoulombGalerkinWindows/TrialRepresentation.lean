-- Adapted from this LOT tree, o070/x0171 at deb4397, TrialRepresentation.lean.
-- Adapted from this LOT tree, o063/1f97b20 at 1f97b20, TrialRepresentation.lean.
-- Adapted from this LOT tree, o060/x0156 at 8f62d8d, TrialRepresentation.lean.
import Submission.Obl.Weinstein__markedCoulombGalerkinWindows.TrialCircle
import Submission.Lib.FiniteMorseApproximation.Family

/-! # Real and complex coordinates for the ordinary finite circle representation -/

noncomputable section
namespace Submission.Obl.Weinstein__markedCoulombGalerkinWindows.CoulombMetric

open Submission.Obl.Weinstein__stationaryCoulombCutoffComparison.Spectral

open Submission.Obl.Weinstein__hessianSpectralWindows
open Submission.Obl.Weinstein__hessianSpectralWindows.VariationHilbert
open Submission.Obl.Weinstein__stationaryWindowActionConcentration.CoulombAction (onSmooth scalarBlock)
open LeanEval.Geometry.WeinsteinConjecture3DProblem
open Submission.Lib.ContactMonopole Submission.Lib.FramedMonopole Submission.Lib.FramedHessianL2
open Submission.Lib.FiniteMorseApproximation
open MeasureTheory MorseIndex Module
open scoped Manifold ContDiff Topology RealInnerProductSpace
open scoped Submission.Obl.Weinstein__hessianSpectralWindows.VariationHilbert
open scoped Submission.Obl.Weinstein__stationaryCoulombCutoffComparison.Spectral.MorseIndex

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M] {I : ModelWithCorners ℝ E H}
  [IsManifold I ∞ M] [MeasurableSpace M] [CompactSpace M] [BorelSpace M] [T2Space M] [I.Boundaryless]
  {a : OneForm I (M := M)} {c : BoxCover I M} (g : Background a c)

local notation "D" => CoulombGrading.reference g
local notation "S" => onSmooth g scalarBlock
local notation "C" => spatialSpace D S

/-- The real connection block of the physical trial space. -/
def connectionTrial (n : ℕ) : Submodule ℝ (C n) where
  carrier := {d | ∀ x, (field g d.val x).2.1 = 0}
  zero_mem' := fun _ => rfl
  add_mem' := by
    rintro x y hx hy p
    change (field g x.val p).2.1 + (field g y.val p).2.1 = 0
    rw [hx,hy,add_zero]
  smul_mem' := fun t x hx p => show t • (field g x.val p).2.1 = 0 by rw [hx,smul_zero]

/-- The spinor block uses ordinary complex scalar multiplication of section values. -/
def spinorTrial (n : ℕ) : Submodule ℂ (M → Spinor) where
  carrier := {ψ | ∃ d : C n, ∀ x, field g d.val x = (0,ψ x,0)}
  zero_mem' := ⟨0,fun _ => rfl⟩
  add_mem' := by
    rintro ψ φ ⟨u,hu⟩ ⟨v,hv⟩
    refine ⟨u+v,fun x => ?_⟩
    change field g u.val x + field g v.val x = _
    rw [hu,hv]
    exact Prod.ext (zero_add _) (Prod.ext rfl (zero_add _))
  smul_mem' := by
    rintro z ψ ⟨d,hd⟩
    refine ⟨trialRotation g n z d,fun x => ?_⟩
    change field g (spinRotation g z d.val) x = _
    rw [spinRotation_field,hd]
    rfl

local notation "B" => connectionTrial g
local notation "V" => spinorTrial g

def connectionPart (n : ℕ) (d : C n) : B n :=
  ⟨trialRotation g n 0 d,fun p => show (0:ℂ) • (field g d.val p).2.1 = 0 from zero_smul ..⟩

def spinorPart (n : ℕ) (d : C n) : V n := by
  refine ⟨fun x => (field g d.val x).2.1,d-trialRotation g n 0 d,fun x => ?_⟩
  change field g d.val x - field g (spinRotation g 0 d.val) x = _
  rw [spinRotation_field]
  apply Prod.ext (sub_self _)
  apply Prod.ext _ (sub_self _)
  change (field g d.val x).2.1 - (0:ℂ) • (field g d.val x).2.1 = _
  rw [zero_smul,sub_zero]

def splitTrial (n : ℕ) : C n →ₗ[ℝ] (B n × V n) where
  toFun x := (connectionPart g n x,spinorPart g n x)
  map_add' x y := Prod.ext (Subtype.ext ((trialRotation g n 0).map_add x y)) (Subtype.ext rfl)
  map_smul' t x := Prod.ext (Subtype.ext ((trialRotation g n 0).map_smul t x)) (Subtype.ext rfl)

theorem splitTrial_bijective (n : ℕ) : Function.Bijective (splitTrial g n) := by
  constructor
  · intro u v h
    apply Subtype.ext
    apply field_injective g
    funext x
    have c := congrArg (fun q : B n × V n => field g q.1.val.val x) h
    have s := congrArg (fun q : B n × V n => q.2.val x) h
    have c₁ := congrArg (fun w : Variation => w.1) c
    have c₂ := congrArg (fun w : Variation => w.2.2) c
    exact Prod.ext c₁ (Prod.ext s c₂)
  · rintro ⟨b,ψ⟩
    obtain ⟨w,hw⟩ := ψ.property
    refine ⟨b.val+w,Prod.ext ?_ ?_⟩
    · apply Subtype.ext
      apply Subtype.ext
      apply field_injective g
      funext x
      change field g (spinRotation g 0 (b.val.val+w.val)) x = field g b.val.val x
      rw [spinRotation_field,map_add,Pi.add_apply,hw]
      apply Prod.ext
      · exact add_zero _
      · apply Prod.ext
        · exact (zero_smul ℂ _).trans (b.property x).symm
        · exact add_zero _
    · apply Subtype.ext
      funext x
      change (field g b.val.val x).2.1 + (field g w.val x).2.1 = ψ.val x
      rw [b.property x,hw,zero_add]

scoped instance (n : ℕ) : FiniteDimensional ℂ (V n) := by
  let h := LinearMap.snd ℝ (B n) (V n) |>.comp (splitTrial g n)
  have sur : Function.Surjective h := by
    intro ψ
    obtain ⟨d,ed⟩ := (splitTrial_bijective g n).2 (0,ψ)
    exact ⟨d,congrArg Prod.snd ed⟩
  letI := FiniteDimensional.of_surjective h sur
  exact Module.Finite.of_restrictScalars_finite ℝ ℂ (V n)

abbrev realModes (n : ℕ) := finrank ℝ (B n)
abbrev complexModes (n : ℕ) := finrank ℂ (V n)

/-- Choose bases only after splitting into the real fixed block and the complex spinor block.
The resulting continuous linear equivalence preserves the entire circle representation. -/
def coordinates (n : ℕ) : C n ≃L[ℝ] State (realModes g n) (complexModes g n) :=
  ((LinearEquiv.ofBijective (splitTrial g n) (splitTrial_bijective g n)).trans
    ((finBasis ℝ (B n)).equivFun.prodCongr ((finBasis ℂ (V n)).equivFun.restrictScalars ℝ))).toContinuousLinearEquiv

theorem coordinates_rotate (n : ℕ) (z : ℂ) (d : C n) :
    coordinates g n (trialRotation g n z d) = rotate z (coordinates g n d) := by
  apply Prod.ext
  · apply congrArg (finBasis ℝ (B n)).equivFun
    apply Subtype.ext
    change trialRotation g n 0 (trialRotation g n z d) = trialRotation g n 0 d
    rw [trialRotation_mul,zero_mul]
  · change (finBasis ℂ (V n)).equivFun (spinorPart g n (trialRotation g n z d)) =
      z • (finBasis ℂ (V n)).equivFun (spinorPart g n d)
    rw [← map_smul]
    exact congrArg (finBasis ℂ (V n)).equivFun (Subtype.ext rfl)

end Submission.Obl.Weinstein__markedCoulombGalerkinWindows.CoulombMetric
