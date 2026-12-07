-- Adapted from this LOT tree, o070/x0171 at deb4397, TrialSignature.lean.
-- Adapted from this LOT tree, o063/x0159 at 63b79b2, TrialSignature.lean.
import Submission.Lib.CoulombTrialData
import Submission.Obl.Weinstein__markedCoulombGalerkinWindows.StabilizedIndex
import Submission.Obl.Weinstein__freeBorelOrbitCriticalDegrees.SliceHessian
import Submission.Obl.Weinstein__freeBorelOrbitCriticalDegrees.FixedSignature

/-! Evaluation of the raw finite negative counts by the cutoff quadratic forms. -/

noncomputable section
namespace Submission.Obl.Weinstein__markedCoulombGalerkinWindows.TrialSignature

open Module QuadraticForm Set
open scoped ContDiff
open Submission.Lib.CoulombTrialData
open Submission.Lib.FiniteMorseApproximation

variable {X Y : Type*} [AddCommGroup X] [Module ℝ X] [FiniteDimensional ℝ X]
  [AddCommGroup Y] [Module ℝ Y]

/-- Only the integrals on the columns matter. The ambient space of fields
can be infinite-dimensional, and the integrand can be defined arbitrarily
on fields outside the range. -/
theorem negativeDimension_range (L : X →ₗ[ℝ] Y) (hL : Function.Injective L)
    (f : Y → ℝ) (Q : QuadraticForm ℝ X) (hf : ∀ x, f (L x) = Q x) :
    negativeDimension (L.range : Set Y) f = sigNeg Q := by
  unfold negativeDimension
  have eqn : {n | ∃ W : Submodule ℝ Y, (W : Set Y) ⊆ L.range ∧ finrank ℝ W = n ∧
      ∀ v ∈ W, v ≠ 0 → f v < 0} =
      {n | ∃ W : Submodule ℝ X, finrank ℝ W = n ∧ ((-Q).restrict W).PosDef} := by
    ext n
    constructor
    · rintro ⟨W,sub,rankW,neg⟩
      let S := W.comap L
      let F : S →ₗ[ℝ] W := (L.comp S.subtype).codRestrict W (fun v => v.property)
      have bij : Function.Bijective F := by
        constructor
        · intro x y he
          apply Subtype.ext
          exact hL (congrArg Subtype.val he)
        · intro w
          obtain ⟨v,hv⟩ := sub w.property
          exact ⟨⟨v,show L v ∈ W from hv ▸ w.property⟩,Subtype.ext hv⟩
      refine ⟨S,(LinearEquiv.ofBijective F bij).finrank_eq.trans rankW,?_⟩
      intro x hx
      have hn : L x.val ≠ 0 := fun eq => hx (Subtype.ext (hL (eq.trans L.map_zero.symm)))
      have h := neg (L x.val) x.property hn
      change 0 < -Q x.val
      rwa [hf,← neg_pos] at h
    · rintro ⟨W,rankW,neg⟩
      refine ⟨W.map L,?_,(Submodule.equivMapOfInjective L hL W).finrank_eq.symm.trans rankW,?_⟩
      · rintro _ ⟨x,_,rfl⟩
        exact ⟨x,rfl⟩
      · rintro _ ⟨x,hx,rfl⟩ hne
        have hn : (⟨x,hx⟩ : W) ≠ 0 := fun he => hne (by rw [show x = 0 from congrArg Subtype.val he,L.map_zero])
        have h := neg (⟨x,hx⟩ : W) hn
        change 0 < -Q x at h
        rw [hf]
        exact neg_pos.mp h
  rw [eqn]
  exact (sigNeg_isGreatest Q).csSup_eq

/-- If a stationary Hessian lies between two shifted cutoff forms, its
frozen index lies between their raw negative dimensions in the opposite order. -/
theorem index_bracket {b c : ℕ} (L : State b c →ₗ[ℝ] Y) (hL : Function.Injective L)
    (f : State b c → ℝ) (x : State b c) (lo hi : Y → ℝ)
    (Qlo Qhi : QuadraticForm ℝ (State b c))
    (hlo : ∀ y, lo (L y) = Qlo y) (hhi : ∀ y, hi (L y) = Qhi y)
    (close : ∀ v, Qlo v ≤ fderiv ℝ (fderiv ℝ f) x v v ∧
      fderiv ℝ (fderiv ℝ f) x v v ≤ Qhi v) :
    negativeDimension (L.range : Set Y) hi ≤ index f x ∧
      index f x ≤ negativeDimension (L.range : Set Y) lo := by
  rw [negativeDimension_range L hL lo Qlo hlo,negativeDimension_range L hL hi Qhi hhi,
    StabilizedIndex.index_eq_signature f x (StabilizedIndex.hessianForm f x) (fun _ => rfl)]
  exact ⟨StabilizedIndex.signature_le LinearMap.id (fun v => (close v).2),
    StabilizedIndex.signature_le LinearMap.id (fun v => (close v).1)⟩

/-- A hyperplane detecting the phase has the full negative index, because
the angular vector belongs to the Hessian radical at a regular critical orbit. -/
theorem index_phase_slice {b c : ℕ} (f : State b c → ℝ) (hf : ContDiff ℝ ∞ f)
    (x : State b c) (reg : regularOrbit f x) (l : State b c →L[ℝ] ℝ) (hl : l (phase x) ≠ 0) :
    index f x = sigNeg ((StabilizedIndex.hessianForm f x).restrict l.ker) := by
  let H := fderiv ℝ (fderiv ℝ f) x
  let p := phase x
  have hp : H p = 0 := (reg p).mpr (Submodule.subset_span (mem_singleton _))
  have sym (v w : State b c) : H v w = H w v := hf.contDiffAt.isSymmSndFDerivAt (x := x) (by simp) v w
  have cut := Submission.Obl.Weinstein__freeBorelOrbitCriticalDegrees.SliceHessian.negativeIndex_slice H p hp sym l hl
  exact cut.symm.trans (Submission.Obl.Weinstein__freeBorelOrbitCriticalDegrees.FixedSignature.negative_dimension _)

/-- Degree-band comparison on the measured phase hyperplane of a free field. -/
theorem free_index_bracket {b c : ℕ} (f : State b c → ℝ) (hf : ContDiff ℝ ∞ f)
    (x : State b c) (reg : regularOrbit f x) (l : State b c →L[ℝ] ℝ) (hl : l (phase x) ≠ 0)
    (L : l.ker →ₗ[ℝ] Y) (hL : Function.Injective L) (lo hi : Y → ℝ)
    (Qlo Qhi : QuadraticForm ℝ l.ker) (hlo : ∀ y, lo (L y) = Qlo y) (hhi : ∀ y, hi (L y) = Qhi y)
    (close : ∀ v : l.ker, Qlo v ≤ fderiv ℝ (fderiv ℝ f) x v.val v.val ∧
      fderiv ℝ (fderiv ℝ f) x v.val v.val ≤ Qhi v) :
    negativeDimension (L.range : Set Y) hi ≤ index f x ∧
      index f x ≤ negativeDimension (L.range : Set Y) lo := by
  rw [negativeDimension_range L hL lo Qlo hlo,negativeDimension_range L hL hi Qhi hhi,
    index_phase_slice f hf x reg l hl]
  exact ⟨StabilizedIndex.signature_le LinearMap.id (fun v => (close v).2),
    StabilizedIndex.signature_le LinearMap.id (fun v => (close v).1)⟩

end Submission.Obl.Weinstein__markedCoulombGalerkinWindows.TrialSignature
