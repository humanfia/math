-- Adapted from this LOT tree, o060 at f6e9829, TrialInertia.lean.
import Submission.Lib.CoulombTrialData
import Mathlib.LinearAlgebra.QuadraticForm.Signature

/-! # Negative dimensions of physical columns measured in finite coordinates -/

noncomputable section
namespace Submission.Obl.Weinstein__stationaryCoulombCutoffComparison.Spectral.TrialInertia

open Function Module Set
open Submission.Lib.CoulombTrialData

variable {U X : Type*} [AddCommGroup U] [Module ℝ U] [FiniteDimensional ℝ U]
  [AddCommGroup X] [Module ℝ X]

/-- The negative dimension computed in ambient fields agrees with the
signature on finite coordinates, even when the ambient space is infinite-dimensional. -/
theorem of_coordinates (e : U →ₗ[ℝ] X) (inj : Injective e) (S : Set X)
    (hs : (e.range : Set X) = S) (f : X → ℝ) (Q : QuadraticForm ℝ U) (hq : ∀ v, f (e v) = Q v) :
    negativeDimension S f = sigNeg Q := by
  subst S
  rw [negativeDimension,← (sigNeg_isGreatest Q).csSup_eq]
  congr 1
  ext n
  constructor
  · rintro ⟨W,hw,hn,neg⟩
    let V := W.comap e
    have hmap : V.map e = W := Submodule.map_comap_eq_self (show W ≤ e.range from hw)
    have hd := (Submodule.equivMapOfInjective e inj V).finrank_eq
    rw [hmap] at hd
    refine ⟨V,hd.trans hn,fun v hv => ?_⟩
    change 0 < -Q v.val
    rw [← hq]
    exact neg_pos.mpr (neg (e v.val) v.property (fun hz => hv (Subtype.ext (inj (hz.trans e.map_zero.symm)))))
  · rintro ⟨V,hn,neg⟩
    refine ⟨V.map e,fun _ ⟨v,_,h⟩ => ⟨v,h⟩,(Submodule.equivMapOfInjective e inj V).finrank_eq.symm.trans hn,?_⟩
    rintro _ ⟨v,hv,rfl⟩ nz
    rw [hq]
    exact neg_pos.mp (neg ⟨v,hv⟩ (fun h => nz (by rw [show v = 0 from congrArg Subtype.val h,e.map_zero])))

/-- Pointwise order of quadratic forms reverses the order of their negative indices. -/
theorem antitone {A B : QuadraticForm ℝ U} (h : ∀ v, A v ≤ B v) : sigNeg B ≤ sigNeg A := by
  obtain ⟨W,hw,hn⟩ := exists_finrank_eq_sigNeg_and_negDef B
  rw [← hw]
  apply le_sigNeg_of_negDef
  intro v hv
  change 0 < -A v.val
  exact neg_pos.mpr ((h v.val).trans_lt (neg_pos.mp (hn v hv)))

/-- A Hessian bracket on a common coordinate slice gives the signed relative
index interval used by the stationary observations. -/
theorem relative_band (e : U →ₗ[ℝ] X) (inj : Injective e) (S : Set X) (hs : (e.range : Set X) = S)
    (lo hi : X → ℝ) (A Q B : QuadraticForm ℝ U)
    (hA : ∀ v, lo (e v) = A v) (hB : ∀ v, hi (e v) = B v)
    (lower : ∀ v, A v ≤ Q v) (upper : ∀ v, Q v ≤ B v) (ref : ℤ) :
    ref - negativeDimension S lo ≤ ref - sigNeg Q ∧ ref - sigNeg Q ≤ ref - negativeDimension S hi := by
  rw [of_coordinates e inj S hs lo A hA,of_coordinates e inj S hs hi B hB]
  have h₁ := antitone lower
  have h₂ := antitone upper
  omega

end Submission.Obl.Weinstein__stationaryCoulombCutoffComparison.Spectral.TrialInertia
