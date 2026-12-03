-- Adapted from: here:o004
-- Source: branch x0111 (continued by x1206), commit dd08984c26f8d54b3518f64ffcbfa870ed2a13da,
-- Submission/Obl/hs304_local_exclusion/WeakProjectorClasses.lean.
-- Namespace/imports adapted for o166. The earlier isometry proof now imports
-- accepted o216 NativeNilpotent instead of copying its proof.
-- Earlier source credits are retained.
import Submission.Obl.hs304_concrete_character_measures.Evaluated.WeakProjectorForm
import Submission.Obl.hs304_concrete_character_measures.Evaluated.WeakProjectorLifting
import Submission.Obl.hs304_compact_character_class_covariance.NativeNilpotent
import Submission.Lib.HS304CategoricalForms.ProjectorClasses
import Mathlib.CategoryTheory.Linear.Basic
import Mathlib.Algebra.Star.Module

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true

/-! Integral projector classes depend only on evaluated projectors over a nil kernel. -/

namespace Submission.Obl.hs304_concrete_character_measures.Evaluated

open CategoryTheory CategoryTheory.Limits
open Submission.Lib.HS304CategoricalForms

noncomputable section

variable {C : Type*} [Category* C] [Preadditive C] [Linear ℚ C]
  {D : Duality C} [D.functor.Additive]

-- Adapted from this LOT tree, o216, session x0776,
-- Submission/Obl/hs304_compact_character_class_covariance/NativeNilpotent.lean,
-- projectorIsometry_of_nilpotent_difference. Reused now through its accepted import.
/-- Nilpotently differing self-adjoint projectors are intertwined by an actual isometry. -/
theorem projectorIsometry_of_nilpotent_difference (A : D.Form) (e f : End A.obj)
    (he : e ≫ e = e) (hf : f ≫ f = f) (hse : A.SelfAdjoint e) (hsf : A.SelfAdjoint f)
    (hn : IsNilpotent (e - f)) :
    ∃ u : A.Isometry A, e ≫ u.iso.hom = u.iso.hom ≫ f := by
  exact Submission.Obl.hs304_compact_character_class_covariance.projectorIsometry_of_nilpotent_difference
    D A e f he hf hse hsf hn

variable [HasBinaryBiproducts C]

/-- The integral class is unchanged by nilpotent differences of self-adjoint projectors. -/
theorem projectorClass_eq_of_nilpotent_difference (A : D.Form) (e f : End A.obj)
    (he : e ≫ e = e) (hf : f ≫ f = f) (hse : A.SelfAdjoint e) (hsf : A.SelfAdjoint f)
    (hn : IsNilpotent (e - f)) :
    projectorClass D A e he hse = projectorClass D A f hf hsf := by
  obtain ⟨u, hu⟩ := projectorIsometry_of_nilpotent_difference A e f he hf hse hsf hn
  exact projectorClass_conjugate D u e he hse f hf hsf hu

variable {S : Type*} [Ring S]

omit [Linear ℚ C] [HasBinaryBiproducts C] in
/-- The concrete correction retains the evaluated map and is an actual projector. -/
theorem correctedProjector_spec_of_nilpotent_ker (A : D.Form)
    (φ : End A.obj →+* S) (hn : ∀ x : End A.obj, φ x = 0 → IsNilpotent x)
    (e : End A.obj) (he : e ≫ e = e) (hs : φ (A.adjoint e) = φ e) :
    correctedProjector A e ≫ correctedProjector A e = correctedProjector A e ∧
      A.SelfAdjoint (correctedProjector A e) ∧ φ (correctedProjector A e) = φ e := by
  let := adjointStarRing A
  have hu := Algebra.projectorMetric_isUnit_of_nilpotent_ker φ hn e hs
  have hq := (Algebra.orthogonalizedProjector_spec e he hu).1
  exact ⟨hq.isIdempotentElem, (A.selfAdjoint_iff _).mpr hq.isSelfAdjoint,
    Algebra.map_orthogonalizedProjector φ e he hu hs⟩

/-- The integral signed-projector class of an evaluated self-adjoint idempotent. -/
def weakProjectorClass (A : D.Form) (φ : End A.obj →+* S)
    (hn : ∀ x : End A.obj, φ x = 0 → IsNilpotent x)
    (e : End A.obj) (he : e ≫ e = e) (hs : φ (A.adjoint e) = φ e) : FormGroup D :=
  projectorClass D A (correctedProjector A e)
    (correctedProjector_spec_of_nilpotent_ker A φ hn e he hs).1
    (correctedProjector_spec_of_nilpotent_ker A φ hn e he hs).2.1

omit [Linear ℚ C] in
/-- The zero projector has zero corrected class. -/
theorem weakProjectorClass_zero (A : D.Form) (φ : End A.obj →+* S)
    (hn : ∀ x : End A.obj, φ x = 0 → IsNilpotent x)
    (he : (0 : End A.obj) ≫ 0 = 0) (hs : φ (A.adjoint 0) = φ 0) :
    weakProjectorClass A φ hn 0 he hs = 0 := by
  simp only [weakProjectorClass, correctedProjector, Algebra.orthogonalizedProjector_zero,
    projectorClass_zero]

omit [Linear ℚ C] in
/-- The total projector has twice the original integral class. -/
theorem weakProjectorClass_one (A : D.Form) (φ : End A.obj →+* S)
    (hn : ∀ x : End A.obj, φ x = 0 → IsNilpotent x)
    (he : (𝟙 A.obj) ≫ 𝟙 A.obj = 𝟙 A.obj) (hs : φ (A.adjoint (𝟙 A.obj)) = φ (𝟙 A.obj)) :
    weakProjectorClass A φ hn (𝟙 A.obj) he hs = 2 • formClass D A := by
  have hq : correctedProjector A (𝟙 A.obj) = 𝟙 A.obj := by
    let := adjointStarRing A
    exact Algebra.orthogonalizedProjector_one
  simp only [weakProjectorClass, hq, projectorClass_one]

/-- Equal evaluated maps identify integral classes of actual self-adjoint projectors. -/
theorem projectorClass_eq_of_evaluation (A : D.Form) (φ : End A.obj →+* S)
    (hn : ∀ x : End A.obj, φ x = 0 → IsNilpotent x)
    (e f : End A.obj) (he : e ≫ e = e) (hf : f ≫ f = f)
    (hse : A.SelfAdjoint e) (hsf : A.SelfAdjoint f) (hφ : φ e = φ f) :
    projectorClass D A e he hse = projectorClass D A f hf hsf := by
  apply projectorClass_eq_of_nilpotent_difference A e f he hf hse hsf
  exact hn _ (by rw [map_sub, hφ, sub_self])

/-- The corrected integral class depends only on the evaluated idempotent. -/
theorem weakProjectorClass_eq_of_evaluation (A : D.Form) (φ : End A.obj →+* S)
    (hn : ∀ x : End A.obj, φ x = 0 → IsNilpotent x)
    (e f : End A.obj) (he : e ≫ e = e) (hf : f ≫ f = f)
    (hse : φ (A.adjoint e) = φ e) (hsf : φ (A.adjoint f) = φ f)
    (hφ : φ e = φ f) :
    weakProjectorClass A φ hn e he hse = weakProjectorClass A φ hn f hf hsf := by
  have hqe := correctedProjector_spec_of_nilpotent_ker A φ hn e he hse
  have hqf := correctedProjector_spec_of_nilpotent_ker A φ hn f hf hsf
  exact projectorClass_eq_of_evaluation A φ hn _ _ hqe.1 hqf.1 hqe.2.1 hqf.2.1
    (hqe.2.2.trans (hφ.trans hqf.2.2.symm))

/-- Corrected integral classes are additive on orthogonal idempotents, even when
their original adjoint identities hold only after evaluation. -/
theorem weakProjectorClass_orthogonal_add (A : D.Form) (φ : End A.obj →+* S)
    (hn : ∀ x : End A.obj, φ x = 0 → IsNilpotent x)
    (e f : End A.obj) (he : e ≫ e = e) (hf : f ≫ f = f)
    (hse : φ (A.adjoint e) = φ e) (hsf : φ (A.adjoint f) = φ f)
    (hef : e ≫ f = 0) (hfe : f ≫ e = 0)
    (hsum : φ (A.adjoint (e + f)) = φ (e + f)) :
    weakProjectorClass A φ hn e he hse + weakProjectorClass A φ hn f hf hsf =
      weakProjectorClass A φ hn (e + f)
        (A.orthogonal_add_idempotent e f he hf hef hfe) hsum := by
  let := adjointStarRing A
  obtain ⟨r, hq, hr, hqφ, hrφ, hqr, hrq⟩ :=
    Algebra.exists_orthogonal_starProjections_of_nilpotent_ker φ hn e f he hf hse hsf hfe hef
  let q := correctedProjector A e
  have hqe : q ≫ q = q := hq.isIdempotentElem
  have hqs : A.SelfAdjoint q := (A.selfAdjoint_iff _).mpr hq.isSelfAdjoint
  have hre : r ≫ r = r := hr.isIdempotentElem
  have hrs : A.SelfAdjoint r := (A.selfAdjoint_iff _).mpr hr.isSelfAdjoint
  have hrf := correctedProjector_spec_of_nilpotent_ker A φ hn f hf hsf
  have hrc : projectorClass D A r hre hrs = weakProjectorClass A φ hn f hf hsf :=
    projectorClass_eq_of_evaluation A φ hn r (correctedProjector A f) hre hrf.1 hrs hrf.2.1
      (hrφ.trans hrf.2.2.symm)
  have hsumId := A.orthogonal_add_idempotent e f he hf hef hfe
  have hsumQ := correctedProjector_spec_of_nilpotent_ker A φ hn (e + f) hsumId hsum
  have hsumφ : φ (q + r) = φ (correctedProjector A (e + f)) := by
    rw [map_add, show φ q = φ e from hqφ, hrφ, hsumQ.2.2, map_add]
  have hsumC := projectorClass_eq_of_evaluation A φ hn (q + r)
    (correctedProjector A (e + f))
    (A.orthogonal_add_idempotent q r hqe hre hrq hqr) hsumQ.1
    (A.add_selfAdjoint q r hqs hrs) hsumQ.2.1 hsumφ
  change projectorClass D A q hqe hqs + weakProjectorClass A φ hn f hf hsf = _
  rw [← hrc, projectorClass_orthogonal_add D A q r hqe hre hqs hrs hrq hqr]
  exact hsumC

end
end Submission.Obl.hs304_concrete_character_measures.Evaluated
