-- Adapted from: here:o004
-- Source: branch x0111 (continued by x1206), commit dd08984c26f8d54b3518f64ffcbfa870ed2a13da,
-- Submission/Obl/hs304_local_exclusion/MappedWeakMeasure.lean.
-- Only namespace, own-module imports and anonymous local-instance names are changed.
-- Local instances have explicit names to avoid collisions on combined imports.
-- Earlier source credits are retained.
import Submission.Obl.hs304_concrete_character_measures.Evaluated.WeakSpectralMeasure

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true

/-! Transport corrected measures using only endomorphism maps and isometries of one form. -/

namespace Submission.Obl.hs304_concrete_character_measures.Evaluated

open CategoryTheory CategoryTheory.Limits
open Submission.Lib.HS304CategoricalForms

noncomputable section

variable {C B : Type*} [Category* C] [Category* B] [Preadditive C] [Preadditive B]
  {D : Duality C} {E : Duality B} [D.functor.Additive] [E.functor.Additive]

/-- The data needed to transport projector classes; a functor on all source forms is unnecessary. -/
structure ProjectorTransport (A : D.Form) (Z : E.Form) where
  map : End A.obj →+* End Z.obj
  selfAdjoint : ∀ e : End A.obj, A.SelfAdjoint e → Z.SelfAdjoint (map e)
  isometry : ∀ u : A.Isometry A, ∃ v : Z.Isometry Z, v.iso.hom = map u.iso.hom

namespace ProjectorTransport

variable {A : D.Form} {Z : E.Form} (F : ProjectorTransport A Z)

omit [D.functor.Additive] [E.functor.Additive] in
theorem map_comp (e f : End A.obj) : F.map (e ≫ f) = F.map e ≫ F.map f := F.map.map_mul f e

omit [D.functor.Additive] [E.functor.Additive] in
theorem map_idempotent (e : End A.obj) (he : e ≫ e = e) :
    F.map e ≫ F.map e = F.map e := (show IsIdempotentElem e from he).map F.map

variable [HasBinaryBiproducts B]

def mapClass (e : End A.obj) (he : e ≫ e = e) (hs : A.SelfAdjoint e) : FormGroup E :=
  projectorClass E Z (F.map e) (F.map_idempotent e he) (F.selfAdjoint e hs)

theorem mapClass_conjugate (u : A.Isometry A) (e f : End A.obj)
    (he : e ≫ e = e) (hf : f ≫ f = f) (hse : A.SelfAdjoint e) (hsf : A.SelfAdjoint f)
    (hu : e ≫ u.iso.hom = u.iso.hom ≫ f) : F.mapClass e he hse = F.mapClass f hf hsf := by
  obtain ⟨v, hv⟩ := F.isometry u
  have hcomm : F.map e ≫ v.iso.hom = v.iso.hom ≫ F.map f := by
    rw [hv, ← F.map_comp, ← F.map_comp, hu]
  exact projectorClass_conjugate E v _ _ _ _ _ _ hcomm

theorem mapClass_orthogonal_add (e f : End A.obj) (he : e ≫ e = e) (hf : f ≫ f = f)
    (hse : A.SelfAdjoint e) (hsf : A.SelfAdjoint f) (hef : e ≫ f = 0) (hfe : f ≫ e = 0) :
    F.mapClass e he hse + F.mapClass f hf hsf =
      F.mapClass (e + f) (A.orthogonal_add_idempotent e f he hf hef hfe)
        (A.add_selfAdjoint e f hse hsf) := by
  have hef' : F.map e ≫ F.map f = 0 := by rw [← F.map_comp, hef, map_zero]
  have hfe' : F.map f ≫ F.map e = 0 := by rw [← F.map_comp, hfe, map_zero]
  simpa only [mapClass, map_add] using projectorClass_orthogonal_add E Z (F.map e) (F.map f)
    (F.map_idempotent e he) (F.map_idempotent f hf) (F.selfAdjoint e hse) (F.selfAdjoint f hsf)
    hef' hfe'

variable [Linear ℚ C]

theorem mapClass_eq_of_nilpotent_difference (e f : End A.obj)
    (he : e ≫ e = e) (hf : f ≫ f = f) (hse : A.SelfAdjoint e) (hsf : A.SelfAdjoint f)
    (hn : IsNilpotent (e - f)) : F.mapClass e he hse = F.mapClass f hf hsf := by
  obtain ⟨u, hu⟩ := projectorIsometry_of_nilpotent_difference A e f he hf hse hsf hn
  exact F.mapClass_conjugate u e f he hf hse hsf hu

variable {R : Type*} [Ring R] (φ : End A.obj →+* R)
  (hn : ∀ x : End A.obj, φ x = 0 → IsNilpotent x)

def weakClass (e : End A.obj) (he : e ≫ e = e) (hs : φ (A.adjoint e) = φ e) : FormGroup E :=
  F.mapClass (correctedProjector A e)
    (correctedProjector_spec_of_nilpotent_ker A φ hn e he hs).1
    (correctedProjector_spec_of_nilpotent_ker A φ hn e he hs).2.1

include hn

theorem mapClass_eq_of_evaluation (e f : End A.obj)
    (he : e ≫ e = e) (hf : f ≫ f = f) (hse : A.SelfAdjoint e) (hsf : A.SelfAdjoint f)
    (hφ : φ e = φ f) : F.mapClass e he hse = F.mapClass f hf hsf :=
  F.mapClass_eq_of_nilpotent_difference e f he hf hse hsf
    (hn _ (by rw [map_sub, hφ, sub_self]))

theorem weakClass_orthogonal_add (e f : End A.obj) (he : e ≫ e = e) (hf : f ≫ f = f)
    (hse : φ (A.adjoint e) = φ e) (hsf : φ (A.adjoint f) = φ f)
    (hef : e ≫ f = 0) (hfe : f ≫ e = 0)
    (hsum : φ (A.adjoint (e + f)) = φ (e + f)) :
    F.weakClass φ hn e he hse + F.weakClass φ hn f hf hsf =
      F.weakClass φ hn (e + f) (A.orthogonal_add_idempotent e f he hf hef hfe) hsum := by
  let := adjointStarRing A
  obtain ⟨r, hq, hr, hqφ, hrφ, hqr, hrq⟩ :=
    Algebra.exists_orthogonal_starProjections_of_nilpotent_ker φ hn e f he hf hse hsf hfe hef
  let q := correctedProjector A e
  have hqe : q ≫ q = q := hq.isIdempotentElem
  have hqs : A.SelfAdjoint q := (A.selfAdjoint_iff _).mpr hq.isSelfAdjoint
  have hre : r ≫ r = r := hr.isIdempotentElem
  have hrs : A.SelfAdjoint r := (A.selfAdjoint_iff _).mpr hr.isSelfAdjoint
  have hrf := correctedProjector_spec_of_nilpotent_ker A φ hn f hf hsf
  have hrc : F.mapClass r hre hrs = F.weakClass φ hn f hf hsf :=
    F.mapClass_eq_of_evaluation φ hn r (correctedProjector A f) hre hrf.1 hrs hrf.2.1
      (hrφ.trans hrf.2.2.symm)
  have hsumId := A.orthogonal_add_idempotent e f he hf hef hfe
  have hsumQ := correctedProjector_spec_of_nilpotent_ker A φ hn (e + f) hsumId hsum
  have hsumφ : φ (q + r) = φ (correctedProjector A (e + f)) := by
    rw [map_add, show φ q = φ e from hqφ, hrφ, hsumQ.2.2, map_add]
  have hsumC := F.mapClass_eq_of_evaluation φ hn (q + r) (correctedProjector A (e + f))
    (A.orthogonal_add_idempotent q r hqe hre hrq hqr) hsumQ.1
    (A.add_selfAdjoint q r hqs hrs) hsumQ.2.1 hsumφ
  change F.mapClass q hqe hqs + F.weakClass φ hn f hf hsf = _
  rw [← hrc, F.mapClass_orthogonal_add q r hqe hre hqs hrs hrq hqr]
  exact hsumC

variable {Γ : Type*} (P : EvaluatedSpectralProjectors A φ Γ)

def measure (I : Set Γ) : FormGroup E :=
  F.weakClass φ hn (P.projector I) (P.idempotent I) (P.evaluatedAdjoint I)

omit [Linear ℚ C] in
theorem measure_empty : F.measure φ hn P ∅ = 0 := by
  simp only [measure, weakClass, P.empty, correctedProjector,
    Algebra.orthogonalizedProjector_zero, mapClass, map_zero, projectorClass_zero]

omit [Linear ℚ C] in
theorem measure_univ : F.measure φ hn P Set.univ = 2 • formClass E Z := by
  have hq : correctedProjector A (𝟙 A.obj) = 𝟙 A.obj := by
    let := adjointStarRing A
    exact Algebra.orthogonalizedProjector_one
  have hm : F.map (𝟙 A.obj) = 𝟙 Z.obj := F.map.map_one
  simp only [measure, weakClass, P.univ, hq, mapClass, hm, projectorClass_one]

theorem measure_union (I J : Set Γ) (hIJ : Disjoint I J) :
    F.measure φ hn P (I ∪ J) = F.measure φ hn P I + F.measure φ hn P J := by
  have hs : φ (A.adjoint (P.projector I + P.projector J)) =
      φ (P.projector I + P.projector J) := by
    rw [← P.union I J hIJ]
    exact P.evaluatedAdjoint (I ∪ J)
  unfold measure
  simp only [P.union I J hIJ]
  exact (F.weakClass_orthogonal_add φ hn (P.projector I) (P.projector J)
    (P.idempotent I) (P.idempotent J) (P.evaluatedAdjoint I) (P.evaluatedAdjoint J)
    (P.orthogonal I J hIJ) (P.orthogonal J I hIJ.symm) hs).symm

end ProjectorTransport
end
end Submission.Obl.hs304_concrete_character_measures.Evaluated
