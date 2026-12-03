-- Adapted from: here:o004
import Submission.Lib.HS304Characters.LocalFiniteSupport
import Submission.Lib.HS304RationalOrbitAverage

/-!
# Finite subgroup support on neighborhoods in the orbit space

Transport the accepted invariant-open support result to a neighborhood of
a point of the quotient. This is the form needed for germs of the orbit
sheaf, whose sections need not have globally finite character support.
-/

namespace Submission.Lib.HS304SheafCharacters

open scoped Submission.Lib.HS304SheafCharacters

open Set TopologicalSpace
open Submission.Lib.HS304RationalOrbitAverage

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

variable {p : ℕ} [Fact p.Prime] {X : Type} [TopologicalSpace X]
  [AddAction (PadicInt p) X] [ContinuousVAdd (PadicInt p) X]

/-- A locally constant section becomes fixed by one open subgroup after shrinking
its quotient neighborhood around any prescribed point. -/
theorem exists_orbit_neighborhood_fixed {A : Type}
    (U : Opens (Quotient (AddAction.orbitRel (PadicInt p) X)))
    (f : LocallyConstant (orbitPreimage (p := p) (X := X) (U : Set _)) A)
    (y : Quotient (AddAction.orbitRel (PadicInt p) X)) (hy : y ∈ U) :
    ∃ (k : ℕ) (V : Opens (Quotient (AddAction.orbitRel (PadicInt p) X))) (hVU : V ≤ U),
      y ∈ V ∧ ∀ (a : PadicInt p) (z : orbitPreimage (p := p) (X := X) (V : Set _)),
        f (sectionInclusion hVU (((p : PadicInt p) ^ k * a) +ᵥ z)) =
          f (sectionInclusion hVU z) := by
  let q : X → Quotient (AddAction.orbitRel (PadicInt p) X) := Quotient.mk''
  obtain ⟨x, hx⟩ := (Quotient.mk_surjective : Function.Surjective q) y
  change q x = y at hx
  let xU : orbitPreimage (p := p) (X := X) (U : Set _) := ⟨x, by
    change q x ∈ U
    rwa [hx]⟩
  obtain ⟨k, S, hS, hxS, hSinv, hfix⟩ :=
    Submission.Lib.HS304Characters.exists_invariant_open_subgroup_fixing
      (p := p) f.isLocallyConstant xU
  have hpre : IsOpen (q ⁻¹' (U : Set _)) := U.isOpen.preimage continuous_quot_mk
  have hSimage : IsOpen ((Subtype.val : orbitPreimage (p := p) (X := X) (U : Set _) → X) '' S) :=
    hpre.isOpenMap_subtype_val S hS
  let V : Opens (Quotient (AddAction.orbitRel (PadicInt p) X)) :=
    ⟨q '' ((Subtype.val : orbitPreimage (p := p) (X := X) (U : Set _) → X) '' S),
      (AddAction.isOpenQuotientMap_quotientMk (Γ := PadicInt p) (T := X)).isOpenMap _ hSimage⟩
  have hVU : V ≤ U := by
    rintro z ⟨_, ⟨w, _, rfl⟩, rfl⟩
    exact w.2
  refine ⟨k, V, hVU, ⟨x, ⟨xU, hxS, rfl⟩, hx⟩, ?_⟩
  intro a z
  have hzS : sectionInclusion hVU z ∈ S := by
    rcases z.2 with ⟨_, ⟨w, hw, rfl⟩, hwz⟩
    obtain ⟨b, hb⟩ := AddAction.mem_orbit_iff.mp (Quotient.exact hwz.symm)
    have hbeq : b +ᵥ w = sectionInclusion hVU z := Subtype.ext hb
    exact hbeq ▸ hSinv b w hw
  exact hfix a (sectionInclusion hVU z) hzS

end Submission.Lib.HS304SheafCharacters
