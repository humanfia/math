-- Adapted from LOT tree oai_304_hilbert_smith, obligation o165 (hs304_concrete_sphere_lattice),
-- session x0610, commit 231100d, file Submission/Obl/hs304_concrete_sphere_lattice/ClosedCoverSections.lean;
-- only the namespace was moved to Submission.Obl.hs304_compact_source_germ_calculus.Poly.
import Mathlib

set_option autoImplicit false

namespace Submission.Obl.hs304_compact_source_germ_calculus.Poly

noncomputable section

variable (R : Type*) [CommRing R] {X : Type*} [TopologicalSpace X]

/-- Restriction to the two members of a closed cover. -/
def closedCoverRestriction (A B : Set X) :
    LocallyConstant X R →ₗ[R] LocallyConstant A R × LocallyConstant B R :=
  (LocallyConstant.comapₗ R ⟨Subtype.val, continuous_subtype_val⟩).prod
    (LocallyConstant.comapₗ R ⟨Subtype.val, continuous_subtype_val⟩)

/-- The difference of the two restrictions to the intersection. -/
def closedCoverDifference (A B : Set X) :
    (LocallyConstant A R × LocallyConstant B R) →ₗ[R] LocallyConstant (↥(A ∩ B)) R :=
  (LocallyConstant.comapₗ R
    ⟨fun x : ↥(A ∩ B) => (⟨x.1, x.2.1⟩ : A),
      continuous_subtype_val.subtype_mk _⟩).comp
      (LinearMap.fst R _ _) -
  (LocallyConstant.comapₗ R
    ⟨fun x : ↥(A ∩ B) => (⟨x.1, x.2.2⟩ : B),
      continuous_subtype_val.subtype_mk _⟩).comp
      (LinearMap.snd R _ _)

theorem closedCoverRestriction_injective (A B : Set X) (hcover : A ∪ B = Set.univ) :
    Function.Injective (closedCoverRestriction R A B) := by
  intro f g h
  ext x
  have hx : x ∈ A ∪ B := by rw [hcover]; trivial
  rcases hx with hx | hx
  · exact congrArg (fun p : LocallyConstant A R × LocallyConstant B R => p.1 ⟨x, hx⟩) h
  · exact congrArg (fun p : LocallyConstant A R × LocallyConstant B R => p.2 ⟨x, hx⟩) h

/-- A compatible pair of locally constant sections on a finite closed cover
glues to a unique section. -/
theorem closedCover_sections_exact (A B : Set X) (hA : IsClosed A) (hB : IsClosed B)
    (hcover : A ∪ B = Set.univ) (fg : LocallyConstant A R × LocallyConstant B R) :
    closedCoverDifference R A B fg = 0 ↔
      ∃ f : LocallyConstant X R, closedCoverRestriction R A B f = fg := by
  classical
  constructor
  · intro h
    have hfg : ∀ x (hx : x ∈ A ∩ B), fg.1 ⟨x, hx.1⟩ = fg.2 ⟨x, hx.2⟩ := by
      intro x hx
      have he := congrArg (fun f : LocallyConstant (↥(A ∩ B)) R => f ⟨x, hx⟩) h
      exact sub_eq_zero.mp he
    refine ⟨LocallyConstant.piecewise hA hB hcover fg.1 fg.2 hfg, ?_⟩
    apply Prod.ext
    · ext x
      exact LocallyConstant.piecewise_apply_left hA hB hcover fg.1 fg.2 hfg x.1 x.2
    · ext x
      exact LocallyConstant.piecewise_apply_right hA hB hcover fg.1 fg.2 hfg x.1 x.2
  · rintro ⟨f, rfl⟩
    ext x
    exact sub_self _

omit [CommRing R] in
/-- The same gluing statement with the subspace order used by direct images:
sections on `A ∩ U` and `B ∩ U` glue on `U`. -/
theorem closedCover_preimage_sections_glue (A B U : Set X)
    (hA : IsClosed A) (hB : IsClosed B) (hcover : A ∪ B = Set.univ)
    (f : LocallyConstant {x : A | (x.1 : X) ∈ U} R)
    (g : LocallyConstant {x : B | (x.1 : X) ∈ U} R)
    (hfg : ∀ (x : X) (ha : x ∈ A) (hb : x ∈ B) (hu : x ∈ U),
      f ⟨⟨x, ha⟩, hu⟩ = g ⟨⟨x, hb⟩, hu⟩) :
    ∃ s : LocallyConstant U R,
      (∀ x, s ⟨x.1.1, x.2⟩ = f x) ∧ (∀ x, s ⟨x.1.1, x.2⟩ = g x) := by
  classical
  let AU : Set U := {x | (x.1 : X) ∈ A}
  let BU : Set U := {x | (x.1 : X) ∈ B}
  have hAU : IsClosed AU := hA.preimage continuous_subtype_val
  have hBU : IsClosed BU := hB.preimage continuous_subtype_val
  have hU : AU ∪ BU = Set.univ := by
    ext x
    have hx : x.1 ∈ A ∪ B := by rw [hcover]; trivial
    simp only [Set.mem_union, Set.mem_univ, iff_true]
    exact hx
  let f' : LocallyConstant AU R := f.comap
    ⟨fun x => ⟨⟨x.1.1, x.2⟩, x.1.2⟩, by fun_prop⟩
  let g' : LocallyConstant BU R := g.comap
    ⟨fun x => ⟨⟨x.1.1, x.2⟩, x.1.2⟩, by fun_prop⟩
  have hagree : ∀ x (hx : x ∈ AU ∩ BU), f' ⟨x, hx.1⟩ = g' ⟨x, hx.2⟩ := by
    intro x hx
    exact hfg x.1 hx.1 hx.2 x.2
  refine ⟨LocallyConstant.piecewise hAU hBU hU f' g' hagree, ?_, ?_⟩
  · intro x
    exact LocallyConstant.piecewise_apply_left hAU hBU hU f' g' hagree
      ⟨x.1.1, x.2⟩ x.1.2
  · intro x
    exact LocallyConstant.piecewise_apply_right hAU hBU hU f' g' hagree
      ⟨x.1.1, x.2⟩ x.1.2

end

end Submission.Obl.hs304_compact_source_germ_calculus.Poly
