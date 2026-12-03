import Mathlib

/-!
Finite generation arguments used at the algebraic end of the homological Serre
spectral sequence. All finiteness here means finite generation over the integers.
-/

namespace Submission.Obl.hs304_homotopy_fiber_finite_type

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

open CategoryTheory

universe v u

/-- A subquotient of a finitely generated abelian group is finitely generated. -/
theorem subquotient_finite {R : Type*} [Ring R] [IsNoetherianRing R]
    {M : Type u} [AddCommGroup M] [Module R M]
    [Module.Finite R M] (N : Submodule R M) (P : Submodule R N) :
    Module.Finite R (N ⧸ P) := by
  have : Module.Finite R N := Module.Finite.of_injective N.subtype N.injective_subtype
  infer_instance

/-- Finite generation passes from the middle term of a short complex to its homology. -/
theorem shortComplex_homology_finite (S : ShortComplex (ModuleCat.{v} ℤ))
    [Module.Finite ℤ S.X₂] : Module.Finite ℤ S.homology := by
  have : Module.Finite ℤ S.cycles := Module.Finite.of_injective S.iCycles.hom
    ((ModuleCat.mono_iff_injective S.iCycles).mp inferInstance)
  exact Module.Finite.of_surjective S.homologyπ.hom
    ((ModuleCat.epi_iff_surjective S.homologyπ).mp inferInstance)

/-- The same observation applies in any degree of a complex. -/
theorem complex_homology_finite {ι : Type u} {c : ComplexShape ι}
    (K : HomologicalComplex (ModuleCat.{v} ℤ) c) (i : ι)
    [Module.Finite ℤ (K.X i)] : Module.Finite ℤ (K.homology i) := by
  have : Module.Finite ℤ (K.sc i).X₂ := by
    change Module.Finite ℤ (K.X i)
    infer_instance
  exact shortComplex_homology_finite (K.sc i)

/-- Every page entry is finitely generated if all entries on the initial page are.
This formulation works for arbitrary shapes and starting pages. -/
theorem spectralSequence_page_finite {ι : Type u} {c : ℤ → ComplexShape ι} {r₀ : ℤ}
    (E : SpectralSequence (ModuleCat.{v} ℤ) c r₀)
    (h₀ : ∀ i : ι, Module.Finite ℤ ((E.page r₀).X i))
    (n : ℕ) (i : ι) : Module.Finite ℤ ((E.page (r₀ + n) (by omega)).X i) := by
  induction n generalizing i with
  | zero =>
      let e := E.pageXIsoOfEq i r₀ (r₀ + (0 : ℕ)) (by simp)
      have := h₀ i
      exact Module.Finite.of_surjective e.hom.hom
        ((ModuleCat.epi_iff_surjective e.hom).mp inferInstance)
  | succ n ih =>
      have hp : r₀ ≤ r₀ + (n : ℤ) := by omega
      let K := E.page (r₀ + n) hp
      have : Module.Finite ℤ (K.X i) := ih i
      have : Module.Finite ℤ (K.homology i) := complex_homology_finite K i
      let e := E.iso (r₀ + n) (r₀ + (n + 1 : ℕ)) i (by omega) hp
      exact Module.Finite.of_surjective e.hom.hom
        ((ModuleCat.epi_iff_surjective e.hom).mp inferInstance)

/-- Finitely many finitely generated associated graded pieces imply finite generation
of a module. The filtration need not be strictly increasing. -/
theorem finite_of_finite_filtration {R : Type*} [Ring R]
    {M : Type u} [AddCommGroup M] [Module R M]
    (F : ℕ → Submodule R M) (hF : Monotone F) (N : ℕ)
    (hbot : F 0 = ⊥) (htop : F N = ⊤)
    (hquot : ∀ i < N, Module.Finite R
      (F (i + 1) ⧸ (F i).comap (F (i + 1)).subtype)) : Module.Finite R M := by
  have hstep : ∀ i ≤ N, Module.Finite R (F i) := by
    intro i hi
    induction i with
    | zero => rw [hbot]; infer_instance
    | succ i ih =>
        have := ih (by omega)
        have := hquot i (by omega)
        have : Module.Finite R ((F i).comap (F (i + 1)).subtype) :=
          Module.Finite.equiv (Submodule.comapSubtypeEquivOfLe (hF (show i ≤ i + 1 by omega))).symm
        exact Module.Finite.of_submodule_quotient ((F i).comap (F (i + 1)).subtype)
  have : Module.Finite R (⊤ : Submodule R M) := htop ▸ hstep N le_rfl
  exact Module.Finite.of_surjective (⊤ : Submodule R M).subtype (by
    intro m
    exact ⟨⟨m, Submodule.mem_top⟩, rfl⟩)

end Submission.Obl.hs304_homotopy_fiber_finite_type
