import Submission.FiniteExact
import Submission.CohomologyScalars
import Submission.ProjectiveClosedImmersion
import Mathlib.Algebra.Homology.DerivedCategory.Ext.ExactSequences

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace Submission.ProperDevissage

noncomputable section

variable {X : Scheme.{0}} (p : X ⟶ Spec (CommRingCat.of ℚ))

/-- Absolute coherent-cohomology finiteness for a module sheaf over `ℚ`. -/
def Good (M : X.Modules) : Prop :=
  ∀ n : ℕ,
    @Module.Finite ℚ (M.sheaf.H n) _ _
      (Submission.sheafCohomologyModule p M n)

noncomputable def cohomologyLinearMap {M N : X.Modules}
    (φ : M ⟶ N) (n : ℕ) :
    letI := Submission.sheafCohomologyModule p M n
    letI := Submission.sheafCohomologyModule p N n
    M.sheaf.H n →ₗ[ℚ] N.sheaf.H n := by
  letI := Submission.sheafCohomologyModule p M n
  letI := Submission.sheafCohomologyModule p N n
  let a := Sheaf.H.map
    ((SheafOfModules.toSheaf X.ringCatSheaf).map φ) n
  exact
    { toAddHom := a
      map_smul' := map_rat_smul a }

local instance moduleToSheaf_additive :
    (SheafOfModules.toSheaf X.ringCatSheaf).Additive where

local instance moduleToSheaf_preservesZeroMorphisms :
    (SheafOfModules.toSheaf X.ringCatSheaf).PreservesZeroMorphisms := by
  letI := moduleToSheaf_additive (X := X)
  exact Functor.preservesZeroMorphisms_of_additive _

noncomputable abbrev additiveShortComplex (S : ShortComplex X.Modules) :
    ShortComplex
      (Sheaf (Opens.grothendieckTopology X.toTopCat)
        AddCommGrpCat.{0}) :=
  @ShortComplex.map _ _ _ _ _ _ S
    (SheafOfModules.toSheaf X.ringCatSheaf)
    (moduleToSheaf_preservesZeroMorphisms (X := X))

noncomputable abbrev constantObject (X : Scheme.{0}) :
    Sheaf (Opens.grothendieckTopology X.toTopCat)
      AddCommGrpCat.{0} :=
  (constantSheaf (Opens.grothendieckTopology X.toTopCat)
    AddCommGrpCat.{0}).obj (AddCommGrpCat.of (ULift ℤ))

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
noncomputable def connectingLinearMap (S : ShortComplex X.Modules)
    (hS : (additiveShortComplex S).ShortExact) (n : ℕ) :
    letI := Submission.sheafCohomologyModule p S.X₃ n
    letI := Submission.sheafCohomologyModule p S.X₁ (n + 1)
    S.X₃.sheaf.H n →ₗ[ℚ] S.X₁.sheaf.H (n + 1) := by
  letI := Submission.sheafCohomologyModule p S.X₃ n
  letI := Submission.sheafCohomologyModule p S.X₁ (n + 1)
  letI : Module ℚ
      (Abelian.Ext (constantObject X) (additiveShortComplex S).X₃ n) := by
    change Module ℚ (S.X₃.sheaf.H n)
    infer_instance
  letI : Module ℚ
      (Abelian.Ext (constantObject X)
        (additiveShortComplex S).X₁ (n + 1)) := by
    change Module ℚ (S.X₁.sheaf.H (n + 1))
    infer_instance
  change Abelian.Ext (constantObject X) (additiveShortComplex S).X₃ n →ₗ[ℚ]
    Abelian.Ext (constantObject X) (additiveShortComplex S).X₁ (n + 1)
  let a := hS.extClass.postcomp (constantObject X)
    (show n + 1 = n + 1 from rfl)
  exact
    { toAddHom := a
      map_smul' := map_rat_smul a }

lemma exact_f_g (S : ShortComplex X.Modules)
    (hS : (additiveShortComplex S).ShortExact) (n : ℕ) :
    Function.Exact
      (cohomologyLinearMap p S.f n)
      (cohomologyLinearMap p S.g n) := by
  let T := additiveShortComplex S
  let A := constantObject X
  have h := Abelian.Ext.covariant_sequence_exact₂' A hS n
  rw [ShortComplex.ab_exact_iff_function_exact] at h
  change Function.Exact
    ((Abelian.Ext.mk₀ (additiveShortComplex S).f).postcomp
      (constantObject X) (add_zero n))
    ((Abelian.Ext.mk₀ (additiveShortComplex S).g).postcomp
      (constantObject X) (add_zero n))
  exact h

lemma exact_g_connecting (S : ShortComplex X.Modules)
    (hS : (additiveShortComplex S).ShortExact) (n : ℕ) :
    Function.Exact
      (cohomologyLinearMap p S.g n)
      (connectingLinearMap p S hS n) := by
  let T := additiveShortComplex S
  let A := constantObject X
  have h := Abelian.Ext.covariant_sequence_exact₃'
    A hS n (n + 1) rfl
  rw [ShortComplex.ab_exact_iff_function_exact] at h
  change Function.Exact
    ((Abelian.Ext.mk₀ (additiveShortComplex S).g).postcomp
      (constantObject X) (add_zero n))
    (hS.extClass.postcomp (constantObject X)
      (show n + 1 = n + 1 from rfl))
  exact h

lemma exact_connecting_f (S : ShortComplex X.Modules)
    (hS : (additiveShortComplex S).ShortExact) (n : ℕ) :
    Function.Exact
      (connectingLinearMap p S hS n)
      (cohomologyLinearMap p S.f (n + 1)) := by
  let T := additiveShortComplex S
  let A := constantObject X
  have h := Abelian.Ext.covariant_sequence_exact₁'
    A hS n (n + 1) rfl
  rw [ShortComplex.ab_exact_iff_function_exact] at h
  change Function.Exact
    (hS.extClass.postcomp (constantObject X)
      (show n + 1 = n + 1 from rfl))
    ((Abelian.Ext.mk₀ (additiveShortComplex S).f).postcomp
      (constantObject X) (add_zero (n + 1)))
  exact h

theorem good_X₂ (S : ShortComplex X.Modules)
    (hS : (additiveShortComplex S).ShortExact)
    (h₁ : Good p S.X₁) (h₃ : Good p S.X₃) :
    Good p S.X₂ := by
  intro n
  letI := Submission.sheafCohomologyModule p S.X₁ n
  letI := Submission.sheafCohomologyModule p S.X₂ n
  letI := Submission.sheafCohomologyModule p S.X₃ n
  letI : Module.Finite ℚ (S.X₁.sheaf.H n) := h₁ n
  letI : Module.Finite ℚ (S.X₃.sheaf.H n) := h₃ n
  exact Submission.ProjectiveSpace.finite_of_exact_neighbors
    (cohomologyLinearMap p S.f n)
    (cohomologyLinearMap p S.g n)
    (exact_f_g p S hS n)

theorem good_X₃ (S : ShortComplex X.Modules)
    (hS : (additiveShortComplex S).ShortExact)
    (h₁ : Good p S.X₁) (h₂ : Good p S.X₂) :
    Good p S.X₃ := by
  intro n
  letI := Submission.sheafCohomologyModule p S.X₁ (n + 1)
  letI := Submission.sheafCohomologyModule p S.X₂ n
  letI := Submission.sheafCohomologyModule p S.X₃ n
  letI : Module.Finite ℚ (S.X₁.sheaf.H (n + 1)) := h₁ (n + 1)
  letI : Module.Finite ℚ (S.X₂.sheaf.H n) := h₂ n
  exact Submission.ProjectiveSpace.finite_of_exact_neighbors
    (cohomologyLinearMap p S.g n)
    (connectingLinearMap p S hS n)
    (exact_g_connecting p S hS n)

theorem good_X₁ (S : ShortComplex X.Modules)
    (hS : (additiveShortComplex S).ShortExact)
    (h₂ : Good p S.X₂) (h₃ : Good p S.X₃) :
    Good p S.X₁ := by
  intro degree
  cases degree with
  | zero =>
      letI := Submission.sheafCohomologyModule p S.X₁ 0
      letI := Submission.sheafCohomologyModule p S.X₂ 0
      letI : Module.Finite ℚ (S.X₂.sheaf.H 0) := h₂ 0
      haveI : Mono (additiveShortComplex S).f := hS.mono_f
      have hinjective :
          Function.Injective (cohomologyLinearMap p S.f 0) := by
        change Function.Injective
          ((Abelian.Ext.mk₀ (additiveShortComplex S).f).postcomp
            (constantObject X) (add_zero 0))
        exact Abelian.Ext.postcomp_mk₀_injective_of_mono
          (constantObject X) (additiveShortComplex S).f
      exact Module.Finite.of_injective
        (cohomologyLinearMap p S.f 0) hinjective
  | succ n =>
      letI := Submission.sheafCohomologyModule p S.X₃ n
      letI := Submission.sheafCohomologyModule p S.X₁ (n + 1)
      letI := Submission.sheafCohomologyModule p S.X₂ (n + 1)
      letI : Module.Finite ℚ (S.X₃.sheaf.H n) := h₃ n
      letI : Module.Finite ℚ (S.X₂.sheaf.H (n + 1)) := h₂ (n + 1)
      exact Submission.ProjectiveSpace.finite_of_exact_neighbors
        (connectingLinearMap p S hS n)
        (cohomologyLinearMap p S.f (n + 1))
        (exact_connecting_f p S hS n)

theorem good_of_isProjective
    (hp : Submission.ProjectiveMorphisms.IsProjective p)
    (M : X.Modules) [M.IsFinitePresentation] :
    Good p M :=
  fun n =>
    Submission.ProjectiveMorphisms.finite_cohomology_of_isProjective
      hp M n

theorem two_of_three (S : ShortComplex X.Modules)
    (hS : (additiveShortComplex S).ShortExact) :
    (Good p S.X₁ → Good p S.X₃ → Good p S.X₂) ∧
      (Good p S.X₁ → Good p S.X₂ → Good p S.X₃) ∧
      (Good p S.X₂ → Good p S.X₃ → Good p S.X₁) :=
  ⟨good_X₂ p S hS, good_X₃ p S hS, good_X₁ p S hS⟩

end

end Submission.ProperDevissage
