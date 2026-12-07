import Submission.ModularCompositionTraceSimple

namespace Submission

open CategoryTheory

noncomputable section

attribute [local instance] Fintype.ofFinite
local instance modularCompositionTraceDecidableEq
    {α : Type*} : DecidableEq α := Classical.decEq α

noncomputable def modularCentralCompositionTrace
    {G : Type} [Group G] [Finite G]
    (V : FDRep BrauerField G) (z : ModularGroupAlgebraCenter G) : BrauerField :=
  ∑ φ : BrauerIrrep G,
    (brauerCompositionMultiplicity V φ : BrauerField) *
      (modularCentralCharacter φ z *
        (Module.finrank BrauerField φ.rep : BrauerField))

theorem brauerCompositionMultiplicity_eq_zero_of_finrank_eq_zero
    {G : Type} [Group G] [Finite G]
    (V : FDRep BrauerField G)
    (hV : Module.finrank BrauerField V = 0) (φ : BrauerIrrep G) :
    brauerCompositionMultiplicity V φ = 0 := by
  haveI : Subsingleton V := Module.finrank_zero_iff.mp hV
  have hcharacter : brauerClassFunctionOfRep V = 0 := by
    apply Subtype.ext
    funext g
    have hrho : FDRep.ρ V (g : G) = 0 := by
      ext x
      exact Subsingleton.elim _ _
    simp [brauerClassFunctionOfRep, brauerCharacter,
      modularEigenvalues, hrho, hV]
  apply Nat.cast_injective (R := ℂ)
  rw [← brauerCharacterBasis_repr_eq_compositionMultiplicity, hcharacter,
    map_zero, Finsupp.zero_apply, Nat.cast_zero]

theorem modularCentralCompositionTrace_eq_zero_of_finrank_eq_zero
    {G : Type} [Group G] [Finite G]
    (V : FDRep BrauerField G) (z : ModularGroupAlgebraCenter G)
    (hV : Module.finrank BrauerField V = 0) :
    modularCentralCompositionTrace V z = 0 := by
  rw [modularCentralCompositionTrace]
  apply Fintype.sum_eq_zero
  intro φ
  rw [brauerCompositionMultiplicity_eq_zero_of_finrank_eq_zero V hV φ]
  simp

theorem trace_modularRepresentationAction_eq_zero_of_finrank_eq_zero
    {G : Type} [Group G] [Finite G]
    (V : FDRep BrauerField G) (e : MonoidAlgebra BrauerField G)
    (hV : Module.finrank BrauerField V = 0) :
    LinearMap.trace BrauerField V (modularRepresentationAction V e) = 0 := by
  haveI : Subsingleton V := Module.finrank_zero_iff.mp hV
  have haction : modularRepresentationAction V e = 0 := by
    ext x
    exact Subsingleton.elim _ _
  rw [haction, map_zero]

theorem modularCentralCompositionTrace_add_subrepresentation_quotient
    {G : Type} [Group G] [Finite G]
    (V : FDRep BrauerField G) (W : Subrepresentation (FDRep.ρ V))
    (z : ModularGroupAlgebraCenter G) :
    modularCentralCompositionTrace V z =
      modularCentralCompositionTrace (brauerSubrepresentation V W) z +
        modularCentralCompositionTrace (brauerQuotientRepresentation V W) z := by
  rw [modularCentralCompositionTrace, modularCentralCompositionTrace,
    modularCentralCompositionTrace, ← Finset.sum_add_distrib]
  apply Fintype.sum_congr
  intro φ
  rw [brauerCompositionMultiplicity_add_subrepresentation_quotient,
    Nat.cast_add]
  ring

theorem trace_modularRepresentationAction_center_eq_compositionTrace_of_simple
    {G : Type} [Group G] [Finite G]
    (V : FDRep BrauerField G) [Simple V]
    (z : ModularGroupAlgebraCenter G) :
    LinearMap.trace BrauerField V (modularRepresentationAction V z.1) =
      modularCentralCompositionTrace V z := by
  rw [trace_modularRepresentationAction_center_of_simple]
  rw [modularCentralCompositionTrace]
  let ψ := simpleBrauerIrrep V
  rw [Fintype.sum_eq_single ψ]
  · rw [brauerCompositionMultiplicity_simple, if_pos rfl]
    simp only [Nat.cast_one, one_mul]
    have hfinrank : Module.finrank BrauerField ψ.rep =
        Module.finrank BrauerField V :=
      (FDRep.isoToLinearEquiv (simpleBrauerIrrepRepIso V)).finrank_eq
    rw [hfinrank]
  · intro φ hφ
    rw [brauerCompositionMultiplicity_simple, if_neg hφ]
    simp

set_option maxHeartbeats 1000000 in
theorem trace_modularRepresentationAction_center_eq_compositionTrace
    {G : Type} [Group G] [Finite G]
    (V : FDRep BrauerField G) (z : ModularGroupAlgebraCenter G) :
    LinearMap.trace BrauerField V (modularRepresentationAction V z.1) =
      modularCentralCompositionTrace V z := by
  generalize hdimension : Module.finrank BrauerField V = dimension
  revert V
  induction dimension using Nat.strong_induction_on with
  | ind dimension inductionHypothesis =>
      intro V hdimension
      by_cases hzero : dimension = 0
      · have hfinrank : Module.finrank BrauerField V = 0 :=
          hdimension.trans hzero
        rw [trace_modularRepresentationAction_eq_zero_of_finrank_eq_zero
          V z.1 hfinrank,
          modularCentralCompositionTrace_eq_zero_of_finrank_eq_zero
            V z hfinrank]
      · haveI : Nontrivial V := by
          rw [← not_subsingleton_iff_nontrivial]
          intro hsub
          haveI : Subsingleton V := hsub
          have hfinrank : Module.finrank BrauerField V = 0 :=
            Module.finrank_eq_zero_of_subsingleton BrauerField V
          exact hzero (hdimension ▸ hfinrank)
        obtain ⟨W, hWne, hWsimple⟩ :=
          exists_nonzero_simpleSubrepresentation_public V
        let Vsub : FDRep BrauerField G := brauerSubrepresentation V W
        let Vquot : FDRep BrauerField G := brauerQuotientRepresentation V W
        letI : Simple Vsub := hWsimple
        have hWpos : 0 < Module.finrank BrauerField W.toSubmodule := by
          rw [Module.finrank_pos_iff_of_free]
          exact Submodule.nontrivial_iff_ne_bot.mpr hWne
        have hquotientLt : Module.finrank BrauerField Vquot < dimension := by
          change Module.finrank BrauerField (V ⧸ W.toSubmodule) < dimension
          have hsum := W.toSubmodule.finrank_quotient_add_finrank
          change Module.finrank BrauerField (V ⧸ W.toSubmodule) +
            Module.finrank BrauerField W.toSubmodule =
              Module.finrank BrauerField V at hsum
          rw [hdimension] at hsum
          omega
        have hquotient :
            LinearMap.trace BrauerField Vquot
                (modularRepresentationAction Vquot z.1) =
              modularCentralCompositionTrace Vquot z :=
          inductionHypothesis _ hquotientLt Vquot rfl
        calc
          LinearMap.trace BrauerField V (modularRepresentationAction V z.1) =
              LinearMap.trace BrauerField Vsub
                  (modularRepresentationAction Vsub z.1) +
                LinearMap.trace BrauerField Vquot
                  (modularRepresentationAction Vquot z.1) :=
            trace_modularRepresentationAction_eq_subrepresentation_add_quotient
              V W z.1
          _ = modularCentralCompositionTrace Vsub z +
                modularCentralCompositionTrace Vquot z := by
            rw [trace_modularRepresentationAction_center_eq_compositionTrace_of_simple,
              hquotient]
          _ = modularCentralCompositionTrace V z :=
            (modularCentralCompositionTrace_add_subrepresentation_quotient
              V W z).symm

end

end Submission
