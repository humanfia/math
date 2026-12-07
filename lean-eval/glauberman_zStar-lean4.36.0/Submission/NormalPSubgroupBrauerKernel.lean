import Submission.NormalPSubgroupModularTriviality
import Submission.ModularCompositionTrace

namespace Submission

noncomputable section

attribute [local instance] Fintype.ofFinite

theorem modularRepresentationAction_isNilpotent_of_centralCharacters_eq_zero
    {G : Type} [Group G] [Finite G]
    (V : FDRep BrauerField G) (z : ModularGroupAlgebraCenter G)
    (hz : ∀ φ : BrauerIrrep G, modularCentralCharacter φ z = 0) :
    IsNilpotent (modularRepresentationAction V z.1) := by
  generalize hdimension : Module.finrank BrauerField V = dimension
  revert V
  induction dimension using Nat.strong_induction_on with
  | ind dimension inductionHypothesis =>
      intro V hdimension
      by_cases hzero : dimension = 0
      · have hfinrank : Module.finrank BrauerField V = 0 :=
          hdimension.trans hzero
        haveI : Subsingleton V := Module.finrank_zero_iff.mp hfinrank
        refine ⟨1, ?_⟩
        rw [pow_one]
        ext v
        exact Subsingleton.elim _ _
      · haveI : Nontrivial V := by
          rw [← not_subsingleton_iff_nontrivial]
          intro hsub
          letI : Subsingleton V := hsub
          exact hzero (hdimension ▸
            Module.finrank_eq_zero_of_subsingleton BrauerField V)
        obtain ⟨W, hWne, hWsimple⟩ :=
          exists_nonzero_simpleSubrepresentation_public V
        let Vsub : FDRep BrauerField G := brauerSubrepresentation V W
        let Vquot : FDRep BrauerField G := brauerQuotientRepresentation V W
        letI : CategoryTheory.Simple Vsub := hWsimple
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
        obtain ⟨n, hn⟩ :=
          inductionHypothesis _ hquotientLt Vquot rfl
        let ψ := simpleBrauerIrrep Vsub
        let i : ψ.rep ≅ Vsub := simpleBrauerIrrepRepIso Vsub
        have hcanonical : modularRepresentationAction ψ.rep z.1 = 0 := by
          change modularGroupAlgebraAction ψ z.1 = 0
          rw [modularGroupAlgebraAction_center_eq_smul_one, hz ψ, zero_smul]
        have hsubAction : modularRepresentationAction Vsub z.1 = 0 := by
          rw [modularRepresentationAction_iso_conj i z.1, hcanonical]
          ext v
          simp [LinearEquiv.conj_apply]
        refine ⟨n + 1, ?_⟩
        apply LinearMap.ext
        intro v
        rw [pow_succ']
        change modularRepresentationAction V z.1
          (((modularRepresentationAction V z.1) ^ n) v) = 0
        have hquotientPower :
            modularRepresentationAction Vquot (z.1 ^ n) = 0 := by
          rw [map_pow, hn]
        have hquotientValue := LinearMap.congr_fun hquotientPower
          (Submodule.Quotient.mk v)
        rw [modularRepresentationAction_quotient_mk] at hquotientValue
        change (Submodule.Quotient.mk
            (modularRepresentationAction V (z.1 ^ n) v) :
              V ⧸ W.toSubmodule) = 0 at hquotientValue
        have hpowerMem :
            modularRepresentationAction V (z.1 ^ n) v ∈ W.toSubmodule := by
          apply (Submodule.Quotient.mk_eq_zero W.toSubmodule).mp
          simpa only [LinearMap.zero_apply] using hquotientValue
        let w : Vsub :=
          ⟨modularRepresentationAction V (z.1 ^ n) v, hpowerMem⟩
        have hsubValue := LinearMap.congr_fun hsubAction w
        have hsubValueVal := congrArg Subtype.val hsubValue
        rw [modularRepresentationAction_subrepresentation_val] at hsubValueVal
        change modularRepresentationAction V z.1
            (modularRepresentationAction V (z.1 ^ n) v) = 0 at hsubValueVal
        rw [map_pow] at hsubValueVal
        exact hsubValueVal

theorem modularGroupAlgebraCenter_isNilpotent_of_centralCharacters_eq_zero
    {G : Type} [Group G] [Finite G]
    (z : ModularGroupAlgebraCenter G)
    (hz : ∀ φ : BrauerIrrep G, modularCentralCharacter φ z = 0) :
    IsNilpotent z := by
  let V : FDRep BrauerField G :=
    FDRep.of (Representation.leftRegular BrauerField G)
  obtain ⟨n, hn⟩ :=
    modularRepresentationAction_isNilpotent_of_centralCharacters_eq_zero
      V z hz
  refine ⟨n, Subtype.ext ?_⟩
  have hregular (a : MonoidAlgebra BrauerField G) :
      modularRepresentationAction V a
          (MonoidAlgebra.single (1 : G) (1 : BrauerField)) = a := by
    induction a using MonoidAlgebra.induction_on with
    | of g =>
        simp [V, modularRepresentationAction,
          Representation.asAlgebraHom_single,
          Representation.ofMulAction_single]
    | add a b ha hb =>
        rw [map_add, LinearMap.add_apply, ha, hb]
    | smul r a ha =>
        rw [map_smul, LinearMap.smul_apply, ha]
  have hvalue := LinearMap.congr_fun hn
    (MonoidAlgebra.single (1 : G) (1 : BrauerField))
  rw [← map_pow, hregular] at hvalue
  exact hvalue

theorem brauerHomomorphismCenter_kernel_isNilpotent_of_normal_isPGroup_two
    {G : Type} [Group G] [Finite G]
    (Q : Subgroup G) [Q.Normal] (hQ : IsPGroup 2 Q)
    (z : ModularGroupAlgebraCenter G)
    (hbrauer : brauerHomomorphismCenter Q hQ z = 0) :
    IsNilpotent z := by
  apply modularGroupAlgebraCenter_isNilpotent_of_centralCharacters_eq_zero
  intro φ
  exact modularCentralCharacter_eq_zero_of_normal_isPGroup_two
    Q hQ φ z hbrauer

end

end Submission
