-- Continued from this LOT tree, o166/x1296, revision f22088e6f6e90a4b1c6e85c8d00b480922632269
-- Source: Submission/Obl/hs304_concrete_character_measures/DerivedHomologyCoproducts.lean; earlier source credits retained.
import Submission.Obl.hs304_concrete_character_measures.CochainHomologyCoproducts
import Submission.Lib.HS304SheafCharacters.UniformDerivedModels
import Submission.Lib.HS304ProperSheaves.ExactDerivedHomologyNatIso

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Submission.Obl.hs304_concrete_character_measures

open CategoryTheory CategoryTheory.Limits
open Submission.Lib.HS304SheafCharacters

noncomputable section

variable {C : Type*} [Category* C] [Abelian C] [HasDerivedCategory C] [EnoughInjectives C]
    {ι : Type} [HasCoproducts.{0} C] [HasExactColimitsOfShape (Discrete ι) C]

/-- Actual chosen derived cohomology preserves the coproduct of any
family having one common lower bound, when coefficient coproducts are exact. -/
theorem derivedPlus_homology_preservesUniformCoproduct
    (A : ι → DerivedCategory.Plus C) (b : ℤ) (hA : ∀ i, (A i).IsGE b) (q : ℤ) :
    PreservesColimit (Discrete.functor A) (DerivedCategory.Plus.homologyFunctor C q) := by
  let M := uniformDerivedInjectiveModel A b hA
  let Q := DerivedCategory.Plus.Q (C := C)
  let H := DerivedCategory.Plus.homologyFunctor C q
  letI : HasCoproduct M.family := boundedPlus_hasCoproduct M.family b M.family_bound
  letI : PreservesColimit (Discrete.functor M.family) Q :=
    derivedPlus_Q_preservesCoproduct M.family b M.family_bound
  letI : PreservesColimit (Discrete.functor M.family)
      (CochainComplex.Plus.ι C ⋙ HomologicalComplex.homologyFunctor C (.up ℤ) q) :=
    boundedCochain_homology_preservesCoproduct M.family b M.family_bound q
  letI : PreservesColimit (Discrete.functor M.family) (Q ⋙ H) :=
    preservesColimit_of_natIso _
      (Submission.Lib.HS304ProperSheaves.cochainPlusHomologyFactors C q).symm
  letI : PreservesColimit (Discrete.functor M.family ⋙ Q) H := by
    apply preservesColimit_of_preserves_colimit_cocone
      (isColimitOfPreserves Q (colimit.isColimit (Discrete.functor M.family)))
    exact isColimitOfPreserves (Q ⋙ H) (colimit.isColimit (Discrete.functor M.family))
  let e : Discrete.functor M.family ⋙ Q ≅ Discrete.functor A :=
    Discrete.natIso (fun i => M.iso i.as)
  exact preservesColimit_of_iso_diagram H e

/-- The result applies to the specified actual cofan, without replacing
its point, inclusions or comparison by independently chosen maps. -/
def derivedPlus_homology_mapCofan_isColimit
    (A : ι → DerivedCategory.Plus C) (b : ℤ) (hA : ∀ i, (A i).IsGE b)
    (c : Cofan A) (hc : IsColimit c) (q : ℤ) :
    IsColimit ((DerivedCategory.Plus.homologyFunctor C q).mapCocone c) := by
  letI := derivedPlus_homology_preservesUniformCoproduct A b hA q
  exact isColimitOfPreserves _ hc

omit [EnoughInjectives C] [HasCoproducts C] [HasExactColimitsOfShape (Discrete ι) C] in
/-- A retract inherits the same cohomological lower bound. -/
theorem derivedPlus_isGE_of_retract {A B : DerivedCategory.Plus C}
    (r : Retract A B) (b : ℤ) [B.IsGE b] : A.IsGE b := by
  apply (DerivedCategory.Plus.isGE_ι_obj_iff A b).mp
  apply (DerivedCategory.isGE_iff _ b).mpr
  intro q hq
  let H := DerivedCategory.Plus.homologyFunctor C q
  change IsZero (H.obj A)
  have hz : IsZero (H.obj B) := DerivedCategory.Plus.isZero_homology_of_isGE B b q hq
  have hi : (r.map H).i = 0 := hz.eq_of_tgt _ _
  exact (IsZero.iff_id_eq_zero _).mpr (by rw [← (r.map H).retract, hi, zero_comp])

/-- For a family of retracts of one bounded-below object, no independent
uniform bound is required. In particular this applies to character subsums. -/
def derivedPlus_homology_mapCofan_of_retracts
    (B : DerivedCategory.Plus C) (A : ι → DerivedCategory.Plus C)
    (r : ∀ i, Retract (A i) B) (c : Cofan A) (hc : IsColimit c) (q : ℤ) :
    IsColimit ((DerivedCategory.Plus.homologyFunctor C q).mapCocone c) := by
  let b := Classical.choose B.property
  have hb := Classical.choose_spec B.property
  letI : B.IsGE b := (DerivedCategory.Plus.isGE_ι_obj_iff B b).mp hb
  exact derivedPlus_homology_mapCofan_isColimit A b
    (fun i => derivedPlus_isGE_of_retract (r i) b) c hc q

end
end Submission.Obl.hs304_concrete_character_measures
