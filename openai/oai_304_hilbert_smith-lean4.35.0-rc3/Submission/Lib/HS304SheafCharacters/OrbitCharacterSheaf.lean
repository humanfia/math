-- Adapted from: here:o004
import Submission.Lib.HS304SheafCharacters.LocallyConstantActions
import Submission.Lib.HS304SheafCharacters.LocallyConstantSheaf
import Submission.Lib.HS304SheafCharacters.OrbitFiniteSupport
import Submission.Lib.HS304SheafCharacters.SheafCharacters
import Submission.Lib.HS304LocalInterfaces

/-!
# The ordinary orbit-sheaf character coproduct

The orbit sheaf of locally constant complex functions is the algebraic
coproduct of its `p`-power character eigensheaves. Local subgroup support
comes from the accepted character library; the sheaf coproduct is detected
on stalks. No dimension or Hausdorff assumption on the base is used.
-/

namespace Submission.Lib.HS304SheafCharacters

open scoped Submission.Lib.HS304SheafCharacters

noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open Submission.Lib.HS304RationalOrbitAverage Submission.Lib.HS304LocalInterfaces

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

section Germs

variable {K : Type} [Field K] {Y : TopCat.{0}}
  (F : TopCat.Sheaf (ModuleCat.{0} K) Y) (T : F ⟶ F)

/-- Powers of a stalk endomorphism act on germs by the corresponding section endomorphism. -/
theorem stalkEnd_pow_germ (U : Opens Y) (y : Y) (hy : y ∈ U)
    (s : F.obj.obj (op U)) (m : ℕ) :
    (stalkEnd F T y ^ m) (F.presheaf.germ U y hy s) =
      F.presheaf.germ U y hy (((T.hom.app (op U)).hom ^ m) s) := by
  induction m with
  | zero => simp only [pow_zero, Module.End.one_apply]
  | succ m ih =>
      simp only [pow_succ', Module.End.mul_apply, ih]
      exact TopCat.Presheaf.stalkFunctor_map_germ_apply U y hy T.hom _

end Germs

variable {p : ℕ} [Fact p.Prime] {X : Type} [TopologicalSpace X]
  [AddAction (PadicInt p) X] [ContinuousVAdd (PadicInt p) X]

/-- The quotient, viewed as a bundled topological space. -/
abbrev orbitBase : TopCat.{0} := TopCat.of (Quotient (AddAction.orbitRel (PadicInt p) X))

/-- Pushforward of the concrete locally constant complex coefficient sheaf. -/
def orbitCoefficientSheaf : TopCat.Sheaf (ModuleCat.{0} ℂ) (orbitBase (p := p) (X := X)) :=
  (TopCat.Sheaf.pushforward (ModuleCat.{0} ℂ)
    (TopCat.ofHom (orbitMap (PadicInt p) X))).obj
      (locallyConstantModuleSheaf ℂ (TopCat.of X))

/-- The inverse-generator convention `Ts(x) = s((-1) +ᵥ x)` used in the paper. -/
def orbitGenerator : orbitCoefficientSheaf (p := p) (X := X) ⟶ orbitCoefficientSheaf where
  hom :=
    { app := fun U => ModuleCat.ofHom
        (locallyConstantTranslate (K := ℂ)
          (X := orbitPreimage (p := p) (X := X) (U.unop : Set _)) (-1 : PadicInt p))
      naturality := by intro U V i; ext f; rfl }

/-- Each stalk element of the orbit sheaf is fixed by one power of the generator. -/
theorem orbitCoefficientStalk_locally_periodic
    (y : orbitBase (p := p) (X := X))
    (v : (sheafStalk y).obj (orbitCoefficientSheaf (p := p) (X := X))) :
    ∃ k : ℕ, (stalkEnd orbitCoefficientSheaf orbitGenerator y ^ (p ^ k)) v = v := by
  let F := orbitCoefficientSheaf (p := p) (X := X)
  let T := orbitGenerator (p := p) (X := X)
  obtain ⟨U, hyU, s, rfl⟩ := F.presheaf.exists_germ_eq v
  let f : LocallyConstant (orbitPreimage (p := p) (X := X) (U : Set _)) ℂ := s
  obtain ⟨k, V, hVU, hyV, hfix⟩ := exists_orbit_neighborhood_fixed U f y hyU
  refine ⟨k, ?_⟩
  have hg : F.presheaf.germ U y hyU s = F.presheaf.germ V y hyV
      (F.obj.map (homOfLE hVU).op s) :=
    (F.presheaf.germ_res_apply (homOfLE hVU) y hyV s).symm
  rw [hg, stalkEnd_pow_germ]
  congr 1
  change (locallyConstantTranslate (K := ℂ)
    (X := orbitPreimage (p := p) (X := X) (V : Set _)) (-1 : PadicInt p) ^ (p ^ k))
      (f.comap (sectionInclusion hVU)) = f.comap (sectionInclusion hVU)
  apply LocallyConstant.ext
  intro z
  rw [locallyConstantTranslate_pow_apply]
  change f (sectionInclusion hVU ((p ^ k) • (-1 : PadicInt p) +ᵥ z)) =
    f (sectionInclusion hVU z)
  rw [nsmul_eq_mul, Nat.cast_pow]
  exact hfix (-1) z

/-- The canonical algebraic sheaf direct sum in the ordinary part of Lemma 6.1. -/
def orbitCharacterCoproductIso :
    (∐ fun a : PowerRoot ℂ p => eigenSheaf
      (orbitCoefficientSheaf (p := p) (X := X)) orbitGenerator a.1) ≅
        orbitCoefficientSheaf := by
  classical
  exact characterCoproductIso orbitCoefficientSheaf orbitGenerator p
    (Fact.out : p.Prime).pos orbitCoefficientStalk_locally_periodic

end

end Submission.Lib.HS304SheafCharacters
