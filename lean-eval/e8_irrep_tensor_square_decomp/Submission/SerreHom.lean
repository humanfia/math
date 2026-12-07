import ChallengeDeps
import Submission.SerreAction

namespace Submission.SerreHom

/-- Images of the Serre generators in a complex Lie algebra, together with
proofs that they annihilate every defining relation of `e8`. -/
structure Certificate (L : Type*) [LieRing L] [LieAlgebra ℂ L] where
  generator : CartanMatrix.Generators (Fin 8) → L
  relations : ∀ x ∈ CartanMatrix.Relations.toSet ℂ CartanMatrix.E₈,
    FreeLieAlgebra.lift ℂ generator x = 0

variable {L : Type*} [LieRing L] [LieAlgebra ℂ L]

namespace Certificate

def generatorOf (h e f : Fin 8 → L) : CartanMatrix.Generators (Fin 8) → L
  | .H i => h i
  | .E i => e i
  | .F i => f i

omit [LieRing L] [LieAlgebra ℂ L] in
@[simp]
theorem generatorOf_H (h e f : Fin 8 → L) (i : Fin 8) :
    generatorOf h e f (.H i) = h i := rfl

omit [LieRing L] [LieAlgebra ℂ L] in
@[simp]
theorem generatorOf_E (h e f : Fin 8 → L) (i : Fin 8) :
    generatorOf h e f (.E i) = e i := rfl

omit [LieRing L] [LieAlgebra ℂ L] in
@[simp]
theorem generatorOf_F (h e f : Fin 8 → L) (i : Fin 8) :
    generatorOf h e f (.F i) = f i := rfl

noncomputable def ofRelationFamilies
    (generator : CartanMatrix.Generators (Fin 8) → L)
    (hh : ∀ p, FreeLieAlgebra.lift ℂ generator
      (CartanMatrix.Relations.HH ℂ p) = 0)
    (ef : ∀ p, FreeLieAlgebra.lift ℂ generator
      (CartanMatrix.Relations.EF ℂ p) = 0)
    (he : ∀ p, FreeLieAlgebra.lift ℂ generator
      (CartanMatrix.Relations.HE ℂ CartanMatrix.E₈ p) = 0)
    (hf : ∀ p, FreeLieAlgebra.lift ℂ generator
      (CartanMatrix.Relations.HF ℂ CartanMatrix.E₈ p) = 0)
    (ade : ∀ p, FreeLieAlgebra.lift ℂ generator
      (CartanMatrix.Relations.adE ℂ CartanMatrix.E₈ p) = 0)
    (adf : ∀ p, FreeLieAlgebra.lift ℂ generator
      (CartanMatrix.Relations.adF ℂ CartanMatrix.E₈ p) = 0) :
    Certificate L where
  generator := generator
  relations := by
    intro x hx
    simp only [CartanMatrix.Relations.toSet, Set.mem_union] at hx
    rcases hx with (((((hx | hx) | hx) | hx) | hx) | hx)
    · rcases hx with ⟨p, rfl⟩
      exact hh p
    · rcases hx with ⟨p, rfl⟩
      exact ef p
    · rcases hx with ⟨p, rfl⟩
      exact he p
    · rcases hx with ⟨p, rfl⟩
      exact hf p
    · rcases hx with ⟨p, rfl⟩
      exact ade p
    · rcases hx with ⟨p, rfl⟩
      exact adf p

noncomputable def ofChevalleyRelations
    (h e f : Fin 8 → L)
    (hh : ∀ i j, ⁅h i, h j⁆ = 0)
    (ef_same : ∀ i, ⁅e i, f i⁆ = h i)
    (ef_ne : ∀ i j, i ≠ j → ⁅e i, f j⁆ = 0)
    (he : ∀ i j, ⁅h i, e j⁆ = CartanMatrix.E₈ i j • e j)
    (hf : ∀ i j, ⁅h i, f j⁆ = (-(CartanMatrix.E₈ i j)) • f j)
    (ade : ∀ i j,
      (LieAlgebra.ad ℂ L (e i) ^ (-CartanMatrix.E₈ i j).toNat) ⁅e i, e j⁆ = 0)
    (adf : ∀ i j,
      (LieAlgebra.ad ℂ L (f i) ^ (-CartanMatrix.E₈ i j).toNat) ⁅f i, f j⁆ = 0) :
    Certificate L :=
  ofRelationFamilies (generatorOf h e f)
    (fun ⟨i, j⟩ => by
      simpa [CartanMatrix.Relations.HH] using hh i j)
    (fun ⟨i, j⟩ => by
      by_cases hij : i = j
      · subst j
        simp [CartanMatrix.Relations.EF, ef_same]
      · simp [CartanMatrix.Relations.EF, hij, ef_ne i j hij])
    (fun ⟨i, j⟩ => by
      simpa [CartanMatrix.Relations.HE, sub_eq_zero] using he i j)
    (fun ⟨i, j⟩ => by
      have hrel : ⁅h i, f j⁆ + CartanMatrix.E₈ i j • f j = 0 := by
        rw [hf]
        simp
      simpa [CartanMatrix.Relations.HF, generatorOf] using hrel)
    (fun ⟨i, j⟩ => by
      simpa [CartanMatrix.Relations.adE, SerreAction.Certificate.map_ad_pow] using ade i j)
    (fun ⟨i, j⟩ => by
      simpa [CartanMatrix.Relations.adF, SerreAction.Certificate.map_ad_pow] using adf i j)

noncomputable def freeHom (c : Certificate L) :
    FreeLieAlgebra ℂ (CartanMatrix.Generators (Fin 8)) →ₗ⁅ℂ⁆ L :=
  FreeLieAlgebra.lift ℂ c.generator

theorem relationsIdeal_le_ker (c : Certificate L) :
    CartanMatrix.Relations.toIdeal ℂ CartanMatrix.E₈ ≤ c.freeHom.ker := by
  rw [CartanMatrix.Relations.toIdeal, LieSubmodule.lieSpan_le]
  intro x hx
  change c.freeHom x = 0
  exact c.relations x hx

noncomputable def quotientLinearMap (c : Certificate L) : LieAlgebra.e₈ ℂ →ₗ[ℂ] L :=
  (CartanMatrix.Relations.toIdeal ℂ CartanMatrix.E₈).toSubmodule.liftQ
    c.freeHom.toLinearMap fun _ hx => c.relationsIdeal_le_ker hx

@[simp]
theorem quotientLinearMap_mk (c : Certificate L)
    (x : FreeLieAlgebra ℂ (CartanMatrix.Generators (Fin 8))) :
    c.quotientLinearMap (LieSubmodule.Quotient.mk x) = c.freeHom x :=
  Submodule.liftQ_apply _ _ _

noncomputable def toLieHom (c : Certificate L) : LieAlgebra.e₈ ℂ →ₗ⁅ℂ⁆ L where
  toLinearMap := c.quotientLinearMap
  map_lie' := by
    intro x y
    induction x using Submodule.Quotient.induction_on
    induction y using Submodule.Quotient.induction_on
    change c.quotientLinearMap (LieSubmodule.Quotient.mk ⁅_, _⁆) = _
    simp only [quotientLinearMap_mk]
    exact c.freeHom.map_lie _ _

@[simp]
theorem toLieHom_generator (c : Certificate L) (x : CartanMatrix.Generators (Fin 8)) :
    c.toLieHom (LieSubmodule.Quotient.mk (FreeLieAlgebra.of ℂ x)) = c.generator x := by
  change c.quotientLinearMap (LieSubmodule.Quotient.mk (FreeLieAlgebra.of ℂ x)) = _
  rw [quotientLinearMap_mk]
  exact FreeLieAlgebra.lift_of_apply c.generator x

end Certificate

end Submission.SerreHom
