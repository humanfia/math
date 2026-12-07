import Submission.Obl.Mazur__primary_section_index_of_split_toric_jacobian.ToricReduction.SplitTorus
import Submission.Lib.SplitToricReduction
namespace Submission.Obl.Mazur__neron_component_of_toric_identity_model.ToricComparison
open AlgebraicGeometry CategoryTheory MonObj MonoidalCategory IsLocalRing
open Submission.Lib.SplitToricReduction
open Submission.Obl.Mazur__primary_section_index_of_split_toric_jacobian.ToricReduction
open scoped CategoryTheory.Obj
noncomputable section
set_option backward.isDefEq.respectTransparency false
variable (p : ℕ) [Fact p.Prime]
variable {L : Type} [AddCommGroup L] [Module.Finite ℤ L]
/-- The images of a finite generating set of characters lie in one finite subfield. -/
theorem character_exponent (u : Multiplicative L →* (AlgebraicClosure (ZMod p))ˣ) :
    ∃ n : ℕ, (n : AlgebraicClosure (ZMod p)) ≠ 0 ∧ u^n = 1 := by
  classical
  obtain ⟨_,s,_,hs⟩ := Group.fg_iff'.mp (AddGroup.fg_iff_mul_fg.mp
    (Module.Finite.iff_addGroup_fg.mp (inferInstance : Module.Finite ℤ L)))
  let t := s.image fun z ↦ ((u z : _) : AlgebraicClosure (ZMod p))
  let E := IntermediateField.adjoin (ZMod p) (t : Set (AlgebraicClosure (ZMod p)))
  have : FiniteDimensional (ZMod p) E :=
    IntermediateField.finiteDimensional_adjoin fun z _ ↦ Algebra.IsIntegral.isIntegral z
  have : Finite E := Module.finite_of_finite (ZMod p)
  let : Fintype E := Fintype.ofFinite E
  let n := Fintype.card E - 1
  have hn : (n : E) = -1 := by
    rw [show (n : E) = _ from Nat.cast_sub (by exact Fintype.card_pos)]
    rw [FiniteField.cast_card_eq_zero, Nat.cast_one, zero_sub]
  refine ⟨n,?_,MonoidHom.eq_of_eqOn_dense hs ?_⟩
  · intro h
    have h' : (n : E) = 0 := E.subtype.injective (by simpa using h)
    simp [hn] at h'
  · intro z hz
    change u z ^ n = 1
    apply Units.ext
    let a : E := ⟨u z,IntermediateField.subset_adjoin _ _ (Finset.mem_image_of_mem _ hz)⟩
    have ha : a ≠ 0 := fun h ↦ (u z).ne_zero (congrArg Subtype.val h)
    exact congrArg Subtype.val (FiniteField.pow_card_sub_one_eq_one a ha)
/-- Over the Witt residue field, the exponent can be chosen to be a unit in the trait. -/
theorem residue_character_exponent (u : Multiplicative L →* (ResidueField (wittRing p))ˣ) :
    ∃ n : ℕ, IsUnit (n : wittRing p) ∧ u^n = 1 := by
  let hπ : Irreducible (p : wittRing p) := WittVector.irreducible p
  let e : ResidueField (wittRing p) ≃+* AlgebraicClosure (ZMod p) :=
    (Ideal.quotEquivOfEq hπ.maximalIdeal_eq).trans WittVector.quotientPEquiv
  let v := Units.mapEquiv e.toMulEquiv
  obtain ⟨n,hn,h⟩ := character_exponent p (v.toMonoidHom.comp u)
  refine ⟨n,(residue_ne_zero_iff_isUnit _).mp (fun H ↦ hn ?_),?_⟩
  · simpa using congrArg e H
  · apply MonoidHom.ext
    intro z
    change u z ^ n = 1
    apply v.injective
    rw [map_pow,map_one]
    exact DFunLike.congr_fun h z
/-- Sections of the split torus over its base field are characters. -/
def characterSections (k : Type) [Field k] (L : Type) [AddCommGroup L] :
    (Multiplicative L →* kˣ) ≃* (𝟙_ (Over (Spec (.of k))) ⟶ (splitTorus k L).X) := by
  let a := Spec.map (CommRingCat.ofHom (algebraMap k k))
  have ha : a = 𝟙 _ :=
    (congrArg Spec.map (show CommRingCat.ofHom (algebraMap k k) = 𝟙 (CommRingCat.of k)
      from CommRingCat.hom_ext (RingHom.ext fun _ ↦ rfl))).trans (Spec.map_id _)
  let j : Over.mk (𝟙 (Spec (.of k))) ≅ Over.mk a :=
    Over.isoMk (Iso.refl _) ((Category.id_comp _).trans ha)
  exact (SplitTorus.points k L k).trans
    (((yonedaGrpObj (splitTorus k L).X).mapIso j.op).groupIsoToMulEquiv)
/-- Transport prime-to-characteristic exponents through the character description of a group. -/
theorem exponent_of_character_equiv {G : Type*} [Group G]
    (e : (Multiplicative L →* (ResidueField (wittRing p))ˣ) ≃* G) (x : G) :
    ∃ n : ℕ, IsUnit (n : wittRing p) ∧ x^n = 1 := by
  obtain ⟨a,rfl⟩ := e.surjective x
  obtain ⟨n,hn,h⟩ := residue_character_exponent p a
  exact ⟨n,hn,(map_pow e a n).symm.trans ((congrArg e h).trans (map_one e))⟩
end
end Submission.Obl.Mazur__neron_component_of_toric_identity_model.ToricComparison
