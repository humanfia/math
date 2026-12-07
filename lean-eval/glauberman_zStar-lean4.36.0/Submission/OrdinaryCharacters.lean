import Submission.ModularIrreps
import Submission.BrauerSuzukiExt.FeitThompson.Representation.Orthogonality

namespace Submission

open CategoryTheory
open scoped BigOperators

attribute [local instance] Fintype.ofFinite

noncomputable def OrdinaryIrrep.repDimension
    {G : Type*} [Group G] (χ : OrdinaryIrrep G) : ℕ :=
  Module.finrank ℂ χ.rep

noncomputable def OrdinaryIrrep.rawRep
    {G : Type*} [Group G] (χ : OrdinaryIrrep G) :
    Representation ℂ G χ.rep :=
  FDRep.ρ χ.rep

theorem OrdinaryIrrep.rawRep_isIrreducible
    {G : Type*} [Group G] (χ : OrdinaryIrrep G) :
    Representation.IsIrreducible χ.rawRep :=
  IrrepIndex.rep_isIrreducible χ

noncomputable def ordinaryIrrepFamily
    (G : Type*) [Group G] [Finite G] :
    OrdinaryIrrep G → Representation.ClassFunction G :=
  fun χ ↦ χ.rawRep.characterClassFunction

private theorem characterClassFunction_eq_of_fdRep_iso
    {G : Type*} [Group G] [Finite G] {V W : FDRep ℂ G}
    (i : V ≅ W) :
    Representation.characterClassFunction V.ρ =
      Representation.characterClassFunction W.ρ := by
  ext c
  rcases ConjClasses.exists_rep c with ⟨g, rfl⟩
  exact congrFun (FDRep.char_iso i) g

theorem ordinaryIrrepFamily_complete
    (G : Type*) [Group G] [Finite G] :
    Representation.IsCompleteIrreducibleCharacterFamily
      (ordinaryIrrepFamily G) := by
  classical
  constructor
  · intro χ
    exact Representation.isIrreducibleCharacter_characterClassFunction
      χ.rawRep χ.rawRep_isIrreducible
  constructor
  · intro χ₀ hχ₀
    rcases hχ₀.1 with ⟨n, ρ, hρchar⟩
    have hρ : Representation.IsIrreducible ρ := by
      apply (Representation.irreducible_iff_character_norm_one ρ).2
      rw [← hρchar]
      exact hχ₀.2
    letI : CategoryTheory.Simple (FDRep.of ρ) :=
      simple_fdRep_of_isIrreducible ρ hρ
    let V : SimpleFDRep ℂ G := ⟨FDRep.of ρ, inferInstance⟩
    let χ : OrdinaryIrrep G := IrrepIndex.mk V
    refine ⟨χ, ?_⟩
    calc
      ordinaryIrrepFamily G χ =
          Representation.characterClassFunction (FDRep.of ρ).ρ := by
        exact characterClassFunction_eq_of_fdRep_iso
          (IrrepIndex.rep_mk_iso V).some
      _ = χ₀ := by simpa using hρchar.symm
  · intro χ ψ hχψ
    have hchar : χ.rawRep.character = ψ.rawRep.character := by
      funext g
      have hg := congrFun hχψ (ConjClasses.mk g)
      exact hg
    letI : Representation.IsIrreducible χ.rawRep := χ.rawRep_isIrreducible
    letI : Representation.IsIrreducible ψ.rawRep := ψ.rawRep_isIrreducible
    have hc : ¬ ringChar ℂ ∣ Nat.card G := by
      simpa only [ringChar.eq_zero, zero_dvd_iff] using
        (Nat.card_pos (α := G)).ne'
    obtain ⟨e⟩ := Representation.equiv_of_irreducible_char_eq
      (ρ := ψ.rawRep) (σ := χ.rawRep) hc hchar.symm
    let F := forget₂ (FDRep ℂ G) (Rep ℂ G)
    let iRep : F.obj χ.rep ≅ F.obj ψ.rep := Rep.mkIso e
    let iFD : χ.rep ≅ ψ.rep := F.preimageIso iRep
    rw [← IrrepIndex.mk_rep χ, ← IrrepIndex.mk_rep ψ]
    apply Quotient.sound
    exact ⟨iFD⟩

theorem ordinaryIrrepFamily_isCharacter
    {G : Type*} [Group G] [Finite G] (χ : OrdinaryIrrep G) :
    Representation.IsCharacter (ordinaryIrrepFamily G χ) :=
  (ordinaryIrrepFamily_complete G).1 χ |>.1

theorem OrdinaryIrrep.family_eq_characterClassFunction
    {G : Type*} [Group G] [Finite G] (χ : OrdinaryIrrep G) :
    ordinaryIrrepFamily G χ = χ.rawRep.characterClassFunction :=
  rfl

theorem OrdinaryIrrep.character_eq_family
    {G : Type*} [Group G] [Finite G]
    (χ : OrdinaryIrrep G) (g : G) :
    χ.character g = ordinaryIrrepFamily G χ (ConjClasses.mk g) :=
  rfl

theorem trivialOrdinaryIrrep_family_eq
    (G : Type*) [Group G] [Finite G] :
    ordinaryIrrepFamily G (trivialOrdinaryIrrep G) =
      (Representation.trivial ℂ G ℂ).characterClassFunction :=
  characterClassFunction_eq_of_fdRep_iso
    (trivialOrdinaryIrrep_rep_iso G).some

@[simp]
theorem trivialOrdinaryIrrep_character
    {G : Type*} [Group G] [Finite G] (g : G) :
    (trivialOrdinaryIrrep G).character g = 1 := by
  rw [OrdinaryIrrep.character_eq_family, trivialOrdinaryIrrep_family_eq]
  change (Representation.trivial ℂ G ℂ).character g = 1
  simp [Representation.character, show (Representation.trivial ℂ G ℂ) g = LinearMap.id from rfl]

private noncomputable def ordinaryClassProjection
    {G : Type*} [Group G] [Finite G] (c : ConjClasses G) :
    Representation.ClassFunction G := by
  classical
  exact fun d ↦ if d = c then (Nat.card G : ℂ) / (Nat.card c.carrier : ℂ) else 0

private theorem ordinaryClassProjection_apply_ne
    {G : Type*} [Group G] [Finite G] {c d : ConjClasses G} (h : d ≠ c) :
    ordinaryClassProjection c d = 0 := by
  classical
  simp [ordinaryClassProjection, h]

private theorem ordinaryClassProjection_inner
    {G : Type*} [Group G] [Finite G]
    (c : ConjClasses G) (φ : Representation.ClassFunction G) :
    Representation.classFunctionInner (ordinaryClassProjection c) φ = star (φ c) := by
  classical
  simp only [Representation.classFunctionInner, ordinaryClassProjection]
  simp_rw [ite_mul, zero_mul]
  rw [← Finset.sum_filter]
  have hcard :
      (Finset.univ.filter (fun g : G ↦ ConjClasses.mk g = c)).card =
        Nat.card c.carrier := by
    rw [← Fintype.card_subtype]
    rw [Nat.card_eq_fintype_card]
    exact Fintype.card_congr (Equiv.subtypeEquivRight (fun g : G ↦
      (ConjClasses.mem_carrier_iff_mk_eq (a := g) (b := c)).symm))
  trans (Nat.card G : ℂ)⁻¹ *
      ((Finset.univ.filter (fun g : G ↦ ConjClasses.mk g = c)).card •
        ((Nat.card G : ℂ) / (Nat.card c.carrier : ℂ) * star (φ c)))
  · congr 1
    calc
      ∑ x ∈ Finset.univ with ConjClasses.mk x = c,
          ↑(Nat.card G) / ↑(Nat.card c.carrier) * star (φ (ConjClasses.mk x)) =
          ∑ _x ∈ Finset.univ with ConjClasses.mk _x = c,
            ↑(Nat.card G) / ↑(Nat.card c.carrier) * star (φ c) := by
              refine Finset.sum_congr rfl ?_
              intro g hg
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hg
              rw [hg]
      _ = (Finset.univ.filter (fun g : G ↦ ConjClasses.mk g = c)).card •
          (↑(Nat.card G) / ↑(Nat.card c.carrier) * star (φ c)) := by
            rw [Finset.sum_const]
  · rw [hcard]
    have hG : (Nat.card G : ℂ) ≠ 0 := by
      exact_mod_cast (Nat.card_pos (α := G)).ne'
    have hc_nonempty : Nonempty c.carrier := by
      rcases ConjClasses.exists_rep c with ⟨g, rfl⟩
      exact ⟨⟨g, ConjClasses.mem_carrier_mk⟩⟩
    have hc : (Nat.card c.carrier : ℂ) ≠ 0 := by
      exact_mod_cast (Nat.card_pos (α := c.carrier)).ne'
    rw [nsmul_eq_mul]
    field_simp [hG, hc]

theorem ordinaryCharacter_second_orthogonality_zero
    {G : Type*} [Group G] [Finite G] (x y : G)
    (hxy : ¬ IsConj x y) :
    ∑ χ : OrdinaryIrrep G,
      χ.character x * star (χ.character y) = 0 := by
  classical
  have hclass : ConjClasses.mk x ≠ ConjClasses.mk y := by
    intro h
    exact hxy (ConjClasses.mk_eq_mk_iff_isConj.mp h)
  have hexpand := Representation.completeFamily_apply_eq_sum_inner
    (ordinaryIrrepFamily_complete G)
    (ordinaryClassProjection (ConjClasses.mk y)) (ConjClasses.mk x)
  rw [ordinaryClassProjection_apply_ne hclass] at hexpand
  calc
    ∑ χ : OrdinaryIrrep G, χ.character x * star (χ.character y) =
        ∑ χ : OrdinaryIrrep G,
          Representation.classFunctionInner
              (ordinaryClassProjection (ConjClasses.mk y))
              (ordinaryIrrepFamily G χ) *
            ordinaryIrrepFamily G χ (ConjClasses.mk x) := by
              apply Finset.sum_congr rfl
              intro χ _
              rw [ordinaryClassProjection_inner]
              simp only [OrdinaryIrrep.character_eq_family, mul_comm]
    _ = 0 := hexpand.symm

theorem ordinaryCharacter_inv
    {G : Type*} [Group G] [Finite G]
    (χ : OrdinaryIrrep G) (g : G) :
    χ.character g⁻¹ = star (χ.character g) := by
  exact Representation.representation_character_inv_eq_star_character χ.rawRep g

theorem ordinaryCharacter_involution_real
    {G : Type*} [Group G] [Finite G]
    (χ : OrdinaryIrrep G) (a : G) (ha : a⁻¹ = a) :
    star (χ.character a) = χ.character a := by
  rw [← ordinaryCharacter_inv χ a, ha]

end Submission
