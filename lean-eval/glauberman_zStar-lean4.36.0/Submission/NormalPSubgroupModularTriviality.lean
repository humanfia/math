import Submission.BrauerProjectionRepresentationAction
import Submission.BrauerSuzukiExt.FeitThompson.Representation.SolvableDimension
import Mathlib.FieldTheory.Finiteness

namespace Submission

open MulAction

noncomputable section

attribute [local instance] Fintype.ofFinite

theorem representation_invariants_ne_bot_of_isPGroup_two
    {P V : Type*} [Group P] [Finite P]
    [AddCommGroup V] [Module BrauerField V] [Nontrivial V]
    (hP : IsPGroup 2 P) (ρ : Representation BrauerField P V) :
    Representation.invariants ρ ≠ ⊥ := by
  letI : Module (ZMod 2) V :=
    Module.compHom V (algebraMap (ZMod 2) BrauerField)
  letI : IsScalarTower (ZMod 2) BrauerField V :=
    IsScalarTower.of_compHom (ZMod 2) BrauerField V
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  let orbit : P → V := fun q ↦ ρ q v
  let W : Submodule (ZMod 2) V :=
    Submodule.span (ZMod 2) (Set.range orbit)
  have hvW : v ∈ W := by
    apply Submodule.subset_span
    exact ⟨1, by simp [orbit]⟩
  let orbitCombination : (P → ZMod 2) → W := fun coefficients ↦
    ⟨(Fintype.linearCombination (ZMod 2) orbit) coefficients, by
      rw [Submodule.mem_span_range_iff_exists_fun]
      exact ⟨coefficients, Fintype.linearCombination_apply _ _ _⟩⟩
  have orbitCombination_surjective : Function.Surjective orbitCombination := by
    intro w
    have hw := w.property
    rw [Submodule.mem_span_range_iff_exists_fun] at hw
    obtain ⟨coefficients, hcoefficients⟩ := hw
    refine ⟨coefficients, Subtype.ext ?_⟩
    simpa [orbitCombination, Fintype.linearCombination_apply] using hcoefficients
  letI : Finite W :=
    Finite.of_surjective orbitCombination orbitCombination_surjective
  have hstable (q : P) (w : V) (hw : w ∈ W) : ρ q w ∈ W := by
    refine Submodule.span_induction (p := fun w _ ↦ ρ q w ∈ W) ?_ ?_ ?_ ?_ hw
    · intro x hx
      obtain ⟨r, rfl⟩ := hx
      apply Submodule.subset_span
      refine ⟨q * r, ?_⟩
      simp only [orbit]
      rw [ρ.map_mul]
      rfl
    · simpa only [map_zero] using W.zero_mem
    · intro x y _ _ hx hy
      simpa using W.add_mem hx hy
    · intro a x _ hx
      change ρ q ((algebraMap (ZMod 2) BrauerField a) • x) ∈ W
      rw [map_smul]
      exact W.smul_mem a hx
  letI : MulAction P W := {
    smul q w := ⟨ρ q w.1, hstable q w.1 w.2⟩
    one_smul w := by
      apply Subtype.ext
      change ρ 1 w.1 = w.1
      simp
    mul_smul q r w := by
      apply Subtype.ext
      change ρ (q * r) w.1 = ρ q (ρ r w.1)
      rw [ρ.map_mul]
      rfl }
  haveI : Nontrivial W := by
    rw [Submodule.nontrivial_iff_ne_bot, Submodule.ne_bot_iff]
    exact ⟨v, hvW, hv⟩
  have hWcard : 2 ∣ Nat.card W := by
    rw [Module.natCard_eq_pow_finrank (K := ZMod 2) (V := W), Nat.card_zmod]
    exact dvd_pow_self 2
      (Module.finrank_pos (R := ZMod 2) (M := W)).ne'
  have hfixedCard : 2 ∣ Nat.card (fixedPoints P W) := by
    apply Nat.modEq_zero_iff_dvd.mp
    exact (hP.card_modEq_card_fixedPoints W).symm.trans
      (Nat.modEq_zero_iff_dvd.mpr hWcard)
  have hfixed : ∃ w : fixedPoints P W, (w.1.1 : V) ≠ 0 := by
    by_contra h
    push Not at h
    let zeroFixed : fixedPoints P W :=
      ⟨0, by
        rw [mem_fixedPoints]
        intro q
        exact Subtype.ext (map_zero (ρ q))⟩
    letI : Subsingleton (fixedPoints P W) :=
      ⟨fun x y ↦ Subtype.ext (Subtype.ext ((h x).trans (h y).symm))⟩
    have hcardOne : Nat.card (fixedPoints P W) = 1 :=
      Nat.card_of_subsingleton zeroFixed
    rw [hcardOne] at hfixedCard
    norm_num at hfixedCard
  obtain ⟨w, hw⟩ := hfixed
  rw [Submodule.ne_bot_iff]
  refine ⟨w.1.1, ?_, hw⟩
  rw [Representation.mem_invariants]
  intro q
  exact congrArg Subtype.val ((mem_fixedPoints.mp w.2) q)

theorem normal_isPGroup_two_le_representation_ker
    {G V : Type*} [Group G] [Finite G]
    [AddCommGroup V] [Module BrauerField V]
    (ρ : Representation BrauerField G V) [Representation.IsIrreducible ρ]
    (Q : Subgroup G) [Q.Normal] (hQ : IsPGroup 2 Q) :
    Q ≤ ρ.ker := by
  letI : Nontrivial V := Subrepresentation.irreducible_module_nontrivial ρ
  apply le_ker_of_normal_invariants_ne_bot ρ Q
  exact representation_invariants_ne_bot_of_isPGroup_two hQ (ρ.comp Q.subtype)

theorem normal_isPGroup_two_modularIrrep_trivial
    {G : Type*} [Group G] [Finite G]
    (Q : Subgroup G) [Q.Normal] (hQ : IsPGroup 2 Q)
    (φ : BrauerIrrep G) :
    ∀ q : Q, FDRep.ρ φ.rep (q : G) = 1 := by
  letI : Representation.IsIrreducible (FDRep.ρ φ.rep) :=
    IrrepIndex.rep_isIrreducible φ
  have hQker :=
    normal_isPGroup_two_le_representation_ker (FDRep.ρ φ.rep) Q hQ
  intro q
  exact hQker q.property

theorem modularCentralCharacter_eq_zero_of_normal_isPGroup_two
    {G : Type} [Group G] [Finite G]
    (Q : Subgroup G) [Q.Normal] (hQ : IsPGroup 2 Q)
    (φ : BrauerIrrep G) (z : ModularGroupAlgebraCenter G)
    (hbrauer : brauerHomomorphismCenter Q hQ z = 0) :
    modularCentralCharacter φ z = 0 := by
  exact modularCentralCharacter_eq_zero_of_brauerHomomorphismCenter_eq_zero
    Q hQ φ (normal_isPGroup_two_modularIrrep_trivial Q hQ φ) z hbrauer

end

end Submission
