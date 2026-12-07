import Mathlib

open scoped MonoidAlgebra

namespace Submission.Isotypic

open Module

variable {G M : Type*} [Group G] [Finite G]
variable [AddCommGroup M] [Module ℂ M]

local notation "R" => MonoidAlgebra ℂ G

theorem two_le_ncard_of_nonisomorphic_simple_maps
    {R₀ M A B : Type*} [Ring R₀]
    [AddCommGroup M] [Module R₀ M] [IsSemisimpleModule R₀ M]
    [AddCommGroup A] [Module R₀ A] [IsSimpleModule R₀ A]
    [AddCommGroup B] [Module R₀ B] [IsSimpleModule R₀ B]
    [Finite (isotypicComponents R₀ M)]
    (f : A →ₗ[R₀] M) (hf : f ≠ 0)
    (g : B →ₗ[R₀] M) (hg : g ≠ 0)
    (hne : ¬ Nonempty (A ≃ₗ[R₀] B)) :
    2 ≤ (isotypicComponents R₀ M).ncard := by
  have hfinj : Function.Injective f := f.injective_of_ne_zero hf
  have hginj : Function.Injective g := g.injective_of_ne_zero hg
  let SA : Submodule R₀ M := LinearMap.range f
  let SB : Submodule R₀ M := LinearMap.range g
  let eA : A ≃ₗ[R₀] SA := LinearEquiv.ofInjective f hfinj
  let eB : B ≃ₗ[R₀] SB := LinearEquiv.ofInjective g hginj
  letI : IsSimpleModule R₀ SA := IsSimpleModule.congr eA.symm
  letI : IsSimpleModule R₀ SB := IsSimpleModule.congr eB.symm
  let cA : Submodule R₀ M := isotypicComponent R₀ M SA
  let cB : Submodule R₀ M := isotypicComponent R₀ M SB
  have hcA : cA ∈ isotypicComponents R₀ M := ⟨SA, inferInstance, rfl⟩
  have hcB : cB ∈ isotypicComponents R₀ M := ⟨SB, inferInstance, rfl⟩
  have hcne : cA ≠ cB := by
    intro heq
    apply hne
    have hle : SA ≤ isotypicComponent R₀ M SB := by
      rw [← show cB = isotypicComponent R₀ M SB from rfl, ← heq]
      exact Submodule.le_isotypicComponent SA
    have htype : IsIsotypicOfType R₀ SA SB := le_isotypicComponent_iff.mp hle
    letI : IsSimpleModule R₀ (⊤ : Submodule R₀ SA) :=
      IsSimpleModule.congr Submodule.topEquiv
    have htop : Nonempty ((⊤ : Submodule R₀ SA) ≃ₗ[R₀] SB) := htype ⊤
    exact htop.map fun e =>
      eA.trans (Submodule.topEquiv.symm.trans (e.trans eB.symm))
  calc
    2 = ({cA, cB} : Set (Submodule R₀ M)).ncard := (Set.ncard_pair hcne).symm
    _ ≤ (isotypicComponents R₀ M).ncard :=
      Set.ncard_le_ncard (by simpa only [Set.pair_subset_iff] using And.intro hcA hcB)

theorem component_end_finrank_is_square
    [Module R M] [IsScalarTower ℂ R M] [Module.Finite ℂ M]
    (c : isotypicComponents R M) :
    ∃ d : ℕ, 0 < d ∧ finrank ℂ (Module.End R c.1) = d ^ 2 := by
  letI : Module.Finite R M := Module.Finite.of_restrictScalars_finite ℂ R M
  haveI : NeZero (Nat.card G : ℂ) :=
    ⟨Nat.cast_ne_zero.mpr (Nat.card_ne_zero.mpr ⟨⟨1⟩, inferInstance⟩)⟩
  haveI : IsSemisimpleModule R c.1 := inferInstance
  obtain ⟨d, hd, S, _, hS, ⟨e⟩⟩ :=
    (IsIsotypic.isotypicComponents c.2).submodule_linearEquiv_fun
  haveI : IsSimpleModule R S := hS
  haveI : Module.Finite ℂ S :=
    Module.Finite.of_injective (S.subtype.restrictScalars ℂ) S.injective_subtype
  have hend : finrank ℂ (Module.End R S) = 1 := by
    have hb : Function.Bijective (algebraMap ℂ (Module.End R S)) :=
      IsSimpleModule.algebraMap_end_bijective_of_isAlgClosed ℂ
    calc
      finrank ℂ (Module.End R S) = finrank ℂ ℂ :=
        (LinearEquiv.finrank_eq
          (LinearEquiv.ofBijective (Algebra.linearMap ℂ (Module.End R S)) hb)).symm
      _ = 1 := by simp
  letI : Module.Free ℂ (Module.End R S) :=
    Module.Free.of_divisionRing ℂ (Module.End R S)
  let E : Module.End R c.1 ≃ₐ[ℂ]
      Matrix (Fin d) (Fin d) (Module.End R S) :=
    (e.conjAlgEquiv ℂ).trans (endVecAlgEquivMatrixEnd (Fin d) ℂ R S)
  refine ⟨d, Nat.pos_of_ne_zero (NeZero.ne d), ?_⟩
  rw [LinearEquiv.finrank_eq E.toLinearEquiv]
  rw [Module.finrank_matrix, hend]
  simp [pow_two]

theorem ncard_eq_four_of_end_finrank_and_two_components
    [Module R M] [IsScalarTower ℂ R M] [Module.Finite ℂ M]
    (hend : finrank ℂ (Module.End R M) = 4)
    (htwo : 2 ≤ (isotypicComponents R M).ncard) :
    (isotypicComponents R M).ncard = 4 := by
  letI : Module.Finite R M := Module.Finite.of_restrictScalars_finite ℂ R M
  haveI : NeZero (Nat.card G : ℂ) :=
    ⟨Nat.cast_ne_zero.mpr (Nat.card_ne_zero.mpr ⟨⟨1⟩, inferInstance⟩)⟩
  let C := isotypicComponents R M
  letI : Fintype C := Fintype.ofFinite C
  letI : DecidableEq C := Classical.decEq C
  let d : C → ℕ := fun c => (component_end_finrank_is_square c).choose
  have hdpos (c : C) : 0 < d c := (component_end_finrank_is_square c).choose_spec.1
  have hd (c : C) : finrank ℂ (Module.End R c.1) = (d c) ^ 2 :=
    (component_end_finrank_is_square c).choose_spec.2
  have hsum : ∑ c : C, (d c) ^ 2 = 4 := by
    have he := (IsSemisimpleModule.endAlgEquiv ℂ R M).toLinearEquiv.finrank_eq
    rw [hend] at he
    simpa only [finrank_pi_fintype, hd] using he.symm
  have hcard : Fintype.card C = (isotypicComponents R M).ncard := by
    simp [C]
  have htwo' : 2 ≤ Fintype.card C := by simpa [hcard] using htwo
  have hall : ∀ c : C, d c = 1 := by
    intro c
    by_contra hne
    have hdc : 2 ≤ d c := by
      have hp := hdpos c
      omega
    have herase : 1 ≤ (Finset.univ.erase c).card := by
      simpa [Finset.card_erase_of_mem (Finset.mem_univ c)] using
        Nat.sub_le_sub_right htwo' 1
    have hrest : (Finset.univ.erase c).card ≤
        ∑ x ∈ Finset.univ.erase c, (d x) ^ 2 := by
      calc
        (Finset.univ.erase c).card = ∑ _x ∈ Finset.univ.erase c, 1 := by simp
        _ ≤ ∑ x ∈ Finset.univ.erase c, (d x) ^ 2 :=
          Finset.sum_le_sum fun x _ => (show 1 ≤ (d x) ^ 2 by nlinarith [hdpos x])
    have hsplit : (d c) ^ 2 + ∑ x ∈ Finset.univ.erase c, (d x) ^ 2 = 4 := by
      rw [← hsum]
      exact Finset.add_sum_erase Finset.univ (fun x => (d x) ^ 2) (Finset.mem_univ c)
    have hc4 : 4 ≤ (d c) ^ 2 := by nlinarith
    omega
  have : Fintype.card C = 4 := by
    have := hsum
    simp only [hall, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at this
    exact this
  rw [← hcard]
  exact this

end Submission.Isotypic
