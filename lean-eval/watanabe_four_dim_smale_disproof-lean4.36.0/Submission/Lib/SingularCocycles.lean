-- Adapted from: here:o008
import Mathlib

/-! # Realizing homology functionals by cocycles and simplicial maps -/

open CategoryTheory CategoryTheory.Limits AlgebraicTopology HomologicalComplex
open scoped Simplicial
noncomputable section

namespace Submission.Lib.SingularCocycles

section

open Module Set Submodule.IsPrincipal
variable {R M : Type*} [CommRing R] [IsDomain R] [IsPrincipalIdealRing R]
  [AddCommGroup M] [Module R M]

/-- In arbitrary rank, a submodule of a free module over a PID is free. Well-order the
coordinates and choose a lift of the generator of each nonzero leading-coefficient ideal. -/
theorem free_submodule_of_pid [Module.Free R M] (N : Submodule R M) : Module.Free R N := by
  classical
  let ι := Module.Free.ChooseBasisIndex R M
  let b : Basis ι R M := Module.Free.chooseBasis R M
  let : LinearOrder ι := linearOrderOfSTO WellOrderingRel
  have wf : WellFounded ((· < ·) : ι → ι → Prop) := WellOrderingRel.isWellOrder.wf
  let a (i : ι) : N →ₗ[R] R := (b.coord i).comp N.subtype
  let P (i : ι) : Submodule R N := {
    carrier := {x | ∀ j, i < j → a j x = 0}
    zero_mem' := by simp
    add_mem' := by intro x y hx hy j hj; simp [hx j hj, hy j hj]
    smul_mem' := by intro r x hx j hj; simp [hx j hj] }
  let J (i : ι) : Ideal R := (P i).map (a i)
  have lift (i : ι) : ∃ u ∈ P i, a i u = generator (J i) := generator_mem (J i)
  choose v hv hv' using lift
  let L := {i : ι // generator (J i) ≠ 0}
  let e (i : L) : N := v i.val
  have hi : LinearIndependent R e := by
    rw [linearIndependent_iff]
    intro f hf
    by_contra h
    have hs := Finsupp.support_nonempty_iff.mpr h
    let i := f.support.max' hs
    have him : i ∈ f.support := f.support.max'_mem hs
    have heq := congrArg (a i.val) hf
    rw [map_zero, Finsupp.linearCombination_apply, Finsupp.sum, map_sum] at heq
    rw [Finset.sum_eq_single i] at heq
    · rw [map_smul, smul_eq_mul, show a i.val (e i) = _ from hv' i.val] at heq
      exact (mul_ne_zero (Finsupp.mem_support_iff.mp him) i.property) heq
    · intro j hj hji
      have hjlt : j < i := lt_of_le_of_ne (Finset.le_max' _ _ hj) hji
      rw [map_smul, show a i.val (e j) = 0 from hv j.val i.val hjlt, smul_zero]
    · exact fun hn ↦ (hn him).elim
  let S := Submodule.span R (Set.range e)
  have lead (x : N) (hn : x ≠ 0) :
      ∃ i : ι, x ∈ P i ∧ a i x ≠ 0 := by
    let f := b.repr x.val
    have hf : f ≠ 0 := by
      intro h
      exact hn (Subtype.ext ((map_eq_zero_iff b.repr b.repr.injective).mp h))
    have hs := Finsupp.support_nonempty_iff.mpr hf
    let i := f.support.max' hs
    refine ⟨i, ?_, Finsupp.mem_support_iff.mp (f.support.max'_mem hs)⟩
    intro j hj
    exact Finsupp.notMem_support_iff.mp fun hj' ↦ (Finset.le_max' _ _ hj').not_gt hj
  have hspan (i : ι) : ∀ x : N, x ∈ P i → a i x ≠ 0 → x ∈ S := by
    induction i using wf.induction with
    | h i ih =>
      intro x hx hn
      obtain ⟨c, hc⟩ := (mem_iff_generator_dvd (J i)).mp (show a i x ∈ J i from ⟨x, hx, rfl⟩)
      have hg : generator (J i) ≠ 0 := by rintro h; simp [h] at hc; exact hn hc
      have hvi : v i ∈ S := Submodule.subset_span (Set.mem_range_self (⟨i, hg⟩ : L))
      let y := x - c • v i
      have hy : y ∈ P i := (P i).sub_mem hx ((P i).smul_mem c (hv i))
      have hyi : a i y = 0 := by simp [y, hv', hc, mul_comm]
      have hyS : y ∈ S := by
        by_cases h0 : y = 0
        · exact h0 ▸ S.zero_mem
        obtain ⟨j, hj, hj'⟩ := lead y h0
        apply ih j _ y hj hj'
        rcases lt_trichotomy j i with h | rfl | h
        · exact h
        · exact (hj' hyi).elim
        · exact (hj' (hy _ h)).elim
      simpa [y] using S.add_mem hyS (S.smul_mem c hvi)
  apply Module.Free.of_basis (Basis.mk hi ?_)
  intro x _
  by_cases hx : x = 0
  · exact hx ▸ S.zero_mem
  obtain ⟨i, hxi, hne⟩ := lead x hx
  exact hspan i x hxi hne


end

private theorem exists_cycle_retraction {R M N : Type*} [CommRing R] [IsDomain R]
    [IsPrincipalIdealRing R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    [Module.Free R N] (d : M →ₗ[R] N) :
    ∃ r : M →ₗ[R] d.ker, r.comp d.ker.subtype = LinearMap.id := by
  let : Module.Free R d.range := free_submodule_of_pid d.range
  obtain ⟨s, hs⟩ := d.rangeRestrict.exists_rightInverse_of_surjective d.range_rangeRestrict
  let p : M →ₗ[R] M := LinearMap.id - s.comp d.rangeRestrict
  have hp (x : M) : p x ∈ d.ker := by
    change d (x - s (d.rangeRestrict x)) = 0
    rw [map_sub]
    have h := congrArg Subtype.val (LinearMap.congr_fun hs (d.rangeRestrict x))
    exact sub_eq_zero.mpr h.symm
  refine ⟨p.codRestrict _ hp, ?_⟩
  ext x
  have hzero : d.rangeRestrict x.val = 0 := Subtype.ext x.prop
  change x.val - s (d.rangeRestrict x.val) = x.val
  simp [hzero]

/-- Over a principal ideal domain, a functional on homology extends to a cocycle
whenever the target of the outgoing differential is free. -/
theorem exists_cocycle {R : Type} [CommRing R] [IsDomain R] [IsPrincipalIdealRing R]
    (S : ShortComplex (ModuleCat.{0} R)) [Module.Free R S.X₃] (A : ModuleCat R)
    (a : S.homology ⟶ A) :
    ∃ φ : S.X₂ ⟶ A, S.f ≫ φ = 0 ∧ S.iCycles ≫ φ = S.homologyπ ≫ a := by
  obtain ⟨r, hr⟩ := exists_cycle_retraction S.g.hom
  let ρ : S.X₂ ⟶ S.cycles := ModuleCat.ofHom r ≫ S.moduleCatCyclesIso.inv
  have hρ : S.iCycles ≫ ρ = 𝟙 _ := by
    rw [← S.moduleCatCyclesIso_hom_i]
    have h : S.moduleCatLeftHomologyData.i ≫ ModuleCat.ofHom r = 𝟙 _ := by
      apply ModuleCat.hom_ext
      exact hr
    change (_ ≫ _) ≫ (ModuleCat.ofHom r ≫ S.moduleCatCyclesIso.inv) = _
    rw [Category.assoc, ← Category.assoc S.moduleCatLeftHomologyData.i, h, Category.id_comp,
      Iso.hom_inv_id]
  refine ⟨ρ ≫ S.homologyπ ≫ a, ?_, ?_⟩
  · rw [← S.toCycles_i, Category.assoc, ← Category.assoc S.iCycles, hρ]
    simp
  · simp [← Category.assoc, hρ]

/-- A map on positive-degree homology of a chain complex is realized by a map to a
one-term complex when the module in the preceding degree is free over a PID. -/
theorem exists_chain_map_to_single {R : Type} [CommRing R] [IsDomain R] [IsPrincipalIdealRing R]
    (C : ChainComplex (ModuleCat.{0} R) ℕ) (n : ℕ) [Module.Free R (C.X n)]
    (A : ModuleCat R) (a : C.homology (n + 1) ⟶ A) :
    ∃ z : C ⟶ (single _ (ComplexShape.down ℕ) (n + 1)).obj A,
      homologyMap z (n + 1) ≫ (singleObjHomologySelfIso _ (n + 1) A).hom = a := by
  let S := C.sc' (n + 2) (n + 1) n
  have hp : (ComplexShape.down ℕ).prev (n + 1) = n + 2 := by simp
  have hn : (ComplexShape.down ℕ).next (n + 1) = n := by simp
  let : Module.Free R S.X₃ := ‹Module.Free R (C.X n)›
  obtain ⟨φ, hz, hφ⟩ := exists_cocycle S A
    ((C.homologyIsoSc' (n + 2) (n + 1) n hp hn).inv ≫ a)
  have hφ' : C.iCycles (n + 1) ≫ φ = C.homologyπ (n + 1) ≫ a := by
    rw [← C.cyclesIsoSc'_hom_iCycles (n + 2) (n + 1) n hp hn, Category.assoc, hφ]
    simp [S]
  have hφd (i : ℕ) (hi : (ComplexShape.down ℕ).Rel i (n + 1)) :
      C.d i (n + 1) ≫ φ = 0 := by
    change n + 2 = i at hi
    subst i
    exact hz
  let z := mkHomToSingle φ hφd
  refine ⟨z, ?_⟩
  apply (cancel_epi (C.homologyπ (n + 1))).mp
  simp only [homologyπ_naturality_assoc, homologyπ_singleObjHomologySelfIso_hom,
    singleObjCyclesSelfIso_hom, cyclesMap_i_assoc, z, mkHomToSingle_f, Category.assoc,
    Iso.inv_hom_id, Category.comp_id]
  exact hφ'

/-- Integral coefficients for simplicial chains. -/
abbrev integerCoefficients := ModuleCat.of ℤ ℤ

/-- The free simplicial module on the simplices of a simplicial set. -/
abbrev linearization (X : SSet.{0}) : SimplicialObject (ModuleCat ℤ) :=
  X ⋙ sigmaConst.obj integerCoefficients

/-- Integral chains in each degree are free, including for infinite sets of simplices. -/
theorem free_chains (X : SSet.{0}) (n : ℕ) :
    Module.Free ℤ ((X.chainComplex integerCoefficients).X n) := by
  let e := (X.isColimitChainComplexXCofan integerCoefficients n).coconePointUniqueUpToIso
    (ModuleCat.finsuppCoconeIsColimit ℤ ℤ (X _⦋n⦌))
  let : Module.Free ℤ (ModuleCat.finsuppCocone ℤ ℤ (X _⦋n⦌)).pt :=
    inferInstanceAs (Module.Free ℤ (X _⦋n⦌ →₀ ℤ))
  exact Module.Free.of_equiv e.symm.toLinearEquiv

/-- Send each simplex to its basis vector in the free simplicial module. -/
def generatorMap (X : SSet.{0}) : X ⟶ linearization X ⋙ forget (ModuleCat ℤ) where
  app n := ↾fun x ↦ (Sigma.ι (fun _ : X.obj n ↦ integerCoefficients) x) 1
  naturality n m f := by
    ext x
    have h (x : X.obj n) : Sigma.ι (fun _ : X.obj n ↦ integerCoefficients) x ≫
        (sigmaConst.obj integerCoefficients).map (X.map f) =
        Sigma.ι (fun _ : X.obj m ↦ integerCoefficients) (X.map f x) := by
      simp
    exact (CategoryTheory.congr_fun (h x) 1).symm

/-- Transpose a chain map along Dold–Kan after restriction to the normalized chains. -/
def cocycleLift {X : SSet.{0}} {T : ChainComplex (ModuleCat ℤ) ℕ}
    (z : X.chainComplex integerCoefficients ⟶ T) :
    linearization X ⟶ DoldKan.Γ₀.obj T :=
  (Abelian.DoldKan.equivalence.toAdjunction.homEquiv (linearization X) T)
    (inclusionOfMooreComplexMap (linearization X) ≫ z)

/-- A chain map on the integral chains of a simplicial set defines a map to the underlying
simplicial set of its Dold–Kan target. -/
def classifyingMap {X : SSet.{0}} {T : ChainComplex (ModuleCat ℤ) ℕ}
    (z : X.chainComplex integerCoefficients ⟶ T) : X ⟶ DoldKan.Γ₀.obj T ⋙ forget (ModuleCat ℤ) :=
  generatorMap X ≫ Functor.whiskerRight (cocycleLift z) _

/-- The induced functional on integral homology of a simplicial map from a free simplicial
module to the denormalization of a one-term complex. -/
def inducedFunctional {X : SSet.{0}} {n : ℕ} {A : ModuleCat ℤ}
    (f : linearization X ⟶ DoldKan.Γ₀.obj ((single _ (ComplexShape.down ℕ) n).obj A)) :
    (X.chainComplex integerCoefficients).homology n ⟶ A :=
  homologyMap (DoldKan.PInftyToNormalizedMooreComplex (linearization X) ≫
    (Abelian.DoldKan.equivalence.toAdjunction.homEquiv _ _).symm f) n ≫
      (singleObjHomologySelfIso _ n A).hom

set_option backward.isDefEq.respectTransparency false in
theorem inducedFunctional_lift {X : SSet.{0}} {n : ℕ} {A : ModuleCat ℤ}
    (z : X.chainComplex integerCoefficients ⟶ (single _ (ComplexShape.down ℕ) n).obj A) :
    inducedFunctional (cocycleLift z) =
      homologyMap z n ≫ (singleObjHomologySelfIso _ n A).hom := by
  rw [inducedFunctional, cocycleLift, Equiv.symm_apply_apply, ← Category.assoc,
    DoldKan.PInftyToNormalizedMooreComplex_comp_inclusionOfMooreComplexMap, homologyMap_comp,
    (DoldKan.homotopyPInftyToId (linearization X)).homologyMap_eq, homologyMap_id, Category.id_comp]

/-- Every positive-degree integral homology functional is induced by a simplicial map to
the Dold–Kan model with the prescribed coefficient module. Restrict the resulting morphism
along `generatorMap X` to obtain the map of underlying simplicial sets. -/
theorem exists_simplicial_representative (X : SSet.{0}) (n : ℕ) (A : ModuleCat ℤ)
    (a : (X.chainComplex integerCoefficients).homology (n + 1) ⟶ A) :
    ∃ f : linearization X ⟶ DoldKan.Γ₀.obj ((single _ (ComplexShape.down ℕ) (n + 1)).obj A),
      inducedFunctional f = a := by
  let : Module.Free ℤ ((X.chainComplex integerCoefficients).X n) := free_chains X n
  obtain ⟨z, hz⟩ := exists_chain_map_to_single _ n A a
  exact ⟨cocycleLift z, (inducedFunctional_lift z).trans hz⟩

end Submission.Lib.SingularCocycles
