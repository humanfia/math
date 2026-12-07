import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex

namespace Submission.Obl.hs304_bicomplex_column_one_obstruction

open CategoryTheory

namespace Cycles

noncomputable section

variable {R : Type} [Ring R]

-- Adapted to arbitrary coefficients from the private chain-homology helpers in
-- LeanPool.HopfProblem, HomologyTheory/SingularMayerVietoris.lean (lines 660–704,
-- 2184–2297). Only Mathlib is needed for these elementary kernel/quotient facts.

abbrev ShortCycle (S : ShortComplex (ModuleCat.{0} R)) := LinearMap.ker S.g.hom

noncomputable def shortClass (S : ShortComplex (ModuleCat.{0} R)) :
    ShortCycle S →ₗ[R] S.homology :=
  S.moduleCatHomologyIso.inv.hom.comp (LinearMap.range S.moduleCatToCycles).mkQ

theorem shortClass_surjective (S : ShortComplex (ModuleCat.{0} R)) :
    Function.Surjective (shortClass S) :=
  ((ModuleCat.epi_iff_surjective S.moduleCatHomologyIso.inv).mp inferInstance).comp
    (LinearMap.range S.moduleCatToCycles).mkQ_surjective

theorem shortClass_eq_zero_iff (S : ShortComplex (ModuleCat.{0} R)) (c : ShortCycle S) :
    shortClass S c = 0 ↔ ∃ b : S.X₁, S.f b = c.1 := by
  have hinj : Function.Injective S.moduleCatHomologyIso.inv :=
    (ModuleCat.mono_iff_injective _).mp inferInstance
  constructor
  · intro h
    have hq : (Submodule.Quotient.mk c :
        ShortCycle S ⧸ LinearMap.range S.moduleCatToCycles) = 0 :=
      hinj (h.trans S.moduleCatHomologyIso.inv.hom.map_zero.symm)
    obtain ⟨b, hb⟩ := (Submodule.Quotient.mk_eq_zero _).mp hq
    exact ⟨b, congrArg Subtype.val hb⟩
  · rintro ⟨b, hb⟩
    have hc : c ∈ LinearMap.range S.moduleCatToCycles := ⟨b, Subtype.ext hb⟩
    have hq := (Submodule.Quotient.mk_eq_zero _).mpr hc
    exact (congrArg S.moduleCatHomologyIso.inv.hom hq).trans
      S.moduleCatHomologyIso.inv.hom.map_zero

abbrev Cycle (K : ChainComplex (ModuleCat.{0} R) ℕ) (n : ℕ) :=
  LinearMap.ker (K.d n ((ComplexShape.down ℕ).next n)).hom

theorem next_nat (n : ℕ) : (ComplexShape.down ℕ).next n = n - 1 := by
  cases n <;> simp

theorem condition (K : ChainComplex (ModuleCat.{0} R) ℕ) (n : ℕ) (c : Cycle K n) :
    (K.d n (n - 1)).hom c.1 = 0 := by
  rw [← next_nat n]
  exact c.2

def mk (K : ChainComplex (ModuleCat.{0} R) ℕ) (n : ℕ) (c : K.X n)
    (hc : (K.d n (n - 1)).hom c = 0) : Cycle K n :=
  ⟨c, by
    change (K.d n ((ComplexShape.down ℕ).next n)).hom c = 0
    rw [next_nat n]
    exact hc⟩

noncomputable def toHomology (K : ChainComplex (ModuleCat.{0} R) ℕ) (n : ℕ) :
    Cycle K n →ₗ[R] K.homology n := shortClass (K.sc n)

theorem toHomology_surjective (K : ChainComplex (ModuleCat.{0} R) ℕ) (n : ℕ) :
    Function.Surjective (toHomology K n) := shortClass_surjective (K.sc n)

theorem toHomology_eq_zero_iff (K : ChainComplex (ModuleCat.{0} R) ℕ) (n : ℕ)
    (c : Cycle K n) :
    toHomology K n c = 0 ↔ ∃ b : K.X (n + 1), (K.d (n + 1) n).hom b = c.1 := by
  refine (shortClass_eq_zero_iff (K.sc n) c).trans ?_
  change (∃ b : K.X ((ComplexShape.down ℕ).prev n),
    (K.d ((ComplexShape.down ℕ).prev n) n).hom b = c.1) ↔ _
  rw [ChainComplex.prev]

theorem toHomology_eq_iff (K : ChainComplex (ModuleCat.{0} R) ℕ) (n : ℕ)
    (c d : Cycle K n) :
    toHomology K n c = toHomology K n d ↔
      ∃ b : K.X (n + 1), (K.d (n + 1) n).hom b = c.1 - d.1 := by
  simpa only [map_sub, sub_eq_zero, Submodule.coe_sub] using
    toHomology_eq_zero_iff K n (c - d)

theorem boundary_of_subsingleton (K : ChainComplex (ModuleCat.{0} R) ℕ) (n : ℕ)
    (h : Subsingleton (K.homology n)) (c : Cycle K n) :
    ∃ b : K.X (n + 1), (K.d (n + 1) n).hom b = c.1 :=
  (toHomology_eq_zero_iff K n c).mp (h.elim _ _)

theorem subsingleton_of_boundaries (K : ChainComplex (ModuleCat.{0} R) ℕ) (n : ℕ)
    (h : ∀ c : Cycle K n, ∃ b : K.X (n + 1), (K.d (n + 1) n).hom b = c.1) :
    Subsingleton (K.homology n) := by
  apply subsingleton_of_forall_eq 0
  intro x
  obtain ⟨c, rfl⟩ := toHomology_surjective K n x
  exact (toHomology_eq_zero_iff K n c).mpr (h c)

noncomputable def map {K L : ChainComplex (ModuleCat.{0} R) ℕ} (f : K ⟶ L) (n : ℕ) :
    Cycle K n →ₗ[R] Cycle L n :=
  ((K.sc n).moduleCatCyclesIso.inv ≫
    ShortComplex.cyclesMap ((HomologicalComplex.shortComplexFunctor _ _ n).map f) ≫
      (L.sc n).moduleCatCyclesIso.hom).hom

@[simp]
theorem map_val {K L : ChainComplex (ModuleCat.{0} R) ℕ} (f : K ⟶ L) (n : ℕ)
    (c : Cycle K n) : (map f n c).1 = (f.f n).hom c.1 := by
  have hcat :
      (K.sc n).moduleCatCyclesIso.inv ≫
        ShortComplex.cyclesMap ((HomologicalComplex.shortComplexFunctor _ _ n).map f) ≫
          (L.sc n).moduleCatCyclesIso.hom ≫ (L.sc n).moduleCatLeftHomologyData.i =
      (K.sc n).moduleCatLeftHomologyData.i ≫ f.f n := by
    rw [(L.sc n).moduleCatCyclesIso_hom_i, ShortComplex.cyclesMap_i,
      (K.sc n).moduleCatCyclesIso_inv_iCycles_assoc]
    rfl
  exact congrArg (fun g => g.hom c) hcat

theorem naturality {K L : ChainComplex (ModuleCat.{0} R) ℕ} (f : K ⟶ L) (n : ℕ)
    (c : Cycle K n) :
    (HomologicalComplex.homologyMap f n).hom (toHomology K n c) =
      toHomology L n (map f n c) := by
  have hcat :
      (K.sc n).moduleCatLeftHomologyData.π ≫ (K.sc n).moduleCatHomologyIso.inv ≫
        ShortComplex.homologyMap ((HomologicalComplex.shortComplexFunctor _ _ n).map f) =
      ((K.sc n).moduleCatCyclesIso.inv ≫
        ShortComplex.cyclesMap ((HomologicalComplex.shortComplexFunctor _ _ n).map f) ≫
          (L.sc n).moduleCatCyclesIso.hom) ≫
        (L.sc n).moduleCatLeftHomologyData.π ≫ (L.sc n).moduleCatHomologyIso.inv := by
    simp only [Category.assoc, ← (K.sc n).moduleCatCyclesIso_inv_π_assoc,
      ← (L.sc n).moduleCatCyclesIso_inv_π, Iso.hom_inv_id_assoc]
    rw [ShortComplex.homologyπ_naturality]
  exact congrArg (fun g => g.hom c) hcat

end

end Cycles

end Submission.Obl.hs304_bicomplex_column_one_obstruction
