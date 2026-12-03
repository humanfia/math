module

public import Mathlib.AlgebraicTopology.DoldKan.Equivalence
public import Mathlib.AlgebraicTopology.SimplicialSet.Homology.Nondegenerate
public import Mathlib.AlgebraicTopology.SingularHomology.HomologyZero
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Limits
public import Mathlib.Algebra.Category.ModuleCat.Colimits
public import Mathlib.Algebra.Category.Grp.Abelian
public import Mathlib.Algebra.Category.Grp.Zero
public import Mathlib.Data.Rat.Defs
public import Mathlib.Tactic.Order
public import Mathlib.Algebra.Homology.SingleHomology

@[expose] public section

/-!
# Elementary properties of the integral Dold–Kan model

These facts distinguish its normalized Moore complex from the free chains
of its underlying simplicial set.
-/

open CategoryTheory Limits AlgebraicTopology Opposite
open scoped Simplicial

namespace Submission.Obl.hs304_odd_em_integral_doldkan_homology_model

noncomputable section

abbrev singleComplex (A : AddCommGrpCat.{0}) (n : ℕ) :=
  (HomologicalComplex.single AddCommGrpCat (ComplexShape.down ℕ) n).obj A

abbrev model (A : AddCommGrpCat.{0}) (n : ℕ) : SSet.{0} :=
  (CategoryTheory.Abelian.DoldKan.Γ.obj (singleComplex A n)) ⋙ forget AddCommGrpCat

theorem model_obj_subsingleton (A : AddCommGrpCat.{0}) (n k : ℕ) (hk : k < n) :
    Subsingleton ((model A n) _⦋k⦌) := by
  apply AddCommGrpCat.subsingleton_of_isZero
  rw [IsZero.iff_id_eq_zero]
  change (𝟙 (∐ fun a : SimplicialObject.Splitting.IndexSet (op ⦋k⦌) =>
    (singleComplex A n).X a.1.unop.len)) = 0
  apply Sigma.hom_ext
  intro a
  have ha : a.1.unop.len ≤ k := SimplexCategory.len_le_of_epi a.e
  have hz := HomologicalComplex.isZero_single_obj_X (ComplexShape.down ℕ)
    n A a.1.unop.len (by omega)
  exact hz.eq_of_src _ _

theorem model_connected (A : AddCommGrpCat.{0}) (n : ℕ) (hn : 0 < n) :
    (model A n).IsConnected := by
  haveI := model_obj_subsingleton A n 0 hn
  letI : Subsingleton (SSet.π₀ (model A n)) :=
    Function.Surjective.subsingleton SSet.π₀.mk_surjective
  exact { nonempty := ⟨(0 : (CategoryTheory.Abelian.DoldKan.Γ.obj (singleComplex A n)) _⦋0⦌)⟩ }

noncomputable def comparison_zero (A : AddCommGrpCat.{0}) (n : ℕ) (hn : 0 < n)
    (Y : TopCat.{0}) [PathConnectedSpace Y] :
    (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℚ) 0).obj
      (ModuleCat.of ℚ ℚ)).obj Y) ≃ₗ[ℚ]
      (((model A n).chainComplex (ModuleCat.of ℚ ℚ)).homology 0) := by
  letI := model_connected A n hn
  exact ((asIso (Y.singularHomology₀ε (ModuleCat.of ℚ ℚ))) ≪≫
    (asIso ((model A n).homology₀ε (ModuleCat.of ℚ ℚ))).symm).toLinearEquiv

theorem model_low_homology_subsingleton (A : AddCommGrpCat.{0}) (n q : ℕ)
    (hq : 0 < q) (hqn : q < n) :
    Subsingleton (((model A n).chainComplex (ModuleCat.of ℚ ℚ)).homology q) := by
  apply ModuleCat.subsingleton_of_isZero
  rw [← HomologicalComplex.exactAt_iff_isZero_homology]
  rw [exactAt_iff_of_quasiIsoAt
    ((model A n).toNormalizedChainComplex (ModuleCat.of ℚ ℚ))]
  apply HomologicalComplex.ExactAt.of_isZero
  rw [IsZero.iff_id_eq_zero]
  apply (model A n).normalizedChainComplex_hom_ext
  intro x hx
  haveI := model_obj_subsingleton A n q hqn
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : q ≠ 0)
  have hx' : x = (model A n).σ (0 : Fin (k + 1))
      (0 : (CategoryTheory.Abelian.DoldKan.Γ.obj (singleComplex A n)) _⦋k⦌) :=
    Subsingleton.elim _ _
  apply (hx ?_).elim
  rw [hx']
  exact (model A n).σ_mem_degenerate (0 : Fin (k + 1))
    (0 : (CategoryTheory.Abelian.DoldKan.Γ.obj (singleComplex A n)) _⦋k⦌)

noncomputable def mooreComplexIso (A : AddCommGrpCat.{0}) (n : ℕ) :
    (AlgebraicTopology.normalizedMooreComplex AddCommGrpCat).obj
      (CategoryTheory.Abelian.DoldKan.Γ.obj (singleComplex A n)) ≅ singleComplex A n :=
  (CategoryTheory.Abelian.DoldKan.equivalence (A := AddCommGrpCat)).counitIso.app _

theorem moore_obj_isZero (A : AddCommGrpCat.{0}) (n k : ℕ) (hk : k ≠ n) :
    IsZero (((normalizedMooreComplex AddCommGrpCat).obj
      (CategoryTheory.Abelian.DoldKan.Γ.obj (singleComplex A n))).X k) :=
  (HomologicalComplex.isZero_single_obj_X (ComplexShape.down ℕ) n A k hk).of_iso
    ((HomologicalComplex.eval AddCommGrpCat (ComplexShape.down ℕ) k).mapIso (mooreComplexIso A n))

/-- In the distinguished degree all simplices of the model are Moore simplices. -/
local instance model_degree_moore_inclusion_isIso (A : AddCommGrpCat.{0}) (n : ℕ) :
    IsIso ((inclusionOfMooreComplexMap
      (CategoryTheory.Abelian.DoldKan.Γ.obj (singleComplex A n))).f n) := by
  rw [inclusionOfMooreComplexMap_f]
  apply (Subobject.isIso_arrow_iff_eq_top _).2
  cases n with
  | zero => rfl
  | succ k =>
    letI : Subsingleton ((CategoryTheory.Abelian.DoldKan.Γ.obj
      (singleComplex A (k + 1))) _⦋k⦌) := model_obj_subsingleton A (k + 1) k (by omega)
    have hz : IsZero ((CategoryTheory.Abelian.DoldKan.Γ.obj
      (singleComplex A (k + 1))) _⦋k⦌) := AddCommGrpCat.isZero_of_subsingleton _
    have hδ (i : Fin (k + 2)) :
        (CategoryTheory.Abelian.DoldKan.Γ.obj (singleComplex A (k + 1))).δ i = 0 :=
      hz.eq_zero_of_tgt _
    simp only [NormalizedMooreComplex.objX_add_one, hδ, kernelSubobject_zero,
      Finset.inf_const, Finset.univ_nonempty]

/-- The canonical coordinate of a model simplex in the distinguished degree. -/
def modelDegreeIso (A : AddCommGrpCat.{0}) (n : ℕ) :
    (CategoryTheory.Abelian.DoldKan.Γ.obj (singleComplex A n)) _⦋n⦌ ≅ A :=
  (asIso ((inclusionOfMooreComplexMap
    (CategoryTheory.Abelian.DoldKan.Γ.obj (singleComplex A n))).f n)).symm ≪≫
    (HomologicalComplex.eval AddCommGrpCat (ComplexShape.down ℕ) n).mapIso
      (mooreComplexIso A n) ≪≫ HomologicalComplex.singleObjXSelf (ComplexShape.down ℕ) n A

/-- Vanishing of one Moore term makes the higher faces jointly injective. -/
theorem eq_of_higher_faces_of_moore_zero (A : SimplicialObject AddCommGrpCat.{0}) (k : ℕ)
    (hz : IsZero (((normalizedMooreComplex AddCommGrpCat).obj A).X (k + 1)))
    (a b : A _⦋k + 1⦌) (hab : ∀ i : Fin (k + 1), A.δ i.succ a = A.δ i.succ b) : a = b := by
  let f : AddCommGrpCat.of ℤ ⟶ A _⦋k + 1⦌ :=
    AddCommGrpCat.ofHom (zmultiplesHom (A _⦋k + 1⦌) (a - b))
  let P := NormalizedMooreComplex.objX A (k + 1)
  have hf : P.Factors f := by
    apply (Subobject.finset_inf_factors f).2
    intro i hi
    apply kernelSubobject_factors
    ext
    change A.δ i.succ ((1 : ℤ) • (a - b)) = 0
    simp [map_zsmul, map_sub, hab i]
  have hfzero : f = 0 := by
    have hzP : IsZero (P : AddCommGrpCat) := hz
    calc
      f = P.factorThru f hf ≫ P.arrow := (P.factorThru_arrow f hf).symm
      _ = 0 := by rw [hzP.eq_zero_of_tgt (P.factorThru f hf), zero_comp]
  exact sub_eq_zero.mp (by simpa [f] using ConcreteCategory.congr_hom hfzero (1 : ℤ))

/-- Outside the distinguished degree a model simplex is determined by its higher faces. -/
theorem model_eq_of_higher_faces (A : AddCommGrpCat.{0}) (n k : ℕ) (hk : k + 1 ≠ n)
    (a b : (model A n) _⦋k + 1⦌)
    (hab : ∀ i : Fin (k + 1), (model A n).δ i.succ a = (model A n).δ i.succ b) : a = b :=
  eq_of_higher_faces_of_moore_zero _ k (moore_obj_isZero A n (k + 1) hk) a b hab

noncomputable def mooreHomologySelfIso (A : AddCommGrpCat.{0}) (n : ℕ) :
    (((AlgebraicTopology.normalizedMooreComplex AddCommGrpCat).obj
      (CategoryTheory.Abelian.DoldKan.Γ.obj (singleComplex A n))).homology n) ≅ A :=
  (HomologicalComplex.homologyFunctor AddCommGrpCat (ComplexShape.down ℕ) n).mapIso
      (mooreComplexIso A n) ≪≫
    HomologicalComplex.singleObjHomologySelfIso (ComplexShape.down ℕ) n A

theorem mooreHomology_subsingleton (A : AddCommGrpCat.{0}) (n q : ℕ) (hq : q ≠ n) :
    Subsingleton (((AlgebraicTopology.normalizedMooreComplex AddCommGrpCat).obj
      (CategoryTheory.Abelian.DoldKan.Γ.obj (singleComplex A n))).homology q) := by
  apply AddCommGrpCat.subsingleton_of_isZero
  exact (HomologicalComplex.isZero_single_obj_homology (ComplexShape.down ℕ) n A q hq).of_iso
    ((HomologicalComplex.homologyFunctor AddCommGrpCat (ComplexShape.down ℕ) q).mapIso
      (mooreComplexIso A n))

end

end Submission.Obl.hs304_odd_em_integral_doldkan_homology_model
