import Mathlib

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-! Nonnegative rational complexes are determined up to chain homotopy by their
graded homology.  We lift homology classes to cycles using projectivity. -/

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Preadditive HomologicalComplex

namespace Submission.Obl.hs304_doldkan_bar_delooping_comparison

/-- The homology of a rational chain complex, viewed as a complex with zero
differential. -/
@[implicit_reducible]
def homologyComplex (K : ChainComplex (ModuleCat.{0} ℚ) ℕ) :
    ChainComplex (ModuleCat.{0} ℚ) ℕ where
  X n := K.homology n
  d _ _ := 0

/-- A choice of cycle representing each homology class. -/
def homologySection (K : ChainComplex (ModuleCat.{0} ℚ) ℕ) (n : ℕ) :
    K.homology n ⟶ K.cycles n :=
  Projective.factorThru (𝟙 _) (K.homologyπ n)

@[reassoc (attr := simp)]
lemma homologySection_π (K : ChainComplex (ModuleCat.{0} ℚ) ℕ) (n : ℕ) :
    homologySection K n ≫ K.homologyπ n = 𝟙 _ :=
  Projective.factorThru_comp _ _

/-- Send the zero-differential homology complex to the original complex by
choosing representatives. -/
def homologyComplexMap (K : ChainComplex (ModuleCat.{0} ℚ) ℕ) : homologyComplex K ⟶ K where
  f n := homologySection K n ≫ K.iCycles n
  comm' i j hij := by
    simp [homologyComplex]

@[reassoc (attr := simp)]
lemma homologyComplexMap_cycles (K : ChainComplex (ModuleCat.{0} ℚ) ℕ) (n : ℕ) :
    cyclesMap (homologyComplexMap K) n =
      (homologyComplex K).iCycles n ≫ homologySection K n := by
  rw [← cancel_mono (K.iCycles n), cyclesMap_i]
  simp [homologyComplexMap, Category.assoc]

lemma homologyComplexMap_quasiIso (K : ChainComplex (ModuleCat.{0} ℚ) ℕ) :
    QuasiIso (homologyComplexMap K) := by
  rw [quasiIso_iff]
  intro n
  rw [quasiIsoAt_iff_isIso_homologyMap]
  let Z := homologyComplex K
  have : IsIso (Z.iCycles n) := Z.isIso_iCycles n _ rfl rfl
  have : IsIso (Z.homologyπ n) := Z.isIso_homologyπ _ n rfl rfl
  have h : Z.homologyπ n ≫ homologyMap (homologyComplexMap K) n = Z.iCycles n := by
    rw [homologyπ_naturality, homologyComplexMap_cycles]
    simp [Category.assoc, Z]
    exact Category.comp_id _
  have h' : homologyMap (homologyComplexMap K) n =
      inv (Z.homologyπ n) ≫ Z.iCycles n := by
    rw [← h]
    simp
  rw [h']
  infer_instance

/-- Every nonnegative rational complex is homotopy equivalent to its homology
with zero differential. -/
def homologyComplexEquiv (K : ChainComplex (ModuleCat.{0} ℚ) ℕ) :
    HomotopyEquiv (homologyComplex K) K :=
  ((ChainComplex.quasiIso_iff_of_projective (homologyComplexMap K)).mp
    (homologyComplexMap_quasiIso K)).choose

/-- Linear equivalences of the homology groups determine a chain homotopy
equivalence of rational complexes. -/
def rationalComplexEquivOfHomology
    (K L : ChainComplex (ModuleCat.{0} ℚ) ℕ)
    (h : ∀ n : ℕ, Nonempty (K.homology n ≃ₗ[ℚ] L.homology n)) :
    HomotopyEquiv K L := by
  let e : homologyComplex K ≅ homologyComplex L :=
    HomologicalComplex.Hom.isoOfComponents (fun n => (h n).some.toModuleIso)
      (by intros; simp [homologyComplex])
  exact (homologyComplexEquiv K).symm.trans
    ((HomotopyEquiv.ofIso e).trans (homologyComplexEquiv L))

end Submission.Obl.hs304_doldkan_bar_delooping_comparison
