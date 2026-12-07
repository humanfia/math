import Submission.ClosedImmersionHigherDirectImage
import Mathlib.Algebra.Homology.GrothendieckAbelian
import Mathlib.Algebra.Homology.Embedding.ExtendHomology
import Mathlib.Algebra.Homology.HomologicalBicomplex
import Mathlib.Algebra.Homology.HomotopyCategory
import Mathlib.Algebra.Homology.HomotopyCategory.SpectralObject
import Mathlib.Algebra.Homology.TotalComplex
import Mathlib.CategoryTheory.Abelian.Injective.Ext
import Mathlib.CategoryTheory.Abelian.RightDerived
import Mathlib.CategoryTheory.Limits.FunctorCategory.Finite
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Zero
import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
import Mathlib.CategoryTheory.Generator.Sheaf
import Mathlib.Topology.Sheaves.Sheafify
import Mathlib.Topology.Sheaves.Stalks

open CategoryTheory AlgebraicGeometry
open CategoryTheory.Limits TopologicalSpace

namespace Submission.HigherDirectImage

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

noncomputable section

universe u v

local instance : ComplexShape.TensorSigns (ComplexShape.up ℕ) where
  ε' := MonoidHom.mk' (fun n : Multiplicative ℕ => (-1 : ℤˣ) ^ n.toAdd)
    (fun p q => by
      change (-1 : ℤˣ) ^ (p.toAdd + q.toAdd) =
        (-1 : ℤˣ) ^ p.toAdd * (-1 : ℤˣ) ^ q.toAdd
      exact pow_add _ _ _)
  rel_add p q r hpq := by
    change p + 1 = q at hpq
    change p + r + 1 = q + r
    omega
  add_rel p q r hpq := by
    change p + 1 = q at hpq
    change r + p + 1 = r + q
    omega
  ε'_succ p q hpq := by
    change p + 1 = q at hpq
    subst q
    change (-1 : ℤˣ) ^ (p + 1) = -((-1 : ℤˣ) ^ p)
    calc
      (-1 : ℤˣ) ^ (p + 1) = (-1 : ℤˣ) ^ p * (-1 : ℤˣ) := by
        exact pow_succ _ _
      _ = -((-1 : ℤˣ) ^ p) := by rw [mul_neg, mul_one]

/-- Colimits of sheaves of abelian groups, given by sheafifying presheaf colimits.  Stated
explicitly so that instance search does not have to rediscover it. -/
instance (priority := high) sheafAddCommGrpHasColimitsOfShape {T : TopCat.{0}}
    {K : Type} [Category.{0} K] :
    HasColimitsOfShape K (TopCat.Sheaf AddCommGrpCat.{0} T) :=
  ⟨fun F => HasColimit.mk
    ⟨Sheaf.sheafifyCocone (colimit.cocone (F ⋙ sheafToPresheaf _ _)),
      Sheaf.isColimitSheafifyCocone _ (colimit.isColimit _)⟩⟩

instance (priority := high) sheafAddCommGrpHasColimitsOfSize {T : TopCat.{0}} :
    HasColimitsOfSize.{0, 0} (TopCat.Sheaf AddCommGrpCat.{0} T) :=
  ⟨fun _ _ => inferInstance⟩

variable {X Y Z : Scheme.{0}}

noncomputable def pushforwardCompIso (h : X ⟶ Y) (g : Y ⟶ Z) :
    TopCat.Sheaf.pushforward AddCommGrpCat.{0} h.base ⋙
        TopCat.Sheaf.pushforward AddCommGrpCat.{0} g.base ≅
      TopCat.Sheaf.pushforward AddCommGrpCat.{0} (h ≫ g).base :=
  Iso.refl _

noncomputable def pushforwardModulesCompIso (h : X ⟶ Y) (g : Y ⟶ Z) :
    Scheme.Modules.pushforward h ⋙ Scheme.Modules.pushforward g ≅
      Scheme.Modules.pushforward (h ≫ g) :=
  Scheme.Modules.pushforwardComp h g

structure LerayResolutionData (h : X ⟶ Y) (g : Y ⟶ Z)
    (F : TopCat.Sheaf AddCommGrpCat.{0} X) where
  sourceResolution : InjectiveResolution F
  termResolution : ∀ n : ℕ,
    InjectiveResolution
      ((TopCat.Sheaf.pushforward AddCommGrpCat.{0} h.base).obj
        (sourceResolution.cocomplex.X n))
  hyperResolution : InjectiveResolution
    (((TopCat.Sheaf.pushforward AddCommGrpCat.{0} h.base).mapHomologicalComplex
      (ComplexShape.up ℕ)).obj sourceResolution.cocomplex)

noncomputable def lerayResolutionData (h : X ⟶ Y) (g : Y ⟶ Z)
    (F : TopCat.Sheaf AddCommGrpCat.{0} X) :
    LerayResolutionData h g F where
  sourceResolution := injectiveResolution F
  termResolution n := injectiveResolution
    ((TopCat.Sheaf.pushforward AddCommGrpCat.{0} h.base).obj
      ((injectiveResolution F).cocomplex.X n))
  hyperResolution := injectiveResolution
    (C := HomologicalComplex (TopCat.Sheaf AddCommGrpCat.{0} Y) (ComplexShape.up ℕ)) _

private lemma quotient_desc_zero
    {C : Type u} [Category.{v} C] [Abelian C] [HasExt C]
    {A B : C} (I : InjectiveResolution A) (J : InjectiveResolution B) :
    (HomotopyCategory.quotient C (ComplexShape.up ℕ)).map
        (InjectiveResolution.desc (0 : A ⟶ B) J I) = 0 := by
  apply (HomotopyCategory.quotient_map_eq_zero_iff _).2
  exact ⟨InjectiveResolution.descHomotopyZero _ (by simp)⟩

private lemma quotient_desc_comp
    {C : Type u} [Category.{v} C] [Abelian C] [HasExt C]
    {A B D : C} (f : A ⟶ B) (g : B ⟶ D)
    (I : InjectiveResolution A) (J : InjectiveResolution B)
    (K : InjectiveResolution D) :
    (HomotopyCategory.quotient C (ComplexShape.up ℕ)).map
          (InjectiveResolution.desc f J I) ≫
        (HomotopyCategory.quotient C (ComplexShape.up ℕ)).map
          (InjectiveResolution.desc g K J) =
      (HomotopyCategory.quotient C (ComplexShape.up ℕ)).map
        (InjectiveResolution.desc (f ≫ g) K I) := by
  rw [← Functor.map_comp]
  exact (HomotopyCategory.eq_of_homotopy _ _
    (InjectiveResolution.descCompHomotopy f g I J K)).symm

noncomputable def LerayResolutionData.firstPushforwardResolution
    {h : X ⟶ Y} {g : Y ⟶ Z}
    {F : TopCat.Sheaf AddCommGrpCat.{0} X}
    (D : LerayResolutionData h g F) :
    CochainComplex
      (HomotopyCategory
        (TopCat.Sheaf AddCommGrpCat.{0} Y)
        (ComplexShape.up ℕ)) ℕ where
  X n := (HomotopyCategory.quotient _ (ComplexShape.up ℕ)).obj
    (D.termResolution n).cocomplex
  d p q := (HomotopyCategory.quotient _ (ComplexShape.up ℕ)).map
    (InjectiveResolution.desc
      ((TopCat.Sheaf.pushforward AddCommGrpCat.{0} h.base).map
        (D.sourceResolution.cocomplex.d p q))
      (D.termResolution q) (D.termResolution p))
  shape p q hpq := by
    rw [D.sourceResolution.cocomplex.shape p q hpq]
    rw [Functor.map_zero]
    exact quotient_desc_zero (D.termResolution p) (D.termResolution q)
  d_comp_d' p q r hpq hqr := by
    rw [quotient_desc_comp]
    rw [← Functor.map_comp]
    rw [D.sourceResolution.cocomplex.d_comp_d p q r]
    rw [Functor.map_zero]
    exact quotient_desc_zero (D.termResolution p) (D.termResolution r)

noncomputable def LerayResolutionData.secondPushforwardResolution
    {h : X ⟶ Y} {g : Y ⟶ Z}
    {F : TopCat.Sheaf AddCommGrpCat.{0} X}
    (D : LerayResolutionData h g F) :
    CochainComplex
      (HomotopyCategory
        (TopCat.Sheaf AddCommGrpCat.{0} Z)
        (ComplexShape.up ℕ)) ℕ :=
  ((TopCat.Sheaf.pushforward AddCommGrpCat.{0} g.base).mapHomotopyCategory
    (ComplexShape.up ℕ)).mapHomologicalComplex (ComplexShape.up ℕ) |>.obj
      D.firstPushforwardResolution

noncomputable def LerayResolutionData.doubleComplex
    {h : X ⟶ Y} {g : Y ⟶ Z}
    {F : TopCat.Sheaf AddCommGrpCat.{0} X}
    (D : LerayResolutionData h g F) :
    HomologicalComplex₂ (TopCat.Sheaf AddCommGrpCat.{0} Z)
      (ComplexShape.up ℕ) (ComplexShape.up ℕ) :=
  (((TopCat.Sheaf.pushforward AddCommGrpCat.{0} g.base).mapHomologicalComplex
    (ComplexShape.up ℕ)).mapHomologicalComplex (ComplexShape.up ℕ)).obj
      D.hyperResolution.cocomplex

noncomputable def LerayResolutionData.total
    {h : X ⟶ Y} {g : Y ⟶ Z}
    {F : TopCat.Sheaf AddCommGrpCat.{0} X}
    (D : LerayResolutionData h g F) :
    CochainComplex (TopCat.Sheaf AddCommGrpCat.{0} Z) ℕ :=
  D.doubleComplex.total (ComplexShape.up ℕ)

def ColumnIndex (p n : ℕ) :=
  { ij : ℕ × ℕ // p ≤ ij.1 ∧ ij.1 + ij.2 = n }

noncomputable abbrev LerayResolutionData.columnObject
    {h : X ⟶ Y} {g : Y ⟶ Z}
    {F : TopCat.Sheaf AddCommGrpCat.{0} X}
    (D : LerayResolutionData h g F) (p n : ℕ) :=
  ∐ fun ij : ColumnIndex p n =>
    (D.doubleComplex.X ij.1.1).X ij.1.2

noncomputable def LerayResolutionData.columnι
    {h : X ⟶ Y} {g : Y ⟶ Z}
    {F : TopCat.Sheaf AddCommGrpCat.{0} X}
    (D : LerayResolutionData h g F) (p n : ℕ) :
    D.columnObject p n ⟶ D.total.X n :=
  Limits.Sigma.desc fun ij =>
    D.doubleComplex.ιTotal (ComplexShape.up ℕ)
      ij.1.1 ij.1.2 n ij.2.2

noncomputable def LerayResolutionData.columnπ
    {h : X ⟶ Y} {g : Y ⟶ Z}
    {F : TopCat.Sheaf AddCommGrpCat.{0} X}
    (D : LerayResolutionData h g F) (p n : ℕ) :
    D.total.X n ⟶ D.columnObject p n :=
  D.doubleComplex.totalDesc fun i j hij =>
    if hi : p ≤ i then
      Limits.Sigma.ι (fun ij : ColumnIndex p n =>
        (D.doubleComplex.X ij.1.1).X ij.1.2) ⟨(i, j), hi, hij⟩
    else 0

set_option backward.isDefEq.respectTransparency false in
theorem LerayResolutionData.columnι_π
    {h : X ⟶ Y} {g : Y ⟶ Z}
    {F : TopCat.Sheaf AddCommGrpCat.{0} X}
    (D : LerayResolutionData h g F) (p n : ℕ) :
    D.columnι p n ≫ D.columnπ p n = 𝟙 _ := by
  apply Limits.Sigma.hom_ext
  rintro ⟨⟨i, j⟩, hi, hij⟩
  dsimp [LerayResolutionData.columnι, LerayResolutionData.columnπ,
    LerayResolutionData.columnObject, ColumnIndex]
  rw [← Category.assoc]
  rw [Limits.Sigma.ι_comp_desc]
  rw [HomologicalComplex₂.ι_totalDesc]
  rw [dif_pos hi]
  simp

noncomputable instance LerayResolutionData.columnι_mono
    {h : X ⟶ Y} {g : Y ⟶ Z}
    {F : TopCat.Sheaf AddCommGrpCat.{0} X}
    (D : LerayResolutionData h g F) (p n : ℕ) : Mono (D.columnι p n) :=
  ⟨fun a b hab => by
    simpa only [Category.assoc, D.columnι_π p n, Category.comp_id] using
      congrArg (fun k => k ≫ D.columnπ p n) hab⟩

noncomputable def LerayResolutionData.columnTransition
    {h : X ⟶ Y} {g : Y ⟶ Z}
    {F : TopCat.Sheaf AddCommGrpCat.{0} X}
    (D : LerayResolutionData h g F) (p n : ℕ) :
    D.columnObject (p + 1) n ⟶ D.columnObject p n :=
  Limits.Sigma.desc fun ij =>
    Limits.Sigma.ι (fun kl : ColumnIndex p n =>
      (D.doubleComplex.X kl.1.1).X kl.1.2)
      ⟨ij.1, le_trans (Nat.le_add_right p 1) ij.2.1, ij.2.2⟩

set_option backward.isDefEq.respectTransparency false in
theorem LerayResolutionData.columnTransition_ι
    {h : X ⟶ Y} {g : Y ⟶ Z}
    {F : TopCat.Sheaf AddCommGrpCat.{0} X}
    (D : LerayResolutionData h g F) (p n : ℕ) :
    D.columnTransition p n ≫ D.columnι p n = D.columnι (p + 1) n := by
  apply Limits.Sigma.hom_ext
  rintro ⟨⟨i, j⟩, hi, hij⟩
  dsimp [LerayResolutionData.columnTransition, LerayResolutionData.columnι,
    LerayResolutionData.columnObject, ColumnIndex]
  simp

noncomputable instance LerayResolutionData.columnTransition_mono
    {h : X ⟶ Y} {g : Y ⟶ Z}
    {F : TopCat.Sheaf AddCommGrpCat.{0} X}
    (D : LerayResolutionData h g F) (p n : ℕ) :
    Mono (D.columnTransition p n) := by
  exact mono_of_mono_fac (D.columnTransition_ι p n)

noncomputable def LerayResolutionData.columnD
    {h : X ⟶ Y} {g : Y ⟶ Z}
    {F : TopCat.Sheaf AddCommGrpCat.{0} X}
    (D : LerayResolutionData h g F) (p n m : ℕ) :
    D.columnObject p n ⟶ D.columnObject p m :=
  D.columnι p n ≫ D.total.d n m ≫ D.columnπ p m

set_option backward.isDefEq.respectTransparency false in
theorem LerayResolutionData.ιTotalOrZero_columnπ_columnι
    {h : X ⟶ Y} {g : Y ⟶ Z}
    {F : TopCat.Sheaf AddCommGrpCat.{0} X}
    (D : LerayResolutionData h g F) (p i j n : ℕ) (hi : p ≤ i) :
    D.doubleComplex.ιTotalOrZero (ComplexShape.up ℕ) i j n ≫
        D.columnπ p n ≫ D.columnι p n =
      D.doubleComplex.ιTotalOrZero (ComplexShape.up ℕ) i j n := by
  dsimp only [LerayResolutionData.total]
  by_cases hij : i + j = n
  · rw [D.doubleComplex.ιTotalOrZero_eq
      (ComplexShape.up ℕ) i j n hij]
    have hπ :
        D.doubleComplex.ιTotal (ComplexShape.up ℕ) i j n hij ≫
            D.columnπ p n =
          Limits.Sigma.ι (fun ij : ColumnIndex p n =>
            (D.doubleComplex.X ij.1.1).X ij.1.2)
            ⟨(i, j), hi, hij⟩ := by
      dsimp [LerayResolutionData.columnπ]
      rw [HomologicalComplex₂.ι_totalDesc, dif_pos hi]
    rw [← Category.assoc, hπ]
    dsimp [LerayResolutionData.columnι]
    rw [Limits.Sigma.ι_comp_desc]
  · rw [D.doubleComplex.ιTotalOrZero_eq_zero
      (ComplexShape.up ℕ) i j n hij]
    simp

set_option backward.isDefEq.respectTransparency false in
theorem LerayResolutionData.columnι_d
    {h : X ⟶ Y} {g : Y ⟶ Z}
    {F : TopCat.Sheaf AddCommGrpCat.{0} X}
    (D : LerayResolutionData h g F) (p n m : ℕ) :
    D.columnD p n m ≫ D.columnι p m =
      D.columnι p n ≫ D.total.d n m := by
  apply Limits.Sigma.hom_ext
  rintro ⟨⟨i, j⟩, hi, hij⟩
  have hι :
      Limits.Sigma.ι (fun ij : ColumnIndex p n =>
          (D.doubleComplex.X ij.1.1).X ij.1.2)
          ⟨(i, j), hi, hij⟩ ≫ D.columnι p n =
        D.doubleComplex.ιTotal (ComplexShape.up ℕ) i j n hij := by
    dsimp [LerayResolutionData.columnι]
    rw [Limits.Sigma.ι_comp_desc]
  have hnexti :
      (ComplexShape.up ℕ).Rel i ((ComplexShape.up ℕ).next i) := by
    rw [ComplexShape.up_Rel, CochainComplex.next]
  have hnextj :
      (ComplexShape.up ℕ).Rel j ((ComplexShape.up ℕ).next j) := by
    rw [ComplexShape.up_Rel, CochainComplex.next]
  have hD₁ :
      D.doubleComplex.ιTotal (ComplexShape.up ℕ) i j n hij ≫
          D.doubleComplex.D₁ (ComplexShape.up ℕ) n m ≫
            D.columnπ p m ≫ D.columnι p m =
        D.doubleComplex.ιTotal (ComplexShape.up ℕ) i j n hij ≫
          D.doubleComplex.D₁ (ComplexShape.up ℕ) n m := by
    rw [← Category.assoc,
      D.doubleComplex.ι_D₁]
    rw [D.doubleComplex.d₁_eq' (ComplexShape.up ℕ) hnexti j m]
    simp only [Category.assoc, Linear.units_smul_comp]
    rw [D.ιTotalOrZero_columnπ_columnι p
      ((ComplexShape.up ℕ).next i) j m
      (by
        rw [CochainComplex.next]
        exact hi.trans (Nat.le_succ i))]
  have hD₂ :
      D.doubleComplex.ιTotal (ComplexShape.up ℕ) i j n hij ≫
          D.doubleComplex.D₂ (ComplexShape.up ℕ) n m ≫
            D.columnπ p m ≫ D.columnι p m =
        D.doubleComplex.ιTotal (ComplexShape.up ℕ) i j n hij ≫
          D.doubleComplex.D₂ (ComplexShape.up ℕ) n m := by
    rw [← Category.assoc,
      D.doubleComplex.ι_D₂]
    rw [D.doubleComplex.d₂_eq' (ComplexShape.up ℕ) i hnextj m]
    simp only [Category.assoc, Linear.units_smul_comp]
    rw [D.ιTotalOrZero_columnπ_columnι p i
      ((ComplexShape.up ℕ).next j) m hi]
  dsimp only [LerayResolutionData.columnD]
  simp only [← Category.assoc, hι, LerayResolutionData.total]
  rw [HomologicalComplex₂.total_d]
  simp only [Preadditive.comp_add, Preadditive.add_comp, Category.assoc]
  rw [hD₁, hD₂]

noncomputable def LerayResolutionData.columnComplex
    {h : X ⟶ Y} {g : Y ⟶ Z}
    {F : TopCat.Sheaf AddCommGrpCat.{0} X}
    (D : LerayResolutionData h g F) (p : ℕ) :
    CochainComplex (TopCat.Sheaf AddCommGrpCat.{0} Z) ℕ where
  X n := D.columnObject p n
  d := D.columnD p
  shape n m hnm := by
    apply (cancel_mono (D.columnι p m)).1
    rw [D.columnι_d]
    rw [D.total.shape n m hnm]
    simp
  d_comp_d' n m k hnm hmk := by
    apply (cancel_mono (D.columnι p k)).1
    rw [Category.assoc, D.columnι_d]
    rw [← Category.assoc, D.columnι_d]
    rw [Category.assoc, D.total.d_comp_d n m k]
    simp

noncomputable def LerayResolutionData.columnInclusion
    {h : X ⟶ Y} {g : Y ⟶ Z}
    {F : TopCat.Sheaf AddCommGrpCat.{0} X}
    (D : LerayResolutionData h g F) (p : ℕ) :
    D.columnComplex p ⟶ D.total where
  f n := D.columnι p n
  comm' n m _ := (D.columnι_d p n m).symm

noncomputable def LerayResolutionData.columnTransitionHom
    {h : X ⟶ Y} {g : Y ⟶ Z}
    {F : TopCat.Sheaf AddCommGrpCat.{0} X}
    (D : LerayResolutionData h g F) (p : ℕ) :
    D.columnComplex (p + 1) ⟶ D.columnComplex p where
  f n := D.columnTransition p n
  comm' n m _ := by
    apply (cancel_mono (D.columnι p m)).1
    change (D.columnTransition p n ≫ D.columnD p n m) ≫
        D.columnι p m =
      (D.columnD (p + 1) n m ≫ D.columnTransition p m) ≫
        D.columnι p m
    calc
      _ = D.columnTransition p n ≫
          (D.columnD p n m ≫ D.columnι p m) :=
        Category.assoc _ _ _
      _ = D.columnTransition p n ≫
          (D.columnι p n ≫ D.total.d n m) :=
        congrArg (fun k => D.columnTransition p n ≫ k)
          (D.columnι_d p n m)
      _ = (D.columnTransition p n ≫ D.columnι p n) ≫
          D.total.d n m :=
        (Category.assoc _ _ _).symm
      _ = D.columnι (p + 1) n ≫ D.total.d n m :=
        congrArg (fun k => k ≫ D.total.d n m)
          (D.columnTransition_ι p n)
      _ = D.columnD (p + 1) n m ≫ D.columnι (p + 1) m :=
        (D.columnι_d (p + 1) n m).symm
      _ = D.columnD (p + 1) n m ≫
          (D.columnTransition p m ≫ D.columnι p m) :=
        congrArg (fun k => D.columnD (p + 1) n m ≫ k)
          (D.columnTransition_ι p m).symm
      _ = (D.columnD (p + 1) n m ≫ D.columnTransition p m) ≫
          D.columnι p m :=
        (Category.assoc _ _ _).symm

noncomputable def LerayResolutionData.columnMapX
    {h : X ⟶ Y} {g : Y ⟶ Z}
    {F : TopCat.Sheaf AddCommGrpCat.{0} X}
    (D : LerayResolutionData h g F)
    (p q : ℕ) (hpq : q ≤ p) (n : ℕ) :
    D.columnObject p n ⟶ D.columnObject q n :=
  Limits.Sigma.desc fun ij =>
    Limits.Sigma.ι (fun kl : ColumnIndex q n =>
      (D.doubleComplex.X kl.1.1).X kl.1.2)
      ⟨ij.1, hpq.trans ij.2.1, ij.2.2⟩

set_option backward.isDefEq.respectTransparency false in
theorem LerayResolutionData.columnMapX_ι
    {h : X ⟶ Y} {g : Y ⟶ Z}
    {F : TopCat.Sheaf AddCommGrpCat.{0} X}
    (D : LerayResolutionData h g F)
    (p q : ℕ) (hpq : q ≤ p) (n : ℕ) :
    D.columnMapX p q hpq n ≫ D.columnι q n =
      D.columnι p n := by
  apply Limits.Sigma.hom_ext
  rintro ⟨⟨i, j⟩, hi, hij⟩
  dsimp [LerayResolutionData.columnMapX, LerayResolutionData.columnι,
    LerayResolutionData.columnObject, ColumnIndex]
  simp

noncomputable def LerayResolutionData.columnMap
    {h : X ⟶ Y} {g : Y ⟶ Z}
    {F : TopCat.Sheaf AddCommGrpCat.{0} X}
    (D : LerayResolutionData h g F)
    (p q : ℕ) (hpq : q ≤ p) :
    D.columnComplex p ⟶ D.columnComplex q where
  f n := D.columnMapX p q hpq n
  comm' n m _ := by
    apply (cancel_mono (D.columnι q m)).1
    change (D.columnMapX p q hpq n ≫ D.columnD q n m) ≫
        D.columnι q m =
      (D.columnD p n m ≫ D.columnMapX p q hpq m) ≫
        D.columnι q m
    calc
      _ = D.columnMapX p q hpq n ≫
          (D.columnD q n m ≫ D.columnι q m) :=
        Category.assoc _ _ _
      _ = D.columnMapX p q hpq n ≫
          (D.columnι q n ≫ D.total.d n m) :=
        congrArg (fun k => D.columnMapX p q hpq n ≫ k)
          (D.columnι_d q n m)
      _ = (D.columnMapX p q hpq n ≫ D.columnι q n) ≫
          D.total.d n m :=
        (Category.assoc _ _ _).symm
      _ = D.columnι p n ≫ D.total.d n m :=
        congrArg (fun k => k ≫ D.total.d n m)
          (D.columnMapX_ι p q hpq n)
      _ = D.columnD p n m ≫ D.columnι p m :=
        (D.columnι_d p n m).symm
      _ = D.columnD p n m ≫
          (D.columnMapX p q hpq m ≫ D.columnι q m) :=
        congrArg (fun k => D.columnD p n m ≫ k)
          (D.columnMapX_ι p q hpq m).symm
      _ = (D.columnD p n m ≫ D.columnMapX p q hpq m) ≫
          D.columnι q m :=
        (Category.assoc _ _ _).symm

noncomputable def LerayResolutionData.columnFiltrationFunctor
    {h : X ⟶ Y} {g : Y ⟶ Z}
    {F : TopCat.Sheaf AddCommGrpCat.{0} X}
    (D : LerayResolutionData h g F) :
    ℕᵒᵖ ⥤ CochainComplex (TopCat.Sheaf AddCommGrpCat.{0} Z) ℕ where
  obj p := D.columnComplex p.unop
  map {p q} φ := D.columnMap p.unop q.unop (leOfHom φ.unop)
  map_id p := by
    apply HomologicalComplex.hom_ext
    intro n
    change D.columnMapX p.unop p.unop (leOfHom (𝟙 p).unop) n =
      𝟙 (D.columnObject p.unop n)
    apply (cancel_mono (D.columnι p.unop n)).1
    rw [D.columnMapX_ι]
    simp
  map_comp {p q r} φ ψ := by
    apply HomologicalComplex.hom_ext
    intro n
    change D.columnMapX p.unop r.unop
        (leOfHom (φ ≫ ψ).unop) n =
      D.columnMapX p.unop q.unop (leOfHom φ.unop) n ≫
        D.columnMapX q.unop r.unop (leOfHom ψ.unop) n
    apply (cancel_mono (D.columnι r.unop n)).1
    rw [D.columnMapX_ι]
    rw [Category.assoc, D.columnMapX_ι, D.columnMapX_ι]

noncomputable def LerayResolutionData.extendedColumnFiltrationFunctor
    {h : X ⟶ Y} {g : Y ⟶ Z}
    {F : TopCat.Sheaf AddCommGrpCat.{0} X}
    (D : LerayResolutionData h g F) :
    ℕᵒᵖ ⥤ CochainComplex (TopCat.Sheaf AddCommGrpCat.{0} Z) ℤ :=
  D.columnFiltrationFunctor ⋙
    ComplexShape.embeddingUpNat.extendFunctor
      (TopCat.Sheaf AddCommGrpCat.{0} Z)

noncomputable def LerayResolutionData.spectralObject
    {h : X ⟶ Y} {g : Y ⟶ Z}
    {F : TopCat.Sheaf AddCommGrpCat.{0} X}
    (D : LerayResolutionData h g F) :
    CategoryTheory.Triangulated.SpectralObject
      (HomotopyCategory (TopCat.Sheaf AddCommGrpCat.{0} Z)
        (ComplexShape.up ℤ)) ℕᵒᵖ :=
  (HomotopyCategory.spectralObjectMappingCone
    (TopCat.Sheaf AddCommGrpCat.{0} Z)).precomp
      D.extendedColumnFiltrationFunctor

section DerivedComposition

variable {C : Type u} [Category.{v} C] [Abelian C]
  [HasInjectiveResolutions C]
variable {D : Type u} [Category.{v} D] [Abelian D]
  [HasInjectiveResolutions D]
variable {E : Type u} [Category.{v} E] [Abelian E]

omit [HasInjectiveResolutions C] [HasInjectiveResolutions D] in
lemma mappedResolutionι_w (A : C ⥤ D) [A.Additive]
    {X : C} (I : InjectiveResolution X) :
    A.map (I.ι.f 0) ≫
      ((A.mapHomologicalComplex (ComplexShape.up ℕ)).obj I.cocomplex).d 0 1 = 0 := by
  change A.map (I.ι.f 0) ≫ A.map (I.cocomplex.d 0 1) = 0
  rw [← A.map_comp, HomologicalComplex.Hom.comm]
  simp

noncomputable def mappedResolutionι (A : C ⥤ D) [A.Additive]
    {X : C} (I : InjectiveResolution X) :
    (CochainComplex.single₀ D).obj (A.obj X) ⟶
      (A.mapHomologicalComplex (ComplexShape.up ℕ)).obj I.cocomplex :=
  (CochainComplex.fromSingle₀Equiv _ _).symm
    ⟨A.map (I.ι.f 0), mappedResolutionι_w A I⟩

omit [HasInjectiveResolutions C] [HasInjectiveResolutions D] in
@[simp]
theorem mappedResolutionι_f_zero (A : C ⥤ D) [A.Additive]
    {X : C} (I : InjectiveResolution X) :
    (mappedResolutionι A I).f 0 = A.map (I.ι.f 0) :=
  CochainComplex.fromSingle₀Equiv_symm_apply_f_zero _ _

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
noncomputable def mappedInjectiveResolutionOfIsZero
    (A : C ⥤ D) [A.Additive] [PreservesFiniteLimits A]
    [A.PreservesInjectiveObjects]
    (X : C) (I : InjectiveResolution X)
    (hpos : ∀ q : ℕ, IsZero ((A.rightDerived (q + 1)).obj X)) :
    InjectiveResolution (A.obj X) where
  cocomplex := (A.mapHomologicalComplex (ComplexShape.up ℕ)).obj I.cocomplex
  injective n := A.injective_obj_of_injective (I.injective n)
  ι := mappedResolutionι A I
  quasiIso := by
    rw [quasiIso_iff]
    intro n
    cases n with
    | zero =>
        rw [CochainComplex.quasiIsoAt₀_iff,
          ShortComplex.quasiIso_iff_of_zeros]
        · have h := (CochainComplex.isIso_liftCycles_iff
              ((A.mapHomologicalComplex (ComplexShape.up ℕ)).obj I.cocomplex)
              (A.map (I.ι.f 0))
              (by
                change A.map (I.ι.f 0) ≫ A.map (I.cocomplex.d 0 1) = 0
                rw [← A.map_comp, HomologicalComplex.Hom.comm]
                simp)).mp
            (inferInstance : IsIso (I.toRightDerivedZero' A))
          dsimp [HomologicalComplex.shortComplexFunctor']
          simpa only [mappedResolutionι_f_zero,
            CochainComplex.single₀ObjXSelf,
            Functor.mapHomologicalComplex_obj_X,
            Functor.mapHomologicalComplex_obj_d] using h
        all_goals
          simp [HomologicalComplex.shortComplexFunctor']
    | succ q =>
        rw [quasiIsoAt_iff_exactAt]
        · rw [HomologicalComplex.exactAt_iff_isZero_homology]
          exact (hpos q).of_iso (I.isoRightDerivedObj A (q + 1)).symm
        · exact CochainComplex.exactAt_succ_single_obj _ _

noncomputable def rightDerivedCompIsoOfIsZero
    (A : C ⥤ D) (B : D ⥤ E)
    [A.Additive] [B.Additive] [PreservesFiniteLimits A]
    [A.PreservesInjectiveObjects]
    (X : C) (hpos : ∀ q : ℕ,
      IsZero ((A.rightDerived (q + 1)).obj X)) (n : ℕ) :
    ((A ⋙ B).rightDerived n).obj X ≅
      (B.rightDerived n).obj (A.obj X) := by
  let I := injectiveResolution X
  let J := mappedInjectiveResolutionOfIsZero A X I hpos
  let e := Functor.mapHomologicalComplexCompIso
    (Iso.refl (A ⋙ B)) (ComplexShape.up ℕ)
  exact I.isoRightDerivedObj (A ⋙ B) n ≪≫
    (HomologicalComplex.homologyFunctor E (ComplexShape.up ℕ) n).mapIso
      (e.symm.app I.cocomplex) ≪≫
    (J.isoRightDerivedObj B n).symm

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
@[reassoc]
lemma rightDerivedCompIsoOfIsZero_hom_naturality
    (A : C ⥤ D) (B : D ⥤ E)
    [A.Additive] [B.Additive] [PreservesFiniteLimits A]
    [A.PreservesInjectiveObjects]
    {X Y : C} (f : X ⟶ Y)
    (hX : ∀ q : ℕ, IsZero ((A.rightDerived (q + 1)).obj X))
    (hY : ∀ q : ℕ, IsZero ((A.rightDerived (q + 1)).obj Y))
    (n : ℕ) :
    ((A ⋙ B).rightDerived n).map f ≫
        (rightDerivedCompIsoOfIsZero A B Y hY n).hom =
      (rightDerivedCompIsoOfIsZero A B X hX n).hom ≫
        (B.rightDerived n).map (A.map f) := by
  let IX := injectiveResolution X
  let IY := injectiveResolution Y
  let JX := mappedInjectiveResolutionOfIsZero A X IX hX
  let JY := mappedInjectiveResolutionOfIsZero A Y IY hY
  let φ := InjectiveResolution.desc f IY IX
  let ψ := (A.mapHomologicalComplex (ComplexShape.up ℕ)).map φ
  let e := Functor.mapHomologicalComplexCompIso
    (Iso.refl (A ⋙ B)) (ComplexShape.up ℕ)
  let eX :
      ((A ⋙ B).mapHomologicalComplex
        (ComplexShape.up ℕ)).obj IX.cocomplex ≅
        (B.mapHomologicalComplex
          (ComplexShape.up ℕ)).obj JX.cocomplex :=
    e.symm.app IX.cocomplex
  let eY :
      ((A ⋙ B).mapHomologicalComplex
        (ComplexShape.up ℕ)).obj IY.cocomplex ≅
        (B.mapHomologicalComplex
          (ComplexShape.up ℕ)).obj JY.cocomplex :=
    e.symm.app IY.cocomplex
  have hφ : IX.ι.f 0 ≫ φ.f 0 = f ≫ IY.ι.f 0 :=
    InjectiveResolution.desc_commutes_zero f IY IX
  have hψ : JX.ι.f 0 ≫ ψ.f 0 = A.map f ≫ JY.ι.f 0 := by
    have hψ' : A.map (IX.ι.f 0) ≫ A.map (φ.f 0) =
        A.map f ≫ A.map (IY.ι.f 0) := by
      rw [← A.map_comp, hφ, A.map_comp]
    simpa only [JX, JY, ψ, mappedInjectiveResolutionOfIsZero,
      mappedResolutionι_f_zero, Functor.mapHomologicalComplex_map_f] using hψ'
  change ((A ⋙ B).rightDerived n).map f ≫
      (IY.isoRightDerivedObj (A ⋙ B) n ≪≫
          (HomologicalComplex.homologyFunctor E
            (ComplexShape.up ℕ) n).mapIso eY ≪≫
          (JY.isoRightDerivedObj B n).symm).hom =
      (IX.isoRightDerivedObj (A ⋙ B) n ≪≫
          (HomologicalComplex.homologyFunctor E
            (ComplexShape.up ℕ) n).mapIso eX ≪≫
          (JX.isoRightDerivedObj B n).symm).hom ≫
        (B.rightDerived n).map (A.map f)
  simp only [Iso.trans_hom, Functor.mapIso_hom, Category.assoc]
  rw [InjectiveResolution.isoRightDerivedObj_hom_naturality_assoc
    f IX IY φ hφ (A ⋙ B) n]
  rw [cancel_epi]
  rw [Iso.symm_hom, Iso.symm_hom]
  have hinv :
      (JX.isoRightDerivedObj B n).inv ≫
          (B.rightDerived n).map (A.map f) =
        (HomologicalComplex.homologyFunctor E
          (ComplexShape.up ℕ) n).map
            ((B.mapHomologicalComplex (ComplexShape.up ℕ)).map ψ) ≫
          (JY.isoRightDerivedObj B n).inv :=
    InjectiveResolution.isoRightDerivedObj_inv_naturality
      (A.map f) JX JY ψ hψ B n
  rw [hinv]
  have he :
      ((A ⋙ B).mapHomologicalComplex
          (ComplexShape.up ℕ)).map φ ≫ eY.hom =
        eX.hom ≫
          (B.mapHomologicalComplex (ComplexShape.up ℕ)).map ψ := by
    dsimp only [eX, eY, ψ, JX, JY,
      mappedInjectiveResolutionOfIsZero]
    exact e.symm.hom.naturality φ
  have hhe := congrArg
    (HomologicalComplex.homologyFunctor E
      (ComplexShape.up ℕ) n).map he
  have hhe' := congrArg
    (fun k => k ≫ (JY.isoRightDerivedObj B n).inv) hhe
  simpa only [Functor.map_comp, Category.assoc] using hhe'

end DerivedComposition

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
noncomputable def presheafStalkPullbackNatIso
    {S T : TopCat.{0}} (f : S ⟶ T) (x : S) :
    TopCat.Presheaf.stalkFunctor AddCommGrpCat.{0} (f x) ≅
      TopCat.Presheaf.pullback AddCommGrpCat.{0} f ⋙
        TopCat.Presheaf.stalkFunctor AddCommGrpCat.{0} x :=
  NatIso.ofComponents
    (fun F => TopCat.Presheaf.stalkPullbackIso AddCommGrpCat.{0} f F x)
    (fun {F G} α => by
      change (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{0} (f x)).map α ≫
          TopCat.Presheaf.stalkPullbackHom AddCommGrpCat.{0} f G x =
        TopCat.Presheaf.stalkPullbackHom AddCommGrpCat.{0} f F x ≫
          (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{0} x).map
            ((TopCat.Presheaf.pullback AddCommGrpCat.{0} f).map α)
      apply F.stalk_hom_ext
      intro U hU
      calc
        F.germ U (f x) hU ≫
              (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{0} (f x)).map α ≫
                TopCat.Presheaf.stalkPullbackHom AddCommGrpCat.{0} f G x =
            α.app (.op U) ≫ G.germ U (f x) hU ≫
              TopCat.Presheaf.stalkPullbackHom AddCommGrpCat.{0} f G x := by
                simpa only [← Category.assoc] using congrArg
                  (fun k => k ≫ TopCat.Presheaf.stalkPullbackHom
                    AddCommGrpCat.{0} f G x)
                  (TopCat.Presheaf.stalkFunctor_map_germ U (f x) hU α)
        _ = α.app (.op U) ≫
              ((TopCat.Presheaf.pullbackPushforwardAdjunction
                AddCommGrpCat.{0} f).unit.app G).app (.op U) ≫
                ((TopCat.Presheaf.pullback AddCommGrpCat.{0} f).obj G).germ
                  ((TopologicalSpace.Opens.map f).obj U) x hU := by
              rw [TopCat.Presheaf.germ_stalkPullbackHom]
        _ = ((TopCat.Presheaf.pullbackPushforwardAdjunction
                AddCommGrpCat.{0} f).unit.app F).app (.op U) ≫
              ((TopCat.Presheaf.pullback AddCommGrpCat.{0} f).map α).app
                (.op ((TopologicalSpace.Opens.map f).obj U)) ≫
                ((TopCat.Presheaf.pullback AddCommGrpCat.{0} f).obj G).germ
                  ((TopologicalSpace.Opens.map f).obj U) x hU := by
              have hunit := congrArg (fun k => k.app (.op U))
                ((TopCat.Presheaf.pullbackPushforwardAdjunction
                  AddCommGrpCat.{0} f).unit.naturality α)
              change α.app (.op U) ≫
                    ((TopCat.Presheaf.pullbackPushforwardAdjunction
                      AddCommGrpCat.{0} f).unit.app G).app (.op U) =
                  ((TopCat.Presheaf.pullbackPushforwardAdjunction
                    AddCommGrpCat.{0} f).unit.app F).app (.op U) ≫
                    ((TopCat.Presheaf.pullback AddCommGrpCat.{0} f).map α).app
                      (.op ((TopologicalSpace.Opens.map f).obj U)) at hunit
              simpa only [← Category.assoc] using congrArg
                (fun k => k ≫
                  ((TopCat.Presheaf.pullback AddCommGrpCat.{0} f).obj G).germ
                    ((TopologicalSpace.Opens.map f).obj U) x hU) hunit
        _ = F.germ U (f x) hU ≫
              TopCat.Presheaf.stalkPullbackHom AddCommGrpCat.{0} f F x ≫
                (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{0} x).map
                  ((TopCat.Presheaf.pullback AddCommGrpCat.{0} f).map α) := by
              rw [← TopCat.Presheaf.stalkFunctor_map_germ]
              rw [← TopCat.Presheaf.germ_stalkPullbackHom_assoc])

noncomputable def sheafificationStalkNatIso
    (S : TopCat.{0}) (x : S) :
    TopCat.Presheaf.stalkFunctor AddCommGrpCat.{0} x ≅
      presheafToSheaf (Opens.grothendieckTopology S) AddCommGrpCat.{0} ⋙
        sheafToPresheaf (Opens.grothendieckTopology S) AddCommGrpCat.{0} ⋙
          TopCat.Presheaf.stalkFunctor AddCommGrpCat.{0} x :=
  NatIso.ofComponents
    (fun F => by
      exact @asIso _ _ _ _
        ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{0} x).map
          (CategoryTheory.toSheafify (Opens.grothendieckTopology S) F))
        (TopCat.Presheaf.stalkFunctor_map_unit_toSheafify_isIso
          x AddCommGrpCat.{0} F))
    (fun {F G} α => by
      change (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{0} x).map α ≫
          (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{0} x).map
            (CategoryTheory.toSheafify (Opens.grothendieckTopology S) G) =
        (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{0} x).map
            (CategoryTheory.toSheafify (Opens.grothendieckTopology S) F) ≫
          (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{0} x).map
            ((presheafToSheaf (Opens.grothendieckTopology S) AddCommGrpCat.{0} ⋙
              sheafToPresheaf (Opens.grothendieckTopology S)
                AddCommGrpCat.{0}).map α)
      rw [← Functor.map_comp, ← Functor.map_comp]
      exact congrArg
        (fun k => (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{0} x).map k)
        ((sheafificationAdjunction (Opens.grothendieckTopology S)
          AddCommGrpCat.{0}).unit.naturality α))

noncomputable def sheafStalkPullbackNatIso
    {S T : TopCat.{0}} (f : S ⟶ T) (x : S) :
    TopCat.Sheaf.forget AddCommGrpCat.{0} T ⋙
        TopCat.Presheaf.stalkFunctor AddCommGrpCat.{0} (f x) ≅
      TopCat.Sheaf.pullback AddCommGrpCat.{0} f ⋙
        TopCat.Sheaf.forget AddCommGrpCat.{0} S ⋙
          TopCat.Presheaf.stalkFunctor AddCommGrpCat.{0} x :=
  Functor.isoWhiskerLeft (TopCat.Sheaf.forget AddCommGrpCat.{0} T)
      (presheafStalkPullbackNatIso f x) ≪≫
    Functor.isoWhiskerLeft
        (TopCat.Sheaf.forget AddCommGrpCat.{0} T ⋙
          TopCat.Presheaf.pullback AddCommGrpCat.{0} f)
        (sheafificationStalkNatIso S x) ≪≫
    (Functor.isoWhiskerRight (TopCat.Sheaf.pullbackIso AddCommGrpCat.{0} f)
      (TopCat.Sheaf.forget AddCommGrpCat.{0} S ⋙
        TopCat.Presheaf.stalkFunctor AddCommGrpCat.{0} x)).symm

theorem sheafPullback_preservesMonomorphisms
    {S T : TopCat.{0}} (f : S ⟶ T) :
    (TopCat.Sheaf.pullback AddCommGrpCat.{0} f).PreservesMonomorphisms := by
  constructor
  intro F G α hα
  apply (TopCat.Presheaf.mono_iff_stalk_mono
    ((TopCat.Sheaf.pullback AddCommGrpCat.{0} f).map α)).2
  intro x
  let e := sheafStalkPullbackNatIso f x
  haveI : Mono
      ((TopCat.Sheaf.forget AddCommGrpCat.{0} T ⋙
        TopCat.Presheaf.stalkFunctor AddCommGrpCat.{0} (f x)).map α) :=
    TopCat.Presheaf.stalk_mono_of_mono α (f x)
  have hmap :
      (TopCat.Sheaf.pullback AddCommGrpCat.{0} f ⋙
          TopCat.Sheaf.forget AddCommGrpCat.{0} S ⋙
            TopCat.Presheaf.stalkFunctor AddCommGrpCat.{0} x).map α =
        (e.app F).inv ≫
          (TopCat.Sheaf.forget AddCommGrpCat.{0} T ⋙
            TopCat.Presheaf.stalkFunctor AddCommGrpCat.{0} (f x)).map α ≫
              (e.app G).hom := by
    rw [← cancel_epi (e.app F).hom]
    change e.hom.app F ≫
          (TopCat.Sheaf.pullback AddCommGrpCat.{0} f ⋙
            TopCat.Sheaf.forget AddCommGrpCat.{0} S ⋙
              TopCat.Presheaf.stalkFunctor AddCommGrpCat.{0} x).map α =
        e.hom.app F ≫ e.inv.app F ≫
          (TopCat.Sheaf.forget AddCommGrpCat.{0} T ⋙
            TopCat.Presheaf.stalkFunctor AddCommGrpCat.{0} (f x)).map α ≫
              e.hom.app G
    rw [← e.hom.naturality α]
    simp only [← Category.assoc, e.hom_inv_id_app, Category.id_comp]
  change Mono
    ((TopCat.Sheaf.pullback AddCommGrpCat.{0} f ⋙
      TopCat.Sheaf.forget AddCommGrpCat.{0} S ⋙
        TopCat.Presheaf.stalkFunctor AddCommGrpCat.{0} x).map α)
  rw [hmap]
  infer_instance

theorem sheafPushforward_preservesInjectiveObjects
    {S T : TopCat.{0}} (f : S ⟶ T) :
    (TopCat.Sheaf.pushforward AddCommGrpCat.{0} f).PreservesInjectiveObjects := by
  letI : (TopCat.Sheaf.pullback AddCommGrpCat.{0} f).PreservesMonomorphisms :=
    sheafPullback_preservesMonomorphisms f
  exact
    { injective_obj := fun h =>
      (TopCat.Sheaf.pullbackPushforwardAdjunction
          AddCommGrpCat.{0} f).map_injective _ h }

noncomputable abbrev freeRepresentableSheafFunctor (S : TopCat.{0}) :
    Opens S ⥤ Sheaf (Opens.grothendieckTopology S) AddCommGrpCat.{0} :=
  yoneda ⋙
    (Functor.whiskeringRight (Opens S)ᵒᵖ Type AddCommGrpCat.{0}).obj
      AddCommGrpCat.free ⋙
    presheafToSheaf (Opens.grothendieckTopology S) AddCommGrpCat.{0}

noncomputable def freeRepresentableSheafMap
    (S : TopCat.{0}) {U V : Opens S} (k : U ⟶ V) :
    (freeRepresentableSheafFunctor S).obj U ⟶
      (freeRepresentableSheafFunctor S).obj V :=
  (freeRepresentableSheafFunctor S).map k

noncomputable def freeRepresentableAdjunctionAddEquiv
    (S : TopCat.{0}) (U : Opens S)
    (F : Sheaf (Opens.grothendieckTopology S) AddCommGrpCat.{0}) :
    ((freeRepresentableSheafFunctor S).obj U ⟶ F) ≃+
      ((((Functor.whiskeringRight (Opens S)ᵒᵖ Type AddCommGrpCat.{0}).obj
        AddCommGrpCat.free).obj (yoneda.obj U)) ⟶ F.obj) := by
  change (((presheafToSheaf (Opens.grothendieckTopology S)
      AddCommGrpCat.{0}).obj
        (((Functor.whiskeringRight (Opens S)ᵒᵖ Type AddCommGrpCat.{0}).obj
          AddCommGrpCat.free).obj (yoneda.obj U))) ⟶ F) ≃+
    ((((Functor.whiskeringRight (Opens S)ᵒᵖ Type AddCommGrpCat.{0}).obj
      AddCommGrpCat.free).obj (yoneda.obj U)) ⟶
        (sheafToPresheaf (Opens.grothendieckTopology S)
          AddCommGrpCat.{0}).obj F)
  exact (sheafificationAdjunction (Opens.grothendieckTopology S)
    AddCommGrpCat.{0}).homAddEquiv _ F

lemma freeRepresentableAdjunctionAddEquiv_precomp
    (S : TopCat.{0}) {U V : Opens S} (k : U ⟶ V)
    (F : Sheaf (Opens.grothendieckTopology S) AddCommGrpCat.{0})
    (a : (freeRepresentableSheafFunctor S).obj V ⟶ F) :
    freeRepresentableAdjunctionAddEquiv S U F
        (freeRepresentableSheafMap S k ≫ a) =
      ((Functor.whiskeringRight (Opens S)ᵒᵖ Type AddCommGrpCat.{0}).obj
          AddCommGrpCat.free).map (yoneda.map k) ≫
        freeRepresentableAdjunctionAddEquiv S V F a := by
  dsimp only [freeRepresentableSheafMap]
  change (sheafificationAdjunction (Opens.grothendieckTopology S)
      AddCommGrpCat.{0}).homAddEquiv _ F
        ((presheafToSheaf (Opens.grothendieckTopology S)
          AddCommGrpCat.{0}).map
            (((Functor.whiskeringRight (Opens S)ᵒᵖ Type
              AddCommGrpCat.{0}).obj AddCommGrpCat.free).map
                (yoneda.map k)) ≫ a) =
    ((Functor.whiskeringRight (Opens S)ᵒᵖ Type AddCommGrpCat.{0}).obj
        AddCommGrpCat.free).map (yoneda.map k) ≫
      (sheafificationAdjunction (Opens.grothendieckTopology S)
        AddCommGrpCat.{0}).homAddEquiv _ F a
  exact (sheafificationAdjunction (Opens.grothendieckTopology S)
    AddCommGrpCat.{0}).homEquiv_naturality_left _ _

noncomputable def freeRepresentableSectionsAddEquiv
    (S : TopCat.{0}) (U : Opens S)
    (F : Sheaf (Opens.grothendieckTopology S) AddCommGrpCat.{0}) :
    ((freeRepresentableSheafFunctor S).obj U ⟶ F) ≃+
      F.obj.obj (.op U) := by
  let e₁ := freeRepresentableAdjunctionAddEquiv S U F
  let e₂ := ((AddCommGrpCat.adj.whiskerRight (Opens S)ᵒᵖ).homEquiv
    (yoneda.obj U) F.obj).trans CategoryTheory.yonedaEquiv
  exact e₁.trans
    { toEquiv := e₂
      map_add' := by intros; rfl }

lemma freeRepresentableSectionsAddEquiv_apply
    (S : TopCat.{0}) (U : Opens S)
    (F : Sheaf (Opens.grothendieckTopology S) AddCommGrpCat.{0})
    (a : (freeRepresentableSheafFunctor S).obj U ⟶ F) :
    freeRepresentableSectionsAddEquiv S U F a =
      CategoryTheory.yonedaEquiv
        ((AddCommGrpCat.adj.whiskerRight (Opens S)ᵒᵖ).homEquiv
          (yoneda.obj U) F.obj
            (freeRepresentableAdjunctionAddEquiv S U F a)) :=
  rfl

lemma freeRepresentableSectionsAddEquiv_comp
    (S : TopCat.{0}) (U : Opens S)
    {F G : Sheaf (Opens.grothendieckTopology S) AddCommGrpCat.{0}}
    (a : (freeRepresentableSheafFunctor S).obj U ⟶ F) (g : F ⟶ G) :
    freeRepresentableSectionsAddEquiv S U G (a ≫ g) =
      g.hom.app (.op U) (freeRepresentableSectionsAddEquiv S U F a) := by
  rfl

lemma freeRepresentableSectionsAddEquiv_precomp
    (S : TopCat.{0}) {U V : Opens S} (k : U ⟶ V)
    (F : Sheaf (Opens.grothendieckTopology S) AddCommGrpCat.{0})
    (a : (freeRepresentableSheafFunctor S).obj V ⟶ F) :
    freeRepresentableSectionsAddEquiv S U F
        (freeRepresentableSheafMap S k ≫ a) =
      F.obj.map k.op (freeRepresentableSectionsAddEquiv S V F a) := by
  rw [freeRepresentableSectionsAddEquiv_apply,
    freeRepresentableSectionsAddEquiv_apply]
  rw [freeRepresentableAdjunctionAddEquiv_precomp]
  rw [(AddCommGrpCat.adj.whiskerRight
    (Opens S)ᵒᵖ).homEquiv_naturality_left]
  exact (CategoryTheory.yonedaEquiv_naturality _ _).symm

noncomputable def sectionsComplex (S : TopCat.{0}) (U : Opens S)
    (K : CochainComplex
      (Sheaf (Opens.grothendieckTopology S) AddCommGrpCat.{0}) ℤ) :
    CochainComplex AddCommGrpCat.{0} ℤ where
  X n := (K.X n).obj.obj (.op U)
  d n m := (K.d n m).hom.app (.op U)
  shape n m h := by rw [K.shape n m h]; rfl
  d_comp_d' i j k hij hjk := by
    rw [← NatTrans.comp_app, ← ObjectProperty.FullSubcategory.comp_hom,
      K.d_comp_d i j k]
    rfl

noncomputable def sectionsComplexRestriction
    (S : TopCat.{0}) {U V : Opens S} (k : U ⟶ V)
    (K : CochainComplex
      (Sheaf (Opens.grothendieckTopology S) AddCommGrpCat.{0}) ℤ) :
    sectionsComplex S V K ⟶ sectionsComplex S U K where
  f n := (K.X n).obj.map k.op
  comm' n m _ := (K.d n m).hom.naturality k.op

noncomputable def sectionsComplexMap
    (S : TopCat.{0}) (U : Opens S)
    {K L : CochainComplex
      (Sheaf (Opens.grothendieckTopology S) AddCommGrpCat.{0}) ℤ}
    (g : K ⟶ L) :
    sectionsComplex S U K ⟶ sectionsComplex S U L where
  f n := (g.f n).hom.app (.op U)
  comm' n m _ := by
    exact congrArg (fun k => k.hom.app (.op U)) (g.comm n m)

noncomputable def homComplexPrecomp
    {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C]
    {A B : C} (g : A ⟶ B) (K : CochainComplex C ℤ) :
    CochainComplex.HomComplex
        ((CochainComplex.singleFunctor C 0).obj B) K ⟶
      CochainComplex.HomComplex
        ((CochainComplex.singleFunctor C 0).obj A) K where
  f n := AddCommGrpCat.ofHom
    { toFun := fun z =>
        (CochainComplex.HomComplex.Cochain.ofHom
          ((CochainComplex.singleFunctor C 0).map g)).comp z (zero_add n)
      map_zero' := by simp
      map_add' := by intros; simp }
  comm' n m _ := by
    ext z
    exact CochainComplex.HomComplex.δ_ofHom_comp
      ((CochainComplex.singleFunctor C 0).map g) z m

noncomputable def homComplexCocyclePrecomp
    {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C]
    {A B : C} (g : A ⟶ B) (K : CochainComplex C ℤ) (n : ℤ) :
    CochainComplex.HomComplex.Cocycle
        ((CochainComplex.singleFunctor C 0).obj B) K n →+
      CochainComplex.HomComplex.Cocycle
        ((CochainComplex.singleFunctor C 0).obj A) K n where
  toFun z := z.precomp ((CochainComplex.singleFunctor C 0).map g)
  map_zero' := by
    ext p q hpq
    simp [CochainComplex.HomComplex.Cocycle.precomp]
  map_add' x y := by
    ext p q hpq
    simp [CochainComplex.HomComplex.Cocycle.precomp]

noncomputable abbrev homComplexPrecompShortComplex
    {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C]
    {A B : C} (g : A ⟶ B) (K : CochainComplex C ℤ) (n : ℤ) :
    ((CochainComplex.HomComplex
      ((CochainComplex.singleFunctor C 0).obj B) K).sc n) ⟶
      ((CochainComplex.HomComplex
        ((CochainComplex.singleFunctor C 0).obj A) K).sc n) :=
  (HomologicalComplex.shortComplexFunctor
    AddCommGrpCat (ComplexShape.up ℤ) n).map (homComplexPrecomp g K)

lemma homComplexPrecomp_cyclesMap'
    {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C]
    {A B : C} (g : A ⟶ B) (K : CochainComplex C ℤ) (n : ℤ) :
    ShortComplex.cyclesMap' (homComplexPrecompShortComplex g K n)
        (CochainComplex.HomComplex.leftHomologyData
          ((CochainComplex.singleFunctor C 0).obj B) K n)
        (CochainComplex.HomComplex.leftHomologyData
          ((CochainComplex.singleFunctor C 0).obj A) K n) =
      AddCommGrpCat.ofHom (homComplexCocyclePrecomp g K n) := by
  apply (cancel_mono
    (CochainComplex.HomComplex.leftHomologyData
      ((CochainComplex.singleFunctor C 0).obj A) K n).i).1
  rw [ShortComplex.cyclesMap'_i]
  ext z
  rfl

lemma homComplex_homologyAddEquiv_symm_mk
    {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C]
    (K L : CochainComplex C ℤ) (n : ℤ)
    (z : CochainComplex.HomComplex.Cocycle K L n) :
    (CochainComplex.HomComplex.homologyAddEquiv K L n).symm
        (CochainComplex.HomComplex.CohomologyClass.mk z) =
      (((CochainComplex.HomComplex.leftHomologyData K L n).cyclesIso.inv ≫
          ((CochainComplex.HomComplex K L).sc n).homologyπ).hom z) := by
  apply (CochainComplex.HomComplex.homologyAddEquiv K L n).injective
  rw [AddEquiv.apply_symm_apply]
  let h := CochainComplex.HomComplex.leftHomologyData K L n
  have hcomp :
      h.cyclesIso.inv ≫ ((CochainComplex.HomComplex K L).sc n).homologyπ ≫
          h.homologyIso.hom =
        h.π := by
    rw [ShortComplex.LeftHomologyData.homologyπ_comp_homologyIso_hom,
      Iso.inv_hom_id_assoc]
  have hz := (ConcreteCategory.congr_hom hcomp z).symm
  change CochainComplex.HomComplex.CohomologyClass.mk z =
    ((CochainComplex.HomComplex.leftHomologyData K L n).homologyIso.hom).hom
      (((CochainComplex.HomComplex K L).sc n).homologyπ.hom
        ((CochainComplex.HomComplex.leftHomologyData K L n).cyclesIso.inv.hom z)) at hz
  exact hz

lemma homComplex_homologyMap_precomp_mk
    {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C]
    {A B : C} (g : A ⟶ B) (K : CochainComplex C ℤ) (n : ℤ)
    (z : CochainComplex.HomComplex.Cocycle
      ((CochainComplex.singleFunctor C 0).obj B) K n) :
    (CochainComplex.HomComplex.homologyAddEquiv
      ((CochainComplex.singleFunctor C 0).obj A) K n)
        ((HomologicalComplex.homologyMap (homComplexPrecomp g K) n).hom
          ((CochainComplex.HomComplex.homologyAddEquiv
            ((CochainComplex.singleFunctor C 0).obj B) K n).symm
              (CochainComplex.HomComplex.CohomologyClass.mk z))) =
      CochainComplex.HomComplex.CohomologyClass.mk
        (homComplexCocyclePrecomp g K n z) := by
  let LB := (CochainComplex.singleFunctor C 0).obj B
  let LA := (CochainComplex.singleFunctor C 0).obj A
  let hB := CochainComplex.HomComplex.leftHomologyData LB K n
  let hA := CochainComplex.HomComplex.leftHomologyData LA K n
  let ψ := homComplexPrecompShortComplex g K n
  have hcycles :
      ShortComplex.cyclesMap' ψ hB hA =
        AddCommGrpCat.ofHom (homComplexCocyclePrecomp g K n) := by
    exact homComplexPrecomp_cyclesMap' g K n
  have hclass :
      (ShortComplex.leftHomologyMap' ψ hB hA).hom
          (CochainComplex.HomComplex.CohomologyClass.mk z) =
        CochainComplex.HomComplex.CohomologyClass.mk
          (homComplexCocyclePrecomp g K n z) := by
    have hz := ConcreteCategory.congr_hom
      (ShortComplex.leftHomologyπ_naturality' ψ hB hA) z
    rw [hcycles] at hz
    exact hz
  have hnat :=
    (ShortComplex.LeftHomologyData.leftHomologyIso_hom_naturality
      ψ hB hA).symm
  have hz := ConcreteCategory.congr_hom hnat
    ((CochainComplex.HomComplex.homologyAddEquiv LB K n).symm
      (CochainComplex.HomComplex.CohomologyClass.mk z))
  change
    (CochainComplex.HomComplex.homologyAddEquiv LA K n)
        ((HomologicalComplex.homologyMap (homComplexPrecomp g K) n).hom
          ((CochainComplex.HomComplex.homologyAddEquiv LB K n).symm
            (CochainComplex.HomComplex.CohomologyClass.mk z))) =
      _ at hz
  simp only [AddCommGrpCat.hom_comp, AddMonoidHom.comp_apply] at hz
  have he := (CochainComplex.HomComplex.homologyAddEquiv LB K n).apply_symm_apply
    (CochainComplex.HomComplex.CohomologyClass.mk z)
  change hB.homologyIso.hom.hom
      ((CochainComplex.HomComplex.homologyAddEquiv LB K n).symm
        (CochainComplex.HomComplex.CohomologyClass.mk z)) =
    CochainComplex.HomComplex.CohomologyClass.mk z at he
  rw [he, hclass] at hz
  exact hz

noncomputable def homComplexPostcomp
    {C : Type u} [Category.{v} C] [Preadditive C]
    (L : CochainComplex C ℤ) {K K' : CochainComplex C ℤ}
    (g : K ⟶ K') :
    CochainComplex.HomComplex L K ⟶
      CochainComplex.HomComplex L K' where
  f n := AddCommGrpCat.ofHom
    { toFun := fun z =>
        z.comp (CochainComplex.HomComplex.Cochain.ofHom g) (add_zero n)
      map_zero' := by simp
      map_add' := by intros; simp }
  comm' n m _ := by
    ext z
    exact CochainComplex.HomComplex.δ_comp_ofHom z g m

noncomputable def homComplexCocyclePostcomp
    {C : Type u} [Category.{v} C] [Preadditive C]
    (L : CochainComplex C ℤ) {K K' : CochainComplex C ℤ}
    (g : K ⟶ K') (n : ℤ) :
    CochainComplex.HomComplex.Cocycle L K n →+
      CochainComplex.HomComplex.Cocycle L K' n where
  toFun z := z.postcomp g
  map_zero' := by
    apply CochainComplex.HomComplex.Cocycle.ext
    simp
  map_add' x y := by
    apply CochainComplex.HomComplex.Cocycle.ext
    simp

noncomputable def homComplexPostcompShortComplex
    {C : Type u} [Category.{v} C] [Preadditive C]
    (L : CochainComplex C ℤ) {K K' : CochainComplex C ℤ}
    (g : K ⟶ K') (n : ℤ) :
    (CochainComplex.HomComplex L K).sc n ⟶
      (CochainComplex.HomComplex L K').sc n :=
  (HomologicalComplex.shortComplexFunctor
    AddCommGrpCat (ComplexShape.up ℤ) n).map
      (homComplexPostcomp L g)

lemma homComplexPostcomp_cyclesMap'
    {C : Type u} [Category.{v} C] [Preadditive C]
    (L : CochainComplex C ℤ) {K K' : CochainComplex C ℤ}
    (g : K ⟶ K') (n : ℤ) :
    ShortComplex.cyclesMap' (homComplexPostcompShortComplex L g n)
        (CochainComplex.HomComplex.leftHomologyData L K n)
        (CochainComplex.HomComplex.leftHomologyData L K' n) =
      AddCommGrpCat.ofHom (homComplexCocyclePostcomp L g n) := by
  apply (cancel_mono
    (CochainComplex.HomComplex.leftHomologyData L K' n).i).1
  rw [ShortComplex.cyclesMap'_i]
  ext z
  rfl

lemma homComplex_homologyMap_postcomp_mk
    {C : Type u} [Category.{v} C] [Preadditive C]
    (L : CochainComplex C ℤ) {K K' : CochainComplex C ℤ}
    (g : K ⟶ K') (n : ℤ)
    (z : CochainComplex.HomComplex.Cocycle L K n) :
    (CochainComplex.HomComplex.homologyAddEquiv L K' n)
        ((HomologicalComplex.homologyMap
          (homComplexPostcomp L g) n).hom
            ((CochainComplex.HomComplex.homologyAddEquiv
              L K n).symm
                (CochainComplex.HomComplex.CohomologyClass.mk z))) =
      CochainComplex.HomComplex.CohomologyClass.mk
        (homComplexCocyclePostcomp L g n z) := by
  let hK := CochainComplex.HomComplex.leftHomologyData L K n
  let hK' := CochainComplex.HomComplex.leftHomologyData L K' n
  let ψ := homComplexPostcompShortComplex L g n
  have hcycles :
      ShortComplex.cyclesMap' ψ hK hK' =
        AddCommGrpCat.ofHom (homComplexCocyclePostcomp L g n) := by
    exact homComplexPostcomp_cyclesMap' L g n
  have hclass :
      (ShortComplex.leftHomologyMap' ψ hK hK').hom
          (CochainComplex.HomComplex.CohomologyClass.mk z) =
        CochainComplex.HomComplex.CohomologyClass.mk
          (homComplexCocyclePostcomp L g n z) := by
    have hz := ConcreteCategory.congr_hom
      (ShortComplex.leftHomologyπ_naturality' ψ hK hK') z
    rw [hcycles] at hz
    exact hz
  have hnat :=
    (ShortComplex.LeftHomologyData.leftHomologyIso_hom_naturality
      ψ hK hK').symm
  have hz := ConcreteCategory.congr_hom hnat
    ((CochainComplex.HomComplex.homologyAddEquiv L K n).symm
      (CochainComplex.HomComplex.CohomologyClass.mk z))
  change
    (CochainComplex.HomComplex.homologyAddEquiv L K' n)
        ((HomologicalComplex.homologyMap
          (homComplexPostcomp L g) n).hom
            ((CochainComplex.HomComplex.homologyAddEquiv L K n).symm
              (CochainComplex.HomComplex.CohomologyClass.mk z))) =
      _ at hz
  simp only [AddCommGrpCat.hom_comp, AddMonoidHom.comp_apply] at hz
  have he := (CochainComplex.HomComplex.homologyAddEquiv L K n).apply_symm_apply
    (CochainComplex.HomComplex.CohomologyClass.mk z)
  change hK.homologyIso.hom.hom
      ((CochainComplex.HomComplex.homologyAddEquiv L K n).symm
        (CochainComplex.HomComplex.CohomologyClass.mk z)) =
    CochainComplex.HomComplex.CohomologyClass.mk z at he
  rw [he, hclass] at hz
  exact hz

noncomputable def sectionsFunctor (S : TopCat.{0}) (U : Opens S) :
    Sheaf (Opens.grothendieckTopology S) AddCommGrpCat.{0} ⥤
      AddCommGrpCat.{0} :=
  sheafToPresheaf (Opens.grothendieckTopology S) AddCommGrpCat.{0} ⋙
    (evaluation (Opens S)ᵒᵖ AddCommGrpCat.{0}).obj (.op U)

noncomputable instance sectionsFunctor_additive (S : TopCat.{0}) (U : Opens S) :
    (sectionsFunctor S U).Additive := by
  dsimp [sectionsFunctor]
  infer_instance

noncomputable def sectionsComplexIsoMap (S : TopCat.{0}) (U : Opens S)
    (K : CochainComplex
      (Sheaf (Opens.grothendieckTopology S) AddCommGrpCat.{0}) ℤ) :
    sectionsComplex S U K ≅
      ((sectionsFunctor S U).mapHomologicalComplex
        (ComplexShape.up ℤ)).obj K :=
  Iso.refl _

noncomputable def sectionsMappedComplexRestriction
    (S : TopCat.{0}) {U V : Opens S} (k : U ⟶ V)
    (K : CochainComplex
      (Sheaf (Opens.grothendieckTopology S) AddCommGrpCat.{0}) ℤ) :
    ((sectionsFunctor S V).mapHomologicalComplex
        (ComplexShape.up ℤ)).obj K ⟶
      ((sectionsFunctor S U).mapHomologicalComplex
        (ComplexShape.up ℤ)).obj K where
  f n := (K.X n).obj.map k.op
  comm' n m _ := (K.d n m).hom.naturality k.op

lemma sectionsComplexIsoMap_hom_naturality
    (S : TopCat.{0}) {U V : Opens S} (k : U ⟶ V)
    (K : CochainComplex
      (Sheaf (Opens.grothendieckTopology S) AddCommGrpCat.{0}) ℤ) :
    sectionsComplexRestriction S k K ≫
        (sectionsComplexIsoMap S U K).hom =
      (sectionsComplexIsoMap S V K).hom ≫
        sectionsMappedComplexRestriction S k K := by
  rfl

lemma sectionsComplexIsoMap_hom_coeff_naturality
    (S : TopCat.{0}) (U : Opens S)
    {K L : CochainComplex
      (Sheaf (Opens.grothendieckTopology S) AddCommGrpCat.{0}) ℤ}
    (g : K ⟶ L) :
    sectionsComplexMap S U g ≫
        (sectionsComplexIsoMap S U L).hom =
      (sectionsComplexIsoMap S U K).hom ≫
        ((sectionsFunctor S U).mapHomologicalComplex
          (ComplexShape.up ℤ)).map g := by
  rfl

noncomputable def sectionsCocomplex (S : TopCat.{0}) (U : Opens S)
    (K : CochainComplex
      (Sheaf (Opens.grothendieckTopology S) AddCommGrpCat.{0}) ℕ) :
    CochainComplex AddCommGrpCat.{0} ℕ :=
  ((sectionsFunctor S U).mapHomologicalComplex
    (ComplexShape.up ℕ)).obj K

noncomputable def sectionsCocomplexRestriction
    (S : TopCat.{0}) {U V : Opens S} (k : U ⟶ V)
    (K : CochainComplex
      (Sheaf (Opens.grothendieckTopology S) AddCommGrpCat.{0}) ℕ) :
    sectionsCocomplex S V K ⟶ sectionsCocomplex S U K where
  f n := (K.X n).obj.map k.op
  comm' n m _ := (K.d n m).hom.naturality k.op

noncomputable def sectionsCocomplexMap
    (S : TopCat.{0}) (U : Opens S)
    {K L : CochainComplex
      (Sheaf (Opens.grothendieckTopology S) AddCommGrpCat.{0}) ℕ}
    (g : K ⟶ L) :
    sectionsCocomplex S U K ⟶ sectionsCocomplex S U L where
  f n := (g.f n).hom.app (.op U)
  comm' n m _ := by
    exact congrArg (fun k => k.hom.app (.op U)) (g.comm n m)

noncomputable def sectionsMapExtendIsoX (S : TopCat.{0}) (U : Opens S)
    (K : CochainComplex
      (Sheaf (Opens.grothendieckTopology S) AddCommGrpCat.{0}) ℕ) (i : ℤ) :
    (((sectionsFunctor S U).mapHomologicalComplex
      (ComplexShape.up ℤ)).obj
        (K.extend ComplexShape.embeddingUpNat)).X i ≅
      ((sectionsCocomplex S U K).extend
        ComplexShape.embeddingUpNat).X i := by
  classical
  by_cases h : ∃ q, ComplexShape.embeddingUpNat.r i = some q
  · let q := h.choose
    let hi := h.choose_spec
    let hqi := ComplexShape.embeddingUpNat.f_eq_of_r_eq_some hi
    exact (sectionsFunctor S U).mapIso
        (K.extendXIso ComplexShape.embeddingUpNat hqi) ≪≫
      ((sectionsCocomplex S U K).extendXIso
        ComplexShape.embeddingUpNat hqi).symm
  · have hi : ComplexShape.embeddingUpNat.r i = none := by
      cases hi' : ComplexShape.embeddingUpNat.r i with
      | none => rfl
      | some q => exact (h ⟨q, hi'⟩).elim
    exact IsZero.iso
      ((sectionsFunctor S U).map_isZero
        (K.isZero_extend_X' ComplexShape.embeddingUpNat i hi))
      ((sectionsCocomplex S U K).isZero_extend_X'
        ComplexShape.embeddingUpNat i hi)

lemma sectionsMapExtendIsoX_eq_some (S : TopCat.{0}) (U : Opens S)
    (K : CochainComplex
      (Sheaf (Opens.grothendieckTopology S) AddCommGrpCat.{0}) ℕ)
    (i : ℤ) (q : ℕ) (hi : ComplexShape.embeddingUpNat.r i = some q) :
    sectionsMapExtendIsoX S U K i =
      (sectionsFunctor S U).mapIso
          (K.extendXIso ComplexShape.embeddingUpNat
            (ComplexShape.embeddingUpNat.f_eq_of_r_eq_some hi)) ≪≫
        ((sectionsCocomplex S U K).extendXIso
          ComplexShape.embeddingUpNat
            (ComplexShape.embeddingUpNat.f_eq_of_r_eq_some hi)).symm := by
  classical
  rw [sectionsMapExtendIsoX]
  split
  · rename_i h
    have hq : h.choose = q := Option.some.inj (h.choose_spec.symm.trans hi)
    subst q
    rfl
  · rename_i h
    exact (h ⟨q, hi⟩).elim

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
noncomputable def sectionsMapExtendIso (S : TopCat.{0}) (U : Opens S)
    (K : CochainComplex
      (Sheaf (Opens.grothendieckTopology S) AddCommGrpCat.{0}) ℕ) :
    ((sectionsFunctor S U).mapHomologicalComplex
        (ComplexShape.up ℤ)).obj
          (K.extend ComplexShape.embeddingUpNat) ≅
      (sectionsCocomplex S U K).extend ComplexShape.embeddingUpNat := by
  let e := ComplexShape.embeddingUpNat
  let FK := sectionsCocomplex S U K
  refine HomologicalComplex.Hom.isoOfComponents
    (sectionsMapExtendIsoX S U K) ?_
  · intro i j hij
    dsimp only [Functor.mapHomologicalComplex_obj_d]
    classical
    by_cases hi : ∃ q, ComplexShape.embeddingUpNat.r i = some q
    · by_cases hj : ∃ r, ComplexShape.embeddingUpNat.r j = some r
      · let q := hi.choose
        let hq := hi.choose_spec
        let r := hj.choose
        let hr := hj.choose_spec
        rw [sectionsMapExtendIsoX_eq_some S U K i q hq,
          sectionsMapExtendIsoX_eq_some S U K j r hr]
        rw [K.extend_d_eq ComplexShape.embeddingUpNat
            (ComplexShape.embeddingUpNat.f_eq_of_r_eq_some hq)
            (ComplexShape.embeddingUpNat.f_eq_of_r_eq_some hr),
          (sectionsCocomplex S U K).extend_d_eq
            ComplexShape.embeddingUpNat
            (ComplexShape.embeddingUpNat.f_eq_of_r_eq_some hq)
            (ComplexShape.embeddingUpNat.f_eq_of_r_eq_some hr)]
        dsimp only [sectionsCocomplex, Functor.mapHomologicalComplex_obj_d]
        simp only [Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom,
          Functor.map_comp, Category.assoc, Iso.inv_hom_id_assoc]
        rw [← Functor.map_comp_assoc]
        simp
      · have hj' : e.r j = none := by
          cases h : e.r j with
          | none => rfl
          | some r => exact (hj ⟨r, h⟩).elim
        exact (FK.isZero_extend_X' e j hj').eq_of_tgt _ _
    · have hi' : e.r i = none := by
        cases h : e.r i with
        | none => rfl
        | some q => exact (hi ⟨q, h⟩).elim
      exact ((sectionsFunctor S U).map_isZero
        (K.isZero_extend_X' e i hi')).eq_of_src _ _

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
lemma sectionsMapExtendIso_hom_naturality
    (S : TopCat.{0}) {U V : Opens S} (k : U ⟶ V)
    (K : CochainComplex
      (Sheaf (Opens.grothendieckTopology S) AddCommGrpCat.{0}) ℕ) :
    sectionsMappedComplexRestriction S k
          (K.extend ComplexShape.embeddingUpNat) ≫
        (sectionsMapExtendIso S U K).hom =
      (sectionsMapExtendIso S V K).hom ≫
        HomologicalComplex.extendMap
          (sectionsCocomplexRestriction S k K)
          ComplexShape.embeddingUpNat := by
  ext i : 1
  change (sectionsMappedComplexRestriction S k
      (K.extend ComplexShape.embeddingUpNat)).f i ≫
        (sectionsMapExtendIsoX S U K i).hom =
    (sectionsMapExtendIsoX S V K i).hom ≫
      (HomologicalComplex.extendMap
        (sectionsCocomplexRestriction S k K)
        ComplexShape.embeddingUpNat).f i
  classical
  by_cases hi : ∃ q, ComplexShape.embeddingUpNat.r i = some q
  · let q := hi.choose
    let hq := hi.choose_spec
    let hqi := ComplexShape.embeddingUpNat.f_eq_of_r_eq_some hq
    rw [sectionsMapExtendIsoX_eq_some S U K i q hq,
      sectionsMapExtendIsoX_eq_some S V K i q hq,
      HomologicalComplex.extendMap_f _ _ hqi]
    simp only [Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom,
      Category.assoc, Iso.inv_hom_id_assoc]
    exact (K.extendXIso ComplexShape.embeddingUpNat hqi).hom.hom.naturality_assoc
      k.op
      ((sectionsCocomplex S U K).extendXIso
        ComplexShape.embeddingUpNat hqi).inv
  · have hi' : ComplexShape.embeddingUpNat.r i = none := by
      cases h : ComplexShape.embeddingUpNat.r i with
      | none => rfl
      | some q => exact (hi ⟨q, h⟩).elim
    exact ((sectionsFunctor S V).map_isZero
      (K.isZero_extend_X' ComplexShape.embeddingUpNat i hi')).eq_of_src _ _

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
lemma sectionsMapExtendIso_hom_coeff_naturality
    (S : TopCat.{0}) (U : Opens S)
    {K L : CochainComplex
      (Sheaf (Opens.grothendieckTopology S) AddCommGrpCat.{0}) ℕ}
    (g : K ⟶ L) :
    ((sectionsFunctor S U).mapHomologicalComplex
          (ComplexShape.up ℤ)).map
            (HomologicalComplex.extendMap g
              ComplexShape.embeddingUpNat) ≫
        (sectionsMapExtendIso S U L).hom =
      (sectionsMapExtendIso S U K).hom ≫
        HomologicalComplex.extendMap
          (sectionsCocomplexMap S U g)
          ComplexShape.embeddingUpNat := by
  ext i : 1
  change (sectionsFunctor S U).map
        ((HomologicalComplex.extendMap g
          ComplexShape.embeddingUpNat).f i) ≫
      (sectionsMapExtendIsoX S U L i).hom =
    (sectionsMapExtendIsoX S U K i).hom ≫
      (HomologicalComplex.extendMap
        (sectionsCocomplexMap S U g)
        ComplexShape.embeddingUpNat).f i
  classical
  by_cases hi : ∃ q, ComplexShape.embeddingUpNat.r i = some q
  · let q := hi.choose
    let hq := hi.choose_spec
    let hqi := ComplexShape.embeddingUpNat.f_eq_of_r_eq_some hq
    rw [sectionsMapExtendIsoX_eq_some S U K i q hq,
      sectionsMapExtendIsoX_eq_some S U L i q hq,
      HomologicalComplex.extendMap_f g ComplexShape.embeddingUpNat hqi,
      HomologicalComplex.extendMap_f
        (sectionsCocomplexMap S U g)
        ComplexShape.embeddingUpNat hqi]
    dsimp only [sectionsCocomplexMap]
    simp only [Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom,
      Functor.map_comp, Category.assoc, Iso.inv_hom_id_assoc]
    rw [← Functor.map_comp_assoc]
    simp
    change (sectionsFunctor S U).map
          (K.extendXIso ComplexShape.embeddingUpNat hqi).hom ≫
        (sectionsFunctor S U).map (g.f q) =
      (sectionsFunctor S U).map
          (K.extendXIso ComplexShape.embeddingUpNat _).hom ≫
        (sectionsFunctor S U).map (g.f q)
    congr 2
  · have hi' : ComplexShape.embeddingUpNat.r i = none := by
      cases h : ComplexShape.embeddingUpNat.r i with
      | none => rfl
      | some q => exact (hi ⟨q, h⟩).elim
    exact ((sectionsFunctor S U).map_isZero
      (K.isZero_extend_X' ComplexShape.embeddingUpNat i hi')).eq_of_src _ _

@[simp]
lemma sectionsComplex_d_hom_apply (S : TopCat.{0}) (U : Opens S)
    (K : CochainComplex
      (Sheaf (Opens.grothendieckTopology S) AddCommGrpCat.{0}) ℤ)
    (n m : ℤ) (x : (K.X n).obj.obj (.op U)) :
    ((sectionsComplex S U K).d n m).hom x =
      (K.d n m).hom.app (.op U) x := rfl

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
noncomputable def homComplexFreeRepresentableIsoSections
    (S : TopCat.{0}) (U : Opens S)
    (K : CochainComplex
      (Sheaf (Opens.grothendieckTopology S) AddCommGrpCat.{0}) ℤ) :
    CochainComplex.HomComplex
        ((CochainComplex.singleFunctor
          (Sheaf (Opens.grothendieckTopology S) AddCommGrpCat.{0}) 0).obj
            ((freeRepresentableSheafFunctor S).obj U)) K ≅
      sectionsComplex S U K := by
  refine HomologicalComplex.Hom.isoOfComponents
    (fun n => ((CochainComplex.HomComplex.Cochain.fromSingleEquiv
      (show 0 + n = n by omega)).trans
        (freeRepresentableSectionsAddEquiv S U (K.X n))).toAddCommGrpIso) ?_
  intro n m hnm
  let L := (CochainComplex.singleFunctor
    (Sheaf (Opens.grothendieckTopology S) AddCommGrpCat.{0}) 0).obj
      ((freeRepresentableSheafFunctor S).obj U)
  let e (q : ℤ) := (CochainComplex.HomComplex.Cochain.fromSingleEquiv
    (X := (freeRepresentableSheafFunctor S).obj U)
    (K := K) (show 0 + q = q by omega)).trans
      (freeRepresentableSectionsAddEquiv S U (K.X q))
  change AddCommGrpCat.ofHom (e n).toAddMonoidHom ≫
        (K.d n m).hom.app (.op U) =
      AddCommGrpCat.ofHom
          (CochainComplex.HomComplex.δ_hom ℤ L K n m).toAddMonoidHom ≫
        AddCommGrpCat.ofHom (e m).toAddMonoidHom
  ext α
  obtain ⟨a, rfl⟩ := CochainComplex.HomComplex.Cochain.fromSingleMk_surjective
    (K := K) α n (by omega)
  simp only [AddCommGrpCat.hom_comp, AddCommGrpCat.hom_ofHom]
  rw [AddMonoidHom.comp_apply, AddMonoidHom.comp_apply]
  change (K.d n m).hom.app (.op U)
      (e n (CochainComplex.HomComplex.Cochain.fromSingleMk
        (p := 0) a (by omega))) =
    e m (CochainComplex.HomComplex.δ n m
      (CochainComplex.HomComplex.Cochain.fromSingleMk
        (p := 0) a (by omega)))
  have he (q : ℤ)
      (b : (freeRepresentableSheafFunctor S).obj U ⟶ K.X q) :
      e q (CochainComplex.HomComplex.Cochain.fromSingleMk
          (p := 0) b (by omega)) =
        freeRepresentableSectionsAddEquiv S U (K.X q) b := by
    dsimp only [e]
    rw [AddEquiv.trans_apply]
    rw [CochainComplex.HomComplex.Cochain.fromSingleEquiv_fromSingleMk]
  rw [he]
  rw [CochainComplex.HomComplex.Cochain.δ_fromSingleMk]
  rw [he]
  exact (freeRepresentableSectionsAddEquiv_comp S U a (K.d n m)).symm
  all_goals omega

@[simp]
lemma homComplexFreeRepresentableIsoSections_hom_f_apply
    (S : TopCat.{0}) (U : Opens S)
    (K : CochainComplex
      (Sheaf (Opens.grothendieckTopology S) AddCommGrpCat.{0}) ℤ)
    (n : ℤ)
    (z : CochainComplex.HomComplex.Cochain
      ((CochainComplex.singleFunctor
        (Sheaf (Opens.grothendieckTopology S) AddCommGrpCat.{0}) 0).obj
          ((freeRepresentableSheafFunctor S).obj U)) K n) :
    ((homComplexFreeRepresentableIsoSections S U K).hom.f n).hom z =
      freeRepresentableSectionsAddEquiv S U (K.X n)
        (CochainComplex.HomComplex.Cochain.fromSingleEquiv
          (p := 0) (q := n) (by omega) z) := by
  rfl

lemma homComplexFreeRepresentableIsoSections_hom_naturality
    (S : TopCat.{0}) {U V : Opens S} (k : U ⟶ V)
    (K : CochainComplex
      (Sheaf (Opens.grothendieckTopology S) AddCommGrpCat.{0}) ℤ) :
    homComplexPrecomp (freeRepresentableSheafMap S k) K ≫
        (homComplexFreeRepresentableIsoSections S U K).hom =
      (homComplexFreeRepresentableIsoSections S V K).hom ≫
        sectionsComplexRestriction S k K := by
  ext n z
  change CochainComplex.HomComplex.Cochain
    ((CochainComplex.singleFunctor
      (Sheaf (Opens.grothendieckTopology S) AddCommGrpCat.{0}) 0).obj
        ((freeRepresentableSheafFunctor S).obj V)) K n at z
  change ((homComplexFreeRepresentableIsoSections S U K).hom.f n).hom
      ((CochainComplex.HomComplex.Cochain.ofHom
        ((CochainComplex.singleFunctor
          (Sheaf (Opens.grothendieckTopology S) AddCommGrpCat.{0}) 0).map
            (freeRepresentableSheafMap S k))).comp z (zero_add n)) =
    (K.X n).obj.map k.op
      (((homComplexFreeRepresentableIsoSections S V K).hom.f n).hom z)
  obtain ⟨a, rfl⟩ :=
    CochainComplex.HomComplex.Cochain.fromSingleMk_surjective
      (K := K) z n (by omega)
  rw [← CochainComplex.HomComplex.Cochain.fromSingleMk_precomp]
  rw [homComplexFreeRepresentableIsoSections_hom_f_apply,
    homComplexFreeRepresentableIsoSections_hom_f_apply]
  simp only [CochainComplex.HomComplex.Cochain.fromSingleEquiv_fromSingleMk]
  exact freeRepresentableSectionsAddEquiv_precomp S k (K.X n) a

lemma homComplexFreeRepresentableIsoSections_hom_coeff_naturality
    (S : TopCat.{0}) (U : Opens S)
    {K L : CochainComplex
      (Sheaf (Opens.grothendieckTopology S) AddCommGrpCat.{0}) ℤ}
    (g : K ⟶ L) :
    (homComplexFreeRepresentableIsoSections S U K).hom ≫
        sectionsComplexMap S U g =
      homComplexPostcomp
          ((CochainComplex.singleFunctor
            (Sheaf (Opens.grothendieckTopology S)
              AddCommGrpCat.{0}) 0).obj
                ((freeRepresentableSheafFunctor S).obj U)) g ≫
        (homComplexFreeRepresentableIsoSections S U L).hom := by
  ext n z
  change CochainComplex.HomComplex.Cochain
    ((CochainComplex.singleFunctor
      (Sheaf (Opens.grothendieckTopology S) AddCommGrpCat.{0}) 0).obj
        ((freeRepresentableSheafFunctor S).obj U)) K n at z
  obtain ⟨a, rfl⟩ :=
    CochainComplex.HomComplex.Cochain.fromSingleMk_surjective
      (K := K) z n (by omega)
  simp only [HomologicalComplex.comp_f, AddCommGrpCat.hom_comp,
    AddMonoidHom.comp_apply]
  rw [homComplexFreeRepresentableIsoSections_hom_f_apply]
  simp only [CochainComplex.HomComplex.Cochain.fromSingleEquiv_fromSingleMk]
  dsimp only [sectionsComplexMap, homComplexPostcomp]
  change (g.f n).hom.app (.op U)
      (freeRepresentableSectionsAddEquiv S U (K.X n) a) =
    ((homComplexFreeRepresentableIsoSections S U L).hom.f n).hom
      ((CochainComplex.HomComplex.Cochain.fromSingleMk
        (p := 0) a (by omega)).comp
          (CochainComplex.HomComplex.Cochain.ofHom g) (add_zero n))
  rw [← CochainComplex.HomComplex.Cochain.fromSingleMk_postcomp]
  rw [homComplexFreeRepresentableIsoSections_hom_f_apply]
  simp only [CochainComplex.HomComplex.Cochain.fromSingleEquiv_fromSingleMk]
  exact (freeRepresentableSectionsAddEquiv_comp S U a (g.f n)).symm

noncomputable def injectiveResolutionCocycle
    {C : Type u} [Category.{v} C] [Abelian C] [HasZeroObject C]
    {F Q : C} (I : InjectiveResolution F) (n : ℕ)
    (a : Q ⟶ I.cocomplex.X n)
    (ha : a ≫ I.cocomplex.d n (n + 1) = 0) :
    CochainComplex.HomComplex.Cocycle
      ((CochainComplex.singleFunctor C 0).obj Q)
      I.cochainComplex (n : ℤ) :=
  CochainComplex.HomComplex.Cocycle.fromSingleMk
    (a ≫ (I.cochainComplexXIso (n : ℤ) n rfl).inv)
    (zero_add (n : ℤ)) ((n + 1 : ℕ) : ℤ) (by omega)
    (by
      rw [I.cochainComplex_d (n : ℤ) ((n + 1 : ℕ) : ℤ)
        n (n + 1) rfl rfl]
      simp only [Category.assoc, Iso.inv_hom_id_assoc]
      rw [← Category.assoc, ha, zero_comp])

lemma injectiveResolutionCocycle_precomp
    {C : Type u} [Category.{v} C] [Abelian C] [HasZeroObject C]
    {F Q Q' : C} (I : InjectiveResolution F) (n : ℕ)
    (a : Q ⟶ I.cocomplex.X n)
    (ha : a ≫ I.cocomplex.d n (n + 1) = 0) (g : Q' ⟶ Q) :
    injectiveResolutionCocycle I n (g ≫ a) (by simp [ha]) =
      homComplexCocyclePrecomp g I.cochainComplex (n : ℤ)
        (injectiveResolutionCocycle I n a ha) := by
  dsimp only [injectiveResolutionCocycle, homComplexCocyclePrecomp]
  apply CochainComplex.HomComplex.Cocycle.ext
  change CochainComplex.HomComplex.Cochain.fromSingleMk
      ((g ≫ a) ≫ (I.cochainComplexXIso (n : ℤ) n rfl).inv)
        (zero_add (n : ℤ)) =
    (CochainComplex.HomComplex.Cochain.ofHom
      ((CochainComplex.singleFunctor C 0).map g)).comp
        (CochainComplex.HomComplex.Cochain.fromSingleMk
          (a ≫ (I.cochainComplexXIso (n : ℤ) n rfl).inv)
            (zero_add (n : ℤ))) (zero_add (n : ℤ))
  rw [← CochainComplex.HomComplex.Cochain.fromSingleMk_precomp]
  simp only [Category.assoc]

lemma injectiveResolutionCocycle_postcomp
    {C : Type u} [Category.{v} C] [Abelian C] [HasZeroObject C]
    {F G Q : C} (I : InjectiveResolution F) (J : InjectiveResolution G)
    {g : F ⟶ G} (φ : InjectiveResolution.Hom I J g)
    (n : ℕ) (a : Q ⟶ I.cocomplex.X n)
    (ha : a ≫ I.cocomplex.d n (n + 1) = 0) :
    injectiveResolutionCocycle J n (a ≫ φ.hom.f n)
        (by simp [reassoc_of% ha]) =
      homComplexCocyclePostcomp
        ((CochainComplex.singleFunctor C 0).obj Q)
        φ.hom' (n : ℤ) (injectiveResolutionCocycle I n a ha) := by
  change injectiveResolutionCocycle J n (a ≫ φ.hom.f n) _ =
    (injectiveResolutionCocycle I n a ha).postcomp φ.hom'
  dsimp only [injectiveResolutionCocycle]
  simpa only [φ.hom'_f (n : ℤ) n rfl, Category.assoc,
    Iso.inv_hom_id_assoc] using
      (CochainComplex.HomComplex.Cocycle.fromSingleMk_postcomp
        (a ≫ (I.cochainComplexXIso (n : ℤ) n rfl).inv)
        (zero_add (n : ℤ)) ((n + 1 : ℕ) : ℤ) (by omega)
        (by
          rw [I.cochainComplex_d (n : ℤ) ((n + 1 : ℕ) : ℤ)
            n (n + 1) rfl rfl]
          simp only [Category.assoc, Iso.inv_hom_id_assoc]
          rw [← Category.assoc, ha, zero_comp])
        φ.hom')

noncomputable def extCohomologyClassAddEquiv
    (S : TopCat.{0}) (F : Sheaf (Opens.grothendieckTopology S)
      AddCommGrpCat.{0}) (I : InjectiveResolution F)
    (U : Opens S) (n : ℕ) :
    F.H' n U ≃+
      CochainComplex.HomComplex.CohomologyClass
        ((CochainComplex.singleFunctor
          (Sheaf (Opens.grothendieckTopology S) AddCommGrpCat.{0}) 0).obj
            ((freeRepresentableSheafFunctor S).obj U))
        I.cochainComplex (n : ℤ) := by
  let Q := (freeRepresentableSheafFunctor S).obj U
  let L := (CochainComplex.singleFunctor
    (Sheaf (Opens.grothendieckTopology S) AddCommGrpCat.{0}) 0).obj Q
  change Abelian.Ext Q F n ≃+
    CochainComplex.HomComplex.CohomologyClass L I.cochainComplex (n : ℤ)
  exact I.extAddEquivCohomologyClass

lemma extCohomologyClassAddEquiv_extMk
    (S : TopCat.{0})
    (F : Sheaf (Opens.grothendieckTopology S) AddCommGrpCat.{0})
    (I : InjectiveResolution F) (U : Opens S) (n : ℕ)
    (a : (freeRepresentableSheafFunctor S).obj U ⟶ I.cocomplex.X n)
    (ha : a ≫ I.cocomplex.d n (n + 1) = 0) :
    extCohomologyClassAddEquiv S F I U n
        (I.extMk a (n + 1) rfl ha) =
      CochainComplex.HomComplex.CohomologyClass.mk
        (injectiveResolutionCocycle I n a ha) := by
  change I.extEquivCohomologyClass (I.extMk a (n + 1) rfl ha) = _
  simpa only [injectiveResolutionCocycle] using
    I.extEquivCohomologyClass_extMk a (n + 1) rfl ha

noncomputable def extHomComplexHomologyIso
    (S : TopCat.{0}) (F : Sheaf (Opens.grothendieckTopology S)
      AddCommGrpCat.{0}) (I : InjectiveResolution F)
    (U : Opens S) (n : ℕ) :
    F.H' n U ≅
      (CochainComplex.HomComplex
        ((CochainComplex.singleFunctor
          (Sheaf (Opens.grothendieckTopology S) AddCommGrpCat.{0}) 0).obj
            ((freeRepresentableSheafFunctor S).obj U))
        I.cochainComplex).homology (n : ℤ) := by
  let L := (CochainComplex.singleFunctor
    (Sheaf (Opens.grothendieckTopology S) AddCommGrpCat.{0}) 0).obj
      ((freeRepresentableSheafFunctor S).obj U)
  let H := CochainComplex.HomComplex.CohomologyClass
    L I.cochainComplex (n : ℤ)
  let e₁ : F.H' n U ≅ AddCommGrpCat.of H :=
    @AddEquiv.toAddCommGrpIso _ _
      (extCohomologyClassAddEquiv S F I U n)
  let e₂ : AddCommGrpCat.of H ≅
      (CochainComplex.HomComplex L I.cochainComplex).homology (n : ℤ) :=
    @AddEquiv.toAddCommGrpIso _ _
      (CochainComplex.HomComplex.homologyAddEquiv
        L I.cochainComplex (n : ℤ)).symm
  exact e₁ ≪≫ e₂

lemma extHomComplexHomologyIso_hom_extMk
    (S : TopCat.{0})
    (F : Sheaf (Opens.grothendieckTopology S) AddCommGrpCat.{0})
    (I : InjectiveResolution F) (U : Opens S) (n : ℕ)
    (a : (freeRepresentableSheafFunctor S).obj U ⟶ I.cocomplex.X n)
    (ha : a ≫ I.cocomplex.d n (n + 1) = 0) :
    (extHomComplexHomologyIso S F I U n).hom.hom
        (I.extMk a (n + 1) rfl ha) =
      (CochainComplex.HomComplex.homologyAddEquiv
        ((CochainComplex.singleFunctor
          (Sheaf (Opens.grothendieckTopology S) AddCommGrpCat.{0}) 0).obj
            ((freeRepresentableSheafFunctor S).obj U))
        I.cochainComplex (n : ℤ)).symm
          (extCohomologyClassAddEquiv S F I U n
            (I.extMk a (n + 1) rfl ha)) := by
  rfl

lemma cohomologyPresheaf_map_extMk
    (S : TopCat.{0})
    (F : Sheaf (Opens.grothendieckTopology S) AddCommGrpCat.{0})
    (I : InjectiveResolution F) {U V : Opens S} (k : U ⟶ V)
    (n : ℕ)
    (a : (freeRepresentableSheafFunctor S).obj V ⟶ I.cocomplex.X n)
    (ha : a ≫ I.cocomplex.d n (n + 1) = 0) :
    ((F.cohomologyPresheaf n).map k.op).hom
        (I.extMk a (n + 1) rfl ha) =
      I.extMk (freeRepresentableSheafMap S k ≫ a)
        (n + 1) rfl (by simp [ha]) := by
  change (Abelian.Ext.mk₀
      (freeRepresentableSheafMap S k)).comp
      (I.extMk a (n + 1) rfl ha) (zero_add n) = _
  exact I.mk₀_comp_extMk a (n + 1) rfl ha
    (freeRepresentableSheafMap S k)

lemma cohomologyPresheafMap_extMk
    (S : TopCat.{0})
    {F G : Sheaf (Opens.grothendieckTopology S) AddCommGrpCat.{0}}
    (g : F ⟶ G) (I : InjectiveResolution F)
    (J : InjectiveResolution G) (φ : InjectiveResolution.Hom I J g)
    (U : Opens S) (n : ℕ)
    (a : (freeRepresentableSheafFunctor S).obj U ⟶ I.cocomplex.X n)
    (ha : a ≫ I.cocomplex.d n (n + 1) = 0) :
    (((Sheaf.cohomologyPresheafFunctor
      (Opens.grothendieckTopology S) n).map g).app (.op U)).hom
        (I.extMk a (n + 1) rfl ha) =
      J.extMk (a ≫ φ.hom.f n) (n + 1) rfl
        (by simp [reassoc_of% ha]) := by
  change (I.extMk a (n + 1) rfl ha).comp
      (Abelian.Ext.mk₀ g) (add_zero n) = _
  exact I.extMk_comp_mk₀ a (n + 1) rfl ha φ

set_option maxHeartbeats 1000000 in
lemma extHomComplexHomologyIso_hom_naturality
    (S : TopCat.{0})
    (F : Sheaf (Opens.grothendieckTopology S) AddCommGrpCat.{0})
    (I : InjectiveResolution F) {U V : Opens S} (k : U ⟶ V)
    (n : ℕ) :
    (F.cohomologyPresheaf n).map k.op ≫
        (extHomComplexHomologyIso S F I U n).hom =
      (extHomComplexHomologyIso S F I V n).hom ≫
        HomologicalComplex.homologyMap
          (homComplexPrecomp (freeRepresentableSheafMap S k)
            I.cochainComplex) (n : ℤ) := by
  ext x
  obtain ⟨a, ha, rfl⟩ := I.extMk_surjective x (n + 1) rfl
  change (freeRepresentableSheafFunctor S).obj V ⟶
    I.cocomplex.X n at a
  change a ≫ I.cocomplex.d n (n + 1) =
    (0 : (freeRepresentableSheafFunctor S).obj V ⟶
      I.cocomplex.X (n + 1)) at ha
  simp only [AddCommGrpCat.hom_comp]
  rw [AddMonoidHom.comp_apply, AddMonoidHom.comp_apply]
  rw [cohomologyPresheaf_map_extMk]
  have hga :
      (freeRepresentableSheafMap S k ≫ a) ≫
          I.cocomplex.d n (n + 1) = 0 := by
    simp [ha]
  change
    (CochainComplex.HomComplex.homologyAddEquiv
      ((CochainComplex.singleFunctor
        (Sheaf (Opens.grothendieckTopology S) AddCommGrpCat.{0}) 0).obj
          ((freeRepresentableSheafFunctor S).obj U))
      I.cochainComplex (n : ℤ)).symm
        (extCohomologyClassAddEquiv S F I U n
          (I.extMk (freeRepresentableSheafMap S k ≫ a)
            (n + 1) rfl hga)) =
      (HomologicalComplex.homologyMap
        (homComplexPrecomp (freeRepresentableSheafMap S k)
          I.cochainComplex) (n : ℤ)).hom
        ((CochainComplex.HomComplex.homologyAddEquiv
          ((CochainComplex.singleFunctor
            (Sheaf (Opens.grothendieckTopology S)
              AddCommGrpCat.{0}) 0).obj
              ((freeRepresentableSheafFunctor S).obj V))
          I.cochainComplex (n : ℤ)).symm
            (extCohomologyClassAddEquiv S F I V n
              (I.extMk a (n + 1) rfl ha)))
  rw [extCohomologyClassAddEquiv_extMk,
    extCohomologyClassAddEquiv_extMk]
  apply (CochainComplex.HomComplex.homologyAddEquiv
    ((CochainComplex.singleFunctor
      (Sheaf (Opens.grothendieckTopology S) AddCommGrpCat.{0}) 0).obj
        ((freeRepresentableSheafFunctor S).obj U))
    I.cochainComplex (n : ℤ)).injective
  rw [AddEquiv.apply_symm_apply]
  rw [homComplex_homologyMap_precomp_mk
    (freeRepresentableSheafMap S k)
    I.cochainComplex (n : ℤ)]
  rw [← injectiveResolutionCocycle_precomp]

set_option maxHeartbeats 1000000 in
lemma extHomComplexHomologyIso_hom_coeff_naturality
    (S : TopCat.{0})
    {F G : Sheaf (Opens.grothendieckTopology S) AddCommGrpCat.{0}}
    (g : F ⟶ G) (I : InjectiveResolution F)
    (J : InjectiveResolution G) (φ : InjectiveResolution.Hom I J g)
    (U : Opens S) (n : ℕ) :
    ((Sheaf.cohomologyPresheafFunctor
        (Opens.grothendieckTopology S) n).map g).app (.op U) ≫
        (extHomComplexHomologyIso S G J U n).hom =
      (extHomComplexHomologyIso S F I U n).hom ≫
        HomologicalComplex.homologyMap
          (homComplexPostcomp
            ((CochainComplex.singleFunctor
              (Sheaf (Opens.grothendieckTopology S)
                AddCommGrpCat.{0}) 0).obj
                  ((freeRepresentableSheafFunctor S).obj U))
            φ.hom') (n : ℤ) := by
  ext x
  obtain ⟨a, ha, rfl⟩ := I.extMk_surjective x (n + 1) rfl
  change (freeRepresentableSheafFunctor S).obj U ⟶
    I.cocomplex.X n at a
  change a ≫ I.cocomplex.d n (n + 1) =
    (0 : (freeRepresentableSheafFunctor S).obj U ⟶
      I.cocomplex.X (n + 1)) at ha
  simp only [AddCommGrpCat.hom_comp]
  rw [AddMonoidHom.comp_apply, AddMonoidHom.comp_apply]
  rw [cohomologyPresheafMap_extMk S g I J φ U n a ha]
  have haφ :
      (a ≫ φ.hom.f n) ≫ J.cocomplex.d n (n + 1) = 0 := by
    rw [Category.assoc, φ.hom.comm]
    rw [← Category.assoc, ha, zero_comp]
  change
    (CochainComplex.HomComplex.homologyAddEquiv
      ((CochainComplex.singleFunctor
        (Sheaf (Opens.grothendieckTopology S)
          AddCommGrpCat.{0}) 0).obj
            ((freeRepresentableSheafFunctor S).obj U))
      J.cochainComplex (n : ℤ)).symm
        (extCohomologyClassAddEquiv S G J U n
          (J.extMk (a ≫ φ.hom.f n) (n + 1) rfl
            haφ)) =
      (HomologicalComplex.homologyMap
        (homComplexPostcomp
          ((CochainComplex.singleFunctor
            (Sheaf (Opens.grothendieckTopology S)
              AddCommGrpCat.{0}) 0).obj
                ((freeRepresentableSheafFunctor S).obj U))
          φ.hom') (n : ℤ)).hom
        ((CochainComplex.HomComplex.homologyAddEquiv
          ((CochainComplex.singleFunctor
            (Sheaf (Opens.grothendieckTopology S)
              AddCommGrpCat.{0}) 0).obj
                ((freeRepresentableSheafFunctor S).obj U))
          I.cochainComplex (n : ℤ)).symm
            (extCohomologyClassAddEquiv S F I U n
              (I.extMk a (n + 1) rfl ha)))
  rw [extCohomologyClassAddEquiv_extMk,
    extCohomologyClassAddEquiv_extMk]
  apply (CochainComplex.HomComplex.homologyAddEquiv
    ((CochainComplex.singleFunctor
      (Sheaf (Opens.grothendieckTopology S)
        AddCommGrpCat.{0}) 0).obj
          ((freeRepresentableSheafFunctor S).obj U))
    J.cochainComplex (n : ℤ)).injective
  rw [AddEquiv.apply_symm_apply]
  rw [homComplex_homologyMap_postcomp_mk]
  rw [← injectiveResolutionCocycle_postcomp]

noncomputable def extSectionsHomologyIso
    (S : TopCat.{0}) (F : Sheaf (Opens.grothendieckTopology S)
      AddCommGrpCat.{0}) (I : InjectiveResolution F)
    (U : Opens S) (n : ℕ) :
    F.H' n U ≅ (sectionsComplex S U I.cochainComplex).homology (n : ℤ) :=
  extHomComplexHomologyIso S F I U n ≪≫
    HomologicalComplex.homologyMapIso
    (homComplexFreeRepresentableIsoSections S U I.cochainComplex) (n : ℤ)

lemma extSectionsHomologyIso_hom_naturality
    (S : TopCat.{0})
    (F : Sheaf (Opens.grothendieckTopology S) AddCommGrpCat.{0})
    (I : InjectiveResolution F) {U V : Opens S} (k : U ⟶ V)
    (n : ℕ) :
    (F.cohomologyPresheaf n).map k.op ≫
        (extSectionsHomologyIso S F I U n).hom =
      (extSectionsHomologyIso S F I V n).hom ≫
        HomologicalComplex.homologyMap
          (sectionsComplexRestriction S k I.cochainComplex) (n : ℤ) := by
  dsimp only [extSectionsHomologyIso]
  simp only [Iso.trans_hom, HomologicalComplex.homologyMapIso_hom]
  rw [← Category.assoc, extHomComplexHomologyIso_hom_naturality]
  simp only [Category.assoc]
  rw [← HomologicalComplex.homologyMap_comp]
  rw [homComplexFreeRepresentableIsoSections_hom_naturality]
  rw [HomologicalComplex.homologyMap_comp]

lemma extSectionsHomologyIso_hom_coeff_naturality
    (S : TopCat.{0})
    {F G : Sheaf (Opens.grothendieckTopology S) AddCommGrpCat.{0}}
    (g : F ⟶ G) (I : InjectiveResolution F)
    (J : InjectiveResolution G) (φ : InjectiveResolution.Hom I J g)
    (U : Opens S) (n : ℕ) :
    ((Sheaf.cohomologyPresheafFunctor
        (Opens.grothendieckTopology S) n).map g).app (.op U) ≫
        (extSectionsHomologyIso S G J U n).hom =
      (extSectionsHomologyIso S F I U n).hom ≫
        HomologicalComplex.homologyMap
          (sectionsComplexMap S U φ.hom') (n : ℤ) := by
  dsimp only [extSectionsHomologyIso]
  simp only [Iso.trans_hom, HomologicalComplex.homologyMapIso_hom]
  rw [← Category.assoc,
    extHomComplexHomologyIso_hom_coeff_naturality S g I J φ U n]
  simp only [Category.assoc]
  rw [← HomologicalComplex.homologyMap_comp]
  rw [← homComplexFreeRepresentableIsoSections_hom_coeff_naturality]
  rw [HomologicalComplex.homologyMap_comp]

noncomputable def sectionsInjectiveResolutionIso
    (S : TopCat.{0}) (U : Opens S)
    {F : Sheaf (Opens.grothendieckTopology S) AddCommGrpCat.{0}}
    (I : InjectiveResolution F) :
    sectionsComplex S U I.cochainComplex ≅
      (sectionsCocomplex S U I.cocomplex).extend
        ComplexShape.embeddingUpNat :=
  sectionsComplexIsoMap S U I.cochainComplex ≪≫
    sectionsMapExtendIso S U I.cocomplex

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
lemma sectionsInjectiveResolutionIso_hom_naturality
    (S : TopCat.{0}) {U V : Opens S} (k : U ⟶ V)
    {F : Sheaf (Opens.grothendieckTopology S) AddCommGrpCat.{0}}
    (I : InjectiveResolution F) :
    sectionsComplexRestriction S k I.cochainComplex ≫
        (sectionsInjectiveResolutionIso S U I).hom =
      (sectionsInjectiveResolutionIso S V I).hom ≫
        HomologicalComplex.extendMap
          (sectionsCocomplexRestriction S k I.cocomplex)
          ComplexShape.embeddingUpNat := by
  dsimp only [sectionsInjectiveResolutionIso]
  simp only [Iso.trans_hom]
  rw [← Category.assoc, sectionsComplexIsoMap_hom_naturality]
  simp only [Category.assoc]
  change (sectionsComplexIsoMap S V I.cochainComplex).hom ≫
      sectionsMappedComplexRestriction S k
        (I.cocomplex.extend ComplexShape.embeddingUpNat) ≫
          (sectionsMapExtendIso S U I.cocomplex).hom =
    (sectionsComplexIsoMap S V I.cochainComplex).hom ≫
      (sectionsMapExtendIso S V I.cocomplex).hom ≫
        HomologicalComplex.extendMap
          (sectionsCocomplexRestriction S k I.cocomplex)
          ComplexShape.embeddingUpNat
  rw [sectionsMapExtendIso_hom_naturality]

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
lemma sectionsInjectiveResolutionIso_hom_coeff_naturality
    (S : TopCat.{0}) (U : Opens S)
    {F G : Sheaf (Opens.grothendieckTopology S) AddCommGrpCat.{0}}
    (I : InjectiveResolution F) (J : InjectiveResolution G)
    {g : F ⟶ G} (φ : InjectiveResolution.Hom I J g) :
    sectionsComplexMap S U φ.hom' ≫
        (sectionsInjectiveResolutionIso S U J).hom =
      (sectionsInjectiveResolutionIso S U I).hom ≫
        HomologicalComplex.extendMap
          (sectionsCocomplexMap S U φ.hom)
          ComplexShape.embeddingUpNat := by
  dsimp only [sectionsInjectiveResolutionIso]
  simp only [Iso.trans_hom]
  rw [← Category.assoc,
    sectionsComplexIsoMap_hom_coeff_naturality]
  simp only [Category.assoc]
  change (sectionsComplexIsoMap S U I.cochainComplex).hom ≫
      ((sectionsFunctor S U).mapHomologicalComplex
        (ComplexShape.up ℤ)).map
          (HomologicalComplex.extendMap φ.hom
            ComplexShape.embeddingUpNat) ≫
        (sectionsMapExtendIso S U J.cocomplex).hom =
    (sectionsComplexIsoMap S U I.cochainComplex).hom ≫
      (sectionsMapExtendIso S U I.cocomplex).hom ≫
        HomologicalComplex.extendMap
          (sectionsCocomplexMap S U φ.hom)
          ComplexShape.embeddingUpNat
  rw [sectionsMapExtendIso_hom_coeff_naturality]

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
noncomputable def sectionsCocomplexExtendHomologyIso
    (S : TopCat.{0}) (U : Opens S)
    (K : CochainComplex
      (Sheaf (Opens.grothendieckTopology S) AddCommGrpCat.{0}) ℕ)
    (n : ℕ) :
    ((sectionsCocomplex S U K).extend
      ComplexShape.embeddingUpNat).homology (n : ℤ) ≅
        (sectionsCocomplex S U K).homology n :=
  (sectionsCocomplex S U K).extendHomologyIso
    ComplexShape.embeddingUpNat rfl

@[reassoc]
lemma sectionsCocomplexExtendHomologyIso_hom_naturality
    (S : TopCat.{0}) {U V : Opens S} (k : U ⟶ V)
    (K : CochainComplex
      (Sheaf (Opens.grothendieckTopology S) AddCommGrpCat.{0}) ℕ)
    (n : ℕ) :
    HomologicalComplex.homologyMap
          (HomologicalComplex.extendMap
            (sectionsCocomplexRestriction S k K)
            ComplexShape.embeddingUpNat) (n : ℤ) ≫
        (sectionsCocomplexExtendHomologyIso S U K n).hom =
      (sectionsCocomplexExtendHomologyIso S V K n).hom ≫
        HomologicalComplex.homologyMap
          (sectionsCocomplexRestriction S k K) n := by
  exact HomologicalComplex.extendHomologyIso_hom_naturality
    (φ := sectionsCocomplexRestriction S k K)
    (e := ComplexShape.embeddingUpNat) (j := n) (j' := (n : ℤ)) rfl

@[reassoc]
lemma sectionsCocomplexExtendHomologyIso_hom_coeff_naturality
    (S : TopCat.{0}) (U : Opens S)
    {K L : CochainComplex
      (Sheaf (Opens.grothendieckTopology S) AddCommGrpCat.{0}) ℕ}
    (g : K ⟶ L) (n : ℕ) :
    HomologicalComplex.homologyMap
          (HomologicalComplex.extendMap
            (sectionsCocomplexMap S U g)
            ComplexShape.embeddingUpNat) (n : ℤ) ≫
        (sectionsCocomplexExtendHomologyIso S U L n).hom =
      (sectionsCocomplexExtendHomologyIso S U K n).hom ≫
        HomologicalComplex.homologyMap
          (sectionsCocomplexMap S U g) n := by
  exact HomologicalComplex.extendHomologyIso_hom_naturality
    (φ := sectionsCocomplexMap S U g)
    (e := ComplexShape.embeddingUpNat) (j := n) (j' := (n : ℤ)) rfl

noncomputable def extSectionsCocomplexHomologyIso
    (S : TopCat.{0}) (F : Sheaf (Opens.grothendieckTopology S)
      AddCommGrpCat.{0}) (I : InjectiveResolution F)
    (U : Opens S) (n : ℕ) :
    F.H' n U ≅ (sectionsCocomplex S U I.cocomplex).homology n :=
  extSectionsHomologyIso S F I U n ≪≫
    HomologicalComplex.homologyMapIso
      (sectionsInjectiveResolutionIso S U I) (n : ℤ) ≪≫
    sectionsCocomplexExtendHomologyIso S U I.cocomplex n

lemma extSectionsCocomplexHomologyIso_hom_naturality
    (S : TopCat.{0})
    (F : Sheaf (Opens.grothendieckTopology S) AddCommGrpCat.{0})
    (I : InjectiveResolution F) {U V : Opens S} (k : U ⟶ V)
    (n : ℕ) :
    (F.cohomologyPresheaf n).map k.op ≫
        (extSectionsCocomplexHomologyIso S F I U n).hom =
      (extSectionsCocomplexHomologyIso S F I V n).hom ≫
        HomologicalComplex.homologyMap
          (sectionsCocomplexRestriction S k I.cocomplex) n := by
  dsimp only [extSectionsCocomplexHomologyIso]
  simp only [Iso.trans_hom, HomologicalComplex.homologyMapIso_hom]
  rw [← Category.assoc, extSectionsHomologyIso_hom_naturality]
  simp only [Category.assoc]
  rw [← HomologicalComplex.homologyMap_comp_assoc]
  rw [sectionsInjectiveResolutionIso_hom_naturality]
  rw [HomologicalComplex.homologyMap_comp_assoc]
  rw [sectionsCocomplexExtendHomologyIso_hom_naturality]

lemma extSectionsCocomplexHomologyIso_hom_coeff_naturality
    (S : TopCat.{0})
    {F G : Sheaf (Opens.grothendieckTopology S) AddCommGrpCat.{0}}
    (g : F ⟶ G) (I : InjectiveResolution F)
    (J : InjectiveResolution G) (φ : InjectiveResolution.Hom I J g)
    (U : Opens S) (n : ℕ) :
    ((Sheaf.cohomologyPresheafFunctor
        (Opens.grothendieckTopology S) n).map g).app (.op U) ≫
        (extSectionsCocomplexHomologyIso S G J U n).hom =
      (extSectionsCocomplexHomologyIso S F I U n).hom ≫
        HomologicalComplex.homologyMap
          (sectionsCocomplexMap S U φ.hom) n := by
  dsimp only [extSectionsCocomplexHomologyIso]
  simp only [Iso.trans_hom, HomologicalComplex.homologyMapIso_hom]
  rw [← Category.assoc,
    extSectionsHomologyIso_hom_coeff_naturality S g I J φ U n]
  simp only [Category.assoc]
  rw [← HomologicalComplex.homologyMap_comp_assoc]
  rw [sectionsInjectiveResolutionIso_hom_coeff_naturality]
  rw [HomologicalComplex.homologyMap_comp_assoc]
  rw [sectionsCocomplexExtendHomologyIso_hom_coeff_naturality]

noncomputable def pushforwardResolutionPresheafCocomplex
    {S T : TopCat.{0}} (f : S ⟶ T)
    {F : Sheaf (Opens.grothendieckTopology S) AddCommGrpCat.{0}}
    (I : InjectiveResolution F) :
    CochainComplex (T.Presheaf AddCommGrpCat.{0}) ℕ :=
  ((sheafToPresheaf (Opens.grothendieckTopology T) AddCommGrpCat.{0}).mapHomologicalComplex
    (ComplexShape.up ℕ)).obj
      (((TopCat.Sheaf.pushforward AddCommGrpCat.{0} f).mapHomologicalComplex
        (ComplexShape.up ℕ)).obj I.cocomplex)

noncomputable def pushforwardResolutionPresheafMap
    {S T : TopCat.{0}} (f : S ⟶ T)
    {F G : Sheaf (Opens.grothendieckTopology S) AddCommGrpCat.{0}}
    {I : InjectiveResolution F} {J : InjectiveResolution G}
    (g : I.cocomplex ⟶ J.cocomplex) :
    pushforwardResolutionPresheafCocomplex f I ⟶
      pushforwardResolutionPresheafCocomplex f J :=
  ((sheafToPresheaf (Opens.grothendieckTopology T)
      AddCommGrpCat.{0}).mapHomologicalComplex
        (ComplexShape.up ℕ)).map
    (((TopCat.Sheaf.pushforward AddCommGrpCat.{0} f).mapHomologicalComplex
      (ComplexShape.up ℕ)).map g)

noncomputable def pushforwardResolutionPresheafEvalIso
    {S T : TopCat.{0}} (f : S ⟶ T)
    {F : Sheaf (Opens.grothendieckTopology S) AddCommGrpCat.{0}}
    (I : InjectiveResolution F) (U : Opens T) :
    (((evaluation (Opens T)ᵒᵖ AddCommGrpCat.{0}).obj (.op U)).mapHomologicalComplex
      (ComplexShape.up ℕ)).obj
        (pushforwardResolutionPresheafCocomplex f I) ≅
      sectionsCocomplex S ((Opens.map f).obj U) I.cocomplex :=
  Iso.refl _

noncomputable def presheafEvaluationRestriction
    (T : TopCat.{0}) {U V : Opens T} (k : U ⟶ V) :
    (evaluation (Opens T)ᵒᵖ AddCommGrpCat.{0}).obj (.op V) ⟶
      (evaluation (Opens T)ᵒᵖ AddCommGrpCat.{0}).obj (.op U) where
  app P := P.map k.op
  naturality _ _ α := (α.naturality k.op).symm

noncomputable def pushforwardResolutionPresheafRestriction
    {S T : TopCat.{0}} (f : S ⟶ T)
    {F : Sheaf (Opens.grothendieckTopology S) AddCommGrpCat.{0}}
    (I : InjectiveResolution F) {U V : Opens T} (k : U ⟶ V) :
    (((evaluation (Opens T)ᵒᵖ AddCommGrpCat.{0}).obj
        (.op V)).mapHomologicalComplex (ComplexShape.up ℕ)).obj
          (pushforwardResolutionPresheafCocomplex f I) ⟶
      (((evaluation (Opens T)ᵒᵖ AddCommGrpCat.{0}).obj
        (.op U)).mapHomologicalComplex (ComplexShape.up ℕ)).obj
          (pushforwardResolutionPresheafCocomplex f I) :=
  (NatTrans.mapHomologicalComplex
    (presheafEvaluationRestriction T k) (ComplexShape.up ℕ)).app
      (pushforwardResolutionPresheafCocomplex f I)

lemma pushforwardResolutionPresheafRestriction_eq
    {S T : TopCat.{0}} (f : S ⟶ T)
    {F : Sheaf (Opens.grothendieckTopology S) AddCommGrpCat.{0}}
    (I : InjectiveResolution F) {U V : Opens T} (k : U ⟶ V) :
    pushforwardResolutionPresheafRestriction f I k =
      sectionsCocomplexRestriction S ((Opens.map f).map k) I.cocomplex := by
  rfl

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
noncomputable def pushforwardResolutionPresheafPointwiseHomologyIso
    {S T : TopCat.{0}} (f : S ⟶ T)
    {F : Sheaf (Opens.grothendieckTopology S) AddCommGrpCat.{0}}
    (I : InjectiveResolution F) (U : Opens T) (n : ℕ) :
    (sectionsCocomplex S ((Opens.map f).obj U) I.cocomplex).homology n ≅
      ((pushforwardResolutionPresheafCocomplex f I).homology n).obj (.op U) := by
  letI : ((evaluation (Opens T)ᵒᵖ AddCommGrpCat.{0}).obj
      (Opposite.op U)).PreservesHomology :=
    { preservesKernels := fun _ => by infer_instance
      preservesCokernels := fun _ => by infer_instance }
  exact @ShortComplex.mapHomologyIso _ _ _ _ _ _
    ((pushforwardResolutionPresheafCocomplex f I).sc n)
    ((evaluation (Opens T)ᵒᵖ AddCommGrpCat.{0}).obj (Opposite.op U))
    (Functor.preservesZeroMorphisms_evaluation_obj (Opposite.op U)) _ _
    (Functor.PreservesHomology.preservesLeftHomologyOf
      ((evaluation (Opens T)ᵒᵖ AddCommGrpCat.{0}).obj (Opposite.op U))
      ((pushforwardResolutionPresheafCocomplex f I).sc n))

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
lemma pushforwardResolutionPresheafPointwiseHomologyIso_hom_naturality
    {S T : TopCat.{0}} (f : S ⟶ T)
    {F : Sheaf (Opens.grothendieckTopology S) AddCommGrpCat.{0}}
    (I : InjectiveResolution F) {U V : Opens T} (k : U ⟶ V)
    (n : ℕ) :
    HomologicalComplex.homologyMap
          (sectionsCocomplexRestriction S ((Opens.map f).map k) I.cocomplex) n ≫
        (pushforwardResolutionPresheafPointwiseHomologyIso f I U n).hom =
      (pushforwardResolutionPresheafPointwiseHomologyIso f I V n).hom ≫
        ((pushforwardResolutionPresheafCocomplex f I).homology n).map k.op := by
  letI : ((evaluation (Opens T)ᵒᵖ AddCommGrpCat.{0}).obj
      (Opposite.op U)).PreservesHomology :=
    { preservesKernels := fun _ => by infer_instance
      preservesCokernels := fun _ => by infer_instance }
  letI : ((evaluation (Opens T)ᵒᵖ AddCommGrpCat.{0}).obj
      (Opposite.op V)).PreservesHomology :=
    { preservesKernels := fun _ => by infer_instance
      preservesCokernels := fun _ => by infer_instance }
  letI : ((evaluation (Opens T)ᵒᵖ AddCommGrpCat.{0}).obj
      (Opposite.op U)).PreservesZeroMorphisms :=
    Functor.preservesZeroMorphisms_evaluation_obj (Opposite.op U)
  letI : ((evaluation (Opens T)ᵒᵖ AddCommGrpCat.{0}).obj
      (Opposite.op V)).PreservesZeroMorphisms :=
    Functor.preservesZeroMorphisms_evaluation_obj (Opposite.op V)
  dsimp only [pushforwardResolutionPresheafPointwiseHomologyIso]
  rw [show HomologicalComplex.homologyMap
        (sectionsCocomplexRestriction S ((Opens.map f).map k) I.cocomplex) n =
      ShortComplex.homologyMap
        (((pushforwardResolutionPresheafCocomplex f I).sc n).mapNatTrans
          (presheafEvaluationRestriction T k)) by rfl]
  rw [ShortComplex.homologyMap_mapNatTrans]
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  rfl

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
lemma pushforwardResolutionPresheafPointwiseHomologyIso_hom_coeff_naturality
    {S T : TopCat.{0}} (f : S ⟶ T)
    {F G : Sheaf (Opens.grothendieckTopology S) AddCommGrpCat.{0}}
    (I : InjectiveResolution F) (J : InjectiveResolution G)
    (g : I.cocomplex ⟶ J.cocomplex) (U : Opens T) (n : ℕ) :
    HomologicalComplex.homologyMap
          (sectionsCocomplexMap S ((Opens.map f).obj U) g) n ≫
        (pushforwardResolutionPresheafPointwiseHomologyIso f J U n).hom =
      (pushforwardResolutionPresheafPointwiseHomologyIso f I U n).hom ≫
        ((HomologicalComplex.homologyMap
          (pushforwardResolutionPresheafMap f g) n).app (.op U)) := by
  let E := (evaluation (Opens T)ᵒᵖ AddCommGrpCat.{0}).obj (.op U)
  letI : E.PreservesHomology :=
    { preservesKernels := fun _ => by infer_instance
      preservesCokernels := fun _ => by infer_instance }
  letI : E.PreservesZeroMorphisms :=
    Functor.preservesZeroMorphisms_evaluation_obj (Opposite.op U)
  let L := pushforwardResolutionPresheafCocomplex f I
  let L' := pushforwardResolutionPresheafCocomplex f J
  let ψ := pushforwardResolutionPresheafMap f g
  change ShortComplex.homologyMap
        (E.mapShortComplex.map ((HomologicalComplex.shortComplexFunctor
          (T.Presheaf AddCommGrpCat.{0}) (ComplexShape.up ℕ) n).map ψ)) ≫
      ((L'.sc n).mapHomologyIso E).hom =
    ((L.sc n).mapHomologyIso E).hom ≫
      E.map (ShortComplex.homologyMap
        ((HomologicalComplex.shortComplexFunctor
          (T.Presheaf AddCommGrpCat.{0}) (ComplexShape.up ℕ) n).map ψ))
  exact ShortComplex.mapHomologyIso_hom_naturality
    ((HomologicalComplex.shortComplexFunctor
      (T.Presheaf AddCommGrpCat.{0}) (ComplexShape.up ℕ) n).map ψ) E

noncomputable def extPushforwardResolutionPresheafHomologyIso
    {S T : TopCat.{0}} (f : S ⟶ T)
    (F : Sheaf (Opens.grothendieckTopology S) AddCommGrpCat.{0})
    (I : InjectiveResolution F) (U : Opens T) (n : ℕ) :
    F.H' n ((Opens.map f).obj U) ≅
      ((pushforwardResolutionPresheafCocomplex f I).homology n).obj (.op U) :=
  extSectionsCocomplexHomologyIso S F I ((Opens.map f).obj U) n ≪≫
    pushforwardResolutionPresheafPointwiseHomologyIso f I U n

lemma extPushforwardResolutionPresheafHomologyIso_hom_naturality
    {S T : TopCat.{0}} (f : S ⟶ T)
    (F : Sheaf (Opens.grothendieckTopology S) AddCommGrpCat.{0})
    (I : InjectiveResolution F) {U V : Opens T} (k : U ⟶ V)
    (n : ℕ) :
    (F.cohomologyPresheaf n).map ((Opens.map f).map k).op ≫
        (extPushforwardResolutionPresheafHomologyIso f F I U n).hom =
      (extPushforwardResolutionPresheafHomologyIso f F I V n).hom ≫
        ((pushforwardResolutionPresheafCocomplex f I).homology n).map k.op := by
  dsimp only [extPushforwardResolutionPresheafHomologyIso]
  simp only [Iso.trans_hom]
  rw [← Category.assoc, extSectionsCocomplexHomologyIso_hom_naturality]
  simp only [Category.assoc]
  rw [pushforwardResolutionPresheafPointwiseHomologyIso_hom_naturality]

lemma extPushforwardResolutionPresheafHomologyIso_hom_coeff_naturality
    {S T : TopCat.{0}} (f : S ⟶ T)
    {F G : Sheaf (Opens.grothendieckTopology S) AddCommGrpCat.{0}}
    (g : F ⟶ G) (I : InjectiveResolution F)
    (J : InjectiveResolution G) (φ : InjectiveResolution.Hom I J g)
    (U : Opens T) (n : ℕ) :
    ((Sheaf.cohomologyPresheafFunctor
        (Opens.grothendieckTopology S) n).map g).app
          (.op ((Opens.map f).obj U)) ≫
        (extPushforwardResolutionPresheafHomologyIso f G J U n).hom =
      (extPushforwardResolutionPresheafHomologyIso f F I U n).hom ≫
        ((HomologicalComplex.homologyMap
          (pushforwardResolutionPresheafMap f φ.hom) n).app (.op U)) := by
  dsimp only [extPushforwardResolutionPresheafHomologyIso]
  simp only [Iso.trans_hom]
  rw [← Category.assoc,
    extSectionsCocomplexHomologyIso_hom_coeff_naturality
      S g I J φ ((Opens.map f).obj U) n]
  simp only [Category.assoc]
  rw [pushforwardResolutionPresheafPointwiseHomologyIso_hom_coeff_naturality]

noncomputable def injectiveResolutionCohomologyPresheafIso
    {S T : TopCat.{0}} (f : S ⟶ T)
    (F : Sheaf (Opens.grothendieckTopology S) AddCommGrpCat.{0})
    (I : InjectiveResolution F) (n : ℕ) :
    (Opens.map f).op ⋙ F.cohomologyPresheaf n ≅
      (pushforwardResolutionPresheafCocomplex f I).homology n :=
  NatIso.ofComponents
    (fun U => extPushforwardResolutionPresheafHomologyIso f F I U.unop n)
    (fun {_ _} k =>
      extPushforwardResolutionPresheafHomologyIso_hom_naturality
        f F I k.unop n)

lemma injectiveResolutionCohomologyPresheafIso_hom_coeff_naturality
    {S T : TopCat.{0}} (f : S ⟶ T)
    {F G : Sheaf (Opens.grothendieckTopology S) AddCommGrpCat.{0}}
    (g : F ⟶ G) (I : InjectiveResolution F)
    (J : InjectiveResolution G) (φ : InjectiveResolution.Hom I J g)
    (n : ℕ) :
    Functor.whiskerLeft (Opens.map f).op
        ((Sheaf.cohomologyPresheafFunctor
          (Opens.grothendieckTopology S) n).map g) ≫
        (injectiveResolutionCohomologyPresheafIso f G J n).hom =
      (injectiveResolutionCohomologyPresheafIso f F I n).hom ≫
        HomologicalComplex.homologyMap
          (pushforwardResolutionPresheafMap f φ.hom) n := by
  apply NatTrans.ext
  funext U
  exact extPushforwardResolutionPresheafHomologyIso_hom_coeff_naturality
    f g I J φ U.unop n

noncomputable def pushforwardResolutionSheafificationIso
    {S T : TopCat.{0}} (f : S ⟶ T)
    {F : Sheaf (Opens.grothendieckTopology S) AddCommGrpCat.{0}}
    (I : InjectiveResolution F) :
    (((presheafToSheaf (Opens.grothendieckTopology T)
      AddCommGrpCat.{0}).mapHomologicalComplex (ComplexShape.up ℕ)).obj
        (pushforwardResolutionPresheafCocomplex f I)) ≅
      ((TopCat.Sheaf.pushforward AddCommGrpCat.{0} f).mapHomologicalComplex
        (ComplexShape.up ℕ)).obj I.cocomplex := by
  let K :=
    ((TopCat.Sheaf.pushforward AddCommGrpCat.{0} f).mapHomologicalComplex
      (ComplexShape.up ℕ)).obj I.cocomplex
  exact (Functor.mapHomologicalComplexCompIso
      (asIso (sheafificationAdjunction
        (Opens.grothendieckTopology T) AddCommGrpCat.{0}).counit)
      (ComplexShape.up ℕ)).app K ≪≫
    (Functor.mapHomologicalComplexIdIso
      (Sheaf (Opens.grothendieckTopology T) AddCommGrpCat.{0})
      (ComplexShape.up ℕ)).app K

lemma pushforwardResolutionSheafificationIso_hom_naturality
    {S T : TopCat.{0}} (f : S ⟶ T)
    {F G : Sheaf (Opens.grothendieckTopology S) AddCommGrpCat.{0}}
    {I : InjectiveResolution F} {J : InjectiveResolution G}
    (g : I.cocomplex ⟶ J.cocomplex) :
    ((presheafToSheaf (Opens.grothendieckTopology T)
      AddCommGrpCat.{0}).mapHomologicalComplex (ComplexShape.up ℕ)).map
        (pushforwardResolutionPresheafMap f g) ≫
        (pushforwardResolutionSheafificationIso f J).hom =
      (pushforwardResolutionSheafificationIso f I).hom ≫
        ((TopCat.Sheaf.pushforward AddCommGrpCat.{0} f).mapHomologicalComplex
          (ComplexShape.up ℕ)).map g := by
  let e := Functor.mapHomologicalComplexCompIso
      (asIso (sheafificationAdjunction
        (Opens.grothendieckTopology T) AddCommGrpCat.{0}).counit)
      (ComplexShape.up ℕ) ≪≫
    Functor.mapHomologicalComplexIdIso
      (Sheaf (Opens.grothendieckTopology T) AddCommGrpCat.{0})
      (ComplexShape.up ℕ)
  exact e.hom.naturality
    (((TopCat.Sheaf.pushforward AddCommGrpCat.{0} f).mapHomologicalComplex
      (ComplexShape.up ℕ)).map g)

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
@[reassoc]
lemma presheafToSheaf_mapHomologyIso_inv_naturality
    (T : TopCat.{0})
    [(presheafToSheaf (Opens.grothendieckTopology T)
      AddCommGrpCat.{0}).PreservesZeroMorphisms]
    [(presheafToSheaf (Opens.grothendieckTopology T)
      AddCommGrpCat.{0}).PreservesHomology]
    {L L' : CochainComplex (T.Presheaf AddCommGrpCat.{0}) ℕ}
    (ψ : L ⟶ L') (n : ℕ) :
    (presheafToSheaf (Opens.grothendieckTopology T)
        AddCommGrpCat.{0}).map (HomologicalComplex.homologyMap ψ n) ≫
        ((L'.sc n).mapHomologyIso
          (presheafToSheaf (Opens.grothendieckTopology T)
            AddCommGrpCat.{0})).inv =
      ((L.sc n).mapHomologyIso
          (presheafToSheaf (Opens.grothendieckTopology T)
            AddCommGrpCat.{0})).inv ≫
        HomologicalComplex.homologyMap
          (((presheafToSheaf (Opens.grothendieckTopology T)
            AddCommGrpCat.{0}).mapHomologicalComplex
              (ComplexShape.up ℕ)).map ψ) n := by
  let S :=
    presheafToSheaf (Opens.grothendieckTopology T) AddCommGrpCat.{0}
  letI : S.PreservesZeroMorphisms := by
    dsimp only [S]
    infer_instance
  letI : S.PreservesHomology :=
    by
      dsimp only [S]
      infer_instance
  exact ShortComplex.mapHomologyIso_inv_naturality
    ((HomologicalComplex.shortComplexFunctor
      (T.Presheaf AddCommGrpCat.{0}) (ComplexShape.up ℕ) n).map ψ) S

@[reassoc]
lemma pushforwardResolutionSheafificationHomologyIso_hom_naturality
    {S T : TopCat.{0}} (f : S ⟶ T)
    {F G : Sheaf (Opens.grothendieckTopology S) AddCommGrpCat.{0}}
    {I : InjectiveResolution F} {J : InjectiveResolution G}
    (g : I.cocomplex ⟶ J.cocomplex) (n : ℕ) :
    HomologicalComplex.homologyMap
          (((presheafToSheaf (Opens.grothendieckTopology T)
            AddCommGrpCat.{0}).mapHomologicalComplex
              (ComplexShape.up ℕ)).map
                (pushforwardResolutionPresheafMap f g)) n ≫
        (HomologicalComplex.homologyMapIso
          (pushforwardResolutionSheafificationIso f J) n).hom =
      (HomologicalComplex.homologyMapIso
          (pushforwardResolutionSheafificationIso f I) n).hom ≫
        HomologicalComplex.homologyMap
          (((TopCat.Sheaf.pushforward AddCommGrpCat.{0} f).mapHomologicalComplex
            (ComplexShape.up ℕ)).map g) n := by
  simp only [HomologicalComplex.homologyMapIso_hom]
  rw [← HomologicalComplex.homologyMap_comp]
  rw [pushforwardResolutionSheafificationIso_hom_naturality]
  rw [HomologicalComplex.homologyMap_comp]

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
noncomputable def rightDerivedPushforwardIsoRightDerived
    (f : X ⟶ Y) (M : X.Modules)
    (I : InjectiveResolution M.sheaf) (n : ℕ) :
    rightDerivedPushforward f M n ≅
      ((TopCat.Sheaf.pushforward AddCommGrpCat.{0} f.base).rightDerived n).obj
        M.sheaf := by
  let L := pushforwardResolutionPresheafCocomplex f.base I
  let S :=
    presheafToSheaf (Opens.grothendieckTopology Y) AddCommGrpCat.{0}
  letI : S.Additive := by
    dsimp only [S]
    infer_instance
  letI : S.PreservesZeroMorphisms := by
    dsimp only [S]
    infer_instance
  letI : S.PreservesHomology :=
    { preservesKernels := fun _ => by infer_instance
      preservesCokernels := fun _ => by infer_instance }
  exact S.mapIso
      (cohomologyPresheafIso f M n ≪≫
        injectiveResolutionCohomologyPresheafIso f.base M.sheaf I n) ≪≫
    ((L.sc n).mapHomologyIso S).symm ≪≫
    HomologicalComplex.homologyMapIso
      (pushforwardResolutionSheafificationIso f.base I) n ≪≫
    (I.isoRightDerivedObj
      (TopCat.Sheaf.pushforward AddCommGrpCat.{0} f.base) n).symm

set_option maxHeartbeats 4000000 in
set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
lemma rightDerivedPushforwardMap_comp_injectiveResolutionCohomologyPresheafIso
    (f : X ⟶ Y) {M N : X.Modules} (g : M ⟶ N)
    (I : InjectiveResolution M.sheaf)
    (J : InjectiveResolution N.sheaf)
    (φ : InjectiveResolution.Hom I J
      ((SheafOfModules.toSheaf X.ringCatSheaf).map g))
    (n : ℕ) :
    rightDerivedPushforwardMap f g n ≫
        (presheafToSheaf (Opens.grothendieckTopology Y)
          AddCommGrpCat.{0}).map
            ((cohomologyPresheafIso f N n).hom ≫
              (injectiveResolutionCohomologyPresheafIso
                f.base N.sheaf J n).hom) =
      (presheafToSheaf (Opens.grothendieckTopology Y)
          AddCommGrpCat.{0}).map
            ((cohomologyPresheafIso f M n).hom ≫
              (injectiveResolutionCohomologyPresheafIso
                f.base M.sheaf I n).hom) ≫
        (presheafToSheaf (Opens.grothendieckTopology Y)
          AddCommGrpCat.{0}).map
            (HomologicalComplex.homologyMap
              (pushforwardResolutionPresheafMap f.base φ.hom) n) := by
  let S :=
    presheafToSheaf (Opens.grothendieckTopology Y) AddCommGrpCat.{0}
  let τ := Functor.whiskerLeft (Opens.map f.base).op
    ((Sheaf.cohomologyPresheafFunctor
      (Opens.grothendieckTopology X) n).map
        ((SheafOfModules.toSheaf X.ringCatSheaf).map g))
  change S.map τ ≫
      S.map (injectiveResolutionCohomologyPresheafIso
        f.base N.sheaf J n).hom =
    S.map (injectiveResolutionCohomologyPresheafIso
        f.base M.sheaf I n).hom ≫
      S.map (HomologicalComplex.homologyMap
        (pushforwardResolutionPresheafMap f.base φ.hom) n)
  rw [← S.map_comp, injectiveResolutionCohomologyPresheafIso_hom_coeff_naturality
    f.base ((SheafOfModules.toSheaf X.ringCatSheaf).map g) I J φ n]
  rw [S.map_comp]

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
@[reassoc]
lemma rightDerivedPushforwardIsoRightDerived_hom_naturality
    (f : X ⟶ Y) {M N : X.Modules} (g : M ⟶ N)
    (I : InjectiveResolution M.sheaf)
    (J : InjectiveResolution N.sheaf)
    (φ : InjectiveResolution.Hom I J
      ((SheafOfModules.toSheaf X.ringCatSheaf).map g))
    (n : ℕ) :
    rightDerivedPushforwardMap f g n ≫
        (rightDerivedPushforwardIsoRightDerived f N J n).hom =
      (rightDerivedPushforwardIsoRightDerived f M I n).hom ≫
        ((TopCat.Sheaf.pushforward AddCommGrpCat.{0} f.base).rightDerived n).map
          ((SheafOfModules.toSheaf X.ringCatSheaf).map g) := by
  let S :=
    presheafToSheaf (Opens.grothendieckTopology Y) AddCommGrpCat.{0}
  let A := TopCat.Sheaf.pushforward AddCommGrpCat.{0} f.base
  let L := pushforwardResolutionPresheafCocomplex f.base I
  let L' := pushforwardResolutionPresheafCocomplex f.base J
  let ψ := pushforwardResolutionPresheafMap f.base φ.hom
  letI : S.Additive := by
    dsimp only [S]
    infer_instance
  letI : S.PreservesZeroMorphisms := by
    dsimp only [S]
    infer_instance
  letI : S.PreservesHomology :=
    { preservesKernels := fun _ => by infer_instance
      preservesCokernels := fun _ => by infer_instance }
  letI : A.Additive := by
    dsimp only [A]
    infer_instance
  dsimp only [rightDerivedPushforwardIsoRightDerived]
  simp only [Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom, Category.assoc]
  rw [← Category.assoc,
    rightDerivedPushforwardMap_comp_injectiveResolutionCohomologyPresheafIso
      f g I J φ n]
  simp only [Category.assoc]
  rw [presheafToSheaf_mapHomologyIso_inv_naturality_assoc Y ψ n]
  rw [pushforwardResolutionSheafificationHomologyIso_hom_naturality_assoc
    f.base φ.hom n]
  have hφ :
      (A.mapHomologicalComplex (ComplexShape.up ℕ) ⋙
          HomologicalComplex.homologyFunctor
            (TopCat.Sheaf AddCommGrpCat.{0} Y) (ComplexShape.up ℕ) n).map φ.hom =
        HomologicalComplex.homologyMap
          ((A.mapHomologicalComplex (ComplexShape.up ℕ)).map φ.hom) n := rfl
  rw [← hφ]
  rw [← InjectiveResolution.isoRightDerivedObj_inv_naturality
    ((SheafOfModules.toSheaf X.ringCatSheaf).map g)
    I J φ.hom φ.ι_f_zero_comp_hom_f_zero A n]

@[reassoc]
lemma rightDerivedPushforwardIsoRightDerived_inv_naturality
    (f : X ⟶ Y) {M N : X.Modules} (g : M ⟶ N)
    (I : InjectiveResolution M.sheaf)
    (J : InjectiveResolution N.sheaf)
    (φ : InjectiveResolution.Hom I J
      ((SheafOfModules.toSheaf X.ringCatSheaf).map g))
    (n : ℕ) :
    ((TopCat.Sheaf.pushforward AddCommGrpCat.{0} f.base).rightDerived n).map
          ((SheafOfModules.toSheaf X.ringCatSheaf).map g) ≫
        (rightDerivedPushforwardIsoRightDerived f N J n).inv =
      (rightDerivedPushforwardIsoRightDerived f M I n).inv ≫
        rightDerivedPushforwardMap f g n := by
  apply (Iso.comp_inv_eq
    (rightDerivedPushforwardIsoRightDerived f N J n)).2
  calc
    _ = (rightDerivedPushforwardIsoRightDerived f M I n).inv ≫
        (rightDerivedPushforwardMap f g n ≫
          (rightDerivedPushforwardIsoRightDerived f N J n).hom) := by
      rw [rightDerivedPushforwardIsoRightDerived_hom_naturality
        f g I J φ n]
      rw [← Category.assoc, Iso.inv_hom_id, Category.id_comp]
    _ = ((rightDerivedPushforwardIsoRightDerived f M I n).inv ≫
        rightDerivedPushforwardMap f g n) ≫
          (rightDerivedPushforwardIsoRightDerived f N J n).hom :=
      (Category.assoc _ _ _).symm

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
noncomputable def compIsoOfIsZero
    (h : X ⟶ Y) (g : Y ⟶ Z) (M : X.Modules)
    (hpos : ∀ q : ℕ,
      IsZero (rightDerivedPushforward h M (q + 1))) (n : ℕ) :
    rightDerivedPushforward (h ≫ g) M n ≅
      rightDerivedPushforward g
        ((Scheme.Modules.pushforward h).obj M) n := by
  let I := injectiveResolution M.sheaf
  let N := (Scheme.Modules.pushforward h).obj M
  let J := injectiveResolution N.sheaf
  let A := TopCat.Sheaf.pushforward AddCommGrpCat.{0} h.base
  let B := TopCat.Sheaf.pushforward AddCommGrpCat.{0} g.base
  letI : A.PreservesInjectiveObjects := by
    dsimp only [A]
    exact sheafPushforward_preservesInjectiveObjects h.base
  have hpos' : ∀ q : ℕ,
      IsZero ((A.rightDerived (q + 1)).obj M.sheaf) :=
    fun q => (hpos q).of_iso
      (rightDerivedPushforwardIsoRightDerived h M I (q + 1)).symm
  exact rightDerivedPushforwardIsoRightDerived (h ≫ g) M I n ≪≫
    rightDerivedCompIsoOfIsZero A B M.sheaf hpos' n ≪≫
    (rightDerivedPushforwardIsoRightDerived g N J n).symm

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
lemma compIsoOfIsZero_naturality
    (h : X ⟶ Y) (g : Y ⟶ Z) {M N : X.Modules} (φ : M ⟶ N)
    (hM : ∀ q : ℕ,
      IsZero (rightDerivedPushforward h M (q + 1)))
    (hN : ∀ q : ℕ,
      IsZero (rightDerivedPushforward h N (q + 1)))
    (n : ℕ) :
    rightDerivedPushforwardMap (h ≫ g) φ n ≫
        (compIsoOfIsZero h g N hN n).hom =
      (compIsoOfIsZero h g M hM n).hom ≫
        rightDerivedPushforwardMap g
          ((Scheme.Modules.pushforward h).map φ) n := by
  let A := TopCat.Sheaf.pushforward AddCommGrpCat.{0} h.base
  let B := TopCat.Sheaf.pushforward AddCommGrpCat.{0} g.base
  let IM := injectiveResolution M.sheaf
  let IN := injectiveResolution N.sheaf
  let PM := (Scheme.Modules.pushforward h).obj M
  let PN := (Scheme.Modules.pushforward h).obj N
  let JM := injectiveResolution PM.sheaf
  let JN := injectiveResolution PN.sheaf
  let φ₀ := (SheafOfModules.toSheaf X.ringCatSheaf).map φ
  let φ₁ := (SheafOfModules.toSheaf Y.ringCatSheaf).map
    ((Scheme.Modules.pushforward h).map φ)
  let α : InjectiveResolution.Hom IM IN φ₀ :=
    { hom := InjectiveResolution.desc φ₀ IN IM
      ι_f_zero_comp_hom_f_zero :=
        InjectiveResolution.desc_commutes_zero φ₀ IN IM }
  let β : InjectiveResolution.Hom JM JN φ₁ :=
    { hom := InjectiveResolution.desc φ₁ JN JM
      ι_f_zero_comp_hom_f_zero :=
        InjectiveResolution.desc_commutes_zero φ₁ JN JM }
  letI : A.PreservesInjectiveObjects := by
    dsimp only [A]
    exact sheafPushforward_preservesInjectiveObjects h.base
  have hφ₁ : φ₁ = A.map φ₀ := rfl
  have hcomp :
      ((TopCat.Sheaf.pushforward AddCommGrpCat.{0}
          (h ≫ g).base).rightDerived n).map φ₀ =
        ((A ⋙ B).rightDerived n).map φ₀ := rfl
  have hM' : ∀ q : ℕ,
      IsZero ((A.rightDerived (q + 1)).obj M.sheaf) :=
    fun q => (hM q).of_iso
      (rightDerivedPushforwardIsoRightDerived h M IM (q + 1)).symm
  have hN' : ∀ q : ℕ,
      IsZero ((A.rightDerived (q + 1)).obj N.sheaf) :=
    fun q => (hN q).of_iso
      (rightDerivedPushforwardIsoRightDerived h N IN (q + 1)).symm
  dsimp only [compIsoOfIsZero]
  simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc]
  rw [rightDerivedPushforwardIsoRightDerived_hom_naturality_assoc
    (h ≫ g) φ IM IN α n]
  rw [hcomp]
  rw [rightDerivedCompIsoOfIsZero_hom_naturality_assoc
    A B φ₀ hM' hN' n]
  rw [← hφ₁]
  dsimp only [B, φ₁]
  rw [rightDerivedPushforwardIsoRightDerived_inv_naturality
    g ((Scheme.Modules.pushforward h).map φ) JM JN β n]

/-- Naturality of the collapse for a global coefficient endomorphism.

This is not the local sectionwise scalar compatibility required to upgrade the
collapse to an isomorphism of module sheaves. -/
lemma compIsoOfIsZero_scalarEndomorphism
    (h : X ⟶ Y) (g : Y ⟶ Z) (M : X.Modules)
    (scalar : M ⟶ M)
    (hpos : ∀ q : ℕ,
      IsZero (rightDerivedPushforward h M (q + 1)))
    (n : ℕ) :
    rightDerivedPushforwardMap (h ≫ g) scalar n ≫
        (compIsoOfIsZero h g M hpos n).hom =
      (compIsoOfIsZero h g M hpos n).hom ≫
        rightDerivedPushforwardMap g
          ((Scheme.Modules.pushforward h).map scalar) n :=
  compIsoOfIsZero_naturality h g scalar hpos hpos n

/-- Compatibility of the collapse with a scalar defined on the global top
open.  The local sectionwise version additionally requires the unresolved
open-restriction comparison. -/
lemma compIsoOfIsZero_globalScalar
    (h : X ⟶ Y) (g : Y ⟶ Z) (M : X.Modules)
    (r : Γ(Z, ⊤))
    (hpos : ∀ q : ℕ,
      IsZero (rightDerivedPushforward h M (q + 1)))
    (n : ℕ) :
    rightDerivedPushforwardMap (h ≫ g)
        (globalScalarHom M ((h ≫ g).appTop r)) n ≫
          (compIsoOfIsZero h g M hpos n).hom =
      (compIsoOfIsZero h g M hpos n).hom ≫
        rightDerivedPushforwardMap g
          (globalScalarHom ((Scheme.Modules.pushforward h).obj M)
            (g.appTop r)) n := by
  rw [show (h ≫ g).appTop r = h.appTop (g.appTop r) by
    exact ConcreteCategory.congr_hom (Scheme.Hom.comp_appTop h g) r]
  rw [← pushforward_globalScalarHom h M (g.appTop r)]
  exact compIsoOfIsZero_scalarEndomorphism h g M
    (globalScalarHom M (h.appTop (g.appTop r))) hpos n

structure LerayFilteredTotal (h : X ⟶ Y) (g : Y ⟶ Z)
    (F : TopCat.Sheaf AddCommGrpCat.{0} X) where
  resolutionData : LerayResolutionData h g F
  total : CochainComplex (TopCat.Sheaf AddCommGrpCat.{0} Z) ℕ
  total_eq : total = resolutionData.total
  column : ℕ → CochainComplex (TopCat.Sheaf AddCommGrpCat.{0} Z) ℕ
  column_eq : column = resolutionData.columnComplex
  inclusion : ∀ p, column p ⟶ total
  transition : ∀ p, column (p + 1) ⟶ column p
  transition_inclusion : ∀ p,
    transition p ≫ inclusion p = inclusion (p + 1)
  columnDegree : ℕ × ℕ → ℕ
  columnDegree_eq : columnDegree = Prod.fst

noncomputable def lerayFilteredTotal (h : X ⟶ Y) (g : Y ⟶ Z)
    (F : TopCat.Sheaf AddCommGrpCat.{0} X) : LerayFilteredTotal h g F where
  resolutionData := lerayResolutionData h g F
  total := (lerayResolutionData h g F).total
  total_eq := rfl
  column := (lerayResolutionData h g F).columnComplex
  column_eq := rfl
  inclusion := (lerayResolutionData h g F).columnInclusion
  transition := (lerayResolutionData h g F).columnTransitionHom
  transition_inclusion p := by
    apply HomologicalComplex.hom_ext
    intro n
    exact (lerayResolutionData h g F).columnTransition_ι p n
  columnDegree := Prod.fst
  columnDegree_eq := rfl

noncomputable def leraySpectralObject (h : X ⟶ Y) (g : Y ⟶ Z)
    (F : TopCat.Sheaf AddCommGrpCat.{0} X) :
    CategoryTheory.Triangulated.SpectralObject
      (HomotopyCategory (TopCat.Sheaf AddCommGrpCat.{0} Z)
        (ComplexShape.up ℤ)) ℕᵒᵖ :=
  (lerayResolutionData h g F).spectralObject

end

end Submission.HigherDirectImage

namespace Submission.ProjectiveMorphisms

noncomputable section

theorem closedImmersion_higherDirectImage_isZero
    {X Y : Scheme.{0}} (i : X ⟶ Y) [IsClosedImmersion i]
    (M : X.Modules) (n : ℕ) :
    IsZero (HigherDirectImage.rightDerivedPushforward i M (n + 1)) := by
  let A := TopCat.Sheaf.pushforward AddCommGrpCat.{0} i.base
  let I := injectiveResolution M.sheaf
  letI : A.Additive := by
    dsimp only [A]
    infer_instance
  letI : A.PreservesZeroMorphisms := by
    dsimp only [A]
    infer_instance
  letI : A.PreservesHomology := by
    dsimp only [A]
    exact closedImmersion_pushforward_preservesHomology i
  have hI : I.cocomplex.ExactAt (n + 1) :=
    (quasiIsoAt_iff_exactAt I.ι (n + 1)
      (CochainComplex.exactAt_succ_single_obj M.sheaf n)).mp inferInstance
  have hMap : IsZero
      (((A.mapHomologicalComplex (ComplexShape.up ℕ)).obj I.cocomplex).homology
        (n + 1)) := by
    change IsZero (((I.cocomplex.sc (n + 1)).map A).homology)
    exact IsZero.of_iso (A.map_isZero hI.isZero_homology)
      ((I.cocomplex.sc (n + 1)).mapHomologyIso A)
  have hDerived :
      IsZero ((A.rightDerived (n + 1)).obj M.sheaf) :=
    IsZero.of_iso hMap (I.isoRightDerivedObj A (n + 1))
  exact IsZero.of_iso hDerived
    (HigherDirectImage.rightDerivedPushforwardIsoRightDerived
      i M I (n + 1))

end

end Submission.ProjectiveMorphisms
