-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Topology/SphereSeparation/SingularSubdivision.lean, DifferentialGeometry/Topology/SphereSeparation/BarycentricFacePairing.lean, DifferentialGeometry/Topology/SphereSeparation/SubdivisionBoundary.lean, DifferentialGeometry/Topology/SphereSeparation/SubdivisionOperator.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Mathlib.AlgebraicTopology.SimplicialSet.Subdivision
import Mathlib.AlgebraicTopology.SingularHomology.HomotopyInvariance
import Mathlib.Algebra.Category.ModuleCat.Colimits
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.Order.Interval.Finset.Fin
import Submission.DG.Topology.Simplex.Coordinates
import Mathlib.Data.Fin.SuccPredOrder
import Submission.DG.Topology.SphereSeparation.PermutationDeletion

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Topology/SphereSeparation/SingularSubdivision.lean ======
section


set_option autoImplicit false

open CategoryTheory
open Convexity.StdSimplex
open CategoryTheory.Limits
open PartialOrder
open Simplicial
open scoped Simplicial

namespace DifferentialGeometry.Topology.SphereSeparation




def uliftOrderHom {α β : Type} [Preorder α] [Preorder β]
    (f : α →o β) : ULift α →o ULift β where
  toFun x := ULift.up (f x.down)
  monotone' _ _ h := f.monotone h


noncomputable def nonemptyFaceLastVertex {n : ℕ}
    (A : NonemptyFiniteChains (ULift (Fin (n + 1)))) :
    ULift (Fin (n + 1)) :=
  A.finset.max' A.nonempty


theorem nonemptyFaceLastVertex_mono {n : ℕ}
    {A B : NonemptyFiniteChains (ULift (Fin (n + 1)))}
    (h : A ≤ B) :
    nonemptyFaceLastVertex A ≤ nonemptyFaceLastVertex B :=
  Finset.max'_subset A.nonempty h


noncomputable def nonemptyFaceLastVertexOrderHom (n : ℕ) :
    NonemptyFiniteChains (ULift (Fin (n + 1))) →o
      ULift (Fin (n + 1)) where
  toFun := nonemptyFaceLastVertex
  monotone' _ _ := nonemptyFaceLastVertex_mono

theorem nonemptyFaceLastVertex_map
    {m n : ℕ} (f : Fin (m + 1) →o Fin (n + 1))
    (A : NonemptyFiniteChains (ULift (Fin (m + 1)))) :
    nonemptyFaceLastVertex (A.map (uliftOrderHom f)) =
      ULift.up (f (nonemptyFaceLastVertex A).down) := by
  classical
  unfold nonemptyFaceLastVertex
  rw [Finset.max'_eq_iff]
  constructor
  · rw [NonemptyFiniteChains.mem_map_iff]
    exact ⟨A.finset.max' A.nonempty, A.finset.max'_mem A.nonempty, rfl⟩
  · intro b hb
    rw [NonemptyFiniteChains.mem_map_iff] at hb
    obtain ⟨a, ha, rfl⟩ := hb
    exact (uliftOrderHom f).monotone (A.finset.le_max' a ha)




noncomputable def simplexCategoryLastVertex :
    SimplexCategory.toPartOrd ⋙ PartOrd.nonemptyFiniteChainsFunctor ⟶
      SimplexCategory.toPartOrd where
  app n := PartOrd.ofHom (nonemptyFaceLastVertexOrderHom n.len)
  naturality {m n} f := by
    ext A
    exact nonemptyFaceLastVertex_map f.toOrderHom A

def standardSimplexNerveIso :
    SSet.stdSimplex ≅ SimplexCategory.toPartOrd ⋙ PartOrd.nerveFunctor :=
  NatIso.ofComponents
    (fun n => SSet.stdSimplex.isoNerve n.len)
    (fun {m n} f => by
      ext d s
      rfl)


noncomputable def subdividedStandardSimplexLastVertex :
    SimplexCategory.sd ⟶ SSet.stdSimplex :=
  Functor.whiskerRight simplexCategoryLastVertex PartOrd.nerveFunctor ≫
    standardSimplexNerveIso.inv



noncomputable def SSet.barycentricSubdivisionLastVertex :
    SSet.sd ⟶ 𝟭 SSet :=
  SSet.sd.descOfIsLeftKanExtension SSet.stdSimplex.sdIso.inv (𝟭 SSet)
    (subdividedStandardSimplexLastVertex ≫
      (Functor.rightUnitor SSet.stdSimplex).inv)

theorem barycentricSubdivisionLastVertex_standardSimplex :
    SSet.stdSimplex.sdIso.inv ≫
        Functor.whiskerLeft SSet.stdSimplex
          SSet.barycentricSubdivisionLastVertex =
      subdividedStandardSimplexLastVertex ≫
        (Functor.rightUnitor SSet.stdSimplex).inv :=
  SSet.sd.descOfIsLeftKanExtension_fac _ _ _

noncomputable def barycentricSubdivisionChainMap
    {C : Type} [Category C] [Preadditive C] [HasCoproducts.{0} C]
    (X : SSet) (R : C) :
    (SSet.sd.obj X).chainComplex R ⟶ X.chainComplex R :=
  SSet.chainComplexMap (SSet.barycentricSubdivisionLastVertex.app X) R


theorem barycentricSubdivisionChainMap_naturality
    {C : Type} [Category C] [Preadditive C] [HasCoproducts.{0} C]
    {X Y : SSet} (f : X ⟶ Y) (R : C) :
    barycentricSubdivisionChainMap X R ≫ SSet.chainComplexMap f R =
      SSet.chainComplexMap (SSet.sd.map f) R ≫
        barycentricSubdivisionChainMap Y R := by
  change ((SSet.chainComplexFunctor C).obj R).map
      (SSet.barycentricSubdivisionLastVertex.app X) ≫
        ((SSet.chainComplexFunctor C).obj R).map f =
    ((SSet.chainComplexFunctor C).obj R).map (SSet.sd.map f) ≫
      ((SSet.chainComplexFunctor C).obj R).map
        (SSet.barycentricSubdivisionLastVertex.app Y)
  rw [← Functor.map_comp, ← Functor.map_comp]
  have h := (SSet.barycentricSubdivisionLastVertex.naturality f).symm
  rw [Functor.id_map] at h
  exact congr_arg (((SSet.chainComplexFunctor C).obj R).map) h



noncomputable def nonemptyFaceBarycenter {n : ℕ}
    (A : Finset (Fin (n + 1))) (hA : A.Nonempty) :
    coordinateSet ℝ (Fin (n + 1)) := by
  let : Nonempty A := hA.coe_sort
  exact coordinateMap Subtype.val
    (coordinateBarycenter : coordinateSet ℝ A)

@[simp]
theorem nonemptyFaceBarycenter_apply {n : ℕ}
    (A : Finset (Fin (n + 1))) (hA : A.Nonempty)
    (i : Fin (n + 1)) :
    nonemptyFaceBarycenter A hA i =
      if i ∈ A then (A.card : ℝ)⁻¹ else 0 := by
  classical
  unfold nonemptyFaceBarycenter
  dsimp only [coordinateMap, coordinateBarycenter]
  change (FunOnFinite.linearMap ℝ ℝ Subtype.val
    (fun _ : A => (Fintype.card A : ℝ)⁻¹)) i = _
  rw [FunOnFinite.linearMap_apply_apply]
  by_cases hi : i ∈ A
  · have hfilter :
        Finset.univ.filter (fun x : A => (x : Fin (n + 1)) = i) =
          {⟨i, hi⟩} := by
      ext x
      simp [Subtype.ext_iff]
    rw [hfilter]
    simp only [Finset.sum_singleton, ite_eq_left hi, Fintype.card_coe]
  · simp [hi]

noncomputable def affineStandardSimplexMap
    {ι κ : Type} [Fintype ι] [Fintype κ]
    (v : ι → coordinateSet ℝ κ) :
    C(coordinateSet ℝ ι, coordinateSet ℝ κ) where
  toFun x :=
    ⟨fun k => ∑ i, x.val i * (v i).val k, by
      constructor
      · intro k
        exact Finset.sum_nonneg fun i _ =>
          mul_nonneg (x.property.1 i) ((v i).property.1 k)
      · rw [Finset.sum_comm]
        simp_rw [← Finset.mul_sum, (fun i => (v i).property.2), mul_one]
        exact x.property.2⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    apply continuous_pi
    intro k
    exact continuous_finsetSum Finset.univ fun i _ =>
      ((continuous_apply i).comp continuous_subtype_val).mul continuous_const

@[simp]
theorem affineStandardSimplexMap_apply
    {ι κ : Type} [Fintype ι] [Fintype κ]
    (v : ι → coordinateSet ℝ κ) (x : coordinateSet ℝ ι) (k : κ) :
    affineStandardSimplexMap v x k = ∑ i, x.val i * (v i).val k :=
  rfl

@[simp]
theorem affineStandardSimplexMap_vertex
    {ι κ : Type} [Fintype ι] [Fintype κ]
    [DecidableEq ι] (v : ι → coordinateSet ℝ κ) (i : ι) :
    affineStandardSimplexMap v (coordinateSingle i) = v i := by
  classical
  ext k
  change ∑ j, (coordinateSingle i : coordinateSet ℝ ι).val j * (v j).val k = (v i).val k
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hji
    simp [Pi.single_eq_of_ne hji]
  · simp


noncomputable def barycentricPrefix {n : ℕ}
    (σ : Equiv.Perm (Fin (n + 1))) (k : Fin (n + 1)) :
    Finset (Fin (n + 1)) :=
  (Finset.Iic k).image σ

theorem barycentricPrefix_nonempty {n : ℕ}
    (σ : Equiv.Perm (Fin (n + 1))) (k : Fin (n + 1)) :
    (barycentricPrefix σ k).Nonempty := by
  classical
  exact ⟨σ k, Finset.mem_image.2 ⟨k, by simp, rfl⟩⟩

@[simp]
theorem mem_barycentricPrefix_iff {n : ℕ}
    (σ : Equiv.Perm (Fin (n + 1))) (k i : Fin (n + 1)) :
    i ∈ barycentricPrefix σ k ↔ σ.symm i ≤ k := by
  classical
  rw [barycentricPrefix, Finset.mem_image]
  constructor
  · rintro ⟨a, ha, rfl⟩
    simpa using ha
  · intro hi
    exact ⟨σ.symm i, by simpa, σ.apply_symm_apply i⟩


theorem barycentricPrefix_mono {n : ℕ}
    (σ : Equiv.Perm (Fin (n + 1))) :
    Monotone (barycentricPrefix σ) := by
  intro k l hkl i hi
  rw [mem_barycentricPrefix_iff] at hi ⊢
  exact hi.trans hkl

@[simp]
theorem barycentricPrefix_card {n : ℕ}
    (σ : Equiv.Perm (Fin (n + 1))) (k : Fin (n + 1)) :
    (barycentricPrefix σ k).card = k + 1 := by
  classical
  rw [barycentricPrefix, Finset.card_image_of_injective _ σ.injective,
    Fin.card_Iic]

@[simp]
theorem barycentricPrefix_last {n : ℕ}
    (σ : Equiv.Perm (Fin (n + 1))) :
    barycentricPrefix σ (Fin.last n) = Finset.univ := by
  ext i
  simp only [mem_barycentricPrefix_iff, Finset.mem_univ, iff_true]
  exact Fin.le_last _

theorem barycentricPrefixBarycenter_apply {n : ℕ}
    (σ : Equiv.Perm (Fin (n + 1))) (k i : Fin (n + 1)) :
    nonemptyFaceBarycenter (barycentricPrefix σ k)
        (barycentricPrefix_nonempty σ k) i =
      if σ.symm i ≤ k then ((k : ℕ) + 1 : ℝ)⁻¹ else 0 := by
  rw [nonemptyFaceBarycenter_apply, barycentricPrefix_card]
  simp

noncomputable def barycentricContractionFactor (n : ℕ) : ℝ :=
  (n : ℝ) / (n + 1)

theorem barycentricContractionFactor_nonneg (n : ℕ) :
    0 ≤ barycentricContractionFactor n := by
  exact div_nonneg (Nat.cast_nonneg n) (by positivity)

theorem barycentricContractionFactor_lt_one (n : ℕ) :
    barycentricContractionFactor n < 1 := by
  rw [barycentricContractionFactor, div_lt_one (by positivity)]
  norm_num

private theorem inv_natSucc_sub_inv_natSucc_le_barycentricContractionFactor
    {n k l : ℕ} (hln : l ≤ n) :
    ((k : ℝ) + 1)⁻¹ - ((l : ℝ) + 1)⁻¹ ≤
      barycentricContractionFactor n := by
  have hk : ((k : ℝ) + 1)⁻¹ ≤ 1 := by
    apply inv_le_one_of_one_le₀
    norm_num
  have hnl : ((n : ℝ) + 1)⁻¹ ≤ ((l : ℝ) + 1)⁻¹ := by
    apply (inv_le_inv₀ (by positivity) (by positivity)).2
    exact_mod_cast Nat.add_le_add_right hln 1
  calc
    ((k : ℝ) + 1)⁻¹ - ((l : ℝ) + 1)⁻¹ ≤
        1 - ((n : ℝ) + 1)⁻¹ := sub_le_sub hk hnl
    _ = barycentricContractionFactor n := by
      rw [barycentricContractionFactor]
      field_simp
      ring

private theorem inv_natSucc_le_barycentricContractionFactor
    {n l : ℕ} (hl : 1 ≤ l) (hln : l ≤ n) :
    ((l : ℝ) + 1)⁻¹ ≤ barycentricContractionFactor n := by
  rw [barycentricContractionFactor, inv_eq_one_div,
    div_le_div_iff₀ (by positivity) (by positivity)]
  norm_cast
  nlinarith

theorem dist_barycentricPrefixBarycenter_apply_le_of_le {n : ℕ}
    (σ : Equiv.Perm (Fin (n + 1))) {k l : Fin (n + 1)} (hkl : k ≤ l)
    (i : Fin (n + 1)) :
    dist
        (nonemptyFaceBarycenter (barycentricPrefix σ k)
          (barycentricPrefix_nonempty σ k) i)
        (nonemptyFaceBarycenter (barycentricPrefix σ l)
          (barycentricPrefix_nonempty σ l) i) ≤
      barycentricContractionFactor n := by
  rw [barycentricPrefixBarycenter_apply,
    barycentricPrefixBarycenter_apply, Real.dist_eq]
  by_cases hik : σ.symm i ≤ k
  · have hil : σ.symm i ≤ l := hik.trans hkl
    rw [ite_eq_left hik, ite_eq_left hil]
    have hinv : ((l : ℝ) + 1)⁻¹ ≤ ((k : ℝ) + 1)⁻¹ := by
      apply (inv_le_inv₀ (by positivity) (by positivity)).2
      exact_mod_cast Nat.add_le_add_right (show (k : ℕ) ≤ l from hkl) 1
    rw [abs_of_nonneg (sub_nonneg.2 hinv)]
    exact inv_natSucc_sub_inv_natSucc_le_barycentricContractionFactor
      (Nat.le_of_lt_succ l.isLt)
  · rw [ite_eq_right hik]
    by_cases hil : σ.symm i ≤ l
    · rw [ite_eq_left hil, zero_sub, abs_neg, abs_of_nonneg (by positivity)]
      have hlt : k < l := lt_of_le_of_ne hkl fun h => hik (h ▸ hil)
      exact inv_natSucc_le_barycentricContractionFactor
        (Nat.succ_le_iff.2 (Nat.zero_lt_of_lt (show (k : ℕ) < l from hlt)))
        (Nat.le_of_lt_succ l.isLt)
    · rw [ite_eq_right hil, sub_zero, abs_zero]
      exact barycentricContractionFactor_nonneg n

noncomputable def barycentricPermutationSimplexMap {n : ℕ}
    (σ : Equiv.Perm (Fin (n + 1))) :
    C(coordinateSet ℝ (Fin (n + 1)), coordinateSet ℝ (Fin (n + 1))) :=
  affineStandardSimplexMap fun k =>
    nonemptyFaceBarycenter (barycentricPrefix σ k)
      (barycentricPrefix_nonempty σ k)

theorem dist_affineStandardSimplexMap_le_of_pairwise
    {ι κ : Type} [Fintype ι] [Fintype κ]
    (v : ι → coordinateSet ℝ κ) {r : ℝ} (hr : 0 ≤ r)
    (hv : ∀ i j k, dist ((v i).val k) ((v j).val k) ≤ r)
    (x y : coordinateSet ℝ ι) :
    dist (affineStandardSimplexMap v x)
        (affineStandardSimplexMap v y) ≤ r := by
  rw [Subtype.dist_eq, dist_pi_le_iff hr]
  intro k
  rw [Real.dist_eq]
  have hdecomp :
      (∑ i, x.val i * (v i).val k) - (∑ j, y.val j * (v j).val k) =
        ∑ i, ∑ j, (x.val i * y.val j) * ((v i).val k - (v j).val k) := by
    calc
      (∑ i, x.val i * (v i).val k) - (∑ j, y.val j * (v j).val k) =
          (∑ i, x.val i * (v i).val k) * (∑ j, y.val j) -
            (∑ i, x.val i) * (∑ j, y.val j * (v j).val k) := by
              rw [x.property.2, y.property.2]
              ring
      _ = ∑ i, ∑ j, (x.val i * y.val j) * ((v i).val k - (v j).val k) := by
        simp_rw [Finset.sum_mul, Finset.mul_sum]
        rw [← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl
        intro i _
        rw [← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl
        intro j _
        ring
  change |(∑ i, x.val i * (v i).val k) - (∑ j, y.val j * (v j).val k)| ≤ r
  rw [hdecomp]
  calc
    |∑ i, ∑ j, (x.val i * y.val j) * ((v i).val k - (v j).val k)| ≤
        ∑ i, |∑ j, (x.val i * y.val j) * ((v i).val k - (v j).val k)| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, ∑ j, |(x.val i * y.val j) * ((v i).val k - (v j).val k)| := by
      exact Finset.sum_le_sum fun i _ => Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, ∑ j, (x.val i * y.val j) * r := by
      apply Finset.sum_le_sum
      intro i _
      apply Finset.sum_le_sum
      intro j _
      rw [abs_mul, abs_of_nonneg (mul_nonneg
        (x.property.1 i) (y.property.1 j))]
      exact mul_le_mul_of_nonneg_left
        (by simpa [Real.dist_eq] using hv i j k)
        (mul_nonneg (x.property.1 i) (y.property.1 j))
    _ = r := by
      calc
        (∑ i, ∑ j, (x.val i * y.val j) * r) =
            ∑ i, (x.val i * r) * ∑ j, y.val j := by
          apply Finset.sum_congr rfl
          intro i _
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro j _
          ring
        _ = ∑ i, x.val i * r := by rw [y.property.2]; simp
        _ = r := by rw [← Finset.sum_mul, x.property.2, one_mul]

theorem dist_barycentricPermutationSimplexMap_le {n : ℕ}
    (σ : Equiv.Perm (Fin (n + 1)))
    (x y : coordinateSet ℝ (Fin (n + 1))) :
    dist (barycentricPermutationSimplexMap σ x)
        (barycentricPermutationSimplexMap σ y) ≤
      barycentricContractionFactor n := by
  apply dist_affineStandardSimplexMap_le_of_pairwise _
    (barycentricContractionFactor_nonneg n)
  intro k l i
  rcases le_total k l with hkl | hlk
  · exact dist_barycentricPrefixBarycenter_apply_le_of_le σ hkl i
  · rw [dist_comm]
    exact dist_barycentricPrefixBarycenter_apply_le_of_le σ hlk i

theorem diam_range_barycentricPermutationSimplexMap_le {n : ℕ}
    (σ : Equiv.Perm (Fin (n + 1))) :
    Metric.diam (Set.range (barycentricPermutationSimplexMap σ)) ≤
      barycentricContractionFactor n := by
  apply Metric.diam_le_of_forall_dist_le
    (barycentricContractionFactor_nonneg n)
  rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩
  exact dist_barycentricPermutationSimplexMap_le σ x y



noncomputable def standardSimplexStraightLineHomotopy
    {Z : Type} [TopologicalSpace Z] {n : ℕ}
    (f g : C(Z, coordinateSet ℝ (Fin (n + 1)))) :
    ContinuousMap.Homotopy f g where
  toFun p :=
    ⟨p.1.1 • (g p.2 : Fin (n + 1) → ℝ) +
        (1 - p.1.1) • (f p.2 : Fin (n + 1) → ℝ), by
      exact (convex_coordinateSet ℝ _)
        (g p.2).2 (f p.2).2 p.1.2.1
        (sub_nonneg.2 p.1.2.2) (add_sub_cancel _ _)⟩
  continuous_toFun := by fun_prop
  map_zero_left x := by
    apply Subtype.ext
    funext i
    simp
    rfl
  map_one_left x := by
    apply Subtype.ext
    funext i
    simp
    rfl

noncomputable def topCatStandardSimplexStraightLineHomotopy
    {Z : TopCat} {n : ℕ}
    (f g : Z ⟶ TopCat.of (coordinateSet ℝ (Fin (n + 1)))) :
    TopCat.Homotopy f g :=
  standardSimplexStraightLineHomotopy f.hom g.hom

noncomputable def standardSimplexPrismChainHomotopy
    {C : Type} [Category C] [Preadditive C] [HasCoproducts.{0} C]
    {Z : TopCat} {n : ℕ}
    (f g : Z ⟶ TopCat.of (coordinateSet ℝ (Fin (n + 1)))) (R : C) :
    _root_.Homotopy
      (((AlgebraicTopology.singularChainComplexFunctor C).obj R).map f)
      (((AlgebraicTopology.singularChainComplexFunctor C).obj R).map g) :=
  (topCatStandardSimplexStraightLineHomotopy f g).singularChainComplexFunctorObjMap R

noncomputable def barycentricPermutationSimplexPrismChainHomotopy
    {C : Type} [Category C] [Preadditive C] [HasCoproducts.{0} C]
    {n : ℕ} (σ : Equiv.Perm (Fin (n + 1))) (R : C) :
    _root_.Homotopy
      (((AlgebraicTopology.singularChainComplexFunctor C).obj R).map
        (𝟙 (TopCat.of (coordinateSet ℝ (Fin (n + 1))))))
      (((AlgebraicTopology.singularChainComplexFunctor C).obj R).map
        (TopCat.ofHom (barycentricPermutationSimplexMap σ))) :=
  standardSimplexPrismChainHomotopy _ _ R

theorem barycentricPermutationSimplex_homologyMap_eq
    {C : Type} [Category C] [Preadditive C] [HasCoproducts.{0} C]
    [CategoryWithHomology C]
    {n q : ℕ} (σ : Equiv.Perm (Fin (n + 1))) (R : C) :
    HomologicalComplex.homologyMap
        (((AlgebraicTopology.singularChainComplexFunctor C).obj R).map
          (𝟙 (TopCat.of (coordinateSet ℝ (Fin (n + 1)))))) q =
      HomologicalComplex.homologyMap
        (((AlgebraicTopology.singularChainComplexFunctor C).obj R).map
          (TopCat.ofHom (barycentricPermutationSimplexMap σ))) q :=
  (barycentricPermutationSimplexPrismChainHomotopy σ R).homologyMap_eq q

@[simp]
theorem barycentricPermutationSimplexMap_vertex {n : ℕ}
    (σ : Equiv.Perm (Fin (n + 1))) (k : Fin (n + 1)) :
    barycentricPermutationSimplexMap σ (coordinateSingle k) =
      nonemptyFaceBarycenter (barycentricPrefix σ k)
        (barycentricPrefix_nonempty σ k) := by
  classical
  exact affineStandardSimplexMap_vertex _ _

noncomputable def singularSimplexBarycentricPiece
    {X : Type} [TopologicalSpace X] {n : ℕ}
    (s : C(coordinateSet ℝ (Fin (n + 1)), X))
    (σ : Equiv.Perm (Fin (n + 1))) :
    C(coordinateSet ℝ (Fin (n + 1)), X) :=
  s.comp (barycentricPermutationSimplexMap σ)

theorem range_singularSimplexBarycentricPiece_subset
    {X : Type} [TopologicalSpace X] {n : ℕ}
    (s : C(coordinateSet ℝ (Fin (n + 1)), X))
    (σ : Equiv.Perm (Fin (n + 1))) :
    Set.range (singularSimplexBarycentricPiece s σ) ⊆ Set.range s := by
  rintro _ ⟨x, rfl⟩
  exact ⟨barycentricPermutationSimplexMap σ x, rfl⟩

theorem range_singularSimplexBarycentricPiece_subset_of_subset
    {X : Type} [TopologicalSpace X] {n : ℕ}
    (s : C(coordinateSet ℝ (Fin (n + 1)), X))
    (σ : Equiv.Perm (Fin (n + 1))) (A : Set X)
    (hs : Set.range s ⊆ A) :
    Set.range (singularSimplexBarycentricPiece s σ) ⊆ A :=
  (range_singularSimplexBarycentricPiece_subset s σ).trans hs

theorem singularSimplexBarycentricPiece_smallFor_twoSets
    {X : Type} [TopologicalSpace X] {n : ℕ}
    (V W : Set X) (s : C(coordinateSet ℝ (Fin (n + 1)), X))
    (σ : Equiv.Perm (Fin (n + 1)))
    (hs : Set.range s ⊆ V ∨ Set.range s ⊆ W) :
    Set.range (singularSimplexBarycentricPiece s σ) ⊆ V ∨
      Set.range (singularSimplexBarycentricPiece s σ) ⊆ W :=
  hs.imp
    (range_singularSimplexBarycentricPiece_subset_of_subset s σ V)
    (range_singularSimplexBarycentricPiece_subset_of_subset s σ W)



noncomputable def barycentricPieceOfSingularSimplex
    (X : TopCat) {n : ℕ}
    (s : (TopCat.toSSet.obj X) _⦋n⦌)
    (σ : Equiv.Perm (Fin (n + 1))) :
    (TopCat.toSSet.obj X) _⦋n⦌ :=
  (X.toSSetObjEquiv _).symm
    ((X.toSSetObjEquiv _ s).comp ((toContinuousMap (coordinateHomeomorph ℝ (Fin (n + 1))).symm).comp
        ((barycentricPermutationSimplexMap σ).comp
          (toContinuousMap (coordinateHomeomorph ℝ (Fin (n + 1)))))))

@[simp]
theorem toSSetObjEquiv_barycentricPieceOfSingularSimplex
    (X : TopCat) {n : ℕ}
    (s : (TopCat.toSSet.obj X) _⦋n⦌)
    (σ : Equiv.Perm (Fin (n + 1))) :
    X.toSSetObjEquiv _ (barycentricPieceOfSingularSimplex X s σ) =
      (X.toSSetObjEquiv _ s).comp ((toContinuousMap (coordinateHomeomorph ℝ (Fin (n + 1))).symm).comp
        ((barycentricPermutationSimplexMap σ).comp
          (toContinuousMap (coordinateHomeomorph ℝ (Fin (n + 1)))))) :=
  Equiv.apply_symm_apply _ _


theorem barycentricPieceOfSingularSimplex_naturality
    {X Y : TopCat} (f : X ⟶ Y) {n : ℕ}
    (s : (TopCat.toSSet.obj X) _⦋n⦌)
    (σ : Equiv.Perm (Fin (n + 1))) :
    (TopCat.toSSet.map f).app _
        (barycentricPieceOfSingularSimplex X s σ) =
      barycentricPieceOfSingularSimplex Y
        ((TopCat.toSSet.map f).app _ s) σ := by
  apply (Y.toSSetObjEquiv _).injective
  ext x
  rfl

theorem barycentricPieceOfSingularSimplex_zero
    (X : TopCat) (s : (TopCat.toSSet.obj X) _⦋0⦌)
    (σ : Equiv.Perm (Fin 1)) :
    barycentricPieceOfSingularSimplex X s σ = s := by
  apply (X.toSSetObjEquiv _).injective
  rw [toSSetObjEquiv_barycentricPieceOfSingularSimplex]
  ext x
  exact congr_arg (X.toSSetObjEquiv _ s) (Subsingleton.elim _ _)

noncomputable def barycentricSubdivisionDegreeMap (X : TopCat) (n : ℕ) :
    ((TopCat.toSSet.obj X).chainComplex (ModuleCat.of ℤ ℤ)).X n ⟶
      ((TopCat.toSSet.obj X).chainComplex (ModuleCat.of ℤ ℤ)).X n :=
  Sigma.desc fun s =>
    ∑ σ : Equiv.Perm (Fin (n + 1)),
      (Equiv.Perm.sign σ : ℤ) •
        (TopCat.toSSet.obj X).ιChainComplex
          (R := ModuleCat.of ℤ ℤ)
          (barycentricPieceOfSingularSimplex X s σ)

@[reassoc (attr := simp)]
theorem ιChainComplex_barycentricSubdivisionDegreeMap
    (X : TopCat) {n : ℕ} (s : (TopCat.toSSet.obj X) _⦋n⦌) :
    (TopCat.toSSet.obj X).ιChainComplex (R := ModuleCat.of ℤ ℤ) s ≫
        barycentricSubdivisionDegreeMap X n =
      ∑ σ : Equiv.Perm (Fin (n + 1)),
        (Equiv.Perm.sign σ : ℤ) •
          (TopCat.toSSet.obj X).ιChainComplex
            (R := ModuleCat.of ℤ ℤ)
            (barycentricPieceOfSingularSimplex X s σ) := by
  dsimp [barycentricSubdivisionDegreeMap, SSet.ιChainComplex]
  apply Sigma.ι_comp_desc

theorem barycentricSubdivisionDegreeMap_naturality
    {X Y : TopCat} (f : X ⟶ Y) (n : ℕ) :
    barycentricSubdivisionDegreeMap X n ≫
        ((((AlgebraicTopology.singularChainComplexFunctor (ModuleCat ℤ)).obj
          (ModuleCat.of ℤ ℤ)).map f).f n) =
      ((((AlgebraicTopology.singularChainComplexFunctor (ModuleCat ℤ)).obj
          (ModuleCat.of ℤ ℤ)).map f).f n) ≫
        barycentricSubdivisionDegreeMap Y n := by
  change barycentricSubdivisionDegreeMap X n ≫
      (SSet.chainComplexMap (TopCat.toSSet.map f) (ModuleCat.of ℤ ℤ)).f n =
    (SSet.chainComplexMap (TopCat.toSSet.map f) (ModuleCat.of ℤ ℤ)).f n ≫
      barycentricSubdivisionDegreeMap Y n
  apply SSet.chainComplex_hom_ext
  intro s
  rw [← Category.assoc, ιChainComplex_barycentricSubdivisionDegreeMap,
    Preadditive.sum_comp]
  simp only [Preadditive.zsmul_comp, SSet.ι_chainComplexMap_f]
  rw [← Category.assoc, SSet.ι_chainComplexMap_f,
    ιChainComplex_barycentricSubdivisionDegreeMap]
  apply Finset.sum_congr rfl
  intro σ _
  rw [barycentricPieceOfSingularSimplex_naturality]


theorem barycentricSubdivisionDegreeMap_zero (X : TopCat) :
    barycentricSubdivisionDegreeMap X 0 = 𝟙 _ := by
  apply SSet.chainComplex_hom_ext
  intro s
  rw [ιChainComplex_barycentricSubdivisionDegreeMap]
  simp [barycentricPieceOfSingularSimplex_zero]

def BarycentricSubdivisionBoundaryCompatible (X : TopCat) : Prop :=
  ∀ n : ℕ,
    barycentricSubdivisionDegreeMap X (n + 1) ≫
        (((AlgebraicTopology.singularChainComplexFunctor (ModuleCat ℤ)).obj
          (ModuleCat.of ℤ ℤ)).obj X).d (n + 1) n =
      (((AlgebraicTopology.singularChainComplexFunctor (ModuleCat ℤ)).obj
          (ModuleCat.of ℤ ℤ)).obj X).d (n + 1) n ≫
        barycentricSubdivisionDegreeMap X n

noncomputable def barycentricSubdivisionChainEndomorphism
    (X : TopCat) (h : BarycentricSubdivisionBoundaryCompatible X) :
    ((AlgebraicTopology.singularChainComplexFunctor (ModuleCat ℤ)).obj
        (ModuleCat.of ℤ ℤ)).obj X ⟶
      ((AlgebraicTopology.singularChainComplexFunctor (ModuleCat ℤ)).obj
        (ModuleCat.of ℤ ℤ)).obj X where
  f n := barycentricSubdivisionDegreeMap X n
  comm' i j hij := by
    obtain rfl : i = j + 1 := by simpa using hij.symm
    exact h j

theorem barycentricSubdivisionChainEndomorphism_naturality
    {X Y : TopCat} (f : X ⟶ Y)
    (hX : BarycentricSubdivisionBoundaryCompatible X)
    (hY : BarycentricSubdivisionBoundaryCompatible Y) :
    barycentricSubdivisionChainEndomorphism X hX ≫
        ((AlgebraicTopology.singularChainComplexFunctor (ModuleCat ℤ)).obj
          (ModuleCat.of ℤ ℤ)).map f =
      ((AlgebraicTopology.singularChainComplexFunctor (ModuleCat ℤ)).obj
          (ModuleCat.of ℤ ℤ)).map f ≫
        barycentricSubdivisionChainEndomorphism Y hY := by
  apply HomologicalComplex.hom_ext
  intro n
  exact barycentricSubdivisionDegreeMap_naturality f n

@[simp]
theorem barycentricSubdivisionChainEndomorphism_f_zero
    (X : TopCat) (h : BarycentricSubdivisionBoundaryCompatible X) :
    (barycentricSubdivisionChainEndomorphism X h).f 0 = 𝟙 _ :=
  barycentricSubdivisionDegreeMap_zero X

end DifferentialGeometry.Topology.SphereSeparation
end
-- ====== end DifferentialGeometry/Topology/SphereSeparation/SingularSubdivision.lean ======

-- ====== begin DifferentialGeometry/Topology/SphereSeparation/BarycentricFacePairing.lean ======
section


set_option autoImplicit false

open Equiv
open scoped Simplicial

open Convexity.StdSimplex

namespace DifferentialGeometry.Topology.SphereSeparation


def adjacentPositionSwap {n : ℕ}
    (σ : Equiv.Perm (Fin (n + 2))) (i : Fin (n + 1)) :
    Equiv.Perm (Fin (n + 2)) :=
  (Equiv.swap i.castSucc i.succ).trans σ

@[simp]
theorem adjacentPositionSwap_apply {n : ℕ}
    (σ : Equiv.Perm (Fin (n + 2))) (i : Fin (n + 1))
    (j : Fin (n + 2)) :
    adjacentPositionSwap σ i j = σ (Equiv.swap i.castSucc i.succ j) :=
  rfl

theorem adjacent_swap_le_iff_of_ne {n : ℕ}
    (i : Fin (n + 1)) (k a : Fin (n + 2)) (hk : k ≠ i.castSucc) :
    Equiv.swap i.castSucc i.succ a ≤ k ↔ a ≤ k := by
  rw [Equiv.swap_apply_def]
  split_ifs with ha hia
  · subst a
    constructor
    · exact fun h => (Fin.castSucc_le_succ i).trans h
    · intro h
      simpa only [Fin.orderSucc_castSucc] using
        Order.succ_le_of_lt (lt_of_le_of_ne h hk.symm)
  · subst a
    constructor
    · intro h
      simpa only [Fin.orderSucc_castSucc] using
        Order.succ_le_of_lt (lt_of_le_of_ne h hk.symm)
    · exact fun h => (Fin.castSucc_le_succ i).trans h
  · rfl

theorem barycentricPrefix_adjacentPositionSwap_of_ne {n : ℕ}
    (σ : Equiv.Perm (Fin (n + 2))) (i : Fin (n + 1))
    (k : Fin (n + 2)) (hk : k ≠ i.castSucc) :
    barycentricPrefix (adjacentPositionSwap σ i) k =
      barycentricPrefix σ k := by
  ext a
  simp only [mem_barycentricPrefix_iff]
  change Equiv.swap i.castSucc i.succ (σ.symm a) ≤ k ↔ σ.symm a ≤ k
  exact adjacent_swap_le_iff_of_ne i k (σ.symm a) hk

theorem barycentricPrefix_adjacentPositionSwap_succAbove {n : ℕ}
    (σ : Equiv.Perm (Fin (n + 2))) (i j : Fin (n + 1)) :
    barycentricPrefix (adjacentPositionSwap σ i)
        (i.castSucc.succAbove j) =
      barycentricPrefix σ (i.castSucc.succAbove j) := by
  apply barycentricPrefix_adjacentPositionSwap_of_ne
  exact Fin.succAbove_ne _ _

theorem barycentricPrefix_castSucc_eq_image_eraseLast {n : ℕ}
    (σ : Equiv.Perm (Fin (n + 2))) (k : Fin (n + 1)) :
    barycentricPrefix σ k.castSucc =
      (barycentricPrefix (eraseLastPermutation σ) k).image
        (σ (Fin.last (n + 1))).succAbove := by
  classical
  ext a
  rw [mem_barycentricPrefix_iff, Finset.mem_image]
  constructor
  · intro ha
    have hqLast : σ.symm a ≠ Fin.last (n + 1) := by
      exact ne_of_lt (lt_of_le_of_lt ha (Fin.castSucc_lt_last k))
    obtain ⟨j, hj⟩ := Fin.eq_castSucc_of_ne_last hqLast
    have hjle : j ≤ k := by
      rw [← hj] at ha
      simpa using ha
    refine ⟨eraseLastPermutation σ j, ?_, ?_⟩
    · rw [mem_barycentricPrefix_iff]
      simpa using hjle
    · rw [succAbove_eraseLastPermutation]
      simpa using congr_arg σ hj
  · rintro ⟨b, hb, rfl⟩
    have heq :
        σ.symm ((σ (Fin.last (n + 1))).succAbove b) =
          ((eraseLastPermutation σ).symm b).castSucc := by
      apply σ.injective
      rw [σ.apply_symm_apply,
        ← succAbove_eraseLastPermutation σ
          ((eraseLastPermutation σ).symm b)]
      simp
    rw [heq]
    simpa using hb


theorem sign_adjacentPositionSwap {n : ℕ}
    (σ : Equiv.Perm (Fin (n + 2))) (i : Fin (n + 1)) :
    Equiv.Perm.sign (adjacentPositionSwap σ i) =
      -Equiv.Perm.sign σ := by
  rw [adjacentPositionSwap, Equiv.Perm.sign_trans,
    Equiv.Perm.sign_swap]
  · simp
  · exact Fin.castSucc_lt_succ.ne

@[simp]
theorem adjacentPositionSwap_involutive {n : ℕ}
    (σ : Equiv.Perm (Fin (n + 2))) (i : Fin (n + 1)) :
    adjacentPositionSwap (adjacentPositionSwap σ i) i = σ := by
  apply Equiv.ext
  intro j
  simp [adjacentPositionSwap]

theorem adjacentPositionSwap_ne {n : ℕ}
    (σ : Equiv.Perm (Fin (n + 2))) (i : Fin (n + 1)) :
    adjacentPositionSwap σ i ≠ σ := by
  intro h
  have h' := Equiv.congr_fun h i.castSucc
  simp only [adjacentPositionSwap_apply, Equiv.swap_apply_left] at h'
  exact Fin.castSucc_lt_succ.ne (σ.injective h'.symm)

theorem affineStandardSimplexMap_stdSimplex_map
    {α β γ : Type} [Fintype α] [Fintype β] [Fintype γ]
    (v : β → coordinateSet ℝ γ) (f : α → β)
    (x : coordinateSet ℝ α) :
    affineStandardSimplexMap v (coordinateMap f x) =
      affineStandardSimplexMap (v ∘ f) x := by
  classical
  ext a
  change (∑ j, (coordinateMap f x).val j * (v j).val a) =
    ∑ i, x.val i * (v (f i)).val a
  simp only [coordinateMap_coe,
    FunOnFinite.linearMap_apply_apply]
  calc
    (∑ j, (∑ i ∈ Finset.univ with f i = j, x i) * v j a) =
        ∑ j, ∑ i ∈ Finset.univ with f i = j, x i * v (f i) a := by
      apply Finset.sum_congr rfl
      intro j _
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i hi
      rw [(Finset.mem_filter.1 hi).2]
    _ = ∑ i ∈ Finset.univ, x i * v (f i) a :=
      Finset.sum_fiberwise Finset.univ f (fun i => x i * v (f i) a)
    _ = ∑ i, x i * v (f i) a := by simp

theorem stdSimplex_map_nonemptyFaceBarycenter
    {m n : ℕ} (f : Fin (m + 1) → Fin (n + 1))
    (hf : Function.Injective f)
    (A : Finset (Fin (m + 1))) (hA : A.Nonempty) :
    coordinateMap f (nonemptyFaceBarycenter A hA) =
      nonemptyFaceBarycenter (A.image f) (hA.image f) := by
  classical
  ext y
  rw [coordinateMap_coe, FunOnFinite.linearMap_apply_apply]
  have hb (A : Finset (Fin (m + 1))) (hA : A.Nonempty) (z : Fin (m + 1)) :
      (nonemptyFaceBarycenter A hA).val z =
        if z ∈ A then (A.card : ℝ)⁻¹ else 0 := nonemptyFaceBarycenter_apply A hA z
  have hb' (z : Fin (n + 1)) :
      (nonemptyFaceBarycenter (A.image f) (hA.image f)).val z =
        if z ∈ A.image f then ((A.image f).card : ℝ)⁻¹ else 0 :=
    nonemptyFaceBarycenter_apply _ _ z
  simp_rw [hb, hb']
  rw [Finset.card_image_of_injective _ hf]
  by_cases hy : y ∈ A.image f
  · obtain ⟨x, hxA, hxy⟩ := Finset.mem_image.1 hy
    subst y
    rw [ite_eq_left hy]
    have hfiber :
        Finset.univ.filter (fun z : Fin (m + 1) => f z = f x) = {x} := by
      ext z
      simp [hf.eq_iff]
    rw [hfiber]
    simp [hxA]
  · rw [ite_eq_right hy]
    apply Finset.sum_eq_zero
    intro x hx
    rw [ite_eq_right]
    intro hxA
    exact hy (Finset.mem_image.2
      ⟨x, hxA, (Finset.mem_filter.1 hx).2⟩)

theorem stdSimplex_map_affineStandardSimplexMap
    {α β γ : Type} [Fintype α] [Fintype β] [Fintype γ]
    (f : β → γ) (v : α → coordinateSet ℝ β)
    (x : coordinateSet ℝ α) :
    coordinateMap f (affineStandardSimplexMap v x) =
      affineStandardSimplexMap (fun i => coordinateMap f (v i)) x := by
  classical
  ext y
  change (FunOnFinite.linearMap ℝ ℝ f (affineStandardSimplexMap v x).val) y =
    ∑ i, x.val i * (coordinateMap f (v i)).val y
  rw [FunOnFinite.linearMap_apply_apply]
  have haff (z : β) :
      (affineStandardSimplexMap v x).val z = ∑ i, x.val i * (v i).val z := rfl
  have hmap (i : α) :
      (coordinateMap f (v i)).val y = ∑ z with f z = y, (v i).val z := by
    rw [coordinateMap_coe, FunOnFinite.linearMap_apply_apply]
  simp_rw [haff, hmap]
  simp_rw [Finset.mul_sum]
  exact Finset.sum_comm

theorem barycentricPermutationSimplexMap_finalFace
    {n : ℕ} (σ : Equiv.Perm (Fin (n + 2)))
    (x : coordinateSet ℝ (Fin (n + 1))) :
    barycentricPermutationSimplexMap σ
        (coordinateMap (Fin.last (n + 1)).succAbove x) =
      coordinateMap (σ (Fin.last (n + 1))).succAbove
        (barycentricPermutationSimplexMap
          (eraseLastPermutation σ) x) := by
  unfold barycentricPermutationSimplexMap
  rw [affineStandardSimplexMap_stdSimplex_map,
    stdSimplex_map_affineStandardSimplexMap]
  apply congrArg (fun v : Fin (n + 1) → coordinateSet ℝ (Fin (n + 2)) =>
    affineStandardSimplexMap v x)
  funext k
  dsimp only [Function.comp_apply]
  rw [stdSimplex_map_nonemptyFaceBarycenter _ Fin.succAbove_right_injective]
  simp only [Fin.succAbove_last_apply, barycentricPrefix_castSucc_eq_image_eraseLast]

theorem barycentricPermutationSimplexMap_adjacentPositionSwap_face
    {n : ℕ} (σ : Equiv.Perm (Fin (n + 2))) (i : Fin (n + 1))
    (x : coordinateSet ℝ (Fin (n + 1))) :
    barycentricPermutationSimplexMap (adjacentPositionSwap σ i)
        (coordinateMap i.castSucc.succAbove x) =
      barycentricPermutationSimplexMap σ
        (coordinateMap i.castSucc.succAbove x) := by
  unfold barycentricPermutationSimplexMap
  rw [affineStandardSimplexMap_stdSimplex_map,
    affineStandardSimplexMap_stdSimplex_map]
  apply congrArg (fun v : Fin (n + 1) → coordinateSet ℝ (Fin (n + 2)) =>
    affineStandardSimplexMap v x)
  funext j
  dsimp only [Function.comp_apply]
  simp only [barycentricPrefix_adjacentPositionSwap_succAbove σ i j]

theorem delta_barycentricPiece_adjacentPositionSwap
    (X : TopCat) {n : ℕ}
    (s : (TopCat.toSSet.obj X) _⦋n + 1⦌)
    (σ : Equiv.Perm (Fin (n + 2))) (i : Fin (n + 1)) :
    (TopCat.toSSet.obj X).δ i.castSucc
        (barycentricPieceOfSingularSimplex X s
          (adjacentPositionSwap σ i)) =
      (TopCat.toSSet.obj X).δ i.castSucc
        (barycentricPieceOfSingularSimplex X s σ) := by
  apply (X.toSSetObjEquiv _).injective
  apply ContinuousMap.ext
  intro x
  simp only [TopCat.toSSetObjEquiv_δ_apply,
    toSSetObjEquiv_barycentricPieceOfSingularSimplex,
    ContinuousMap.comp_apply]
  apply congr_arg (X.toSSetObjEquiv _ s)
  apply (coordinateHomeomorph ℝ (Fin (n + 2))).injective
  change barycentricPermutationSimplexMap (adjacentPositionSwap σ i)
      (coordinateEquiv ℝ _ (Convexity.StdSimplex.map i.castSucc.succAbove x)) =
    barycentricPermutationSimplexMap σ
      (coordinateEquiv ℝ _ (Convexity.StdSimplex.map i.castSucc.succAbove x))
  rw [coordinateEquiv_map]
  exact barycentricPermutationSimplexMap_adjacentPositionSwap_face σ i
    (coordinateEquiv ℝ _ x)

end DifferentialGeometry.Topology.SphereSeparation
end
-- ====== end DifferentialGeometry/Topology/SphereSeparation/BarycentricFacePairing.lean ======

-- ====== begin DifferentialGeometry/Topology/SphereSeparation/SubdivisionBoundary.lean ======
section


set_option autoImplicit false

open CategoryTheory
open CategoryTheory.Limits
open Simplicial
open scoped Simplicial

namespace DifferentialGeometry.Topology.SphereSeparation



noncomputable def appendOmittedVertexPermutation {n : ℕ}
    (p : Fin (n + 2)) (τ : Equiv.Perm (Fin (n + 1))) :
    Equiv.Perm (Fin (n + 2)) :=
  (extendLastPermutation τ).trans
    (Fin.cycleIcc p (Fin.last (n + 1)))

@[simp]
theorem appendOmittedVertexPermutation_apply_castSucc {n : ℕ}
    (p : Fin (n + 2)) (τ : Equiv.Perm (Fin (n + 1)))
    (i : Fin (n + 1)) :
    appendOmittedVertexPermutation p τ i.castSucc = p.succAbove (τ i) := by
  simp only [appendOmittedVertexPermutation, Equiv.trans_apply,
    extendLastPermutation_apply_castSucc]
  have h := Fin.cycleIcc_comp_succAbove p (Fin.last (n + 1)) (Fin.le_last p)
  rw [← Fin.succAbove_last_apply (τ i)]
  exact congr_fun h (τ i)

@[simp]
theorem appendOmittedVertexPermutation_apply_last {n : ℕ}
    (p : Fin (n + 2)) (τ : Equiv.Perm (Fin (n + 1))) :
    appendOmittedVertexPermutation p τ (Fin.last (n + 1)) = p := by
  simp only [appendOmittedVertexPermutation, Equiv.trans_apply,
    extendLastPermutation_apply_last]
  exact Fin.cycleIcc_of_last (Fin.le_last p)

theorem appendOmittedVertexPermutation_sign {n : ℕ}
    (p : Fin (n + 2)) (τ : Equiv.Perm (Fin (n + 1))) :
    Equiv.Perm.sign (appendOmittedVertexPermutation p τ) =
      (-1) ^ ((n + 1) - (p : ℕ)) * Equiv.Perm.sign τ := by
  rw [appendOmittedVertexPermutation, Equiv.Perm.sign_trans,
    Fin.sign_cycleIcc_of_le (Fin.le_last p), sign_extendLastPermutation]
  simp only [Fin.val_last]

theorem appendOmittedVertexPermutation_boundary_sign {n : ℕ}
    (p : Fin (n + 2)) (τ : Equiv.Perm (Fin (n + 1))) :
    ((Equiv.Perm.sign (appendOmittedVertexPermutation p τ) : ℤ) *
        (-1 : ℤ) ^ (n + 1)) =
      (-1 : ℤ) ^ (p : ℕ) * (Equiv.Perm.sign τ : ℤ) := by
  rw [appendOmittedVertexPermutation_sign]
  simp only [Units.val_mul]
  have hp_le : (p : ℕ) ≤ n + 1 := Nat.le_of_lt_succ p.isLt
  have hparity :
      Even (((n + 1) - (p : ℕ)) + (n + 1)) ↔ Even (p : ℕ) := by
    constructor
    · rintro ⟨k, hk⟩
      use (n + 1) - k
      omega
    · rintro ⟨k, hk⟩
      use (n + 1) - k
      omega
  have hpow :
      (-1 : ℤ) ^ (((n + 1) - (p : ℕ)) + (n + 1)) =
        (-1 : ℤ) ^ (p : ℕ) :=
    neg_one_pow_congr hparity
  calc
    (-1 : ℤ) ^ ((n + 1) - (p : ℕ)) *
          (Equiv.Perm.sign τ : ℤ) * (-1 : ℤ) ^ (n + 1) =
        ((-1 : ℤ) ^ ((n + 1) - (p : ℕ)) *
          (-1 : ℤ) ^ (n + 1)) * (Equiv.Perm.sign τ : ℤ) := by ring
    _ = (-1 : ℤ) ^ (p : ℕ) * (Equiv.Perm.sign τ : ℤ) := by
      rw [← pow_add, hpow]

noncomputable def omittedVertexPermutationEquiv (n : ℕ) :
    (Fin (n + 2) × Equiv.Perm (Fin (n + 1))) ≃
      Equiv.Perm (Fin (n + 2)) where
  toFun q := appendOmittedVertexPermutation q.1 q.2
  invFun σ := (σ (Fin.last (n + 1)), eraseLastPermutation σ)
  left_inv q := by
    rcases q with ⟨p, τ⟩
    apply Prod.ext
    · exact appendOmittedVertexPermutation_apply_last p τ
    · apply Equiv.ext
      intro i
      have hi := succAbove_eraseLastPermutation
        (appendOmittedVertexPermutation p τ) i
      rw [appendOmittedVertexPermutation_apply_last,
        appendOmittedVertexPermutation_apply_castSucc] at hi
      exact p.succAbove_right_injective hi
  right_inv σ := by
    exact extendLast_eraseLast_trans_cycleIcc σ

@[simp]
theorem omittedVertexPermutationEquiv_apply {n : ℕ}
    (q : Fin (n + 2) × Equiv.Perm (Fin (n + 1))) :
    omittedVertexPermutationEquiv n q =
      appendOmittedVertexPermutation q.1 q.2 :=
  rfl

@[simp]
theorem eraseLastPermutation_appendOmittedVertexPermutation {n : ℕ}
    (p : Fin (n + 2)) (τ : Equiv.Perm (Fin (n + 1))) :
    eraseLastPermutation (appendOmittedVertexPermutation p τ) = τ := by
  have h := (omittedVertexPermutationEquiv n).left_inv (p, τ)
  exact congr_arg Prod.snd h

theorem delta_barycentricPiece_appendOmittedVertex_finalFace
    (X : TopCat) {n : ℕ}
    (s : (TopCat.toSSet.obj X) _⦋n + 1⦌)
    (p : Fin (n + 2)) (τ : Equiv.Perm (Fin (n + 1))) :
    (TopCat.toSSet.obj X).δ (Fin.last (n + 1))
        (barycentricPieceOfSingularSimplex X s
          (appendOmittedVertexPermutation p τ)) =
      barycentricPieceOfSingularSimplex X
        ((TopCat.toSSet.obj X).δ p s) τ := by
  apply (X.toSSetObjEquiv _).injective
  apply ContinuousMap.ext
  intro x
  simp only [TopCat.toSSetObjEquiv_δ_apply,
    toSSetObjEquiv_barycentricPieceOfSingularSimplex,
    ContinuousMap.comp_apply]
  apply congr_arg (X.toSSetObjEquiv _ s)
  apply (Convexity.StdSimplex.coordinateHomeomorph ℝ (Fin (n + 2))).injective
  change barycentricPermutationSimplexMap (appendOmittedVertexPermutation p τ)
      (Convexity.StdSimplex.coordinateEquiv ℝ _
        (Convexity.StdSimplex.map (Fin.last (n + 1)).succAbove x)) =
    Convexity.StdSimplex.coordinateEquiv ℝ _ (Convexity.StdSimplex.map p.succAbove
      ((Convexity.StdSimplex.coordinateEquiv ℝ _).symm
        (barycentricPermutationSimplexMap τ (Convexity.StdSimplex.coordinateEquiv ℝ _ x))))
  rw [Convexity.StdSimplex.coordinateEquiv_map, Convexity.StdSimplex.coordinateEquiv_map,
    Equiv.apply_symm_apply, barycentricPermutationSimplexMap_finalFace,
    appendOmittedVertexPermutation_apply_last,
    eraseLastPermutation_appendOmittedVertexPermutation]



theorem sum_sign_delta_barycentricPiece_castSucc_eq_zero
    (X : TopCat) {n : ℕ}
    (s : (TopCat.toSSet.obj X) _⦋n + 1⦌) (i : Fin (n + 1)) :
    ∑ σ : Equiv.Perm (Fin (n + 2)),
        (Equiv.Perm.sign σ : ℤ) •
          (TopCat.toSSet.obj X).ιChainComplex
            (R := ModuleCat.of ℤ ℤ)
            ((TopCat.toSSet.obj X).δ i.castSucc
              (barycentricPieceOfSingularSimplex X s σ)) = 0 := by
  classical
  exact Finset.sum_involution
    (fun σ _ => adjacentPositionSwap σ i)
    (fun σ _ => by
      rw [delta_barycentricPiece_adjacentPositionSwap,
        sign_adjacentPositionSwap]
      simp)
    (fun σ _ _ => adjacentPositionSwap_ne σ i)
    (fun _ _ => Finset.mem_univ _)
    (fun σ _ => adjacentPositionSwap_involutive σ i)

theorem sum_signed_delta_barycentricPiece_castSucc_eq_zero
    (X : TopCat) {n : ℕ}
    (s : (TopCat.toSSet.obj X) _⦋n + 1⦌) (i : Fin (n + 1)) :
    ∑ σ : Equiv.Perm (Fin (n + 2)),
        (Equiv.Perm.sign σ : ℤ) •
          ((-1 : ℤ) ^ (i : ℕ) •
            (TopCat.toSSet.obj X).ιChainComplex
              (R := ModuleCat.of ℤ ℤ)
              ((TopCat.toSSet.obj X).δ i.castSucc
                (barycentricPieceOfSingularSimplex X s σ))) = 0 := by
  classical
  calc
    (∑ σ : Equiv.Perm (Fin (n + 2)),
        (Equiv.Perm.sign σ : ℤ) •
          ((-1 : ℤ) ^ (i : ℕ) •
            (TopCat.toSSet.obj X).ιChainComplex
              (R := ModuleCat.of ℤ ℤ)
              ((TopCat.toSSet.obj X).δ i.castSucc
                (barycentricPieceOfSingularSimplex X s σ)))) =
      (-1 : ℤ) ^ (i : ℕ) •
        (∑ σ : Equiv.Perm (Fin (n + 2)),
          (Equiv.Perm.sign σ : ℤ) •
            (TopCat.toSSet.obj X).ιChainComplex
              (R := ModuleCat.of ℤ ℤ)
              ((TopCat.toSSet.obj X).δ i.castSucc
                (barycentricPieceOfSingularSimplex X s σ))) := by
      rw [Finset.smul_sum]
      apply Finset.sum_congr rfl
      intro σ _
      simp only [smul_smul]
      congr 1
      ring
    _ = 0 := by
      rw [sum_sign_delta_barycentricPiece_castSucc_eq_zero]
      simp

theorem sum_finalFaces_barycentricPiece
    (X : TopCat) {n : ℕ}
    (s : (TopCat.toSSet.obj X) _⦋n + 1⦌) :
    (∑ σ : Equiv.Perm (Fin (n + 2)),
        (Equiv.Perm.sign σ : ℤ) •
          ((-1 : ℤ) ^ (n + 1) •
            (TopCat.toSSet.obj X).ιChainComplex
              (R := ModuleCat.of ℤ ℤ)
              ((TopCat.toSSet.obj X).δ (Fin.last (n + 1))
                (barycentricPieceOfSingularSimplex X s σ)))) =
      ∑ p : Fin (n + 2),
        (-1 : ℤ) ^ (p : ℕ) •
          (∑ τ : Equiv.Perm (Fin (n + 1)),
            (Equiv.Perm.sign τ : ℤ) •
              (TopCat.toSSet.obj X).ιChainComplex
                (R := ModuleCat.of ℤ ℤ)
                (barycentricPieceOfSingularSimplex X
                  ((TopCat.toSSet.obj X).δ p s) τ)) := by
  classical
  rw [← Equiv.sum_comp (omittedVertexPermutationEquiv n),
    Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro p _
  rw [Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro τ _
  simp only [omittedVertexPermutationEquiv_apply,
    delta_barycentricPiece_appendOmittedVertex_finalFace, smul_smul]
  rw [appendOmittedVertexPermutation_boundary_sign]

theorem barycentricSubdivisionBoundaryCompatible (X : TopCat) :
    BarycentricSubdivisionBoundaryCompatible X := by
  intro n
  change barycentricSubdivisionDegreeMap X (n + 1) ≫
      ((TopCat.toSSet.obj X).chainComplex (ModuleCat.of ℤ ℤ)).d (n + 1) n =
    ((TopCat.toSSet.obj X).chainComplex (ModuleCat.of ℤ ℤ)).d (n + 1) n ≫
      barycentricSubdivisionDegreeMap X n
  apply SSet.chainComplex_hom_ext
  intro s
  rw [← Category.assoc, ιChainComplex_barycentricSubdivisionDegreeMap,
    Preadditive.sum_comp]
  simp only [Preadditive.zsmul_comp, SSet.ιChainComplex_d]
  rw [← Category.assoc, SSet.ιChainComplex_d, Preadditive.sum_comp]
  simp only [Preadditive.zsmul_comp,
    ιChainComplex_barycentricSubdivisionDegreeMap]
  have hsplit (σ : Equiv.Perm (Fin (n + 2))) :
      (∑ j : Fin (n + 2),
          (-1 : ℤ) ^ (j : ℕ) •
            (TopCat.toSSet.obj X).ιChainComplex
              (R := ModuleCat.of ℤ ℤ)
              ((TopCat.toSSet.obj X).δ j
                (barycentricPieceOfSingularSimplex X s σ))) =
        (∑ i : Fin (n + 1),
          (-1 : ℤ) ^ (i : ℕ) •
            (TopCat.toSSet.obj X).ιChainComplex
              (R := ModuleCat.of ℤ ℤ)
              ((TopCat.toSSet.obj X).δ i.castSucc
                (barycentricPieceOfSingularSimplex X s σ))) +
          (-1 : ℤ) ^ (n + 1) •
            (TopCat.toSSet.obj X).ιChainComplex
              (R := ModuleCat.of ℤ ℤ)
              ((TopCat.toSSet.obj X).δ (Fin.last (n + 1))
                (barycentricPieceOfSingularSimplex X s σ)) := by
    simpa using Fin.sum_univ_castSucc (fun j : Fin (n + 2) =>
      (-1 : ℤ) ^ (j : ℕ) •
        (TopCat.toSSet.obj X).ιChainComplex
          (R := ModuleCat.of ℤ ℤ)
          ((TopCat.toSSet.obj X).δ j
            (barycentricPieceOfSingularSimplex X s σ)))
  simp_rw [hsplit, smul_add]
  rw [Finset.sum_add_distrib]
  have hinternal :
      (∑ σ : Equiv.Perm (Fin (n + 2)),
        (Equiv.Perm.sign σ : ℤ) •
          (∑ i : Fin (n + 1),
            (-1 : ℤ) ^ (i : ℕ) •
              (TopCat.toSSet.obj X).ιChainComplex
                (R := ModuleCat.of ℤ ℤ)
                ((TopCat.toSSet.obj X).δ i.castSucc
                  (barycentricPieceOfSingularSimplex X s σ)))) = 0 := by
    simp_rw [Finset.smul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_eq_zero
    intro i _
    exact sum_signed_delta_barycentricPiece_castSucc_eq_zero X s i
  rw [hinternal, zero_add, sum_finalFaces_barycentricPiece]

end DifferentialGeometry.Topology.SphereSeparation
end
-- ====== end DifferentialGeometry/Topology/SphereSeparation/SubdivisionBoundary.lean ======

-- ====== begin DifferentialGeometry/Topology/SphereSeparation/SubdivisionOperator.lean ======
section


set_option autoImplicit false

open CategoryTheory

namespace DifferentialGeometry.Topology.SphereSeparation

noncomputable def singularBarycentricSubdivision (X : TopCat) :
    ((AlgebraicTopology.singularChainComplexFunctor (ModuleCat ℤ)).obj
        (ModuleCat.of ℤ ℤ)).obj X ⟶
      ((AlgebraicTopology.singularChainComplexFunctor (ModuleCat ℤ)).obj
        (ModuleCat.of ℤ ℤ)).obj X :=
  barycentricSubdivisionChainEndomorphism X
    (barycentricSubdivisionBoundaryCompatible X)

@[simp]
theorem singularBarycentricSubdivision_f
    (X : TopCat) (n : ℕ) :
    (singularBarycentricSubdivision X).f n =
      barycentricSubdivisionDegreeMap X n :=
  rfl

theorem singularBarycentricSubdivision_f_zero (X : TopCat) :
    (singularBarycentricSubdivision X).f 0 = 𝟙 _ :=
  barycentricSubdivisionDegreeMap_zero X


theorem singularBarycentricSubdivision_naturality
    {X Y : TopCat} (f : X ⟶ Y) :
    singularBarycentricSubdivision X ≫
        ((AlgebraicTopology.singularChainComplexFunctor (ModuleCat ℤ)).obj
          (ModuleCat.of ℤ ℤ)).map f =
      ((AlgebraicTopology.singularChainComplexFunctor (ModuleCat ℤ)).obj
          (ModuleCat.of ℤ ℤ)).map f ≫
        singularBarycentricSubdivision Y :=
  barycentricSubdivisionChainEndomorphism_naturality f
    (barycentricSubdivisionBoundaryCompatible X)
    (barycentricSubdivisionBoundaryCompatible Y)


noncomputable def singularBarycentricSubdivisionIterate
    (X : TopCat) : (k : ℕ) →
    (((AlgebraicTopology.singularChainComplexFunctor (ModuleCat ℤ)).obj
      (ModuleCat.of ℤ ℤ)).obj X ⟶ ((AlgebraicTopology.singularChainComplexFunctor (ModuleCat ℤ)).obj
      (ModuleCat.of ℤ ℤ)).obj X)
  | 0 => 𝟙 _
  | k + 1 => singularBarycentricSubdivisionIterate X k ≫
      singularBarycentricSubdivision X

@[simp]
theorem singularBarycentricSubdivisionIterate_zero (X : TopCat) :
    singularBarycentricSubdivisionIterate X 0 = 𝟙 _ := by
  rfl

theorem singularBarycentricSubdivisionIterate_succ
    (X : TopCat) (k : ℕ) :
    singularBarycentricSubdivisionIterate X (k + 1) =
      singularBarycentricSubdivisionIterate X k ≫
        singularBarycentricSubdivision X := by
  rfl


theorem singularBarycentricSubdivisionIterate_naturality
    {X Y : TopCat} (f : X ⟶ Y) (k : ℕ) :
    singularBarycentricSubdivisionIterate X k ≫
        ((AlgebraicTopology.singularChainComplexFunctor (ModuleCat ℤ)).obj
          (ModuleCat.of ℤ ℤ)).map f =
      ((AlgebraicTopology.singularChainComplexFunctor (ModuleCat ℤ)).obj
          (ModuleCat.of ℤ ℤ)).map f ≫
        singularBarycentricSubdivisionIterate Y k := by
  induction k with
  | zero => simp [singularBarycentricSubdivisionIterate]
  | succ k ih =>
      rw [singularBarycentricSubdivisionIterate_succ,
        singularBarycentricSubdivisionIterate_succ,
        Category.assoc, singularBarycentricSubdivision_naturality,
        ← Category.assoc, ih, Category.assoc]

@[simp]
theorem singularBarycentricSubdivisionIterate_f_zero
    (X : TopCat) (k : ℕ) :
    (singularBarycentricSubdivisionIterate X k).f 0 = 𝟙 _ := by
  induction k with
  | zero => simp [singularBarycentricSubdivisionIterate]
  | succ k ih =>
      rw [singularBarycentricSubdivisionIterate_succ]
      simp only [HomologicalComplex.comp_f,
        singularBarycentricSubdivision_f_zero, ih, Category.comp_id]

end DifferentialGeometry.Topology.SphereSeparation
end
-- ====== end DifferentialGeometry/Topology/SphereSeparation/SubdivisionOperator.lean ======
