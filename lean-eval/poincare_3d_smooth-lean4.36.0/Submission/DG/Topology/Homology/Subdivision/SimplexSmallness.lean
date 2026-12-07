-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Topology/Homology/SmallChains/Compactness.lean, DifferentialGeometry/Topology/Homology/Subdivision/AffinePieces.lean, DifferentialGeometry/Topology/Homology/Subdivision/Mesh.lean, DifferentialGeometry/Topology/Homology/Subdivision/Universal.lean, DifferentialGeometry/Topology/Homology/Subdivision/Singular.lean, DifferentialGeometry/Topology/Homology/Subdivision/UniversalGeometry.lean, DifferentialGeometry/Topology/Homology/Subdivision/MeshChains.lean, DifferentialGeometry/Topology/Homology/Subdivision/SimplexSmallness.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import Submission.DG.Topology.Homology.SmallChains.Subspace
import Submission.DG.Topology.Simplex.Coordinates
import Submission.DG.Topology.Homology.Subdivision.Barycentric
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Submission.DG.Topology.Homology.Subdivision.Restriction
import Mathlib.CategoryTheory.Endomorphism
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Algebra.Category.ModuleCat.EpiMono

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Topology/Homology/SmallChains/Compactness.lean ======
section


set_option autoImplicit false

noncomputable section

open CategoryTheory Opposite Simplicial

universe u v

namespace DifferentialGeometry.Homology

variable (X : TopCat.{u}) {ι : Type v} (U : ι → Set X)
  (hopen : ∀ i, IsOpen (U i)) (hcover : ∀ x : X, ∃ i, x ∈ U i)

include hopen hcover

theorem exists_small_precomp_radius {n : ℕ} (σ : TopCat.toSSet.obj X _⦋n⦌) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (m : ℕ)
      (τ : C(Convexity.StdSimplex ℝ (Fin (m + 1)), Convexity.StdSimplex ℝ (Fin (n + 1)))),
      (∀ a b, dist (τ a) (τ b) < δ) →
        ((X.toSSetObjEquiv (op ⦋m⦌)).symm
          ((X.toSSetObjEquiv (op ⦋n⦌) σ).comp τ)) ∈
            (smallSingularSimplices X U).obj (op ⦋m⦌) := by
  let f : C(Convexity.StdSimplex ℝ (Fin (n + 1)), X) := X.toSSetObjEquiv (op ⦋n⦌) σ
  have hUopen : ∀ i, IsOpen (f ⁻¹' U i) := fun i ↦ (hopen i).preimage f.continuous
  have hUcover : Set.univ ⊆ ⋃ i, f ⁻¹' U i := by
    intro x _
    exact Set.mem_iUnion.mpr (hcover (f x))
  obtain ⟨δ, hδ, hball⟩ := lebesgue_number_lemma_of_metric
    (isCompact_univ : IsCompact (Set.univ : Set (Convexity.StdSimplex ℝ (Fin (n + 1)))))
    hUopen hUcover
  refine ⟨δ, hδ, ?_⟩
  intro m τ hτ
  let a : Convexity.StdSimplex ℝ (Fin (m + 1)) :=
    Convexity.StdSimplex.single 0
  obtain ⟨i, hi⟩ := hball (τ a) (Set.mem_univ _)
  refine ⟨i, ?_⟩
  rintro _ ⟨b, rfl⟩
  exact hi (hτ b a)

theorem exists_uniform_small_precomp_radius {n : ℕ}
    (F : Finset (TopCat.toSSet.obj X _⦋n⦌)) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ σ ∈ F, ∀ (m : ℕ)
      (τ : C(Convexity.StdSimplex ℝ (Fin (m + 1)), Convexity.StdSimplex ℝ (Fin (n + 1)))),
      (∀ a b, dist (τ a) (τ b) < δ) →
        ((X.toSSetObjEquiv (op ⦋m⦌)).symm
          ((X.toSSetObjEquiv (op ⦋n⦌) σ).comp τ)) ∈
            (smallSingularSimplices X U).obj (op ⦋m⦌) := by
  classical
  induction F using Finset.induction_on with
  | empty => exact ⟨1, zero_lt_one, by simp⟩
  | @insert σ F hσ hF =>
    obtain ⟨δ, hδ, hδF⟩ := hF
    obtain ⟨ε, hε, hεσ⟩ := exists_small_precomp_radius X U hopen hcover σ
    refine ⟨min δ ε, lt_min hδ hε, ?_⟩
    intro ρ hρ m τ hτ
    obtain rfl | hρ := Finset.mem_insert.mp hρ
    · exact hεσ m τ (fun a b ↦ (hτ a b).trans_le (min_le_right _ _))
    · exact hδF ρ hρ m τ (fun a b ↦ (hτ a b).trans_le (min_le_left _ _))

end DifferentialGeometry.Homology
end
end
-- ====== end DifferentialGeometry/Topology/Homology/SmallChains/Compactness.lean ======

-- ====== begin DifferentialGeometry/Topology/Homology/Subdivision/AffinePieces.lean ======
section


set_option autoImplicit false

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite Simplicial

universe u

namespace DifferentialGeometry.Homology


def BarycentricFlag (n : ℕ) : Type :=
  match n with
  | 0 => Unit
  | n + 1 => Fin (n + 2) × BarycentricFlag n

instance (n : ℕ) : Fintype (BarycentricFlag n) := by
  induction n with
  | zero => exact inferInstanceAs (Fintype Unit)
  | succ n hn => exact inferInstanceAs (Fintype (Fin (n + 2) × BarycentricFlag n))


theorem card_barycentricFlag (n : ℕ) : Fintype.card (BarycentricFlag n) = (n + 1).factorial := by
  induction n with
  | zero => rfl
  | succ n hn =>
    change Fintype.card (Fin (n + 2) × BarycentricFlag n) = (n + 1 + 1).factorial
    rw [Fintype.card_prod, Fintype.card_fin, hn, Nat.factorial_succ (n + 1)]


def barycentricFlagSign (n : ℕ) : BarycentricFlag n → ℤ :=
  match n with
  | 0 => fun _ ↦ 1
  | n + 1 => fun p ↦ (-1) ^ p.1.val * barycentricFlagSign n p.2

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]


def barycentricPieceVertices (n : ℕ) :
    (Fin (n + 1) → E) → BarycentricFlag n → Fin (n + 1) → E :=
  match n with
  | 0 => fun v _ ↦ v
  | n + 1 => fun v p ↦ Fin.cons (Finset.univ.centerMass (fun _ ↦ (1 : ℝ)) v)
      (barycentricPieceVertices n (v ∘ p.1.succAbove) p.2)


theorem barycentricPieceVertices_mem (n : ℕ) (v : Fin (n + 1) → E)
    (p : BarycentricFlag n) {s : Set E} (hs : Convex ℝ s) (hv : ∀ i, v i ∈ s)
    (i : Fin (n + 1)) : barycentricPieceVertices n v p i ∈ s := by
  induction n with
  | zero => exact hv i
  | succ n hn =>
    refine Fin.cases ?_ (fun j ↦ ?_) i
    · exact hs.centerMass_mem (fun _ _ ↦ zero_le_one)
        (by simpa using (Nat.cast_pos.mpr (Nat.succ_pos (n + 1)) :
          (0 : ℝ) < ((n + 1 + 1 : ℕ) : ℝ))) (fun j _ ↦ hv j)
    · exact hn (v ∘ p.1.succAbove) p.2 (fun j ↦ hv (p.1.succAbove j)) j

variable {k : Type u} [Ring k] (R : ModuleCat.{u} k)


theorem affineSubdivisionMap_pieces (n : ℕ) (v : Fin (n + 1) → E) :
    (TopCat.toSSet.obj (TopCat.of E)).ιChainComplex (affineSingularSimplex v) ≫
        affineSubdivisionMap R n =
      ∑ p : BarycentricFlag n, barycentricFlagSign n p •
        (TopCat.toSSet.obj (TopCat.of E)).ιChainComplex
          (affineSingularSimplex (barycentricPieceVertices n v p)) := by
  induction n with
  | zero =>
    rw [affineSubdivisionMap_zero, Category.comp_id]
    change _ = ∑ _ : Unit, (1 : ℤ) • _
    simp only [Finset.univ_unique, Finset.sum_singleton, one_smul]
    rfl
  | succ n hn =>
    rw [ι_affineSubdivisionMap_succ]
    rw [← Category.assoc, SSet.ιChainComplex_d]
    simp only [Preadditive.sum_comp, Preadditive.zsmul_comp,
      singularSimplexBarycenter, singularSimplexVertices_affineSingularSimplex,
      δ_affineSingularSimplex]
    simp only [← Category.assoc, hn, Preadditive.sum_comp, Preadditive.zsmul_comp,
      ι_affineCone]
    change _ = ∑ p : Fin (n + 2) × BarycentricFlag n, _
    rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro p _
    rw [← mul_smul, singularSimplexVertices_affineSingularSimplex]
    rfl

end DifferentialGeometry.Homology
end
end
-- ====== end DifferentialGeometry/Topology/Homology/Subdivision/AffinePieces.lean ======

-- ====== begin DifferentialGeometry/Topology/Homology/Subdivision/Mesh.lean ======
section


set_option autoImplicit false

noncomputable section

open Finset

universe u

namespace DifferentialGeometry.Homology

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]


theorem dist_vertexBarycenter_le (n : ℕ) (v : Fin (n + 1) → E) (j : Fin (n + 1)) {D : ℝ}
    (hv : ∀ i j, dist (v i) (v j) ≤ D) :
    dist (Finset.univ.centerMass (fun _ ↦ (1 : ℝ)) v) (v j) ≤
      (n : ℝ) / (n + 1) * D := by
  have hn : (n : ℝ) + 1 ≠ 0 := by positivity
  have he : Finset.univ.centerMass (fun _ ↦ (1 : ℝ)) v - v j =
      ((n : ℝ) + 1)⁻¹ • ∑ i, (v i - v j) := by
    simp only [Finset.centerMass, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, one_smul, Nat.cast_add, Nat.cast_one, nsmul_eq_mul, mul_one,
      Finset.sum_sub_distrib]
    rw [smul_sub]
    congr 1
    rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
    simp [hn]
  have hs : (∑ i, ‖v i - v j‖) ≤ (n : ℝ) * D := by
    calc
      _ = ∑ i ∈ Finset.univ.erase j, ‖v i - v j‖ := by
        rw [Finset.sum_erase_eq_sub (Finset.mem_univ j)]
        simp
      _ ≤ ∑ _i ∈ Finset.univ.erase j, D := by
        apply Finset.sum_le_sum
        intro i _
        exact (dist_eq_norm (v i) (v j)) ▸ hv i j
      _ = _ := by simp
  rw [dist_eq_norm, he, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  calc
    _ ≤ ((n : ℝ) + 1)⁻¹ * (∑ i, ‖v i - v j‖) :=
      mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
    _ ≤ ((n : ℝ) + 1)⁻¹ * ((n : ℝ) * D) :=
      mul_le_mul_of_nonneg_left hs (by positivity)
    _ = _ := by ring


theorem dist_affineSimplex_le {n : ℕ} (v : Fin (n + 1) → E) {D : ℝ}
    (hv : ∀ i j, dist (v i) (v j) ≤ D)
    (x y : Convexity.StdSimplex ℝ (Fin (n + 1))) :
    dist (affineSimplex v x) (affineSimplex v y) ≤ D := by
  have hy : ∀ i, affineSimplex v y ∈ Metric.closedBall (v i) D := fun i ↦
    range_affineSimplex_subset v (convex_closedBall (v i) D)
      (fun j ↦ hv j i) ⟨y, rfl⟩
  exact range_affineSimplex_subset v (convex_closedBall (affineSimplex v y) D)
    (fun i ↦ by simpa only [Metric.mem_closedBall, dist_comm] using hy i) ⟨x, rfl⟩


theorem dist_barycentricPieceVertices_le (n : ℕ) (v : Fin (n + 1) → E)
    (p : BarycentricFlag n) {D : ℝ} (hv : ∀ i j, dist (v i) (v j) ≤ D)
    (i j : Fin (n + 1)) :
    dist (barycentricPieceVertices n v p i) (barycentricPieceVertices n v p j) ≤
      (n : ℝ) / (n + 1) * D := by
  induction n with
  | zero =>
    have hij : i = j := @Subsingleton.elim (Fin 1) inferInstance i j
    rw [hij, dist_self]
    simp
  | succ n hn =>
    have hD : 0 ≤ D := le_trans dist_nonneg (hv 0 0)
    have hface : ∀ a b, dist ((v ∘ p.1.succAbove) a) ((v ∘ p.1.succAbove) b) ≤ D :=
      fun a b ↦ hv _ _
    have hapex (a : Fin (n + 1)) :
        dist (barycentricPieceVertices n (v ∘ p.1.succAbove) p.2 a)
            (Finset.univ.centerMass (fun _ ↦ (1 : ℝ)) v) ≤
          ((n + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) + 1) * D := by
      apply barycentricPieceVertices_mem n (v ∘ p.1.succAbove) p.2
        (convex_closedBall _ _) _ a
      intro b
      exact (dist_comm _ _).le.trans (dist_vertexBarycenter_le (n + 1) v _ hv)
    refine Fin.cases ?_ (fun a ↦ ?_) i
    · refine Fin.cases ?_ (fun b ↦ ?_) j
      · change dist _ _ ≤ _
        rw [dist_self]
        positivity
      · change dist (Finset.univ.centerMass (fun _ ↦ (1 : ℝ)) v)
          (barycentricPieceVertices n (v ∘ p.1.succAbove) p.2 b) ≤ _
        rw [dist_comm]
        exact hapex b
    · refine Fin.cases ?_ (fun b ↦ ?_) j
      · exact hapex a
      · change dist (barycentricPieceVertices n (v ∘ p.1.succAbove) p.2 a)
          (barycentricPieceVertices n (v ∘ p.1.succAbove) p.2 b) ≤ _
        refine (hn (v ∘ p.1.succAbove) p.2 hface a b).trans ?_
        apply mul_le_mul_of_nonneg_right _ hD
        push_cast
        apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
        nlinarith


theorem dist_affineBarycentricPiece_le (n : ℕ) (v : Fin (n + 1) → E)
    (p : BarycentricFlag n) {D : ℝ} (hv : ∀ i j, dist (v i) (v j) ≤ D)
    (x y : Convexity.StdSimplex ℝ (Fin (n + 1))) :
    dist (affineSimplex (barycentricPieceVertices n v p) x)
        (affineSimplex (barycentricPieceVertices n v p) y) ≤
      (n : ℝ) / (n + 1) * D :=
  dist_affineSimplex_le _ (dist_barycentricPieceVertices_le n v p hv) x y

end DifferentialGeometry.Homology
end
end
-- ====== end DifferentialGeometry/Topology/Homology/Subdivision/Mesh.lean ======

-- ====== begin DifferentialGeometry/Topology/Homology/Subdivision/Universal.lean ======
section


set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits Opposite Simplicial
universe u
noncomputable section
namespace DifferentialGeometry.Homology
private abbrev simplexAmbient (n : ℕ) := ULift.{u} (Fin (n + 1) → ℝ)
private def simplexRegion (n : ℕ) : Set (simplexAmbient.{u} n) :=
  ULift.down ⁻¹' Convexity.StdSimplex.coordinateSet ℝ (Fin (n + 1))
private theorem convex_simplexRegion (n : ℕ) : Convex ℝ (simplexRegion.{u} n) := by
  intro x hx y hy a b ha hb hab
  exact (Convexity.StdSimplex.convex_coordinateSet ℝ (Fin (n + 1))) hx hy ha hb hab
private def simplexRegionHomeo (n : ℕ) :
    SimplexCategory.toTop.{u}.obj ⦋n⦌ ≃ₜ simplexRegion.{u} n where
  toFun x := ⟨⟨x.down.weights⟩, x.down.weights_nonneg, x.down.total_of_fintype⟩
  invFun x := ⟨(Convexity.StdSimplex.coordinateEquiv ℝ (Fin (n + 1))).symm
    ⟨x.val.down, x.property⟩⟩
  left_inv x := by
    apply ULift.ext
    exact (Convexity.StdSimplex.coordinateEquiv ℝ (Fin (n + 1))).left_inv x.down
  right_inv x := by
    apply Subtype.ext
    apply ULift.ext
    exact congrArg Subtype.val
      ((Convexity.StdSimplex.coordinateEquiv ℝ (Fin (n + 1))).right_inv
        ⟨x.val.down, x.property⟩)
  continuous_toFun :=
    (continuous_uliftUp.comp
      ((Convexity.StdSimplex.isEmbedding_toFun_comp_weights ℝ (Fin (n + 1))).continuous.comp
        continuous_uliftDown)).subtype_mk _
  continuous_invFun :=
    continuous_uliftUp.comp
      ((Convexity.StdSimplex.coordinateHomeomorph ℝ (Fin (n + 1))).symm.continuous.comp
        ((continuous_uliftDown.comp continuous_subtype_val).subtype_mk _))
private def simplexCoordinatesMap {n m : ℕ} (f : ⦋n⦌ ⟶ ⦋m⦌) :
    simplexAmbient.{u} n →L[ℝ] simplexAmbient.{u} m where
  toFun x := ⟨FunOnFinite.linearMap ℝ ℝ f x.down⟩
  map_add' x y := by
    apply ULift.ext
    exact map_add (FunOnFinite.linearMap ℝ ℝ f) x.down y.down
  map_smul' a x := by
    apply ULift.ext
    exact map_smul (FunOnFinite.linearMap ℝ ℝ f) a x.down
  cont := continuous_uliftUp.comp ((FunOnFinite.continuous_linearMap ℝ ℝ f).comp
    continuous_uliftDown)
private theorem simplexCoordinatesMap_mem {n m : ℕ} (f : ⦋n⦌ ⟶ ⦋m⦌) :
    Set.MapsTo (simplexCoordinatesMap.{u} f) (simplexRegion n) (simplexRegion m) := by
  intro x hx
  exact (Convexity.StdSimplex.coordinateMap f ⟨x.down, hx⟩).property
private def simplexEmbedding (n : ℕ) :
    SimplexCategory.toTop.{u}.obj ⦋n⦌ ⟶ TopCat.of (simplexAmbient.{u} n) :=
  TopCat.ofHom ⟨fun x ↦ ⟨x.down.weights⟩,
    continuous_uliftUp.comp
      ((Convexity.StdSimplex.isEmbedding_toFun_comp_weights ℝ (Fin (n + 1))).continuous.comp
        continuous_uliftDown)⟩
private theorem simplexEmbedding_naturality {n m : ℕ} (f : ⦋n⦌ ⟶ ⦋m⦌) :
    SimplexCategory.toTop.map f ≫ simplexEmbedding m =
      simplexEmbedding n ≫ TopCat.ofHom (⟨simplexCoordinatesMap f,
        (simplexCoordinatesMap f).continuous⟩ : C(simplexAmbient n, simplexAmbient m)) := by
  ext x : 1
  apply ULift.ext
  exact congrArg Subtype.val (Convexity.StdSimplex.coordinateEquiv_map f x.down)

private def simplexSupportedIso (n : ℕ) :
    TopCat.toSSet.obj (SimplexCategory.toTop.{u}.obj ⦋n⦌) ≅
      (smallSingularSimplices (TopCat.of (simplexAmbient.{u} n))
        (fun _ : Unit ↦ simplexRegion n) : SSet) :=
  TopCat.toSSet.mapIso (TopCat.isoOfHomeo (simplexRegionHomeo n)) ≪≫
    singularSubspaceIso _ _

private theorem simplexSupportedIso_inclusion (n : ℕ) :
    (simplexSupportedIso.{u} n).hom ≫
        (smallSingularSimplices (TopCat.of (simplexAmbient.{u} n))
          (fun _ : Unit ↦ simplexRegion n)).ι =
      TopCat.toSSet.map (simplexEmbedding n) := rfl

private def simplexSupportedMap {n m : ℕ} (f : ⦋n⦌ ⟶ ⦋m⦌) :
    (smallSingularSimplices (TopCat.of (simplexAmbient.{u} n))
      (fun _ : Unit ↦ simplexRegion n) : SSet) ⟶
    (smallSingularSimplices (TopCat.of (simplexAmbient.{u} m))
      (fun _ : Unit ↦ simplexRegion m) : SSet) :=
  smallSingularSimplicesMap
    (TopCat.ofHom (⟨simplexCoordinatesMap f, (simplexCoordinatesMap f).continuous⟩ :
      C(simplexAmbient n, simplexAmbient m))) (fun _ ↦ ⟨(), simplexCoordinatesMap_mem f⟩)

private theorem simplexSupportedIso_naturality {n m : ℕ} (f : ⦋n⦌ ⟶ ⦋m⦌) :
    TopCat.toSSet.map (SimplexCategory.toTop.map f) ≫ (simplexSupportedIso.{u} m).hom =
      (simplexSupportedIso.{u} n).hom ≫ simplexSupportedMap f := by
  apply (cancel_mono (smallSingularSimplices (TopCat.of (simplexAmbient.{u} m))
    (fun _ : Unit ↦ simplexRegion m)).ι).mp
  simp only [Category.assoc, simplexSupportedIso_inclusion, simplexSupportedMap,
    smallSingularSimplicesMap_ι]
  rw [← Category.assoc, simplexSupportedIso_inclusion, ← Functor.map_comp,
    ← Functor.map_comp, simplexEmbedding_naturality]

variable {k : Type u} [Ring k] (R : ModuleCat.{u} k)

private def simplexSupportedChainIso (n : ℕ) :=
  ((SSet.chainComplexFunctor (ModuleCat.{u} k)).obj R).mapIso (simplexSupportedIso.{u} n)

private theorem simplexSupportedChainIso_naturality {n m : ℕ} (f : ⦋n⦌ ⟶ ⦋m⦌) :
    SSet.chainComplexMap (TopCat.toSSet.map (SimplexCategory.toTop.map f)) R ≫
        (simplexSupportedChainIso R m).hom =
      (simplexSupportedChainIso R n).hom ≫ SSet.chainComplexMap (simplexSupportedMap f) R := by
  change ((SSet.chainComplexFunctor _).obj R).map _ ≫
      ((SSet.chainComplexFunctor _).obj R).map _ =
    ((SSet.chainComplexFunctor _).obj R).map _ ≫
      ((SSet.chainComplexFunctor _).obj R).map _
  rw [← Functor.map_comp, ← Functor.map_comp, simplexSupportedIso_naturality]

private theorem simplexSupportedChainIso_inv_naturality {n m : ℕ} (f : ⦋n⦌ ⟶ ⦋m⦌) :
    (simplexSupportedChainIso R n).inv ≫
        SSet.chainComplexMap (TopCat.toSSet.map (SimplexCategory.toTop.map f)) R =
      SSet.chainComplexMap (simplexSupportedMap f) R ≫ (simplexSupportedChainIso R m).inv := by
  apply (Iso.inv_comp_eq _).mpr
  rw [← Category.assoc]
  exact (Iso.eq_comp_inv _).mpr (simplexSupportedChainIso_naturality R f)


def simplexSubdivision (n : ℕ) :
    (TopCat.toSSet.obj (SimplexCategory.toTop.{u}.obj ⦋n⦌)).chainComplex R ⟶
      (TopCat.toSSet.obj (SimplexCategory.toTop.{u}.obj ⦋n⦌)).chainComplex R :=
  (simplexSupportedChainIso R n).hom ≫
    smallAffineSubdivision (convex_simplexRegion n) R ≫ (simplexSupportedChainIso R n).inv


def simplexStraightening (n : ℕ) :
    (TopCat.toSSet.obj (SimplexCategory.toTop.{u}.obj ⦋n⦌)).chainComplex R ⟶
      (TopCat.toSSet.obj (SimplexCategory.toTop.{u}.obj ⦋n⦌)).chainComplex R :=
  (simplexSupportedChainIso R n).hom ≫
    SSet.chainComplexMap (smallAffineStraightening (convex_simplexRegion n)) R ≫
      (simplexSupportedChainIso R n).inv


def simplexSubdivisionHomotopy (n : ℕ) :
    Homotopy (simplexSubdivision R n) (simplexStraightening R n) :=
  ((smallAffineSubdivisionHomotopy (convex_simplexRegion n) R).compLeft
    (simplexSupportedChainIso R n).hom).compRight (simplexSupportedChainIso R n).inv

theorem simplexSubdivision_naturality {n m : ℕ} (f : ⦋n⦌ ⟶ ⦋m⦌) :
    simplexSubdivision R n ≫
        SSet.chainComplexMap (TopCat.toSSet.map (SimplexCategory.toTop.map f)) R =
      SSet.chainComplexMap (TopCat.toSSet.map (SimplexCategory.toTop.map f)) R ≫
        simplexSubdivision R m := by
  have hB : smallAffineSubdivision (convex_simplexRegion n) R ≫
        SSet.chainComplexMap (simplexSupportedMap f) R =
      SSet.chainComplexMap (simplexSupportedMap f) R ≫
        smallAffineSubdivision (convex_simplexRegion m) R := by
    apply HomologicalComplex.hom_f_injective
    funext d
    exact smallAffineSubdivisionMap_naturality_linear _ R _ (simplexCoordinatesMap f)
      (simplexCoordinatesMap_mem f) d
  simp only [simplexSubdivision, Category.assoc]
  rw [simplexSupportedChainIso_inv_naturality]
  rw [← Category.assoc (smallAffineSubdivision (convex_simplexRegion n) R), hB]
  simp only [Category.assoc]
  rw [← Category.assoc ((simplexSupportedChainIso R n).hom),
    ← simplexSupportedChainIso_naturality]
  simp only [Category.assoc]


theorem simplexSubdivisionHomotopy_naturality {n m : ℕ} (f : ⦋n⦌ ⟶ ⦋m⦌) (d : ℕ) :
    (simplexSubdivisionHomotopy R n).hom d (d + 1) ≫
        (SSet.chainComplexMap (TopCat.toSSet.map (SimplexCategory.toTop.map f)) R).f (d + 1) =
      (SSet.chainComplexMap (TopCat.toSSet.map (SimplexCategory.toTop.map f)) R).f d ≫
        (simplexSubdivisionHomotopy R m).hom d (d + 1) := by
  have h := HomologicalComplex.congr_hom (simplexSupportedChainIso_naturality R f) d
  have hi := HomologicalComplex.congr_hom (simplexSupportedChainIso_inv_naturality R f) (d + 1)
  simp only [HomologicalComplex.comp_f] at h hi
  simp only [simplexSubdivisionHomotopy, Homotopy.compRight_hom, Homotopy.compLeft_hom,
    smallAffineSubdivisionHomotopy_hom, Category.assoc]
  rw [hi]
  rw [← Category.assoc (smallAffineSubdivisionHomotopyMap (convex_simplexRegion n) R d)]
  have hH : smallAffineSubdivisionHomotopyMap (convex_simplexRegion n) R d ≫
        (SSet.chainComplexMap (simplexSupportedMap f) R).f (d + 1) =
      (SSet.chainComplexMap (simplexSupportedMap f) R).f d ≫
        smallAffineSubdivisionHomotopyMap (convex_simplexRegion m) R d :=
    smallAffineSubdivisionHomotopyMap_naturality_linear _ R _ (simplexCoordinatesMap f)
      (simplexCoordinatesMap_mem f) d
  rw [hH]
  simp only [Category.assoc]
  rw [← Category.assoc ((simplexSupportedChainIso R n).hom.f d), ← h]
  simp only [Category.assoc]


def fundamentalSingularSimplex (n : ℕ) :
    TopCat.toSSet.obj (SimplexCategory.toTop.{u}.obj ⦋n⦌) _⦋n⦌ :=
  ULift.up (𝟙 _)


def fundamentalSimplexChain (n : ℕ) :
    R ⟶ ((TopCat.toSSet.obj (SimplexCategory.toTop.{u}.obj ⦋n⦌)).chainComplex R).X n :=
  (TopCat.toSSet.obj (SimplexCategory.toTop.{u}.obj ⦋n⦌)).ιChainComplex
    (fundamentalSingularSimplex n)


def barycentricSimplexChain (n : ℕ) :
    R ⟶ ((TopCat.toSSet.obj (SimplexCategory.toTop.{u}.obj ⦋n⦌)).chainComplex R).X n :=
  fundamentalSimplexChain R n ≫ (simplexSubdivision R n).f n


def barycentricSimplexHomotopyChain (n : ℕ) :
    R ⟶ ((TopCat.toSSet.obj (SimplexCategory.toTop.{u}.obj ⦋n⦌)).chainComplex R).X (n + 1) :=
  fundamentalSimplexChain R n ≫ (simplexSubdivisionHomotopy R n).hom n (n + 1)


theorem fundamentalSimplexChain_boundary (n : ℕ) :
    fundamentalSimplexChain R (n + 1) ≫
        ((TopCat.toSSet.obj (SimplexCategory.toTop.{u}.obj ⦋n + 1⦌)).chainComplex R).d (n + 1) n =
      ∑ i : Fin (n + 2), (-1) ^ i.val •
        (fundamentalSimplexChain R n ≫
          (SSet.chainComplexMap (TopCat.toSSet.map
            (SimplexCategory.toTop.map (SimplexCategory.δ i))) R).f n) := by
  rw [fundamentalSimplexChain, SSet.ιChainComplex_d]
  apply Finset.sum_congr rfl
  intro i _
  rw [fundamentalSimplexChain, SSet.ι_chainComplexMap_f]
  rfl


theorem barycentricSimplexChain_boundary (n : ℕ) :
    barycentricSimplexChain R (n + 1) ≫
        ((TopCat.toSSet.obj (SimplexCategory.toTop.{u}.obj ⦋n + 1⦌)).chainComplex R).d (n + 1) n =
      ∑ i : Fin (n + 2), (-1) ^ i.val •
        (barycentricSimplexChain R n ≫
          (SSet.chainComplexMap (TopCat.toSSet.map
            (SimplexCategory.toTop.map (SimplexCategory.δ i))) R).f n) := by
  rw [barycentricSimplexChain, Category.assoc, (simplexSubdivision R (n + 1)).comm,
    ← Category.assoc, fundamentalSimplexChain_boundary]
  simp only [Preadditive.sum_comp, Preadditive.zsmul_comp, Category.assoc]
  apply Finset.sum_congr rfl
  intro i _
  have h := HomologicalComplex.congr_hom (simplexSubdivision_naturality R (SimplexCategory.δ i)) n
  simp only [HomologicalComplex.comp_f] at h
  rw [← h]
  rfl

private theorem simplexEmbedding_fundamental (n : ℕ) :
    (TopCat.toSSet.map (simplexEmbedding.{u} n)).app (op ⦋n⦌) (fundamentalSingularSimplex n) =
      affineSingularSimplex (fun i ↦ ULift.up (Pi.single i (1 : ℝ))) := by
  apply ((TopCat.of (simplexAmbient.{u} n)).toSSetObjEquiv (op ⦋n⦌)).injective
  apply ContinuousMap.ext
  intro x
  apply ULift.ext
  change (x.weights : Fin (n + 1) → ℝ) =
    (∑ i, x.weights i • ULift.up (Pi.single i (1 : ℝ))).down
  change (x.weights : Fin (n + 1) → ℝ) =
    (ULift.moduleEquiv : simplexAmbient.{u} n ≃ₗ[ℝ] (Fin (n + 1) → ℝ))
      (∑ i, x.weights i • ULift.up (Pi.single i (1 : ℝ)))
  rw [map_sum]
  simp only [map_smul, ULift.moduleEquiv_apply]
  ext i
  simp [Finset.sum_apply, Pi.single_apply]


theorem fundamentalSimplexChain_straightening (n : ℕ) :
    fundamentalSimplexChain R n ≫ (simplexStraightening R n).f n =
      fundamentalSimplexChain R n := by
  have hσ : (smallAffineStraightening (convex_simplexRegion n)).app (op ⦋n⦌)
        ((simplexSupportedIso.{u} n).hom.app (op ⦋n⦌) (fundamentalSingularSimplex n)) =
      (simplexSupportedIso.{u} n).hom.app (op ⦋n⦌) (fundamentalSingularSimplex n) := by
    apply Subtype.ext
    change affineSingularSimplex (singularSimplexVertices
        ((TopCat.toSSet.map (simplexEmbedding n)).app (op ⦋n⦌) (fundamentalSingularSimplex n))) =
      (TopCat.toSSet.map (simplexEmbedding n)).app (op ⦋n⦌) (fundamentalSingularSimplex n)
    rw [simplexEmbedding_fundamental, singularSimplexVertices_affineSingularSimplex]
  have h : fundamentalSimplexChain R n ≫ (simplexSupportedChainIso R n).hom.f n ≫
        (SSet.chainComplexMap (smallAffineStraightening (convex_simplexRegion n)) R).f n =
      fundamentalSimplexChain R n ≫ (simplexSupportedChainIso R n).hom.f n := by
    rw [fundamentalSimplexChain, ← Category.assoc]
    change ((TopCat.toSSet.obj (SimplexCategory.toTop.obj ⦋n⦌)).ιChainComplex
        (fundamentalSingularSimplex n) ≫
        (SSet.chainComplexMap (simplexSupportedIso n).hom R).f n) ≫ _ = _
    rw [SSet.ι_chainComplexMap_f, SSet.ι_chainComplexMap_f, hσ]
    exact (SSet.ι_chainComplexMap_f _ _ _ R (fundamentalSingularSimplex n)).symm
  have hid := HomologicalComplex.congr_hom (simplexSupportedChainIso R n).hom_inv_id n
  simp only [HomologicalComplex.comp_f, HomologicalComplex.id_f] at hid
  change fundamentalSimplexChain R n ≫ (simplexSupportedChainIso R n).hom.f n ≫
      (SSet.chainComplexMap (smallAffineStraightening (convex_simplexRegion n)) R).f n ≫
        (simplexSupportedChainIso R n).inv.f n = _
  simpa only [Category.assoc, hid, Category.comp_id] using
    congrArg (fun q ↦ q ≫ (simplexSupportedChainIso R n).inv.f n) h


@[simp]
theorem barycentricSimplexChain_zero :
    barycentricSimplexChain R 0 = fundamentalSimplexChain R 0 := by
  have hid := HomologicalComplex.congr_hom (simplexSupportedChainIso R 0).hom_inv_id 0
  simp only [HomologicalComplex.comp_f, HomologicalComplex.id_f] at hid
  simp only [barycentricSimplexChain, simplexSubdivision, HomologicalComplex.comp_f,
    smallAffineSubdivision_f, smallAffineSubdivisionMap_zero, Category.id_comp,
    hid, Category.comp_id]


@[simp]
theorem barycentricSimplexHomotopyChain_zero : barycentricSimplexHomotopyChain R 0 = 0 := by
  simp only [barycentricSimplexHomotopyChain, simplexSubdivisionHomotopy,
    Homotopy.compRight_hom, Homotopy.compLeft_hom, smallAffineSubdivisionHomotopy_hom,
    smallAffineSubdivisionHomotopyMap_zero, comp_zero, zero_comp]


theorem barycentricSimplexHomotopyChain_boundary (n : ℕ) :
    barycentricSimplexChain R (n + 1) - fundamentalSimplexChain R (n + 1) =
      (∑ i : Fin (n + 2), (-1) ^ i.val •
        (barycentricSimplexHomotopyChain R n ≫
          (SSet.chainComplexMap (TopCat.toSSet.map
            (SimplexCategory.toTop.map (SimplexCategory.δ i))) R).f (n + 1))) +
      barycentricSimplexHomotopyChain R (n + 1) ≫
        ((TopCat.toSSet.obj (SimplexCategory.toTop.{u}.obj ⦋n + 1⦌)).chainComplex R).d (n + 2) (n + 1) := by
  have h := (simplexSubdivisionHomotopy R (n + 1)).comm (n + 1)
  rw [Homotopy.dNext_succ_chainComplex, Homotopy.prevD_chainComplex] at h
  have he := congrArg (fun q ↦ fundamentalSimplexChain R (n + 1) ≫ q) h
  simp only [Preadditive.comp_add] at he
  rw [fundamentalSimplexChain_straightening] at he
  apply (sub_eq_iff_eq_add).mpr
  change fundamentalSimplexChain R (n + 1) ≫ (simplexSubdivision R (n + 1)).f (n + 1) = _
  rw [he]
  congr 2
  rw [← Category.assoc, fundamentalSimplexChain_boundary]
  simp only [Preadditive.sum_comp, Preadditive.zsmul_comp, Category.assoc]
  apply Finset.sum_congr rfl
  intro i _
  rw [← simplexSubdivisionHomotopy_naturality R (SimplexCategory.δ i) n]
  rfl

end DifferentialGeometry.Homology
end
end
-- ====== end DifferentialGeometry/Topology/Homology/Subdivision/Universal.lean ======

-- ====== begin DifferentialGeometry/Topology/Homology/Subdivision/Singular.lean ======
section


set_option autoImplicit false

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite Simplicial AlgebraicTopology

universe u

namespace DifferentialGeometry.Homology

variable {k : Type u} [Ring k] (R : ModuleCat.{u} k) (X : TopCat.{u})


def singularSimplexMap {n : ℕ} (σ : TopCat.toSSet.obj X _⦋n⦌) :
    SimplexCategory.toTop.obj ⦋n⦌ ⟶ X := σ.down

local notation "K" => _root_.SSet.chainComplex (TopCat.toSSet.obj X) R


@[reassoc]
theorem fundamentalSimplexChain_pushforward {n : ℕ} (σ : TopCat.toSSet.obj X _⦋n⦌) :
    fundamentalSimplexChain R n ≫
        (SSet.chainComplexMap (TopCat.toSSet.map (singularSimplexMap X σ)) R).f n =
      (TopCat.toSSet.obj X).ιChainComplex σ := by
  rw [fundamentalSimplexChain, SSet.ι_chainComplexMap_f]
  rfl

private theorem pushforward_face {n : ℕ} (σ : TopCat.toSSet.obj X _⦋n + 1⦌)
    (i : Fin (n + 2)) :
    SSet.chainComplexMap (TopCat.toSSet.map
        (SimplexCategory.toTop.map (SimplexCategory.δ i))) R ≫
      SSet.chainComplexMap (TopCat.toSSet.map (singularSimplexMap X σ)) R =
      SSet.chainComplexMap (TopCat.toSSet.map (singularSimplexMap X ((TopCat.toSSet.obj X).δ i σ))) R := by
  change ((SSet.chainComplexFunctor _).obj R).map _ ≫
      ((SSet.chainComplexFunctor _).obj R).map _ =
    ((SSet.chainComplexFunctor _).obj R).map _
  rw [← Functor.map_comp, ← TopCat.toSSet.map_comp]
  rfl


def singularSubdivisionMap (n : ℕ) : (K).X n ⟶ (K).X n :=
  Sigma.desc (fun σ : TopCat.toSSet.obj X _⦋n⦌ ↦ barycentricSimplexChain R n ≫
    (SSet.chainComplexMap (TopCat.toSSet.map (singularSimplexMap X σ)) R).f n)


@[reassoc]
theorem ι_singularSubdivisionMap {n : ℕ} (σ : TopCat.toSSet.obj X _⦋n⦌) :
    (TopCat.toSSet.obj X).ιChainComplex σ ≫ singularSubdivisionMap R X n =
      barycentricSimplexChain R n ≫
        (SSet.chainComplexMap (TopCat.toSSet.map (singularSimplexMap X σ)) R).f n :=
  Sigma.ι_comp_desc _ _


@[simp]
theorem singularSubdivisionMap_zero : singularSubdivisionMap R X 0 = 𝟙 _ := by
  apply SSet.chainComplex_hom_ext
  intro σ
  rw [ι_singularSubdivisionMap, barycentricSimplexChain_zero,
    fundamentalSimplexChain_pushforward, Category.comp_id]


theorem singularSubdivisionMap_comm (n : ℕ) :
    singularSubdivisionMap R X (n + 1) ≫ (K).d (n + 1) n =
      (K).d (n + 1) n ≫ singularSubdivisionMap R X n := by
  apply SSet.chainComplex_hom_ext
  intro σ
  rw [← Category.assoc, ι_singularSubdivisionMap, Category.assoc,
    (SSet.chainComplexMap (TopCat.toSSet.map (singularSimplexMap X σ)) R).comm, ← Category.assoc, barycentricSimplexChain_boundary]
  rw [← Category.assoc ((TopCat.toSSet.obj X).ιChainComplex σ), SSet.ιChainComplex_d]
  simp only [Preadditive.sum_comp, Preadditive.zsmul_comp, Category.assoc,
    ι_singularSubdivisionMap]
  apply Finset.sum_congr rfl
  intro i _
  have h := HomologicalComplex.congr_hom (pushforward_face R X σ i) n
  simp only [HomologicalComplex.comp_f] at h
  rw [h]


def singularSubdivision : (K) ⟶ (K) where
  f := singularSubdivisionMap R X
  comm' i j hij := by
    have h : j + 1 = i := hij
    subst i
    exact singularSubdivisionMap_comm R X j


@[simp]
theorem singularSubdivision_f (n : ℕ) :
    (singularSubdivision R X).f n = singularSubdivisionMap R X n := rfl


def singularSubdivisionHomotopyMap (n : ℕ) : (K).X n ⟶ (K).X (n + 1) :=
  Sigma.desc (fun σ : TopCat.toSSet.obj X _⦋n⦌ ↦ barycentricSimplexHomotopyChain R n ≫
    (SSet.chainComplexMap (TopCat.toSSet.map (singularSimplexMap X σ)) R).f (n + 1))


@[reassoc]
theorem ι_singularSubdivisionHomotopyMap {n : ℕ} (σ : TopCat.toSSet.obj X _⦋n⦌) :
    (TopCat.toSSet.obj X).ιChainComplex σ ≫ singularSubdivisionHomotopyMap R X n =
      barycentricSimplexHomotopyChain R n ≫
        (SSet.chainComplexMap (TopCat.toSSet.map (singularSimplexMap X σ)) R).f (n + 1) :=
  Sigma.ι_comp_desc _ _


@[simp]
theorem singularSubdivisionHomotopyMap_zero : singularSubdivisionHomotopyMap R X 0 = 0 := by
  apply SSet.chainComplex_hom_ext
  intro σ
  rw [ι_singularSubdivisionHomotopyMap, barycentricSimplexHomotopyChain_zero,
    zero_comp, comp_zero]


theorem singularSubdivisionHomotopyMap_comm (n : ℕ) :
    singularSubdivisionMap R X (n + 1) - 𝟙 _ =
      (K).d (n + 1) n ≫ singularSubdivisionHomotopyMap R X n +
        singularSubdivisionHomotopyMap R X (n + 1) ≫ (K).d (n + 2) (n + 1) := by
  apply SSet.chainComplex_hom_ext
  intro σ
  rw [Preadditive.comp_sub, ι_singularSubdivisionMap, Category.comp_id,
    ← fundamentalSimplexChain_pushforward R X σ, ← Preadditive.sub_comp,
    barycentricSimplexHomotopyChain_boundary, Preadditive.add_comp, Preadditive.comp_add,
    fundamentalSimplexChain_pushforward]
  congr 1
  · rw [← Category.assoc, SSet.ιChainComplex_d]
    simp only [Preadditive.sum_comp, Preadditive.zsmul_comp, Category.assoc,
      ι_singularSubdivisionHomotopyMap]
    apply Finset.sum_congr rfl
    intro i _
    have h := HomologicalComplex.congr_hom (pushforward_face R X σ i) (n + 1)
    simp only [HomologicalComplex.comp_f] at h
    rw [h]
  · rw [Category.assoc, ← (SSet.chainComplexMap (TopCat.toSSet.map (singularSimplexMap X σ)) R).comm]
    rw [← Category.assoc ((TopCat.toSSet.obj X).ιChainComplex σ),
      ι_singularSubdivisionHomotopyMap, Category.assoc]


def singularSubdivisionHomotopy : Homotopy (singularSubdivision R X) (𝟙 (K)) where
  hom i j := if h : i + 1 = j then
    singularSubdivisionHomotopyMap R X i ≫ eqToHom (congrArg (K).X h) else 0
  zero i j hij := by
    change ¬ i + 1 = j at hij
    exact dite_eq_right hij
  comm n := by
    cases n with
    | zero =>
      rw [Homotopy.dNext_zero_chainComplex, Homotopy.prevD_chainComplex]
      simp only [dite_eq_left rfl, eqToHom_refl, Category.comp_id,
        singularSubdivisionHomotopyMap_zero, zero_comp, zero_add,
        singularSubdivision_f, singularSubdivisionMap_zero, HomologicalComplex.id_f]
    | succ n =>
      rw [Homotopy.dNext_succ_chainComplex, Homotopy.prevD_chainComplex]
      simp only [dite_eq_left rfl, eqToHom_refl, Category.comp_id,
        singularSubdivision_f, HomologicalComplex.id_f]
      exact sub_eq_iff_eq_add.mp (singularSubdivisionHomotopyMap_comm R X n)


@[simp]
theorem singularSubdivisionHomotopy_hom (n : ℕ) :
    (singularSubdivisionHomotopy R X).hom n (n + 1) =
      singularSubdivisionHomotopyMap R X n := by
  change (if h : n + 1 = n + 1 then
    singularSubdivisionHomotopyMap R X n ≫ eqToHom (congrArg (K).X h) else 0) = _
  rw [dite_eq_left rfl, eqToHom_refl, Category.comp_id]

variable {Y : TopCat.{u}} (f : X ⟶ Y)


theorem singularSimplexMap_naturality {n : ℕ} (σ : TopCat.toSSet.obj X _⦋n⦌) :
    singularSimplexMap Y ((TopCat.toSSet.map f).app (op ⦋n⦌) σ) =
      singularSimplexMap X σ ≫ f := rfl

private theorem pushforward_postcomp {n : ℕ} (σ : TopCat.toSSet.obj X _⦋n⦌) :
    SSet.chainComplexMap (TopCat.toSSet.map (singularSimplexMap X σ)) R ≫
        SSet.chainComplexMap (TopCat.toSSet.map f) R =
      SSet.chainComplexMap (TopCat.toSSet.map
        (singularSimplexMap Y ((TopCat.toSSet.map f).app (op ⦋n⦌) σ))) R := by
  change ((SSet.chainComplexFunctor _).obj R).map _ ≫
      ((SSet.chainComplexFunctor _).obj R).map _ =
    ((SSet.chainComplexFunctor _).obj R).map _
  rw [← Functor.map_comp, ← TopCat.toSSet.map_comp, singularSimplexMap_naturality]


theorem singularSubdivisionMap_naturality (n : ℕ) :
    singularSubdivisionMap R X n ≫ (SSet.chainComplexMap (TopCat.toSSet.map f) R).f n =
      (SSet.chainComplexMap (TopCat.toSSet.map f) R).f n ≫ singularSubdivisionMap R Y n := by
  apply SSet.chainComplex_hom_ext
  intro σ
  rw [← Category.assoc, ι_singularSubdivisionMap, Category.assoc]
  rw [← Category.assoc ((TopCat.toSSet.obj X).ιChainComplex σ),
    SSet.ι_chainComplexMap_f, ι_singularSubdivisionMap]
  have h := HomologicalComplex.congr_hom (pushforward_postcomp R X f σ) n
  simp only [HomologicalComplex.comp_f] at h
  rw [h]


theorem singularSubdivision_naturality :
    singularSubdivision R X ≫ SSet.chainComplexMap (TopCat.toSSet.map f) R =
      SSet.chainComplexMap (TopCat.toSSet.map f) R ≫ singularSubdivision R Y := by
  apply HomologicalComplex.hom_f_injective
  funext n
  exact singularSubdivisionMap_naturality R X f n


theorem singularSubdivisionHomotopyMap_naturality (n : ℕ) :
    singularSubdivisionHomotopyMap R X n ≫
        (SSet.chainComplexMap (TopCat.toSSet.map f) R).f (n + 1) =
      (SSet.chainComplexMap (TopCat.toSSet.map f) R).f n ≫
        singularSubdivisionHomotopyMap R Y n := by
  apply SSet.chainComplex_hom_ext
  intro σ
  rw [← Category.assoc, ι_singularSubdivisionHomotopyMap, Category.assoc]
  rw [← Category.assoc ((TopCat.toSSet.obj X).ιChainComplex σ),
    SSet.ι_chainComplexMap_f, ι_singularSubdivisionHomotopyMap]
  have h := HomologicalComplex.congr_hom (pushforward_postcomp R X f σ) (n + 1)
  simp only [HomologicalComplex.comp_f] at h
  rw [h]

end DifferentialGeometry.Homology
end
end
-- ====== end DifferentialGeometry/Topology/Homology/Subdivision/Singular.lean ======

-- ====== begin DifferentialGeometry/Topology/Homology/Subdivision/UniversalGeometry.lean ======
section


set_option autoImplicit false

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite Simplicial

universe u

namespace DifferentialGeometry.Homology


def simplexCoordinateEmbedding (n : ℕ) :
    SimplexCategory.toTop.{u}.obj ⦋n⦌ ⟶ TopCat.of (ULift.{u} (Fin (n + 1) → ℝ)) :=
  TopCat.ofHom ⟨fun x ↦ ⟨x.down.weights⟩,
    continuous_uliftUp.comp
      ((Convexity.StdSimplex.isEmbedding_toFun_comp_weights ℝ (Fin (n + 1))).continuous.comp
        continuous_uliftDown)⟩

private def coordinateRegion (n : ℕ) : Set (ULift.{u} (Fin (n + 1) → ℝ)) :=
  ULift.down ⁻¹' Convexity.StdSimplex.coordinateSet ℝ (Fin (n + 1))

private theorem convex_coordinateRegion (n : ℕ) : Convex ℝ (coordinateRegion.{u} n) := by
  intro x hx y hy a b ha hb hab
  exact (Convexity.StdSimplex.convex_coordinateSet ℝ (Fin (n + 1))) hx hy ha hb hab

private def coordinateRegionHomeo (n : ℕ) :
    SimplexCategory.toTop.{u}.obj ⦋n⦌ ≃ₜ coordinateRegion.{u} n where
  toFun x := ⟨⟨x.down.weights⟩, x.down.weights_nonneg, x.down.total_of_fintype⟩
  invFun x := ⟨(Convexity.StdSimplex.coordinateEquiv ℝ (Fin (n + 1))).symm
    ⟨x.val.down, x.property⟩⟩
  left_inv x := by
    apply ULift.ext
    exact (Convexity.StdSimplex.coordinateEquiv ℝ (Fin (n + 1))).left_inv x.down
  right_inv x := by
    apply Subtype.ext
    apply ULift.ext
    exact congrArg Subtype.val
      ((Convexity.StdSimplex.coordinateEquiv ℝ (Fin (n + 1))).right_inv
        ⟨x.val.down, x.property⟩)
  continuous_toFun :=
    (continuous_uliftUp.comp
      ((Convexity.StdSimplex.isEmbedding_toFun_comp_weights ℝ (Fin (n + 1))).continuous.comp
        continuous_uliftDown)).subtype_mk _
  continuous_invFun :=
    continuous_uliftUp.comp
      ((Convexity.StdSimplex.coordinateHomeomorph ℝ (Fin (n + 1))).symm.continuous.comp
        ((continuous_uliftDown.comp continuous_subtype_val).subtype_mk _))

variable {k : Type u} [Ring k] (R : ModuleCat.{u} k)

private def coordinateChainIso (n : ℕ) :=
  ((SSet.chainComplexFunctor (ModuleCat.{u} k)).obj R).mapIso
    (TopCat.toSSet.mapIso (TopCat.isoOfHomeo (coordinateRegionHomeo n)) ≪≫
      singularSubspaceIso (TopCat.of (ULift.{u} (Fin (n + 1) → ℝ))) (coordinateRegion n))

private theorem coordinateChainIso_inclusion (n : ℕ) :
    (coordinateChainIso R n).hom ≫
      SSet.chainComplexMap
        (smallSingularSimplices (TopCat.of (ULift.{u} (Fin (n + 1) → ℝ)))
          (fun _ : Unit ↦ coordinateRegion n)).ι R =
      SSet.chainComplexMap (TopCat.toSSet.map (simplexCoordinateEmbedding n)) R := by
  change ((SSet.chainComplexFunctor _).obj R).map _ ≫
      ((SSet.chainComplexFunctor _).obj R).map _ =
    ((SSet.chainComplexFunctor _).obj R).map _
  rw [← Functor.map_comp]
  rfl

private theorem coordinateChainIso_inv_inclusion (n : ℕ) :
    (coordinateChainIso R n).inv ≫
        SSet.chainComplexMap (TopCat.toSSet.map (simplexCoordinateEmbedding n)) R =
      SSet.chainComplexMap
        (smallSingularSimplices (TopCat.of (ULift.{u} (Fin (n + 1) → ℝ)))
          (fun _ : Unit ↦ coordinateRegion n)).ι R := by
  rw [← coordinateChainIso_inclusion R n, Iso.inv_hom_id_assoc]


theorem mono_simplexCoordinateEmbedding_chainMap_f (n d : ℕ) :
    Mono ((SSet.chainComplexMap (TopCat.toSSet.map (simplexCoordinateEmbedding n)) R).f d) := by
  have h := HomologicalComplex.congr_hom (coordinateChainIso_inclusion R n) d
  simp only [HomologicalComplex.comp_f] at h
  rw [← h]
  have : Mono ((SSet.chainComplexMap
      (smallSingularSimplices (TopCat.of (ULift.{u} (Fin (n + 1) → ℝ)))
        (fun _ : Unit ↦ coordinateRegion n)).ι R).f d) :=
    mono_smallChainMap_f _ _ R d
  infer_instance


theorem simplexSubdivision_coordinateEmbedding (n : ℕ) :
    simplexSubdivision R n ≫
        SSet.chainComplexMap (TopCat.toSSet.map (simplexCoordinateEmbedding n)) R =
      SSet.chainComplexMap (TopCat.toSSet.map (simplexCoordinateEmbedding n)) R ≫
        affineSubdivision R := by
  change ((coordinateChainIso R n).hom ≫
      smallAffineSubdivision (convex_coordinateRegion n) R ≫ (coordinateChainIso R n).inv) ≫
        SSet.chainComplexMap (TopCat.toSSet.map (simplexCoordinateEmbedding n)) R = _
  simp only [Category.assoc]
  rw [coordinateChainIso_inv_inclusion]
  rw [smallAffineSubdivision_inclusion]
  rw [← Category.assoc ((coordinateChainIso R n).hom), coordinateChainIso_inclusion]


theorem affineSimplex_coordinateVertices (n : ℕ) (x : Convexity.StdSimplex ℝ (Fin (n + 1))) :
    affineSimplex (fun i ↦ (ULift.up (Pi.single i (1 : ℝ)) :
      ULift.{u} (Fin (n + 1) → ℝ))) x = ULift.up (x.weights : Fin (n + 1) → ℝ) := by
  apply ULift.ext
  change (ULift.moduleEquiv : ULift.{u} (Fin (n + 1) → ℝ) ≃ₗ[ℝ] (Fin (n + 1) → ℝ))
      (∑ i, x.weights i • ULift.up (Pi.single i (1 : ℝ))) = (x.weights : Fin (n + 1) → ℝ)
  rw [map_sum]
  simp only [map_smul, ULift.moduleEquiv_apply]
  ext i
  simp [Finset.sum_apply, Pi.single_apply]


theorem singularSimplexMap_coordinateVertices (n : ℕ) :
    singularSimplexMap (TopCat.of (ULift.{u} (Fin (n + 1) → ℝ)))
        (affineSingularSimplex (fun i ↦ ULift.up (Pi.single i (1 : ℝ)))) =
      simplexCoordinateEmbedding n := by
  apply TopCat.ext
  intro x
  exact affineSimplex_coordinateVertices n x.down


theorem barycentricSimplexChain_coordinateEmbedding (n : ℕ) :
    barycentricSimplexChain R n ≫
        (SSet.chainComplexMap (TopCat.toSSet.map (simplexCoordinateEmbedding n)) R).f n =
      (TopCat.toSSet.obj (TopCat.of (ULift.{u} (Fin (n + 1) → ℝ)))).ιChainComplex
        (affineSingularSimplex (fun i ↦ ULift.up (Pi.single i (1 : ℝ)))) ≫
          affineSubdivisionMap R n := by
  have h := HomologicalComplex.congr_hom (simplexSubdivision_coordinateEmbedding R n) n
  simp only [HomologicalComplex.comp_f, affineSubdivision_f] at h
  rw [barycentricSimplexChain, Category.assoc, h, ← Category.assoc]
  rw [← singularSimplexMap_coordinateVertices, fundamentalSimplexChain_pushforward]

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]


def vertexCoordinateMap {n : ℕ} (v : Fin (n + 1) → E) :
    ULift.{u} (Fin (n + 1) → ℝ) →L[ℝ] E where
  toFun x := ∑ i, x.down i • v i
  map_add' x y := by
    change (∑ i, (x.down i + y.down i) • v i) = _
    simp only [add_smul, Finset.sum_add_distrib]
  map_smul' a x := by
    change (∑ i, (a * x.down i) • v i) = a • ∑ i, x.down i • v i
    simp only [Finset.smul_sum, mul_smul]
  cont := continuous_finsetSum _ (fun i _ ↦
    ((continuous_apply i).comp continuous_uliftDown).smul continuous_const)


@[simp]
theorem vertexCoordinateMap_vertex {n : ℕ} (v : Fin (n + 1) → E) (i : Fin (n + 1)) :
    vertexCoordinateMap v (ULift.up (Pi.single i (1 : ℝ))) = v i := by
  simp [vertexCoordinateMap, Pi.single_apply]


theorem simplexCoordinateEmbedding_vertexCoordinateMap {n : ℕ} (v : Fin (n + 1) → E) :
    simplexCoordinateEmbedding n ≫ TopCat.ofHom (⟨vertexCoordinateMap v,
        (vertexCoordinateMap v).continuous⟩ : C(ULift.{u} (Fin (n + 1) → ℝ), E)) =
      singularSimplexMap (TopCat.of E) (affineSingularSimplex v) := rfl


theorem singularSubdivisionMap_affine {n : ℕ} (v : Fin (n + 1) → E) :
    (TopCat.toSSet.obj (TopCat.of E)).ιChainComplex (affineSingularSimplex v) ≫
        singularSubdivisionMap R (TopCat.of E) n =
      (TopCat.toSSet.obj (TopCat.of E)).ιChainComplex (affineSingularSimplex v) ≫
        affineSubdivisionMap R n := by
  let F := SSet.chainComplexMap (TopCat.toSSet.map
    (TopCat.ofHom (⟨vertexCoordinateMap v, (vertexCoordinateMap v).continuous⟩ :
      C(ULift.{u} (Fin (n + 1) → ℝ), E)))) R
  have hF : SSet.chainComplexMap (TopCat.toSSet.map (simplexCoordinateEmbedding n)) R ≫ F =
      SSet.chainComplexMap (TopCat.toSSet.map
        (singularSimplexMap (TopCat.of E) (affineSingularSimplex v))) R := by
    change ((SSet.chainComplexFunctor _).obj R).map _ ≫
        ((SSet.chainComplexFunctor _).obj R).map _ =
      ((SSet.chainComplexFunctor _).obj R).map _
    rw [← Functor.map_comp, ← TopCat.toSSet.map_comp,
      simplexCoordinateEmbedding_vertexCoordinateMap]
  have hf := HomologicalComplex.congr_hom hF n
  simp only [HomologicalComplex.comp_f] at hf
  rw [ι_singularSubdivisionMap, ← hf, ← Category.assoc,
    barycentricSimplexChain_coordinateEmbedding, Category.assoc]
  have hn : affineSubdivisionMap R n ≫ F.f n = F.f n ≫ affineSubdivisionMap R n :=
    affineSubdivisionMap_naturality_linear (vertexCoordinateMap v) R n
  rw [hn, ← Category.assoc]
  change (_ ≫ (SSet.chainComplexMap _ R).f n) ≫ _ = _
  rw [SSet.ι_chainComplexMap_f, map_affineSingularSimplex_linear]
  have hv : vertexCoordinateMap v ∘
      (fun i ↦ ULift.up (Pi.single i (1 : ℝ))) = v := by
    funext i
    exact vertexCoordinateMap_vertex v i
  rw [hv]

end DifferentialGeometry.Homology
end
end
-- ====== end DifferentialGeometry/Topology/Homology/Subdivision/UniversalGeometry.lean ======

-- ====== begin DifferentialGeometry/Topology/Homology/Subdivision/MeshChains.lean ======
section


set_option autoImplicit false

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite Simplicial

universe u

namespace DifferentialGeometry.Homology

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {k : Type u} [Ring k] (R : ModuleCat.{u} k)

local notation "K" => _root_.SSet.chainComplex (TopCat.toSSet.obj (TopCat.of E)) R


def affineMeshSubmodule (s : Set E) (n : ℕ) (D : ℝ) : Submodule k ((K).X n) :=
  Submodule.span k {c | ∃ v : Fin (n + 1) → E, (∀ i, v i ∈ s) ∧
    (∀ i j, dist (v i) (v j) ≤ D) ∧ ∃ r : R,
      c = (TopCat.toSSet.obj (TopCat.of E)).ιChainComplex (R := R) (affineSingularSimplex v) r}


theorem affineGenerator_mem_affineMeshSubmodule {s : Set E} {n : ℕ} {D : ℝ}
    (v : Fin (n + 1) → E) (hvs : ∀ i, v i ∈ s)
    (hvD : ∀ i j, dist (v i) (v j) ≤ D) (r : R) :
    (TopCat.toSSet.obj (TopCat.of E)).ιChainComplex (R := R) (affineSingularSimplex v) r ∈
      affineMeshSubmodule R s n D :=
  Submodule.subset_span ⟨v, hvs, hvD, r, rfl⟩


theorem affineMeshSubmodule_le_comap_subdivision {s : Set E} (hs : Convex ℝ s)
    (n : ℕ) (D : ℝ) :
    affineMeshSubmodule R s n D ≤
      (affineMeshSubmodule R s n ((n : ℝ) / (n + 1) * D)).comap
        (singularSubdivisionMap R (TopCat.of E) n).hom := by
  apply Submodule.span_le.mpr
  rintro _ ⟨v, hvs, hvD, r, rfl⟩
  change (singularSubdivisionMap R (TopCat.of E) n)
    ((TopCat.toSSet.obj (TopCat.of E)).ιChainComplex (R := R) (affineSingularSimplex v) r) ∈
      affineMeshSubmodule R s n ((n : ℝ) / (n + 1) * D)
  have he := congrArg (fun f ↦ ModuleCat.Hom.hom f r)
    ((singularSubdivisionMap_affine R v).trans (affineSubdivisionMap_pieces R n v))
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_sum,
    LinearMap.sum_apply, ModuleCat.hom_zsmul, LinearMap.smul_apply] at he
  rw [he]
  apply Submodule.sum_mem
  intro p _
  apply (affineMeshSubmodule R s n ((n : ℝ) / (n + 1) * D)).toAddSubgroup.zsmul_mem
  exact affineGenerator_mem_affineMeshSubmodule R (barycentricPieceVertices n v p)
    (barycentricPieceVertices_mem n v p hs hvs)
    (dist_barycentricPieceVertices_le n v p hvD) r


theorem singularSubdivision_pow_mem_affineMeshSubmodule {s : Set E} (hs : Convex ℝ s)
    (n m : ℕ) {D : ℝ} {c : (K).X n} (hc : c ∈ affineMeshSubmodule R s n D) :
    (End.of (singularSubdivision R (TopCat.of E)) ^ m).asHom.f n c ∈
      affineMeshSubmodule R s n (((n : ℝ) / (n + 1)) ^ m * D) := by
  induction m with
  | zero => simpa only [pow_zero, End.one_asHom, HomologicalComplex.id_f,
      ModuleCat.id_apply, one_mul] using hc
  | succ m hm =>
    rw [pow_succ' (End.of (singularSubdivision R (TopCat.of E))) m, End.mul_asHom, HomologicalComplex.comp_f, ModuleCat.comp_apply]
    have h := affineMeshSubmodule_le_comap_subdivision R hs n
      (((n : ℝ) / (n + 1)) ^ m * D) hm
    simpa only [Submodule.mem_comap, pow_succ', mul_assoc, singularSubdivision_f] using h


theorem exists_uniform_subdivision_mesh_threshold {s : Set E} (hs : Convex ℝ s)
    (n : ℕ) (D : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ m ≥ N,
      ((n : ℝ) / (n + 1)) ^ m * D < ε ∧
      ∀ c ∈ affineMeshSubmodule R s n D,
        (End.of (singularSubdivision R (TopCat.of E)) ^ m).asHom.f n c ∈
          affineMeshSubmodule R s n (((n : ℝ) / (n + 1)) ^ m * D) := by
  have hr0 : (0 : ℝ) ≤ (n : ℝ) / (n + 1) := by positivity
  have hr1 : (n : ℝ) / (n + 1) < 1 :=
    (div_lt_one (by positivity)).mpr (lt_add_one (n : ℝ))
  have ht : Filter.Tendsto (fun m : ℕ ↦ ((n : ℝ) / (n + 1)) ^ m * D)
      Filter.atTop (nhds 0) := by
    simpa only [zero_mul] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1).mul_const D
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp ((tendsto_order.mp ht).2 ε hε)
  exact ⟨N, fun m hm ↦ ⟨hN m hm,
    fun _ hc ↦ singularSubdivision_pow_mem_affineMeshSubmodule R hs n m hc⟩⟩

end DifferentialGeometry.Homology
end
end
-- ====== end DifferentialGeometry/Topology/Homology/Subdivision/MeshChains.lean ======

-- ====== begin DifferentialGeometry/Topology/Homology/Subdivision/SimplexSmallness.lean ======
section


set_option autoImplicit false

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite Simplicial

universe u v

namespace DifferentialGeometry.Homology

private theorem convex_coordinateSimplex (n : ℕ) :
    Convex ℝ (ULift.down ⁻¹' Convexity.StdSimplex.coordinateSet ℝ (Fin (n + 1)) :
      Set (ULift.{u} (Fin (n + 1) → ℝ))) := by
  intro x hx y hy a b ha hb hab
  exact (Convexity.StdSimplex.convex_coordinateSet ℝ (Fin (n + 1))) hx hy ha hb hab


def affineSimplexCoordinateLift {n : ℕ} (v : Fin (n + 1) → ULift.{u} (Fin (n + 1) → ℝ))
    (hv : ∀ i, (v i).down ∈ Convexity.StdSimplex.coordinateSet ℝ (Fin (n + 1))) :
    C(Convexity.StdSimplex ℝ (Fin (n + 1)), Convexity.StdSimplex ℝ (Fin (n + 1))) :=
  ⟨fun x ↦ (Convexity.StdSimplex.coordinateHomeomorph ℝ (Fin (n + 1))).symm
      ⟨(affineSimplex v x).down,
        range_affineSimplex_subset v (convex_coordinateSimplex n) hv ⟨x, rfl⟩⟩,
    (Convexity.StdSimplex.coordinateHomeomorph ℝ (Fin (n + 1))).symm.continuous.comp
      ((continuous_uliftDown.comp (affineSimplex v).continuous).subtype_mk _)⟩


theorem dist_affineSimplexCoordinateLift_le {n : ℕ}
    (v : Fin (n + 1) → ULift.{u} (Fin (n + 1) → ℝ))
    (hv : ∀ i, (v i).down ∈ Convexity.StdSimplex.coordinateSet ℝ (Fin (n + 1))) {D : ℝ}
    (hD : ∀ i j, dist (v i) (v j) ≤ D)
    (x y : Convexity.StdSimplex ℝ (Fin (n + 1))) :
    dist (affineSimplexCoordinateLift v hv x) (affineSimplexCoordinateLift v hv y) ≤ D := by
  change dist (affineSimplex v x) (affineSimplex v y) ≤ D
  exact dist_affineSimplex_le v hD x y


def affineSingularSimplexCoordinateLift {n : ℕ}
    (v : Fin (n + 1) → ULift.{u} (Fin (n + 1) → ℝ))
    (hv : ∀ i, (v i).down ∈ Convexity.StdSimplex.coordinateSet ℝ (Fin (n + 1))) :
    TopCat.toSSet.obj (SimplexCategory.toTop.{u}.obj ⦋n⦌) _⦋n⦌ :=
  ((SimplexCategory.toTop.obj ⦋n⦌).toSSetObjEquiv (op ⦋n⦌)).symm
    ⟨fun x ↦ ULift.up (affineSimplexCoordinateLift v hv x),
      continuous_uliftUp.comp (affineSimplexCoordinateLift v hv).continuous⟩


theorem affineSingularSimplexCoordinateLift_embedding {n : ℕ}
    (v : Fin (n + 1) → ULift.{u} (Fin (n + 1) → ℝ))
    (hv : ∀ i, (v i).down ∈ Convexity.StdSimplex.coordinateSet ℝ (Fin (n + 1))) :
    (TopCat.toSSet.map (simplexCoordinateEmbedding n)).app (op ⦋n⦌)
        (affineSingularSimplexCoordinateLift v hv) = affineSingularSimplex v := by
  apply ((TopCat.of (ULift.{u} (Fin (n + 1) → ℝ))).toSSetObjEquiv (op ⦋n⦌)).injective
  apply ContinuousMap.ext
  intro x
  rfl

variable {k : Type u} [Ring k] (R : ModuleCat.{u} k)


theorem singularSubdivision_pow_naturality {X Y : TopCat.{u}} (f : X ⟶ Y) (m : ℕ) :
    (End.of (singularSubdivision R X) ^ m).asHom ≫ SSet.chainComplexMap (TopCat.toSSet.map f) R =
      SSet.chainComplexMap (TopCat.toSSet.map f) R ≫ (End.of (singularSubdivision R Y) ^ m).asHom := by
  induction m with
  | zero => simp only [pow_zero, End.one_asHom, Category.id_comp, Category.comp_id]
  | succ m hm =>
    rw [pow_succ' (End.of (singularSubdivision R X)) m,
      pow_succ' (End.of (singularSubdivision R Y)) m, End.mul_asHom, End.mul_asHom]
    simp only [Category.assoc]
    rw [singularSubdivision_naturality]
    rw [← Category.assoc (End.of (singularSubdivision R X) ^ m).asHom, hm]
    simp only [Category.assoc]

variable (X : TopCat.{u}) {ι : Type v} (U : ι → Set X)

private theorem affineMeshSubmodule_le_coordinate_map {n : ℕ}
    (σ : TopCat.toSSet.obj X _⦋n⦌) {δ : ℝ}
    (hsmall : ∀ τ : C(Convexity.StdSimplex ℝ (Fin (n + 1)), Convexity.StdSimplex ℝ (Fin (n + 1))),
      (∀ a b, dist (τ a) (τ b) < δ) →
        ((X.toSSetObjEquiv (op ⦋n⦌)).symm ((X.toSSetObjEquiv (op ⦋n⦌) σ).comp τ)) ∈
          (smallSingularSimplices X U).obj (op ⦋n⦌)) {D : ℝ} (hDδ : D < δ) :
    affineMeshSubmodule R
      (ULift.down ⁻¹' Convexity.StdSimplex.coordinateSet ℝ (Fin (n + 1)) : Set (ULift.{u} (Fin (n + 1) → ℝ))) n D ≤
    ((LinearMap.range ((smallChainMap X U R).f n).hom).comap
      ((SSet.chainComplexMap (TopCat.toSSet.map (singularSimplexMap X σ)) R).f n).hom).map
      ((SSet.chainComplexMap (TopCat.toSSet.map (simplexCoordinateEmbedding n)) R).f n).hom := by
  apply Submodule.span_le.mpr
  rintro _ ⟨v, hvs, hvD, r, rfl⟩
  let τ := affineSingularSimplexCoordinateLift v hvs
  have hτ : (TopCat.toSSet.map (singularSimplexMap X σ)).app (op ⦋n⦌) τ ∈
      (smallSingularSimplices X U).obj (op ⦋n⦌) := by
    change ((X.toSSetObjEquiv (op ⦋n⦌)).symm
      ((X.toSSetObjEquiv (op ⦋n⦌) σ).comp (affineSimplexCoordinateLift v hvs))) ∈ _
    exact hsmall _ (fun a b ↦ (dist_affineSimplexCoordinateLift_le v hvs hvD a b).trans_lt hDδ)
  let τsmall : (smallSingularSimplices X U : SSet) _⦋n⦌ :=
    ⟨(TopCat.toSSet.map (singularSimplexMap X σ)).app (op ⦋n⦌) τ, hτ⟩
  refine Submodule.mem_map.mpr ⟨(TopCat.toSSet.obj (SimplexCategory.toTop.obj ⦋n⦌)).ιChainComplex
    (R := R) τ r, ?_, ?_⟩
  · change (SSet.chainComplexMap (TopCat.toSSet.map (singularSimplexMap X σ)) R).f n
      ((TopCat.toSSet.obj (SimplexCategory.toTop.obj ⦋n⦌)).ιChainComplex (R := R) τ r) ∈
        LinearMap.range ((smallChainMap X U R).f n).hom
    refine ⟨(smallSingularSimplices X U : SSet).ιChainComplex (R := R) τsmall r, ?_⟩
    have he : (smallSingularSimplices X U : SSet).ιChainComplex
        τsmall ≫
          (smallChainMap X U R).f n =
        (TopCat.toSSet.obj (SimplexCategory.toTop.obj ⦋n⦌)).ιChainComplex τ ≫
          (SSet.chainComplexMap (TopCat.toSSet.map (singularSimplexMap X σ)) R).f n := by
      rw [ι_smallChainMap_f, SSet.ι_chainComplexMap_f]
    exact congrArg (fun q ↦ ModuleCat.Hom.hom q r) he
  · have he := SSet.ι_chainComplexMap_f _ _
      (TopCat.toSSet.map (simplexCoordinateEmbedding n)) R τ
    change _ = (TopCat.toSSet.obj (TopCat.of (ULift.{u} (Fin (n + 1) → ℝ)))).ιChainComplex
      (R := R) (affineSingularSimplex v) r
    rw [show τ = affineSingularSimplexCoordinateLift v hvs from rfl,
      affineSingularSimplexCoordinateLift_embedding] at he
    exact congrArg (fun q ↦ ModuleCat.Hom.hom q r) he

theorem exists_small_subdivision_power_generator
    (hopen : ∀ i, IsOpen (U i)) (hcover : ∀ x : X, ∃ i, x ∈ U i)
    {n : ℕ} (σ : TopCat.toSSet.obj X _⦋n⦌) :
    ∃ N : ℕ, ∀ m ≥ N, ∀ r : R,
      (End.of (singularSubdivision R X) ^ m).asHom.f n
          ((TopCat.toSSet.obj X).ιChainComplex (R := R) σ r) ∈
        LinearMap.range ((smallChainMap X U R).f n).hom := by
  let v₀ : Fin (n + 1) → ULift.{u} (Fin (n + 1) → ℝ) :=
    fun i ↦ ULift.up (Pi.single i (1 : ℝ))
  let D₀ : ℝ := Metric.diam (Set.range v₀)
  have hv₀ : ∀ i, (v₀ i).down ∈ Convexity.StdSimplex.coordinateSet ℝ (Fin (n + 1)) :=
    fun i ↦ Convexity.StdSimplex.single_mem_coordinateSet ℝ i
  have hD₀ : ∀ i j, dist (v₀ i) (v₀ j) ≤ D₀ := fun i j ↦
    Metric.dist_le_diam_of_mem (Set.finite_range v₀).isBounded ⟨i, rfl⟩ ⟨j, rfl⟩
  obtain ⟨δ, hδ, hsmall⟩ := exists_small_precomp_radius X U hopen hcover σ
  obtain ⟨N, hN⟩ := exists_uniform_subdivision_mesh_threshold R
    (convex_coordinateSimplex n) n D₀ hδ
  refine ⟨N, ?_⟩
  intro m hm r
  let J := SSet.chainComplexMap (TopCat.toSSet.map (simplexCoordinateEmbedding n)) R
  let F := SSet.chainComplexMap (TopCat.toSSet.map (singularSimplexMap X σ)) R
  let c := (End.of (singularSubdivision R (SimplexCategory.toTop.obj ⦋n⦌)) ^ m).asHom.f n
    (fundamentalSimplexChain R n r)
  have hJfund : fundamentalSimplexChain R n ≫ J.f n =
      (TopCat.toSSet.obj (TopCat.of (ULift.{u} (Fin (n + 1) → ℝ)))).ιChainComplex
        (R := R) (affineSingularSimplex v₀) := by
    change fundamentalSimplexChain R n ≫
      (SSet.chainComplexMap (TopCat.toSSet.map (simplexCoordinateEmbedding n)) R).f n = _
    rw [← singularSimplexMap_coordinateVertices, fundamentalSimplexChain_pushforward]
  have hJc : J.f n c =
      (End.of (singularSubdivision R (TopCat.of (ULift.{u} (Fin (n + 1) → ℝ)))) ^ m).asHom.f n
        ((TopCat.toSSet.obj (TopCat.of (ULift.{u} (Fin (n + 1) → ℝ)))).ιChainComplex
          (R := R) (affineSingularSimplex v₀) r) := by
    have hn := HomologicalComplex.congr_hom
      (singularSubdivision_pow_naturality R (simplexCoordinateEmbedding n) m) n
    have he := congrArg (fun q ↦ ModuleCat.Hom.hom q (fundamentalSimplexChain R n r)) hn
    change J.f n c =
      (End.of (singularSubdivision R (TopCat.of (ULift.{u} (Fin (n + 1) → ℝ)))) ^ m).asHom.f n
        (J.f n (fundamentalSimplexChain R n r)) at he
    rw [show J.f n (fundamentalSimplexChain R n r) =
      (TopCat.toSSet.obj (TopCat.of (ULift.{u} (Fin (n + 1) → ℝ)))).ιChainComplex
        (R := R) (affineSingularSimplex v₀) r from
      congrArg (fun q ↦ ModuleCat.Hom.hom q r) hJfund] at he
    exact he
  have hmesh : J.f n c ∈ affineMeshSubmodule R
      (ULift.down ⁻¹' Convexity.StdSimplex.coordinateSet ℝ (Fin (n + 1)) : Set (ULift.{u} (Fin (n + 1) → ℝ)))
      n (((n : ℝ) / (n + 1)) ^ m * D₀) := by
    rw [hJc]
    exact (hN m hm).2 _ (affineGenerator_mem_affineMeshSubmodule R v₀ hv₀ hD₀ r)
  have himage := affineMeshSubmodule_le_coordinate_map R X U σ (hsmall n)
    (hN m hm).1 hmesh
  obtain ⟨a, ha, hac⟩ := Submodule.mem_map.mp himage
  have hJmono : Mono (J.f n) := mono_simplexCoordinateEmbedding_chainMap_f R n n
  have hac' : a = c := (ModuleCat.mono_iff_injective (J.f n)).mp hJmono hac
  subst a
  have hFfund := fundamentalSimplexChain_pushforward R X σ
  have hn := HomologicalComplex.congr_hom
    (singularSubdivision_pow_naturality R (singularSimplexMap X σ) m) n
  have he := congrArg (fun q ↦ ModuleCat.Hom.hom q (fundamentalSimplexChain R n r)) hn
  change F.f n c = (End.of (singularSubdivision R X) ^ m).asHom.f n
    (F.f n (fundamentalSimplexChain R n r)) at he
  rw [show F.f n (fundamentalSimplexChain R n r) =
    (TopCat.toSSet.obj X).ιChainComplex (R := R) σ r from
      congrArg (fun q ↦ ModuleCat.Hom.hom q r) hFfund] at he
  rw [← he]
  exact ha

end DifferentialGeometry.Homology
end
end
-- ====== end DifferentialGeometry/Topology/Homology/Subdivision/SimplexSmallness.lean ======
