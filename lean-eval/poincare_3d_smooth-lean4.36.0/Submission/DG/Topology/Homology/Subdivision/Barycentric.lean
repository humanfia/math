-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Topology/Homology/Subdivision/AffineSimplex.lean, DifferentialGeometry/Topology/Homology/Subdivision/Cone.lean, DifferentialGeometry/Topology/Homology/Subdivision/Barycentric.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Mathlib.AlgebraicTopology.SimplicialSet.TopAdj
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Analysis.Convex.Combination
import Mathlib.Algebra.Category.ModuleCat.Colimits
import Mathlib.AlgebraicTopology.SingularHomology.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.Tuple.Basic

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Topology/Homology/Subdivision/AffineSimplex.lean ======
section


set_option autoImplicit false

noncomputable section

open CategoryTheory Opposite Simplicial

universe u

namespace DifferentialGeometry.Homology

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]


def affineSimplex {n : ℕ} (v : Fin (n + 1) → E) :
    C(Convexity.StdSimplex ℝ (Fin (n + 1)), E) where
  toFun x := ∑ i, x.weights i • v i
  continuous_toFun := continuous_finsetSum _ (fun i _ ↦
    (Convexity.StdSimplex.continuous_weights_apply ℝ i).smul continuous_const)


theorem affineSimplex_apply {n : ℕ} (v : Fin (n + 1) → E)
    (x : Convexity.StdSimplex ℝ (Fin (n + 1))) : affineSimplex v x = ∑ i, x.weights i • v i := rfl


@[simp]
theorem affineSimplex_vertex {n : ℕ} (v : Fin (n + 1) → E) (i : Fin (n + 1)) :
    affineSimplex v (Convexity.StdSimplex.single i) = v i := by
  change ∑ j, (Finsupp.single i (1 : ℝ)) j • v j = v i
  rw [← Finsupp.sum_fintype (Finsupp.single i (1 : ℝ))
    (fun j a => a • v j) (fun _ => zero_smul _ _), Finsupp.sum_single_index]
  · exact one_smul ℝ _
  · exact zero_smul ℝ _

theorem affineSimplex_comp_map {n m : ℕ} (v : Fin (n + 1) → E)
    (f : Fin (m + 1) → Fin (n + 1)) :
    (affineSimplex v).comp ⟨Convexity.StdSimplex.map f, Convexity.StdSimplex.continuous_map ℝ f⟩ =
      affineSimplex (v ∘ f) := by
  ext x
  change ∑ j, (x.weights.mapDomain f) j • v j = ∑ i, x.weights i • v (f i)
  rw [← Finsupp.sum_fintype (x.weights.mapDomain f)
    (fun j a => a • v j) (fun _ => zero_smul _ _),
    ← Finsupp.sum_fintype x.weights (fun i a => a • v (f i)) (fun _ => zero_smul _ _)]
  exact Finsupp.sum_mapDomain_index (fun _ => zero_smul _ _)
    (fun _ _ _ => add_smul _ _ _)



theorem range_affineSimplex_subset {n : ℕ} (v : Fin (n + 1) → E) {s : Set E}
    (hs : Convex ℝ s) (hv : ∀ i, v i ∈ s) : Set.range (affineSimplex v) ⊆ s := by
  rintro _ ⟨x, rfl⟩
  exact hs.sum_mem (fun i _ ↦ x.weights_nonneg i) x.total_of_fintype (fun i _ ↦ hv i)


def affineSimplexIn {s : Set E} (hs : Convex ℝ s) {n : ℕ} (v : Fin (n + 1) → s) :
    C(Convexity.StdSimplex ℝ (Fin (n + 1)), s) :=
  ⟨fun x ↦ ⟨affineSimplex (fun i ↦ (v i : E)) x,
      range_affineSimplex_subset _ hs (fun i ↦ (v i).property) ⟨x, rfl⟩⟩,
    (affineSimplex (fun i ↦ (v i : E))).continuous.subtype_mk _⟩


def affineSingularSimplex {n : ℕ} (v : Fin (n + 1) → E) :
    TopCat.toSSet.obj (TopCat.of E) _⦋n⦌ :=
  ((TopCat.of E).toSSetObjEquiv (op ⦋n⦌)).symm (affineSimplex v)


def singularSimplexVertices {n : ℕ} (σ : TopCat.toSSet.obj (TopCat.of E) _⦋n⦌) :
    Fin (n + 1) → E :=
  fun i ↦ (TopCat.of E).toSSetObjEquiv (op ⦋n⦌) σ (Convexity.StdSimplex.single i)


@[simp]
theorem singularSimplexVertices_affineSingularSimplex {n : ℕ} (v : Fin (n + 1) → E) :
    singularSimplexVertices (affineSingularSimplex v) = v := by
  funext i
  exact affineSimplex_vertex v i

omit [NormedSpace ℝ E] in
theorem singularSimplexVertices_map {n m : ℕ} (f : ⦋m⦌ ⟶ ⦋n⦌)
    (σ : TopCat.toSSet.obj (TopCat.of E) _⦋n⦌) :
    singularSimplexVertices ((TopCat.toSSet.obj (TopCat.of E)).map f.op σ) =
      singularSimplexVertices σ ∘ f := by
  funext i
  change (TopCat.of E).toSSetObjEquiv (op ⦋n⦌) σ
      (Convexity.StdSimplex.map f (Convexity.StdSimplex.single i)) = _
  rw [Convexity.StdSimplex.map_single]
  rfl

omit [NormedSpace ℝ E] in
@[simp]
theorem singularSimplexVertices_δ {n : ℕ}
    (σ : TopCat.toSSet.obj (TopCat.of E) _⦋n + 1⦌) (i : Fin (n + 2)) :
    singularSimplexVertices ((TopCat.toSSet.obj (TopCat.of E)).δ i σ) =
      singularSimplexVertices σ ∘ i.succAbove :=
  singularSimplexVertices_map (SimplexCategory.δ i) σ


theorem map_affineSingularSimplex {n m : ℕ} (f : ⦋m⦌ ⟶ ⦋n⦌) (v : Fin (n + 1) → E) :
    (TopCat.toSSet.obj (TopCat.of E)).map f.op (affineSingularSimplex v) =
      affineSingularSimplex (v ∘ f) := by
  apply ((TopCat.of E).toSSetObjEquiv (op ⦋m⦌)).injective
  change (affineSimplex v).comp
    ⟨Convexity.StdSimplex.map f, Convexity.StdSimplex.continuous_map ℝ f⟩ = affineSimplex (v ∘ f)
  exact affineSimplex_comp_map v f

def affineStraightening : TopCat.toSSet.obj (TopCat.of E) ⟶ TopCat.toSSet.obj (TopCat.of E) where
  app n := ↾fun σ ↦ affineSingularSimplex (n := n.unop.len) (singularSimplexVertices σ)
  naturality n m f := by
    ext σ
    change affineSingularSimplex (singularSimplexVertices
      ((TopCat.toSSet.obj (TopCat.of E)).map f σ)) =
        (TopCat.toSSet.obj (TopCat.of E)).map f
          (affineSingularSimplex (singularSimplexVertices σ))
    exact (congrArg affineSingularSimplex (singularSimplexVertices_map f.unop σ)).trans
      (map_affineSingularSimplex f.unop (singularSimplexVertices σ)).symm


@[simp]
theorem affineStraightening_affineSingularSimplex {n : ℕ} (v : Fin (n + 1) → E) :
    (affineStraightening (E := E)).app (op ⦋n⦌) (affineSingularSimplex v) =
      affineSingularSimplex v := by
  change affineSingularSimplex (singularSimplexVertices (affineSingularSimplex v)) = _
  rw [singularSimplexVertices_affineSingularSimplex]


theorem affineSingularSimplex_vertices_zero (σ : TopCat.toSSet.obj (TopCat.of E) _⦋0⦌) :
    affineSingularSimplex (singularSimplexVertices σ) = σ := by
  apply ((TopCat.of E).toSSetObjEquiv (op ⦋0⦌)).injective
  ext x
  obtain rfl := Subsingleton.elim x (Convexity.StdSimplex.single (0 : Fin 1))
  exact affineSimplex_vertex _ 0


@[simp]
theorem δ_affineSingularSimplex {n : ℕ} (v : Fin (n + 2) → E) (i : Fin (n + 2)) :
    (TopCat.toSSet.obj (TopCat.of E)).δ i (affineSingularSimplex v) =
      affineSingularSimplex (v ∘ i.succAbove) := by
  apply ((TopCat.of E).toSSetObjEquiv (op ⦋n⦌)).injective
  change (affineSimplex v).comp
    ⟨Convexity.StdSimplex.map i.succAbove, Convexity.StdSimplex.continuous_map ℝ i.succAbove⟩ =
      affineSimplex (v ∘ i.succAbove)
  exact affineSimplex_comp_map v i.succAbove


def affineSingularSimplexIn {s : Set E} (hs : Convex ℝ s) {n : ℕ}
    (v : Fin (n + 1) → s) : TopCat.toSSet.obj (TopCat.of s) _⦋n⦌ :=
  ((TopCat.of s).toSSetObjEquiv (op ⦋n⦌)).symm (affineSimplexIn hs v)


theorem affineSingularSimplexIn_inclusion {s : Set E} (hs : Convex ℝ s) {n : ℕ}
    (v : Fin (n + 1) → s) :
    (TopCat.toSSet.map (TopCat.ofHom (⟨Subtype.val, continuous_subtype_val⟩ : C(s, E)))).app
      (op ⦋n⦌) (affineSingularSimplexIn hs v) =
        affineSingularSimplex (fun i ↦ (v i : E)) := rfl

end DifferentialGeometry.Homology
end
end
-- ====== end DifferentialGeometry/Topology/Homology/Subdivision/AffineSimplex.lean ======

-- ====== begin DifferentialGeometry/Topology/Homology/Subdivision/Cone.lean ======
section


set_option autoImplicit false

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite Simplicial

universe u

namespace DifferentialGeometry.Homology

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {k : Type u} [Ring k] (R : ModuleCat.{u} k)


theorem affineCone_boundary_generator {n : ℕ} (p : E) (v : Fin (n + 2) → E) :
    (TopCat.toSSet.obj (TopCat.of E)).ιChainComplex
        (affineSingularSimplex (Fin.cons p v)) ≫
      ((TopCat.toSSet.obj (TopCat.of E)).chainComplex R).d (n + 2) (n + 1) =
    (TopCat.toSSet.obj (TopCat.of E)).ιChainComplex (affineSingularSimplex v) -
      ∑ i : Fin (n + 2), (-1 : ℤ) ^ i.val •
        (TopCat.toSSet.obj (TopCat.of E)).ιChainComplex
          (affineSingularSimplex (Fin.cons p (v ∘ i.succAbove))) := by
  rw [SSet.ιChainComplex_d, Fin.sum_univ_succ]
  simp only [δ_affineSingularSimplex, Fin.val_zero, pow_zero, one_zsmul,
    Fin.succAbove_zero, Fin.cons_comp_succ, Fin.cons_comp_succ_succAbove,
    Fin.val_succ, pow_succ, mul_neg_one, neg_zsmul, Finset.sum_neg_distrib]
  rw [sub_eq_add_neg]
  rfl


theorem affineCone_boundary_generator_zero (p q : E) :
    (TopCat.toSSet.obj (TopCat.of E)).ιChainComplex
        (affineSingularSimplex (Fin.cons p (fun _ : Fin 1 ↦ q))) ≫
      ((TopCat.toSSet.obj (TopCat.of E)).chainComplex R).d 1 0 =
    (TopCat.toSSet.obj (TopCat.of E)).ιChainComplex
        (affineSingularSimplex (fun _ : Fin 1 ↦ q)) -
      (TopCat.toSSet.obj (TopCat.of E)).ιChainComplex
        (affineSingularSimplex (fun _ : Fin 1 ↦ p)) := by
  rw [SSet.ιChainComplex_d, Fin.sum_univ_two]
  simp only [δ_affineSingularSimplex]
  have h₀ : Fin.cons p (fun _ : Fin 1 ↦ q) ∘ (0 : Fin 2).succAbove =
      (fun _ : Fin 1 ↦ q) := rfl
  have h₁ : Fin.cons p (fun _ : Fin 1 ↦ q) ∘ (1 : Fin 2).succAbove =
      (fun _ : Fin 1 ↦ p) := by
    funext i
    fin_cases i
    rfl
  rw [h₀, h₁]
  simp [sub_eq_add_neg]

def affineCone (p : E) (n : ℕ) :
    ((TopCat.toSSet.obj (TopCat.of E)).chainComplex R).X n ⟶
      ((TopCat.toSSet.obj (TopCat.of E)).chainComplex R).X (n + 1) :=
  Sigma.desc (fun σ ↦ (TopCat.toSSet.obj (TopCat.of E)).ιChainComplex
    (affineSingularSimplex (Fin.cons p (singularSimplexVertices σ))))


@[reassoc (attr := simp)]
theorem ι_affineCone (p : E) {n : ℕ}
    (σ : TopCat.toSSet.obj (TopCat.of E) _⦋n⦌) :
    (TopCat.toSSet.obj (TopCat.of E)).ιChainComplex σ ≫ affineCone R p n =
      (TopCat.toSSet.obj (TopCat.of E)).ιChainComplex
        (affineSingularSimplex (Fin.cons p (singularSimplexVertices σ))) :=
  Sigma.ι_comp_desc _ _

theorem affineCone_boundary (p : E) (n : ℕ) :
    affineCone R p (n + 1) ≫
        ((TopCat.toSSet.obj (TopCat.of E)).chainComplex R).d (n + 2) (n + 1) +
      ((TopCat.toSSet.obj (TopCat.of E)).chainComplex R).d (n + 1) n ≫ affineCone R p n =
        (SSet.chainComplexMap (affineStraightening (E := E)) R).f (n + 1) := by
  apply SSet.chainComplex_hom_ext
  intro σ
  rw [Preadditive.comp_add, ← Category.assoc, ι_affineCone,
    affineCone_boundary_generator, ← Category.assoc, SSet.ιChainComplex_d]
  simp only [Preadditive.sum_comp, Preadditive.zsmul_comp, ι_affineCone,
    SSet.ι_chainComplexMap_f, singularSimplexVertices_δ]
  apply sub_add_cancel


def singularChainAugmentation :
    ((TopCat.toSSet.obj (TopCat.of E)).chainComplex R).X 0 ⟶ R :=
  Sigma.desc (fun _ : TopCat.toSSet.obj (TopCat.of E) _⦋0⦌ ↦ 𝟙 R)

omit [NormedSpace ℝ E] in
@[reassoc (attr := simp)]
theorem ι_singularChainAugmentation (σ : TopCat.toSSet.obj (TopCat.of E) _⦋0⦌) :
    (TopCat.toSSet.obj (TopCat.of E)).ιChainComplex σ ≫
      singularChainAugmentation (E := E) R = 𝟙 R :=
  Sigma.ι_comp_desc _ _

omit [NormedSpace ℝ E] in
theorem d_singularChainAugmentation :
    ((TopCat.toSSet.obj (TopCat.of E)).chainComplex R).d 1 0 ≫
      singularChainAugmentation (E := E) R = 0 := by
  apply SSet.chainComplex_hom_ext
  intro σ
  rw [← Category.assoc, SSet.ιChainComplex_d, Fin.sum_univ_two]
  simp only [Preadditive.add_comp, Preadditive.neg_comp,
    ι_singularChainAugmentation, Fin.val_zero, Fin.val_one, pow_zero, pow_one,
    one_zsmul, neg_one_zsmul, add_neg_cancel, comp_zero]


theorem affineCone_boundary_zero (p : E) :
    affineCone R p 0 ≫ ((TopCat.toSSet.obj (TopCat.of E)).chainComplex R).d 1 0 =
      𝟙 _ - singularChainAugmentation (E := E) R ≫
          (TopCat.toSSet.obj (TopCat.of E)).ιChainComplex
            (affineSingularSimplex (fun _ : Fin 1 ↦ p)) := by
  apply SSet.chainComplex_hom_ext
  intro σ
  rw [← Category.assoc, ι_affineCone, Preadditive.comp_sub, Category.comp_id]
  have hσ : singularSimplexVertices σ = (fun _ : Fin 1 ↦ singularSimplexVertices σ 0) := by
    funext i
    fin_cases i
    rfl
  rw [hσ, affineCone_boundary_generator_zero]
  have hpoint : affineSingularSimplex (fun _ : Fin 1 ↦ singularSimplexVertices σ 0) = σ := by
    rw [← hσ]
    exact affineSingularSimplex_vertices_zero σ
  rw [hpoint]
  rw [← Category.assoc, ι_singularChainAugmentation, Category.id_comp]


theorem affineStraightening_f_zero :
    (SSet.chainComplexMap (affineStraightening (E := E)) R).f 0 = 𝟙 _ := by
  apply SSet.chainComplex_hom_ext
  intro σ
  rw [SSet.ι_chainComplexMap_f, Category.comp_id]
  change (TopCat.toSSet.obj (TopCat.of E)).ιChainComplex
      (affineSingularSimplex (singularSimplexVertices σ)) = _
  rw [affineSingularSimplex_vertices_zero]


theorem affineCone_straightening (p : E) (n : ℕ) :
    affineCone R p n ≫ (SSet.chainComplexMap (affineStraightening (E := E)) R).f (n + 1) =
      affineCone R p n := by
  apply SSet.chainComplex_hom_ext
  intro σ
  rw [← Category.assoc, ι_affineCone, SSet.ι_chainComplexMap_f,
    affineStraightening_affineSingularSimplex]


theorem straightening_affineCone (p : E) (n : ℕ) :
    (SSet.chainComplexMap (affineStraightening (E := E)) R).f n ≫ affineCone R p n =
      affineCone R p n := by
  apply SSet.chainComplex_hom_ext
  intro σ
  rw [← Category.assoc, SSet.ι_chainComplexMap_f, ι_affineCone, ι_affineCone]
  change (TopCat.toSSet.obj (TopCat.of E)).ιChainComplex
      (affineSingularSimplex (Fin.cons p
        (singularSimplexVertices (affineSingularSimplex (singularSimplexVertices σ))))) = _
  rw [singularSimplexVertices_affineSingularSimplex]

end DifferentialGeometry.Homology
end
end
-- ====== end DifferentialGeometry/Topology/Homology/Subdivision/Cone.lean ======

-- ====== begin DifferentialGeometry/Topology/Homology/Subdivision/Barycentric.lean ======
section


set_option autoImplicit false

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite Simplicial

universe u

namespace DifferentialGeometry.Homology

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]


def singularSimplexBarycenter {n : ℕ}
    (σ : TopCat.toSSet.obj (TopCat.of E) _⦋n⦌) : E :=
  Finset.univ.centerMass (fun _ : Fin (n + 1) ↦ (1 : ℝ)) (singularSimplexVertices σ)


theorem singularSimplexBarycenter_mem {n : ℕ}
    (σ : TopCat.toSSet.obj (TopCat.of E) _⦋n⦌) {s : Set E}
    (hs : Convex ℝ s) (hv : ∀ i, singularSimplexVertices σ i ∈ s) :
    singularSimplexBarycenter σ ∈ s :=
  hs.centerMass_mem (fun _ _ ↦ zero_le_one)
    (by simpa using (Nat.cast_pos.mpr (Nat.succ_pos n) : (0 : ℝ) < ((n + 1 : ℕ) : ℝ)))
    (fun i _ ↦ hv i)

variable {k : Type u} [Ring k] (R : ModuleCat.{u} k)


def affineSubdivisionMap (n : ℕ) :
    ((TopCat.toSSet.obj (TopCat.of E)).chainComplex R).X n ⟶
      ((TopCat.toSSet.obj (TopCat.of E)).chainComplex R).X n :=
  match n with
  | 0 => 𝟙 _
  | n + 1 => Sigma.desc (fun σ ↦
      (TopCat.toSSet.obj (TopCat.of E)).ιChainComplex σ ≫
        ((TopCat.toSSet.obj (TopCat.of E)).chainComplex R).d (n + 1) n ≫
          affineSubdivisionMap n ≫ affineCone R (singularSimplexBarycenter σ) n)


@[simp]
theorem affineSubdivisionMap_zero : affineSubdivisionMap (E := E) R 0 = 𝟙 _ := rfl


@[reassoc]
theorem ι_affineSubdivisionMap_succ (n : ℕ)
    (σ : TopCat.toSSet.obj (TopCat.of E) _⦋n + 1⦌) :
    (TopCat.toSSet.obj (TopCat.of E)).ιChainComplex σ ≫ affineSubdivisionMap R (n + 1) =
      (TopCat.toSSet.obj (TopCat.of E)).ιChainComplex σ ≫
        ((TopCat.toSSet.obj (TopCat.of E)).chainComplex R).d (n + 1) n ≫
          affineSubdivisionMap R n ≫ affineCone R (singularSimplexBarycenter σ) n :=
  Sigma.ι_comp_desc _ _


theorem affineSubdivisionMap_straightening (n : ℕ) :
    affineSubdivisionMap (E := E) R n ≫
      (SSet.chainComplexMap (affineStraightening (E := E)) R).f n =
        affineSubdivisionMap R n := by
  cases n with
  | zero => rw [affineSubdivisionMap_zero, affineStraightening_f_zero, Category.id_comp]
  | succ n =>
    apply SSet.chainComplex_hom_ext
    intro σ
    rw [← Category.assoc, ι_affineSubdivisionMap_succ]
    simp only [Category.assoc, affineCone_straightening]


theorem affineSubdivisionMap_comm (n : ℕ) :
    affineSubdivisionMap (E := E) R (n + 1) ≫
        ((TopCat.toSSet.obj (TopCat.of E)).chainComplex R).d (n + 1) n =
      ((TopCat.toSSet.obj (TopCat.of E)).chainComplex R).d (n + 1) n ≫
        affineSubdivisionMap R n := by
  induction n with
  | zero =>
    apply SSet.chainComplex_hom_ext
    intro σ
    rw [← Category.assoc, ι_affineSubdivisionMap_succ]
    simp only [affineSubdivisionMap_zero, Category.id_comp, Category.comp_id, Category.assoc]
    rw [affineCone_boundary_zero]
    simp only [Preadditive.comp_sub, Category.comp_id]
    rw [← Category.assoc _ (singularChainAugmentation (E := E) R),
      d_singularChainAugmentation, zero_comp, comp_zero, sub_zero]
  | succ n hn =>
    apply SSet.chainComplex_hom_ext
    intro σ
    rw [← Category.assoc, ι_affineSubdivisionMap_succ]
    simp only [Category.assoc]
    rw [eq_sub_of_add_eq (affineCone_boundary R (singularSimplexBarycenter σ) n)]
    simp only [Preadditive.comp_sub, affineSubdivisionMap_straightening]
    rw [← Category.assoc (affineSubdivisionMap R (n + 1)), hn]
    simp only [Category.assoc]
    rw [← Category.assoc
      (((TopCat.toSSet.obj (TopCat.of E)).chainComplex R).d (n + 2) (n + 1))]
    simp only [HomologicalComplex.d_comp_d, zero_comp, comp_zero, sub_zero]

def affineSubdivision :
    (TopCat.toSSet.obj (TopCat.of E)).chainComplex R ⟶
      (TopCat.toSSet.obj (TopCat.of E)).chainComplex R where
  f := affineSubdivisionMap R
  comm' i j hij := by
    change j + 1 = i at hij
    subst i
    exact affineSubdivisionMap_comm R j


@[simp]
theorem affineSubdivision_f (n : ℕ) :
    (affineSubdivision (E := E) R).f n = affineSubdivisionMap R n := rfl


theorem affineSubdivision_comp_straightening :
    affineSubdivision (E := E) R ≫ SSet.chainComplexMap (affineStraightening (E := E)) R =
      affineSubdivision R := by
  apply HomologicalComplex.hom_f_injective
  funext n
  exact affineSubdivisionMap_straightening (E := E) R n

end DifferentialGeometry.Homology
end
end
-- ====== end DifferentialGeometry/Topology/Homology/Subdivision/Barycentric.lean ======
