-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Topology/Homology/Subdivision/Homotopy.lean, DifferentialGeometry/Topology/Homology/Subdivision/Naturality.lean, DifferentialGeometry/Topology/Homology/Subdivision/Support.lean, DifferentialGeometry/Topology/Homology/Subdivision/Restriction.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Mathlib.Algebra.Homology.Homotopy
import Mathlib.Tactic.Abel
import Submission.DG.Topology.Homology.Subdivision.Barycentric
import Submission.DG.Topology.Homology.SmallChains.Subspace

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Topology/Homology/Subdivision/Homotopy.lean ======
section


set_option autoImplicit false

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite Simplicial

universe u

namespace DifferentialGeometry.Homology

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {k : Type u} [Ring k] (R : ModuleCat.{u} k)

local notation "K" => _root_.SSet.chainComplex (TopCat.toSSet.obj (TopCat.of E)) R
local notation "S" => SSet.chainComplexMap (affineStraightening (E := E)) R
local notation "B" => affineSubdivision (E := E) R
local notation "F" => (B - S)

private theorem straightening_f_idempotent (n : ℕ) : (S).f n ≫ (S).f n = (S).f n := by
  apply SSet.chainComplex_hom_ext
  intro σ
  rw [← Category.assoc, SSet.ι_chainComplexMap_f, SSet.ι_chainComplexMap_f]
  change (TopCat.toSSet.obj (TopCat.of E)).ιChainComplex
      ((affineStraightening (E := E)).app (op ⦋n⦌)
        (affineSingularSimplex (singularSimplexVertices σ))) = _
  rw [affineStraightening_affineSingularSimplex]
  rfl

private theorem difference_f_straightening (n : ℕ) : (F).f n ≫ (S).f n = (F).f n := by
  rw [HomologicalComplex.sub_f_apply, Preadditive.sub_comp, affineSubdivision_f,
    affineSubdivisionMap_straightening, straightening_f_idempotent]

private theorem difference_f_zero : (F).f 0 = 0 := by
  rw [HomologicalComplex.sub_f_apply, affineSubdivision_f, affineSubdivisionMap_zero,
    affineStraightening_f_zero, sub_self]


theorem affineCone_fills_cycle (p : E) {n : ℕ} {T : ModuleCat.{u} k}
    (z : T ⟶ (K).X (n + 1)) (hz : z ≫ (K).d (n + 1) n = 0)
    (haff : z ≫ (S).f (n + 1) = z) :
    z ≫ affineCone R p (n + 1) ≫ (K).d (n + 2) (n + 1) = z := by
  rw [eq_sub_of_add_eq (affineCone_boundary R p n), Preadditive.comp_sub, haff,
    ← Category.assoc, hz, zero_comp, sub_zero]


def affineSubdivisionHomotopyMap (n : ℕ) : (K).X n ⟶ (K).X (n + 1) :=
  match n with
  | 0 => 0
  | n + 1 => Sigma.desc (fun σ ↦
      ((TopCat.toSSet.obj (TopCat.of E)).ιChainComplex σ ≫ (F).f (n + 1) -
        (TopCat.toSSet.obj (TopCat.of E)).ιChainComplex σ ≫ (K).d (n + 1) n ≫
          affineSubdivisionHomotopyMap n) ≫ affineCone R (singularSimplexBarycenter σ) (n + 1))


@[simp]
theorem affineSubdivisionHomotopyMap_zero : affineSubdivisionHomotopyMap (E := E) R 0 = 0 := rfl


@[reassoc]
theorem ι_affineSubdivisionHomotopyMap_succ (n : ℕ)
    (σ : TopCat.toSSet.obj (TopCat.of E) _⦋n + 1⦌) :
    (TopCat.toSSet.obj (TopCat.of E)).ιChainComplex σ ≫
        affineSubdivisionHomotopyMap R (n + 1) =
      ((TopCat.toSSet.obj (TopCat.of E)).ιChainComplex σ ≫ (F).f (n + 1) -
        (TopCat.toSSet.obj (TopCat.of E)).ιChainComplex σ ≫ (K).d (n + 1) n ≫
          affineSubdivisionHomotopyMap R n) ≫
        affineCone R (singularSimplexBarycenter σ) (n + 1) :=
  Sigma.ι_comp_desc _ _


theorem affineSubdivisionHomotopyMap_straightening (n : ℕ) :
    affineSubdivisionHomotopyMap (E := E) R n ≫ (S).f (n + 1) =
      affineSubdivisionHomotopyMap R n := by
  cases n with
  | zero => rw [affineSubdivisionHomotopyMap_zero, zero_comp]
  | succ n =>
    apply SSet.chainComplex_hom_ext
    intro σ
    rw [← Category.assoc, ι_affineSubdivisionHomotopyMap_succ]
    simp only [Category.assoc, affineCone_straightening]

private def homotopyPrev (n : ℕ) : (K).X n ⟶ (K).X n :=
  match n with
  | 0 => 0
  | n + 1 => (K).d (n + 1) n ≫ affineSubdivisionHomotopyMap R n

private theorem d_homotopyPrev (n : ℕ) : (K).d (n + 1) n ≫ homotopyPrev R n = 0 := by
  cases n with
  | zero => exact comp_zero
  | succ n =>
    change (K).d (n + 2) (n + 1) ≫
      ((K).d (n + 1) n ≫ affineSubdivisionHomotopyMap R n) = 0
    rw [← Category.assoc, (K).d_comp_d, zero_comp]

private theorem affineSubdivisionHomotopyMap_comm_aux (n : ℕ) :
    (F).f n = homotopyPrev R n +
      affineSubdivisionHomotopyMap R n ≫ (K).d (n + 1) n := by
  induction n with
  | zero => simp only [homotopyPrev, affineSubdivisionHomotopyMap_zero,
      difference_f_zero, zero_comp, add_zero]
  | succ n hn =>
    change (F).f (n + 1) = (K).d (n + 1) n ≫ affineSubdivisionHomotopyMap R n +
      affineSubdivisionHomotopyMap R (n + 1) ≫ (K).d (n + 2) (n + 1)
    apply SSet.chainComplex_hom_ext
    intro σ
    simp only [Preadditive.comp_add]
    rw [← Category.assoc _ (affineSubdivisionHomotopyMap R (n + 1)),
      ι_affineSubdivisionHomotopyMap_succ, Category.assoc]
    let z : R ⟶ (K).X (n + 1) :=
      (TopCat.toSSet.obj (TopCat.of E)).ιChainComplex σ ≫ (F).f (n + 1) -
        (TopCat.toSSet.obj (TopCat.of E)).ιChainComplex σ ≫ (K).d (n + 1) n ≫
          affineSubdivisionHomotopyMap R n
    have hza : z ≫ (S).f (n + 1) = z := by
      dsimp only [z]
      simp only [Preadditive.sub_comp, Category.assoc, difference_f_straightening,
        affineSubdivisionHomotopyMap_straightening]
    have hzc : z ≫ (K).d (n + 1) n = 0 := by
      dsimp only [z]
      simp only [Preadditive.sub_comp, Category.assoc]
      rw [(F).comm, hn]
      simp only [Preadditive.comp_add]
      rw [d_homotopyPrev]
      simp only [comp_zero, zero_add, sub_self]
    rw [affineCone_fills_cycle R (singularSimplexBarycenter σ) z hzc hza]
    dsimp only [z]
    abel


theorem affineSubdivisionHomotopyMap_comm (n : ℕ) :
    (F).f (n + 1) = (K).d (n + 1) n ≫ affineSubdivisionHomotopyMap R n +
      affineSubdivisionHomotopyMap R (n + 1) ≫ (K).d (n + 2) (n + 1) :=
  affineSubdivisionHomotopyMap_comm_aux R (n + 1)

def affineSubdivisionHomotopy : Homotopy (B) (S) where
  hom i j := if h : i + 1 = j then
    affineSubdivisionHomotopyMap R i ≫ eqToHom (congrArg (K).X h) else 0
  zero i j hij := by
    change ¬ i + 1 = j at hij
    exact dite_eq_right hij
  comm n := by
    cases n with
    | zero =>
      rw [Homotopy.dNext_zero_chainComplex, Homotopy.prevD_chainComplex]
      simp only [dite_eq_left rfl, eqToHom_refl, Category.comp_id,
        affineSubdivisionHomotopyMap_zero, zero_comp, zero_add,
        affineSubdivision_f, affineSubdivisionMap_zero, affineStraightening_f_zero]
    | succ n =>
      rw [Homotopy.dNext_succ_chainComplex, Homotopy.prevD_chainComplex]
      simp only [dite_eq_left rfl, eqToHom_refl, Category.comp_id]
      exact sub_eq_iff_eq_add.mp (affineSubdivisionHomotopyMap_comm R n)


@[simp]
theorem affineSubdivisionHomotopy_hom (n : ℕ) :
    (affineSubdivisionHomotopy (E := E) R).hom n (n + 1) =
      affineSubdivisionHomotopyMap R n := by
  change (if h : n + 1 = n + 1 then
    affineSubdivisionHomotopyMap R n ≫ eqToHom (congrArg (K).X h) else 0) = _
  rw [dite_eq_left rfl, eqToHom_refl, Category.comp_id]

end DifferentialGeometry.Homology
end
end
-- ====== end DifferentialGeometry/Topology/Homology/Subdivision/Homotopy.lean ======

-- ====== begin DifferentialGeometry/Topology/Homology/Subdivision/Naturality.lean ======
section


set_option autoImplicit false

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite Simplicial

universe u

namespace DifferentialGeometry.Homology

variable {E E' : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] (f : E →L[ℝ] E')

local notation "Φ" => TopCat.toSSet.map
  (TopCat.ofHom (ContinuousMap.mk f (ContinuousLinearMap.continuous f)))


theorem affineSimplex_map_linear {n : ℕ} (v : Fin (n + 1) → E) :
    (⟨f, f.continuous⟩ : C(E, E')).comp (affineSimplex v) = affineSimplex (f ∘ v) := by
  ext x
  change f (∑ i, x.weights i • v i) = ∑ i, x.weights i • f (v i)
  simp only [map_sum, map_smul]


theorem map_affineSingularSimplex_linear {n : ℕ} (v : Fin (n + 1) → E) :
    (Φ).app (op ⦋n⦌) (affineSingularSimplex v) = affineSingularSimplex (f ∘ v) := by
  apply ((TopCat.of E').toSSetObjEquiv (op ⦋n⦌)).injective
  exact affineSimplex_map_linear f v


theorem singularSimplexVertices_map_linear {n : ℕ}
    (σ : TopCat.toSSet.obj (TopCat.of E) _⦋n⦌) :
    singularSimplexVertices ((Φ).app (op ⦋n⦌) σ) = f ∘ singularSimplexVertices σ := rfl


theorem singularSimplexBarycenter_map_linear {n : ℕ}
    (σ : TopCat.toSSet.obj (TopCat.of E) _⦋n⦌) :
    singularSimplexBarycenter ((Φ).app (op ⦋n⦌) σ) = f (singularSimplexBarycenter σ) := by
  simp only [singularSimplexBarycenter, singularSimplexVertices_map_linear,
    Finset.centerMass, Function.comp_apply, map_smul, map_sum]


theorem affineStraightening_naturality_linear :
    (Φ) ≫ affineStraightening (E := E') = affineStraightening (E := E) ≫ (Φ) := by
  ext n σ
  exact (congrArg affineSingularSimplex (singularSimplexVertices_map_linear f σ)).trans
    (map_affineSingularSimplex_linear f (singularSimplexVertices σ)).symm

variable {k : Type u} [Ring k] (R : ModuleCat.{u} k)

local notation "T" => _root_.SSet.chainComplexMap (Φ) R
local notation "K" => _root_.SSet.chainComplex (TopCat.toSSet.obj (TopCat.of E)) R
local notation "L" => _root_.SSet.chainComplex (TopCat.toSSet.obj (TopCat.of E')) R
local notation "S" => _root_.SSet.chainComplexMap (affineStraightening (E := E)) R
local notation "S'" => _root_.SSet.chainComplexMap (affineStraightening (E := E')) R


theorem affineStraightening_chain_naturality_linear : (T) ≫ (S') = (S) ≫ (T) := by
  change ((SSet.chainComplexFunctor _).obj R).map _ ≫
      ((SSet.chainComplexFunctor _).obj R).map _ =
    ((SSet.chainComplexFunctor _).obj R).map _ ≫
      ((SSet.chainComplexFunctor _).obj R).map _
  rw [← Functor.map_comp, ← Functor.map_comp, affineStraightening_naturality_linear]


@[reassoc]
theorem affineCone_naturality_linear (p : E) (n : ℕ) :
    affineCone R p n ≫ (T).f (n + 1) = (T).f n ≫ affineCone R (f p) n := by
  apply SSet.chainComplex_hom_ext
  intro σ
  rw [← Category.assoc, ι_affineCone, SSet.ι_chainComplexMap_f,
    map_affineSingularSimplex_linear]
  rw [← Category.assoc ((TopCat.toSSet.obj (TopCat.of E)).ιChainComplex σ) ((T).f n),
    SSet.ι_chainComplexMap_f, ι_affineCone, singularSimplexVertices_map_linear, Fin.comp_cons]


theorem affineSubdivisionMap_naturality_linear (n : ℕ) :
    affineSubdivisionMap (E := E) R n ≫ (T).f n =
      (T).f n ≫ affineSubdivisionMap (E := E') R n := by
  induction n with
  | zero => rw [affineSubdivisionMap_zero, affineSubdivisionMap_zero,
      Category.id_comp, Category.comp_id]
  | succ n hn =>
    apply SSet.chainComplex_hom_ext
    intro σ
    rw [← Category.assoc, ι_affineSubdivisionMap_succ]
    simp only [Category.assoc]
    rw [affineCone_naturality_linear]
    rw [← Category.assoc (affineSubdivisionMap (E := E) R n), hn]
    simp only [Category.assoc]
    rw [← Category.assoc ((K).d (n + 1) n), ← (T).comm]
    simp only [Category.assoc]
    rw [← Category.assoc ((TopCat.toSSet.obj (TopCat.of E)).ιChainComplex σ) ((T).f (n + 1)),
      SSet.ι_chainComplexMap_f]
    rw [← Category.assoc ((TopCat.toSSet.obj (TopCat.of E)).ιChainComplex σ) ((T).f (n + 1)),
      SSet.ι_chainComplexMap_f, ι_affineSubdivisionMap_succ, singularSimplexBarycenter_map_linear]


theorem affineSubdivision_naturality_linear :
    affineSubdivision (E := E) R ≫ (T) = (T) ≫ affineSubdivision (E := E') R := by
  apply HomologicalComplex.hom_f_injective
  funext n
  exact affineSubdivisionMap_naturality_linear f R n

private theorem difference_naturality_linear (n : ℕ) :
    (affineSubdivision (E := E) R - S).f n ≫ (T).f n =
      (T).f n ≫ (affineSubdivision (E := E') R - S').f n := by
  rw [HomologicalComplex.sub_f_apply, Preadditive.sub_comp, affineSubdivision_f,
    affineSubdivisionMap_naturality_linear]
  have h := HomologicalComplex.congr_hom (affineStraightening_chain_naturality_linear f R) n
  simp only [HomologicalComplex.comp_f] at h
  rw [← h, HomologicalComplex.sub_f_apply, Preadditive.comp_sub, affineSubdivision_f]


theorem affineSubdivisionHomotopyMap_naturality_linear (n : ℕ) :
    affineSubdivisionHomotopyMap (E := E) R n ≫ (T).f (n + 1) =
      (T).f n ≫ affineSubdivisionHomotopyMap (E := E') R n := by
  induction n with
  | zero => rw [affineSubdivisionHomotopyMap_zero, affineSubdivisionHomotopyMap_zero,
      zero_comp, comp_zero]
  | succ n hn =>
    apply SSet.chainComplex_hom_ext
    intro σ
    have hz :
        ((TopCat.toSSet.obj (TopCat.of E)).ιChainComplex σ ≫
            (affineSubdivision (E := E) R - S).f (n + 1) -
          (TopCat.toSSet.obj (TopCat.of E)).ιChainComplex σ ≫ (K).d (n + 1) n ≫
            affineSubdivisionHomotopyMap R n) ≫ (T).f (n + 1) =
        (TopCat.toSSet.obj (TopCat.of E')).ιChainComplex ((Φ).app (op ⦋n + 1⦌) σ) ≫
            (affineSubdivision (E := E') R - S').f (n + 1) -
          (TopCat.toSSet.obj (TopCat.of E')).ιChainComplex ((Φ).app (op ⦋n + 1⦌) σ) ≫
            (L).d (n + 1) n ≫ affineSubdivisionHomotopyMap R n := by
      rw [Preadditive.sub_comp]
      simp only [Category.assoc]
      rw [difference_naturality_linear, hn]
      rw [← Category.assoc ((K).d (n + 1) n), ← (T).comm]
      simp only [Category.assoc]
      rw [← Category.assoc ((TopCat.toSSet.obj (TopCat.of E)).ιChainComplex σ) ((T).f (n + 1)),
        SSet.ι_chainComplexMap_f]
      rw [← Category.assoc ((TopCat.toSSet.obj (TopCat.of E)).ιChainComplex σ) ((T).f (n + 1)),
        SSet.ι_chainComplexMap_f]
    rw [← Category.assoc, ι_affineSubdivisionHomotopyMap_succ, Category.assoc,
      affineCone_naturality_linear, ← Category.assoc, hz]
    rw [← Category.assoc ((TopCat.toSSet.obj (TopCat.of E)).ιChainComplex σ) ((T).f (n + 1)),
      SSet.ι_chainComplexMap_f, ι_affineSubdivisionHomotopyMap_succ,
      singularSimplexBarycenter_map_linear]

end DifferentialGeometry.Homology
end
end
-- ====== end DifferentialGeometry/Topology/Homology/Subdivision/Naturality.lean ======

-- ====== begin DifferentialGeometry/Topology/Homology/Subdivision/Support.lean ======
section


set_option autoImplicit false

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite Simplicial

universe u

namespace DifferentialGeometry.Homology

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {s : Set E} (hs : Convex ℝ s)

local notation "A" => smallSingularSimplices (TopCat.of E) (fun _ : Unit ↦ s)

omit [NormedSpace ℝ E] in
private theorem small_vertices_mem {n : ℕ} (σ : (A : SSet) _⦋n⦌) (i : Fin (n + 1)) :
    singularSimplexVertices σ.val i ∈ s := by
  obtain ⟨_, hσ⟩ := σ.property
  exact hσ ⟨Convexity.StdSimplex.single i, rfl⟩


def smallBarycenter {n : ℕ} (σ : (A : SSet) _⦋n⦌) : s :=
  ⟨singularSimplexBarycenter σ.val,
    singularSimplexBarycenter_mem _ hs (small_vertices_mem σ)⟩


def smallAffineSimplex {n : ℕ} (σ : (A : SSet) _⦋n⦌) : (A : SSet) _⦋n⦌ :=
  ⟨affineSingularSimplex (singularSimplexVertices σ.val), by
    refine ⟨(), ?_⟩
    exact range_affineSimplex_subset _ hs (small_vertices_mem σ)⟩


def smallConeSimplex (p : s) {n : ℕ} (σ : (A : SSet) _⦋n⦌) :
    (A : SSet) _⦋n + 1⦌ :=
  ⟨affineSingularSimplex (Fin.cons (p : E) (singularSimplexVertices σ.val)), by
    refine ⟨(), ?_⟩
    exact range_affineSimplex_subset _ hs (Fin.cases p.property (small_vertices_mem σ))⟩


def smallAffineStraightening : (A : SSet) ⟶ (A : SSet) :=
  SSet.Subcomplex.lift ((A).ι ≫ affineStraightening) (by
    intro n τ hτ
    obtain ⟨σ, rfl⟩ := hτ
    exact (smallAffineSimplex hs (n := n.unop.len) σ).property)


@[reassoc]
theorem smallAffineStraightening_ι :
    smallAffineStraightening hs ≫ (A).ι = (A).ι ≫ affineStraightening := rfl

variable {k : Type u} [Ring k] (R : ModuleCat.{u} k)

local notation "KA" => _root_.SSet.chainComplex (A : SSet) R
local notation "K" => _root_.SSet.chainComplex (TopCat.toSSet.obj (TopCat.of E)) R
local notation "I" => _root_.SSet.chainComplexMap (SSet.Subcomplex.ι (A)) R
local notation "SA" => _root_.SSet.chainComplexMap (smallAffineStraightening hs) R
local notation "S" => _root_.SSet.chainComplexMap (affineStraightening (E := E)) R


theorem smallAffineStraightening_inclusion : (SA) ≫ (I) = (I) ≫ (S) := by
  change ((SSet.chainComplexFunctor _).obj R).map _ ≫
      ((SSet.chainComplexFunctor _).obj R).map _ =
    ((SSet.chainComplexFunctor _).obj R).map _ ≫
      ((SSet.chainComplexFunctor _).obj R).map _
  rw [← Functor.map_comp, ← Functor.map_comp, smallAffineStraightening_ι]


def smallAffineCone (p : s) (n : ℕ) : (KA).X n ⟶ (KA).X (n + 1) :=
  Sigma.desc (fun σ ↦ (A : SSet).ιChainComplex (smallConeSimplex hs p σ))


@[reassoc]
theorem ι_smallAffineCone (p : s) {n : ℕ} (σ : (A : SSet) _⦋n⦌) :
    (A : SSet).ιChainComplex σ ≫ smallAffineCone hs R p n =
      (A : SSet).ιChainComplex (smallConeSimplex hs p σ) :=
  Sigma.ι_comp_desc _ _


@[reassoc]
theorem smallAffineCone_inclusion (p : s) (n : ℕ) :
    smallAffineCone hs R p n ≫ (I).f (n + 1) = (I).f n ≫ affineCone R (p : E) n := by
  apply SSet.chainComplex_hom_ext
  intro σ
  rw [← Category.assoc, ι_smallAffineCone, SSet.ι_chainComplexMap_f,
    ← Category.assoc, SSet.ι_chainComplexMap_f, ι_affineCone]
  rfl


def smallAffineSubdivisionMap (n : ℕ) : (KA).X n ⟶ (KA).X n :=
  match n with
  | 0 => 𝟙 _
  | n + 1 => Sigma.desc (fun σ ↦ (A : SSet).ιChainComplex σ ≫
      (KA).d (n + 1) n ≫ smallAffineSubdivisionMap n ≫
        smallAffineCone hs R (smallBarycenter hs σ) n)


@[simp]
theorem smallAffineSubdivisionMap_zero : smallAffineSubdivisionMap hs R 0 = 𝟙 _ := rfl


@[reassoc]
theorem ι_smallAffineSubdivisionMap_succ (n : ℕ) (σ : (A : SSet) _⦋n + 1⦌) :
    (A : SSet).ιChainComplex σ ≫ smallAffineSubdivisionMap hs R (n + 1) =
      (A : SSet).ιChainComplex σ ≫ (KA).d (n + 1) n ≫
        smallAffineSubdivisionMap hs R n ≫ smallAffineCone hs R (smallBarycenter hs σ) n :=
  Sigma.ι_comp_desc _ _


theorem smallAffineSubdivisionMap_inclusion (n : ℕ) :
    smallAffineSubdivisionMap hs R n ≫ (I).f n = (I).f n ≫ affineSubdivisionMap R n := by
  induction n with
  | zero => rw [smallAffineSubdivisionMap_zero, affineSubdivisionMap_zero,
      Category.id_comp, Category.comp_id]
  | succ n hn =>
    apply SSet.chainComplex_hom_ext
    intro σ
    rw [← Category.assoc, ι_smallAffineSubdivisionMap_succ]
    simp only [Category.assoc]
    rw [smallAffineCone_inclusion]
    rw [← Category.assoc (smallAffineSubdivisionMap hs R n), hn]
    simp only [Category.assoc]
    rw [← Category.assoc ((KA).d (n + 1) n), ← (I).comm]
    simp only [Category.assoc]
    rw [← Category.assoc _ ((I).f (n + 1)), SSet.ι_chainComplexMap_f]
    rw [← Category.assoc ((A : SSet).ιChainComplex σ) ((I).f (n + 1)),
      SSet.ι_chainComplexMap_f, ι_affineSubdivisionMap_succ]
    rfl

private theorem smallDifference_inclusion (n : ℕ) :
    (smallAffineSubdivisionMap hs R n - (SA).f n) ≫ (I).f n =
      (I).f n ≫ (affineSubdivision R - S).f n := by
  rw [Preadditive.sub_comp, smallAffineSubdivisionMap_inclusion]
  have h := HomologicalComplex.congr_hom (smallAffineStraightening_inclusion hs R) n
  simp only [HomologicalComplex.comp_f] at h
  rw [h, HomologicalComplex.sub_f_apply, Preadditive.comp_sub, affineSubdivision_f]


def smallAffineSubdivisionHomotopyMap (n : ℕ) : (KA).X n ⟶ (KA).X (n + 1) :=
  match n with
  | 0 => 0
  | n + 1 => Sigma.desc (fun σ ↦
      ((A : SSet).ιChainComplex σ ≫ (smallAffineSubdivisionMap hs R (n + 1) - (SA).f (n + 1)) -
        (A : SSet).ιChainComplex σ ≫ (KA).d (n + 1) n ≫
          smallAffineSubdivisionHomotopyMap n) ≫
        smallAffineCone hs R (smallBarycenter hs σ) (n + 1))


@[simp]
theorem smallAffineSubdivisionHomotopyMap_zero :
    smallAffineSubdivisionHomotopyMap hs R 0 = 0 := rfl


@[reassoc]
theorem ι_smallAffineSubdivisionHomotopyMap_succ (n : ℕ) (σ : (A : SSet) _⦋n + 1⦌) :
    (A : SSet).ιChainComplex σ ≫ smallAffineSubdivisionHomotopyMap hs R (n + 1) =
      ((A : SSet).ιChainComplex σ ≫ (smallAffineSubdivisionMap hs R (n + 1) - (SA).f (n + 1)) -
        (A : SSet).ιChainComplex σ ≫ (KA).d (n + 1) n ≫
          smallAffineSubdivisionHomotopyMap hs R n) ≫
        smallAffineCone hs R (smallBarycenter hs σ) (n + 1) :=
  Sigma.ι_comp_desc _ _

theorem smallAffineSubdivisionHomotopyMap_inclusion (n : ℕ) :
    smallAffineSubdivisionHomotopyMap hs R n ≫ (I).f (n + 1) =
      (I).f n ≫ affineSubdivisionHomotopyMap R n := by
  induction n with
  | zero => rw [smallAffineSubdivisionHomotopyMap_zero, affineSubdivisionHomotopyMap_zero,
      zero_comp, comp_zero]
  | succ n hn =>
    apply SSet.chainComplex_hom_ext
    intro σ
    have hz :
        ((A : SSet).ιChainComplex σ ≫
            (smallAffineSubdivisionMap hs R (n + 1) - (SA).f (n + 1)) -
          (A : SSet).ιChainComplex σ ≫ (KA).d (n + 1) n ≫
            smallAffineSubdivisionHomotopyMap hs R n) ≫ (I).f (n + 1) =
        (TopCat.toSSet.obj (TopCat.of E)).ιChainComplex σ.val ≫
            (affineSubdivision R - S).f (n + 1) -
          (TopCat.toSSet.obj (TopCat.of E)).ιChainComplex σ.val ≫
            (K).d (n + 1) n ≫ affineSubdivisionHomotopyMap R n := by
      rw [Preadditive.sub_comp]
      simp only [Category.assoc]
      rw [smallDifference_inclusion, hn]
      rw [← Category.assoc ((KA).d (n + 1) n), ← (I).comm]
      simp only [Category.assoc]
      rw [← Category.assoc ((A : SSet).ιChainComplex σ) ((I).f (n + 1)),
        SSet.ι_chainComplexMap_f]
      rw [← Category.assoc ((A : SSet).ιChainComplex σ) ((I).f (n + 1)),
        SSet.ι_chainComplexMap_f]
      rfl
    rw [← Category.assoc, ι_smallAffineSubdivisionHomotopyMap_succ, Category.assoc,
      smallAffineCone_inclusion, ← Category.assoc, hz]
    rw [← Category.assoc ((A : SSet).ιChainComplex σ) ((I).f (n + 1)),
      SSet.ι_chainComplexMap_f, ι_affineSubdivisionHomotopyMap_succ]
    rfl

end DifferentialGeometry.Homology
end
end
-- ====== end DifferentialGeometry/Topology/Homology/Subdivision/Support.lean ======

-- ====== begin DifferentialGeometry/Topology/Homology/Subdivision/Restriction.lean ======
section


set_option autoImplicit false

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite Simplicial

universe u

namespace DifferentialGeometry.Homology

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {s : Set E} (hs : Convex ℝ s) {k : Type u} [Ring k] (R : ModuleCat.{u} k)

local notation "A" => smallSingularSimplices (TopCat.of E) (fun _ : Unit ↦ s)
local notation "KA" => _root_.SSet.chainComplex (A : SSet) R
local notation "K" => _root_.SSet.chainComplex (TopCat.toSSet.obj (TopCat.of E)) R
local notation "I" => _root_.SSet.chainComplexMap (SSet.Subcomplex.ι (A)) R
local notation "SA" => _root_.SSet.chainComplexMap (smallAffineStraightening hs) R
local notation "S" => _root_.SSet.chainComplexMap (affineStraightening (E := E)) R

private theorem smallSubdivision_comm (n : ℕ) :
    smallAffineSubdivisionMap hs R (n + 1) ≫ (KA).d (n + 1) n =
      (KA).d (n + 1) n ≫ smallAffineSubdivisionMap hs R n := by
  have : Mono ((I).f n) := mono_smallChainMap_f _ _ R n
  apply (cancel_mono ((I).f n)).mp
  simp only [Category.assoc]
  rw [← (I).comm, ← Category.assoc, smallAffineSubdivisionMap_inclusion,
    Category.assoc, affineSubdivisionMap_comm, smallAffineSubdivisionMap_inclusion]
  rw [← Category.assoc ((KA).d (n + 1) n), ← (I).comm]
  simp only [Category.assoc]


def smallAffineSubdivision : (KA) ⟶ (KA) where
  f := smallAffineSubdivisionMap hs R
  comm' i j hij := by
    have h : j + 1 = i := hij
    subst i
    exact smallSubdivision_comm hs R j


@[simp]
theorem smallAffineSubdivision_f (n : ℕ) :
    (smallAffineSubdivision hs R).f n = smallAffineSubdivisionMap hs R n := rfl


theorem smallAffineSubdivision_inclusion :
    smallAffineSubdivision hs R ≫ (I) = (I) ≫ affineSubdivision R := by
  apply HomologicalComplex.hom_f_injective
  funext n
  exact smallAffineSubdivisionMap_inclusion hs R n

private theorem smallHomotopy_comm (n : ℕ) :
    (smallAffineSubdivision hs R - SA).f (n + 1) =
      (KA).d (n + 1) n ≫ smallAffineSubdivisionHomotopyMap hs R n +
        smallAffineSubdivisionHomotopyMap hs R (n + 1) ≫ (KA).d (n + 2) (n + 1) := by
  have : Mono ((I).f (n + 1)) := mono_smallChainMap_f _ _ R (n + 1)
  apply (cancel_mono ((I).f (n + 1))).mp
  rw [HomologicalComplex.sub_f_apply, Preadditive.sub_comp, smallAffineSubdivision_f,
    smallAffineSubdivisionMap_inclusion]
  have hS := HomologicalComplex.congr_hom (smallAffineStraightening_inclusion hs R) (n + 1)
  simp only [HomologicalComplex.comp_f] at hS
  rw [hS, ← Preadditive.comp_sub]
  change (I).f (n + 1) ≫ (affineSubdivision R - S).f (n + 1) = _
  rw [affineSubdivisionHomotopyMap_comm, Preadditive.comp_add, Preadditive.add_comp]
  simp only [Category.assoc]
  rw [smallAffineSubdivisionHomotopyMap_inclusion]
  rw [← (I).comm, ← Category.assoc (smallAffineSubdivisionHomotopyMap hs R (n + 1)),
    smallAffineSubdivisionHomotopyMap_inclusion]
  rw [← Category.assoc ((KA).d (n + 1) n), ← (I).comm]
  simp only [Category.assoc]

private theorem smallStraightening_zero : (SA).f 0 = 𝟙 _ := by
  have : Mono ((I).f 0) := mono_smallChainMap_f _ _ R 0
  apply (cancel_mono ((I).f 0)).mp
  have h := HomologicalComplex.congr_hom (smallAffineStraightening_inclusion hs R) 0
  simpa only [HomologicalComplex.comp_f, affineStraightening_f_zero,
    Category.id_comp, Category.comp_id] using h


def smallAffineSubdivisionHomotopy : Homotopy (smallAffineSubdivision hs R) (SA) where
  hom i j := if h : i + 1 = j then
    smallAffineSubdivisionHomotopyMap hs R i ≫ eqToHom (congrArg (KA).X h) else 0
  zero i j hij := by
    change ¬ i + 1 = j at hij
    exact dite_eq_right hij
  comm n := by
    cases n with
    | zero =>
      rw [Homotopy.dNext_zero_chainComplex, Homotopy.prevD_chainComplex]
      simp only [dite_eq_left rfl, eqToHom_refl, Category.comp_id,
        smallAffineSubdivisionHomotopyMap_zero, zero_comp, zero_add,
        smallAffineSubdivision_f, smallAffineSubdivisionMap_zero, smallStraightening_zero]
    | succ n =>
      rw [Homotopy.dNext_succ_chainComplex, Homotopy.prevD_chainComplex]
      simp only [dite_eq_left rfl, eqToHom_refl, Category.comp_id]
      exact sub_eq_iff_eq_add.mp (smallHomotopy_comm hs R n)


@[simp]
theorem smallAffineSubdivisionHomotopy_hom (n : ℕ) :
    (smallAffineSubdivisionHomotopy hs R).hom n (n + 1) =
      smallAffineSubdivisionHomotopyMap hs R n := by
  change (if h : n + 1 = n + 1 then
    smallAffineSubdivisionHomotopyMap hs R n ≫ eqToHom (congrArg (KA).X h) else 0) = _
  rw [dite_eq_left rfl, eqToHom_refl, Category.comp_id]

variable {E' : Type u} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {t : Set E'} (ht : Convex ℝ t) (f : E →L[ℝ] E') (hf : Set.MapsTo f s t)

local notation "A'" => smallSingularSimplices (TopCat.of E') (fun _ : Unit ↦ t)
local notation "I'" => _root_.SSet.chainComplexMap (SSet.Subcomplex.ι (A')) R
local notation "Φ" => TopCat.toSSet.map
  (TopCat.ofHom (ContinuousMap.mk f (ContinuousLinearMap.continuous f)))
local notation "T" => _root_.SSet.chainComplexMap (Φ) R
local notation "Tₛ" => _root_.SSet.chainComplexMap
  (smallSingularSimplicesMap (X := TopCat.of E) (Y := TopCat.of E')
    (U := fun _ : Unit ↦ s) (V := fun _ : Unit ↦ t)
    (TopCat.ofHom (ContinuousMap.mk f (ContinuousLinearMap.continuous f)))
    (fun _ ↦ Exists.intro Unit.unit hf)) R

private theorem supported_linear_inclusion (n : ℕ) :
    (Tₛ).f n ≫ (I').f n = (I).f n ≫ (T).f n := by
  have h : (Tₛ) ≫ (I') = (I) ≫ (T) := by
    change ((SSet.chainComplexFunctor _).obj R).map _ ≫
        ((SSet.chainComplexFunctor _).obj R).map _ =
      ((SSet.chainComplexFunctor _).obj R).map _ ≫
        ((SSet.chainComplexFunctor _).obj R).map _
    rw [← Functor.map_comp, ← Functor.map_comp, smallSingularSimplicesMap_ι]
  exact HomologicalComplex.congr_hom h n


theorem smallAffineSubdivisionMap_naturality_linear (n : ℕ) :
    smallAffineSubdivisionMap hs R n ≫ (Tₛ).f n =
      (Tₛ).f n ≫ smallAffineSubdivisionMap ht R n := by
  have : Mono ((I').f n) := mono_smallChainMap_f _ _ R n
  apply (cancel_mono ((I').f n)).mp
  simp only [Category.assoc]
  rw [supported_linear_inclusion R f hf, smallAffineSubdivisionMap_inclusion]
  rw [← Category.assoc, smallAffineSubdivisionMap_inclusion, Category.assoc,
    affineSubdivisionMap_naturality_linear]
  rw [← Category.assoc ((Tₛ).f n), supported_linear_inclusion R f hf]
  simp only [Category.assoc]


theorem smallAffineSubdivisionHomotopyMap_naturality_linear (n : ℕ) :
    smallAffineSubdivisionHomotopyMap hs R n ≫ (Tₛ).f (n + 1) =
      (Tₛ).f n ≫ smallAffineSubdivisionHomotopyMap ht R n := by
  have : Mono ((I').f (n + 1)) := mono_smallChainMap_f _ _ R (n + 1)
  apply (cancel_mono ((I').f (n + 1))).mp
  simp only [Category.assoc]
  rw [supported_linear_inclusion R f hf, smallAffineSubdivisionHomotopyMap_inclusion]
  rw [← Category.assoc, smallAffineSubdivisionHomotopyMap_inclusion, Category.assoc,
    affineSubdivisionHomotopyMap_naturality_linear]
  rw [← Category.assoc ((Tₛ).f n), supported_linear_inclusion R f hf]
  simp only [Category.assoc]

end DifferentialGeometry.Homology
end
end
-- ====== end DifferentialGeometry/Topology/Homology/Subdivision/Restriction.lean ======
