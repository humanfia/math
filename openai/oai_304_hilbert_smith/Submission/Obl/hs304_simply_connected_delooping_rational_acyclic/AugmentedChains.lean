module

public import Mathlib
import all Submission.Obl.hs304_rational_em_homology_detection.RationalChains
import all LeanPool.HopfProblem.HomologyTheory.SingularMayerVietoris

public section

/-! Elementary augmented rational singular chains. The concrete simplex,
path-simplex, and free-chain APIs come from the imported pinned
`LeanPool.HopfProblem.HomologyTheory.SingularMayerVietoris` and the accepted
rational-chain comparison. -/

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Submission.Obl.hs304_simply_connected_delooping_rational_acyclic

open CategoryTheory
open Mathoverflow1973
open Submission.Obl.hs304_rational_em_homology_detection

-- The set-based simplex is the private model used by
-- LeanPool.HopfProblem, HomologyTheory/SingularMayerVietoris.lean.
@[expose] abbrev Simplex (n : ℕ) : Type :=
  { f : Fin (n + 1) → ℝ // (∀ i, 0 ≤ f i) ∧ ∑ i, f i = 1 }

def vertexZero (n : ℕ) : Simplex n := by
  exact Mathoverflow1973.SimplexSet.vertex (S := ℝ) (0 : Fin (n + 1))

theorem simplex_contractible (n : ℕ) : ContractibleSpace (Simplex n) := by
  exact (Mathoverflow1973.SimplexSet.convex ℝ (Fin (n + 1))).contractibleSpace
    ⟨(vertexZero n).val, (vertexZero n).property⟩

@[expose] abbrev chains (X : Type) [TopologicalSpace X] :=
  (TopCat.toSSet.obj (TopCat.of X)).chainComplex (ModuleCat.of ℚ ℚ)

@[expose] abbrev Chains (X : Type) [TopologicalSpace X] (n : ℕ) := (chains X).X n

def simplex {X : Type} [TopologicalSpace X] {n : ℕ} (σ : C(Simplex n, X)) :
    Chains X n := by exact rationalSimplex X n σ

@[expose] def chainMap {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) : chains X ⟶ chains Y :=
  SSet.chainComplexMap (TopCat.toSSet.map (TopCat.ofHom f)) (ModuleCat.of ℚ ℚ)

@[expose] abbrev boundary (X : Type) [TopologicalSpace X] (n : ℕ) :
    Chains X (n + 1) →ₗ[ℚ] Chains X n := ((chains X).d (n + 1) n).hom

def extendLinear {X : Type} [TopologicalSpace X] (n : ℕ)
    {A : Type} [AddCommGroup A] [Module ℚ A]
    (u : C(Simplex n, X) → A) : Chains X n →ₗ[ℚ] A := by exact rationalChainLift X n u

@[simp] theorem extendLinear_simplex {X : Type} [TopologicalSpace X] (n : ℕ)
    {A : Type} [AddCommGroup A] [Module ℚ A]
    (u : C(Simplex n, X) → A) (σ : C(Simplex n, X)) :
    extendLinear n u (simplex σ) = u σ := rationalChainLift_simplex X n u σ

theorem chains_ext {X : Type} [TopologicalSpace X] (n : ℕ)
    {A : Type} [AddCommGroup A] [Module ℚ A] {f g : Chains X n →ₗ[ℚ] A}
    (h : ∀ σ : C(Simplex n, X), f (simplex σ) = g (simplex σ)) : f = g :=
  rationalChain_ext X n h

@[simp] theorem chainMap_simplex {X Y : Type} [TopologicalSpace X]
    [TopologicalSpace Y] (f : C(X, Y)) {n : ℕ} (σ : C(Simplex n, X)) :
    (chainMap f).f n (simplex σ) = simplex (f.comp σ) :=
  rationalChainMap_simplex f n σ

def augmentation (X : Type) [TopologicalSpace X] : Chains X 0 →ₗ[ℚ] ℚ :=
  extendLinear 0 (fun _ => 1)

@[expose] def IsAugmentedCycle (X : Type) [TopologicalSpace X] : ∀ n : ℕ, Chains X n → Prop
  | 0, c => augmentation X c = 0
  | n + 1, c => boundary X n c = 0

@[simp] theorem augmentation_simplex {X : Type} [TopologicalSpace X]
    (σ : C(Simplex 0, X)) : augmentation X (simplex σ) = 1 :=
  rationalChainLift_simplex X 0 _ σ

theorem augmentation_natural {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) :
    (augmentation Y).comp ((chainMap f).f 0).hom = augmentation X := by
  apply chains_ext
  intro σ
  simp only [LinearMap.comp_apply, chainMap_simplex, augmentation_simplex]

theorem augmentation_boundary (X : Type) [TopologicalSpace X] :
    (augmentation X).comp (boundary X 0) = 0 := by
  apply chains_ext
  intro σ
  change augmentation X ((chains X).d 1 0 (rationalSimplex X 1 σ)) = 0
  rw [rationalBoundary_simplex]
  simp [Fin.sum_univ_succ, augmentation, extendLinear, rationalChainLift_simplex]

theorem boundary_boundary (X : Type) [TopologicalSpace X] (n : ℕ) :
    (boundary X n).comp (boundary X (n + 1)) = 0 :=
  congrArg ModuleCat.Hom.hom ((chains X).d_comp_d (n + 2) (n + 1) n)

theorem boundary_natural {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) (n : ℕ) :
    (boundary Y n).comp ((chainMap f).f (n + 1)).hom =
      ((chainMap f).f n).hom.comp (boundary X n) :=
  congrArg ModuleCat.Hom.hom ((chainMap f).comm (n + 1) n)

@[simp] theorem chainMap_comp {X Y Z : Type} [TopologicalSpace X]
    [TopologicalSpace Y] [TopologicalSpace Z] (f : C(X, Y)) (g : C(Y, Z)) :
    chainMap (g.comp f) = chainMap f ≫ chainMap g :=
  ((AlgebraicTopology.singularChainComplexFunctor (ModuleCat.{0} ℚ)).obj
    (ModuleCat.of ℚ ℚ)).map_comp (TopCat.ofHom f) (TopCat.ofHom g)

@[simp] theorem chainMap_id (X : Type) [TopologicalSpace X] :
    chainMap (ContinuousMap.id X) = 𝟙 (chains X) :=
  ((AlgebraicTopology.singularChainComplexFunctor (ModuleCat.{0} ℚ)).obj
    (ModuleCat.of ℚ ℚ)).map_id (TopCat.of X)

theorem chainMap_comp_apply {X Y Z : Type} [TopologicalSpace X]
    [TopologicalSpace Y] [TopologicalSpace Z] (f : C(X, Y)) (g : C(Y, Z))
    (n : ℕ) (c : Chains X n) :
    (chainMap g).f n ((chainMap f).f n c) = (chainMap (g.comp f)).f n c :=
  (congrArg (fun m : chains X ⟶ chains Z => (m.f n).hom c) (chainMap_comp f g)).symm

theorem boundary_chainMap_apply {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) (n : ℕ) (c : Chains X (n + 1)) :
    boundary Y n ((chainMap f).f (n + 1) c) = (chainMap f).f n (boundary X n c) :=
  LinearMap.congr_fun (boundary_natural f n) c

/-- The boundary of the singular simplex of a path is its endpoint difference. -/
private theorem boundary_path {X : Type} [TopologicalSpace X] {a b : X} (p : Path a b) :
    boundary X 0 (simplex (FirstHurewicz.pathSimplex p)) =
      simplex (ContinuousMap.const (Simplex 0) b) -
        simplex (ContinuousMap.const (Simplex 0) a) := by
  change (rationalComplex X).d 1 0 (rationalSimplex X 1 _) = _
  rw [rationalBoundary_simplex]
  simp only [Fin.sum_univ_succ, Fin.succ_zero_eq_one, Fin.val_zero, pow_zero, one_zsmul, Fin.val_succ,
    zero_add, pow_one, neg_smul, Fin.sum_univ_zero, add_zero, neg_one_zsmul,
    FirstHurewicz.pathSimplex_face_zero, FirstHurewicz.pathSimplex_face_one,
    simplex, sub_eq_add_neg]
  rfl

/-- A zero-simplex is constant at its unique vertex. -/
theorem simplex_zero_eq_const {X : Type} [TopologicalSpace X]
    (σ : C(Simplex 0, X)) :
    σ = ContinuousMap.const _ (σ (vertexZero 0)) := by
  ext t
  exact congrArg σ (FirstHurewicz.simplexZero_eq_vertex t)

/-- In a path connected space, augmentation-zero zero-chains bound. -/
theorem zero_cycle_bounds (X : Type) [TopologicalSpace X] [PathConnectedSpace X]
    (c : Chains X 0) (hc : augmentation X c = 0) :
    ∃ b : Chains X 1, boundary X 0 b = c := by
  classical
  obtain ⟨a⟩ := PathConnectedSpace.nonempty (X := X)
  let B : Chains X 0 →ₗ[ℚ] Chains X 1 := extendLinear 0 (fun σ =>
    simplex (FirstHurewicz.pathSimplex
      (PathConnectedSpace.somePath a (σ (vertexZero 0)))))
  let A : Chains X 0 →ₗ[ℚ] Chains X 0 :=
    (LinearMap.toSpanSingleton ℚ (Chains X 0)
      (simplex (ContinuousMap.const (Simplex 0) a))).comp (augmentation X)
  have hB : (boundary X 0).comp B = LinearMap.id - A := by
    apply chains_ext
    intro σ
    simp only [LinearMap.comp_apply, B, extendLinear_simplex,
      boundary_path, LinearMap.sub_apply, LinearMap.id_apply, A,
      augmentation_simplex, LinearMap.toSpanSingleton_apply_one]
    rw [← simplex_zero_eq_const σ]
  refine ⟨B c, ?_⟩
  have hBc := LinearMap.congr_fun hB c
  simpa only [LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.id_apply,
    A, hc, map_zero, sub_zero] using hBc

end Submission.Obl.hs304_simply_connected_delooping_rational_acyclic
