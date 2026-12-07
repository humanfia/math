-- Adapted from: lean-pool:HopfProblem
/-
The complement-collapse argument is adapted from LeanPool.HopfProblem,
LeanPool/HopfProblem/MainTheorem/SixSphereCube1.lean.
Copyright (c) 2026 Boris Alexeev. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib

/-! # The simplex with collapsed boundary as a sphere -/

open Convexity Finset Set Topology
namespace Submission.Lib.SphereRealization

noncomputable section

/-- The strictly positive barycentric coordinates of a standard simplex. -/
abbrev PositiveSimplex (n : ℕ) := {p : StdSimplex ℝ (Fin (n + 1)) // ∀ i, 0 < p.weights i}

private def weight {n : ℕ} (x : Fin n → ℝ) : Fin (n + 1) → ℝ :=
  Fin.cons 1 (fun i ↦ Real.exp (x i))

private theorem weight_pos {n : ℕ} (x : Fin n → ℝ) (i) : 0 < weight x i :=
  Fin.cases (by simp [weight]) (fun j ↦ by simp [weight, Real.exp_pos]) i

private theorem sum_weight_pos {n : ℕ} (x : Fin n → ℝ) : 0 < ∑ i, weight x i :=
  sum_pos (fun i _ ↦ weight_pos x i) univ_nonempty

private def normalizeWeights {n : ℕ} (x : Fin n → ℝ) : PositiveSimplex n := by
  classical
  let s := ∑ i, weight x i
  let p : Fin (n + 1) → ℝ := fun i ↦ weight x i / s
  let w : Fin (n + 1) →₀ ℝ := Finsupp.equivFunOnFinite.symm p
  have hw (i) : 0 < w i := div_pos (weight_pos x i) (sum_weight_pos x)
  refine ⟨⟨w, fun i ↦ (hw i).le, ?_⟩, hw⟩
  rw [Finsupp.sum_fintype _ _ (by simp)]
  change ∑ i, weight x i / s = 1
  rw [← Finset.sum_div, div_self (sum_weight_pos x).ne']

private def logRatio {n : ℕ} (p : PositiveSimplex n) (i : Fin n) : ℝ :=
  Real.log (p.val.weights i.succ / p.val.weights 0)

/-- Positive barycentric coordinates parametrize Euclidean space through logarithmic ratios. -/
def positiveSimplexHomeomorph (n : ℕ) : (Fin n → ℝ) ≃ₜ PositiveSimplex n where
  toFun := normalizeWeights
  invFun := logRatio
  left_inv x := by
    funext i
    change Real.log ((weight x i.succ / ∑ j, weight x j) / (weight x 0 / ∑ j, weight x j)) = _
    rw [div_div_div_cancel_right₀ (sum_weight_pos x).ne']
    simp [weight]
  right_inv p := by
    have h (i : Fin (n + 1)) : weight (logRatio p) i = p.val.weights i / p.val.weights 0 := by
      refine Fin.cases ?_ (fun j ↦ ?_) i
      · simp [weight, (p.prop 0).ne']
      · simp [weight, logRatio, Real.exp_log (div_pos (p.prop _) (p.prop 0))]
    apply Subtype.ext
    apply StdSimplex.ext
    ext i
    change weight (logRatio p) i / (∑ j, weight (logRatio p) j) = _
    simp_rw [h]
    rw [← Finset.sum_div, p.val.total_of_fintype, div_div_div_cancel_right₀ (p.prop 0).ne', div_one]
  continuous_toFun := by
    apply Continuous.subtype_mk
    apply (StdSimplex.isEmbedding_toFun_comp_weights ℝ _).continuous_iff.mpr
    apply continuous_pi
    intro i
    have hw (j : Fin (n + 1)) : Continuous (fun x : Fin n → ℝ ↦ weight x j) := by
      refine Fin.cases (by simpa [weight] using (continuous_const : Continuous (fun _ : Fin n → ℝ ↦ (1 : ℝ)))) ?_ j
      intro k
      simpa [weight, Function.comp_def] using (Real.continuous_exp.comp (continuous_apply k))
    exact (hw i).div (continuous_finsetSum _ (fun j _ ↦ hw j)) (fun x ↦ (sum_weight_pos x).ne')
  continuous_invFun := by
    apply continuous_pi
    intro i
    exact (((StdSimplex.continuous_weights_apply ℝ i.succ).comp continuous_subtype_val).div
      ((StdSimplex.continuous_weights_apply ℝ 0).comp continuous_subtype_val)
      (fun p ↦ (p.prop 0).ne')).log (fun p ↦ (div_pos (p.prop _) (p.prop _)).ne')

/-- Collapse the complement of an open set to the compactification point. The
quotient description here also occurs in LeanPool.HopfProblem,
MainTheorem/SixSphereCube1.lean. -/
private def collapseComplement {K : Type*} (U : Set K) (x : K) : OnePoint U := by
  classical
  exact if hx : x ∈ U then (⟨x, hx⟩ : U) else OnePoint.infty

private theorem preimage_collapseComplement {K : Type*} (U : Set K) (s : Set (OnePoint U))
    (h : OnePoint.infty ∉ s) :
    collapseComplement U ⁻¹' s = Subtype.val '' (((↑) : U → OnePoint U) ⁻¹' s) := by
  classical
  ext x
  by_cases hx : x ∈ U
  · constructor
    · exact fun h' ↦ ⟨⟨x, hx⟩, by simpa [collapseComplement, hx] using h', rfl⟩
    · rintro ⟨⟨_, hp⟩, h', rfl⟩
      simpa [collapseComplement, hp] using h'
  · constructor
    · intro h'
      exact (h (by simpa [collapseComplement, hx] using h')).elim
    · rintro ⟨y, _, rfl⟩
      exact (hx y.prop).elim

private theorem continuous_collapseComplement {K : Type*} [TopologicalSpace K] [T2Space K]
    {U : Set K} (hU : IsOpen U) : Continuous (collapseComplement U) := by
  apply continuous_def.mpr
  intro s hs
  by_cases hin : OnePoint.infty ∈ s
  · apply isClosed_compl_iff.mp
    rw [← preimage_compl, preimage_collapseComplement U _ (notMem_compl_iff.mpr hin)]
    apply IsCompact.isClosed
    apply IsCompact.image _ continuous_subtype_val
    exact ((OnePoint.isOpen_iff_of_mem hin).mp hs).2
  · rw [preimage_collapseComplement U s hin]
    exact hU.isOpenEmbedding_subtypeVal.isOpenMap _ ((OnePoint.isOpen_iff_of_notMem hin).mp hs)

private def positiveSet (n : ℕ) : Set (StdSimplex ℝ (Fin (n + 1))) := {p | ∀ i, 0 < p.weights i}

private theorem isOpen_positiveSet (n : ℕ) : IsOpen (positiveSet n) := by
  change IsOpen {p : StdSimplex ℝ (Fin (n + 1)) | ∀ i, 0 < p.weights i}
  simp_rw [Set.ofPred_forall]
  exact isOpen_iInter_of_finite fun i ↦ isOpen_lt continuous_const (StdSimplex.continuous_weights_apply ℝ i)

abbrev UnitSphere (n : ℕ) := Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1

private def positiveCompactificationSphere (n : ℕ) : OnePoint (positiveSet n) ≃ₜ UnitSphere n :=
  (positiveSimplexHomeomorph n).symm.onePointCongr.trans
    (onePointEquivSphereOfFinrankEq (by simp))

/-- The characteristic map from the simplex that takes its boundary to one point. -/
def simplexSphereMap (n : ℕ) : C(StdSimplex ℝ (Fin (n + 1)), UnitSphere n) := by
  letI : T2Space (StdSimplex ℝ (Fin (n + 1))) :=
    (StdSimplex.isEmbedding_toFun_comp_weights ℝ _).t2Space
  exact ⟨fun p ↦ positiveCompactificationSphere n (collapseComplement (positiveSet n) p),
    (positiveCompactificationSphere n).continuous.comp (continuous_collapseComplement (isOpen_positiveSet n))⟩

private theorem simplexSphereMap_eq_iff (n : ℕ) (p q : StdSimplex ℝ (Fin (n + 1))) :
    simplexSphereMap n p = simplexSphereMap n q ↔
      p = q ∨ (p ∉ positiveSet n ∧ q ∉ positiveSet n) := by
  classical
  change positiveCompactificationSphere n _ = positiveCompactificationSphere n _ ↔ _
  rw [(positiveCompactificationSphere n).injective.eq_iff]
  by_cases hp : p ∈ positiveSet n <;> by_cases hq : q ∈ positiveSet n
  · simp [collapseComplement, hp, hq]
  · have h : p ≠ q := fun h ↦ hq (h ▸ hp)
    simp [collapseComplement, hp, hq, h]
  · have h : p ≠ q := fun h ↦ hp (h ▸ hq)
    simp [collapseComplement, hp, hq, h]
  · simp [collapseComplement, hp, hq]

/-- In positive dimensions the characteristic map presents the sphere as a quotient. -/
theorem isQuotientMap_simplexSphereMap (n : ℕ) : IsQuotientMap (simplexSphereMap (n + 1)) := by
  let q := simplexSphereMap (n + 1)
  apply q.continuous.isClosedMap.isQuotientMap q.continuous
  intro x
  obtain ⟨y, rfl⟩ := (positiveCompactificationSphere (n + 1)).surjective x
  induction y using OnePoint.rec with
  | infty =>
    let v : StdSimplex ℝ (Fin (n + 1 + 1)) := .single 0
    have hv : v ∉ positiveSet (n + 1) := by
      intro h
      have he := h (Fin.succ 0)
      simp [v, StdSimplex.single] at he
    exact ⟨v, by simp [q, simplexSphereMap, collapseComplement, hv]⟩
  | coe p =>
    exact ⟨p.val, by simp [q, simplexSphereMap, collapseComplement, p.prop]⟩
open CategoryTheory Opposite
open scoped Simplicial

/-- The geometric simplex in the realization of the singular simplicial set. -/
private def realizedSingular (X : TopCat.{0}) {m : SimplexCategory}
    (f : C(StdSimplex ℝ (Fin (m.len + 1)), X)) :
    C(StdSimplex ℝ (Fin (m.len + 1)), |TopCat.toSSet.obj X|) :=
  (SSet.toTop.obj (TopCat.toSSet.obj X)).toSSetObjEquiv (op m)
    ((sSetTopAdj.unit.app _).app (op m) ((X.toSSetObjEquiv _).symm f))

private theorem realizedSingular_naturality (X : TopCat.{0}) {n m : SimplexCategory} (θ : n ⟶ m)
    (f : C(StdSimplex ℝ (Fin (m.len + 1)), X)) (t : StdSimplex ℝ (Fin (n.len + 1))) :
    realizedSingular X (m := n) (f.comp ⟨StdSimplex.map θ, by fun_prop⟩) t =
      realizedSingular X (m := m) f (StdSimplex.map θ t) := by
  let η := sSetTopAdj.unit.app (TopCat.toSSet.obj X)
  let a := (X.toSSetObjEquiv (op m)).symm f
  have h := CategoryTheory.congr_fun (η.naturality θ.op) a
  change η.app (op n) ((TopCat.toSSet.obj X).map θ.op a) =
    (TopCat.toSSet.obj (SSet.toTop.obj (TopCat.toSSet.obj X))).map θ.op (η.app (op m) a) at h
  dsimp only [realizedSingular]
  rw [← TopCat.toSSetObjEquiv_symm_naturality, h]
  rfl

private theorem counit_realizedSingular (X : TopCat.{0}) {m : SimplexCategory}
    (f : C(StdSimplex ℝ (Fin (m.len + 1)), X)) (t : StdSimplex ℝ (Fin (m.len + 1))) :
    sSetTopAdj.counit.app X (realizedSingular X (m := m) f t) = f t := by
  let a := (X.toSSetObjEquiv (op m)).symm f
  have h := CategoryTheory.congr_fun (NatTrans.congr_app (sSetTopAdj.right_triangle_components X) (op m)) a
  exact congrArg (fun b ↦ X.toSSetObjEquiv (op m) b t) h

private def realizedVertex (X : TopCat.{0}) (x : X) : |TopCat.toSSet.obj X| :=
  realizedSingular X (m := ⦋0⦌) (ContinuousMap.const _ x) (StdSimplex.single 0)

private theorem realizedSingular_const (X : TopCat.{0}) {m : SimplexCategory} (x : X)
    (t : StdSimplex ℝ (Fin (m.len + 1))) :
    realizedSingular X (m := m) (ContinuousMap.const _ x) t = realizedVertex X x := by
  let θ := SimplexCategory.const m ⦋0⦌ 0
  have h := realizedSingular_naturality X θ (ContinuousMap.const _ x) t
  change realizedSingular X (m := m) (ContinuousMap.const _ x) t = _ at h
  rw [h]
  exact congrArg _ (Subsingleton.elim (StdSimplex.map θ t) _)

private theorem realizedSingular_boundary (n : ℕ) (p : StdSimplex ℝ (Fin (n + 2)))
    (hp : p ∉ positiveSet (n + 1)) :
    realizedSingular (TopCat.of (UnitSphere (n + 1))) (m := ⦋n + 1⦌) (simplexSphereMap (n + 1)) p =
      realizedVertex _ (positiveCompactificationSphere (n + 1) OnePoint.infty) := by
  classical
  let X := TopCat.of (UnitSphere (n + 1))
  let q := simplexSphereMap (n + 1)
  change ¬ ∀ i, 0 < p.weights i at hp
  obtain ⟨i, hi⟩ := not_forall.mp hp
  have hz : p.weights i = 0 := le_antisymm (not_lt.mp hi) (StdSimplex.weights_nonneg i)
  obtain ⟨t, ht⟩ := (StdSimplex.mem_range_map_iff i.succAbove p).mpr (by
    intro j hj
    have hji : j = i := by simpa [Fin.range_succAbove] using hj
    simpa only [hji] using hz)
  let θ := SimplexCategory.δ i
  have hface (z : StdSimplex ℝ (Fin (n + 1))) : StdSimplex.map θ z ∉ positiveSet (n + 1) := by
    intro h
    have hz := (StdSimplex.mem_range_map_iff i.succAbove (StdSimplex.map i.succAbove z)).mp
      ⟨z, rfl⟩ i (by simp)
    exact (h i).ne' hz
  have hf : q.comp ⟨StdSimplex.map θ, by fun_prop⟩ =
      ContinuousMap.const _ (positiveCompactificationSphere (n + 1) OnePoint.infty) := by
    ext z
    simp [q, simplexSphereMap, collapseComplement, hface z]
  change realizedSingular X (m := ⦋n + 1⦌) q p = _
  rw [← ht]
  change realizedSingular X (m := ⦋n + 1⦌) q (StdSimplex.map θ t) = _
  rw [← realizedSingular_naturality X θ q t, hf]
  exact realizedSingular_const _ _ _

/-- Evaluation of the realization of the singular complex of a positive-dimensional
sphere has a continuous right inverse. -/
theorem exists_sphere_realization_section (n : ℕ) :
    ∃ s : C(UnitSphere (n + 1), |TopCat.toSSet.obj (TopCat.of (UnitSphere (n + 1)))|),
      Function.RightInverse s (sSetTopAdj.counit.app (TopCat.of (UnitSphere (n + 1)))) := by
  let X := TopCat.of (UnitSphere (n + 1))
  let q := simplexSphereMap (n + 1)
  let σ := realizedSingular X (m := ⦋n + 1⦌) q
  have h : Function.FactorsThrough σ q := by
    intro p t he
    rcases (simplexSphereMap_eq_iff _ p t).mp he with rfl | ⟨hp, ht⟩
    · rfl
    · exact (realizedSingular_boundary n p hp).trans (realizedSingular_boundary n t ht).symm
  let hq := isQuotientMap_simplexSphereMap n
  let s := hq.lift σ h
  refine ⟨s, ?_⟩
  intro x
  obtain ⟨p, rfl⟩ := hq.surjective x
  have hs : s (q p) = σ p := DFunLike.congr_fun (hq.lift_comp σ h) p
  rw [hs]
  exact counit_realizedSingular X (m := ⦋n + 1⦌) q p

/-- A chosen section of evaluation for a sphere of positive dimension. -/
def sphereRealizationSection (n : ℕ) :
    C(UnitSphere (n + 1), |TopCat.toSSet.obj (TopCat.of (UnitSphere (n + 1)))|) :=
  (exists_sphere_realization_section n).choose

theorem counit_sphereRealizationSection (n : ℕ) (x : UnitSphere (n + 1)) :
    sSetTopAdj.counit.app (TopCat.of (UnitSphere (n + 1))) (sphereRealizationSection n x) = x :=
  (exists_sphere_realization_section n).choose_spec x

/-- Realize a map out of the singular simplicial set of a sphere directly on the sphere. -/
def realizeOnSphere (n : ℕ) {K : SSet.{0}}
    (f : TopCat.toSSet.obj (TopCat.of (UnitSphere (n + 1))) ⟶ K) :
    C(UnitSphere (n + 1), |K|) :=
  (SSet.toTop.map f).hom.comp (sphereRealizationSection n)

theorem counit_realizeOnSphere_map (n : ℕ) {Y : TopCat.{0}}
    (v : TopCat.of (UnitSphere (n + 1)) ⟶ Y) (x : UnitSphere (n + 1)) :
    sSetTopAdj.counit.app Y (realizeOnSphere n (TopCat.toSSet.map v) x) = v x := by
  have h := CategoryTheory.congr_fun (sSetTopAdj.counit.naturality v) (sphereRealizationSection n x)
  change _ = v (sSetTopAdj.counit.app _ (sphereRealizationSection n x)) at h
  exact h.trans (congrArg v (counit_sphereRealizationSection n x))

end
end Submission.Lib.SphereRealization
