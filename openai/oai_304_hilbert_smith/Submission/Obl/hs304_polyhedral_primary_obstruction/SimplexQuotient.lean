module

public import Mathlib

/-!
The prefix-minimum cube/simplex quotient and its product-coordinate comparison.
The product-coordinate quotient has singleton fibers off the boundary, so based
maps and based homotopies descend along it.
-/

@[expose] public section

namespace Submission.Obl.hs304_polyhedral_primary_obstruction

open Set Topology
open scoped BigOperators

noncomputable section

abbrev Cube (n : ℕ) := Fin n → unitInterval
abbrev Simplex (n : ℕ) := Convexity.StdSimplex ℝ (Fin (n + 1))

def simplexBoundary (n : ℕ) : Set (Simplex n) :=
  {s | ∃ i, s.weights i = 0}

def simplexOfWeights {n : ℕ} (w : Fin (n + 1) → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1) : Simplex n where
  weights := Finsupp.equivFunOnFinite.symm w
  nonneg i := by simpa using hw i
  total := by simpa [Finsupp.sum_fintype] using hs

@[simp] theorem simplexOfWeights_weights {n : ℕ} (w : Fin (n + 1) → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1) (i : Fin (n + 1)) :
    (simplexOfWeights w hw hs).weights i = w i := by
  simp [simplexOfWeights]

theorem continuous_simplexOfWeights {A : Type*} [TopologicalSpace A] {n : ℕ}
    (w : A → Fin (n + 1) → ℝ) (hw : ∀ a i, 0 ≤ w a i)
    (hs : ∀ a, ∑ i, w a i = 1) (hc : ∀ i, Continuous (fun a => w a i)) :
    Continuous (fun a => simplexOfWeights (w a) (hw a) (hs a)) := by
  apply (Convexity.StdSimplex.isEmbedding_toFun_comp_weights ℝ _).continuous_iff.mpr
  exact continuous_pi fun i => by simpa using hc i

-- Adapted from LeanPool.HopfProblem.Hurewicz.HigherHurewicz1.lean,
-- HigherHurewicz.SimplexGeometry.prefixMinimum and simplexQuotient.
def prefixMinimum {n : ℕ} (u : Cube n) (k : ℕ) : unitInterval :=
  (Finset.univ.filter fun i : Fin n => i.val < k).inf u

@[simp] theorem prefixMinimum_zero {n : ℕ} (u : Cube n) : prefixMinimum u 0 = 1 := by
  simp [prefixMinimum]
  rfl

theorem prefixMinimum_antitone {n : ℕ} (u : Cube n) : Antitone (prefixMinimum u) := by
  intro k l hkl
  apply Finset.inf_mono
  intro i hi
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
  exact hi.trans_le hkl

theorem prefixMinimum_succ {n : ℕ} (u : Cube n) (k : ℕ) (hk : k < n) :
    prefixMinimum u (k + 1) = min (prefixMinimum u k) (u ⟨k, hk⟩) := by
  have hset : (Finset.univ.filter fun i : Fin n => i.val < k + 1) =
      insert ⟨k, hk⟩ (Finset.univ.filter fun i : Fin n => i.val < k) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
    omega
  unfold prefixMinimum
  rw [hset, Finset.inf_insert, min_comm]

def extendedMinimum {n : ℕ} (u : Cube n) (k : ℕ) : unitInterval :=
  if k ≤ n then prefixMinimum u k else 0

@[simp] theorem extendedMinimum_zero {n : ℕ} (u : Cube n) : extendedMinimum u 0 = 1 := by
  simp [extendedMinimum]

@[simp] theorem extendedMinimum_last {n : ℕ} (u : Cube n) :
    extendedMinimum u (n + 1) = 0 := by simp [extendedMinimum]

theorem extendedMinimum_antitone {n : ℕ} (u : Cube n) : Antitone (extendedMinimum u) := by
  intro k l hkl
  by_cases hl : l ≤ n
  · simpa only [extendedMinimum, ite_eq_left hl, ite_eq_left (hkl.trans hl)] using
      prefixMinimum_antitone u hkl
  · rw [extendedMinimum, ite_eq_right hl]
    exact bot_le

theorem continuous_extendedMinimum (n k : ℕ) :
    Continuous (fun u : Cube n => extendedMinimum u k) := by
  by_cases hk : k ≤ n
  · simpa only [extendedMinimum, ite_eq_left hk, prefixMinimum] using
      (Continuous.finset_inf_apply (s := Finset.univ.filter fun i : Fin n => i.val < k)
        (fun i _ => continuous_apply i))
  · simp only [extendedMinimum, ite_eq_right hk]
    exact continuous_const

def prefixQuotient (n : ℕ) : C(Cube n, Simplex n) where
  toFun u := simplexOfWeights
    (fun i => (extendedMinimum u i.val : ℝ) - (extendedMinimum u (i.val + 1) : ℝ))
    (fun i => sub_nonneg.mpr (extendedMinimum_antitone u (Nat.le_succ i.val)))
    (by
      rw [Fin.sum_univ_eq_sum_range
        (fun k => (extendedMinimum u k : ℝ) - (extendedMinimum u (k + 1) : ℝ)),
        Finset.sum_range_sub']
      simp)
  continuous_toFun := continuous_simplexOfWeights _ _ _ fun i =>
    (continuous_subtype_val.comp (continuous_extendedMinimum n i.val)).sub
      (continuous_subtype_val.comp (continuous_extendedMinimum n (i.val + 1)))

@[simp] theorem prefixQuotient_weights {n : ℕ} (u : Cube n) (i : Fin (n + 1)) :
    (prefixQuotient n u).weights i =
      (extendedMinimum u i.val : ℝ) - (extendedMinimum u (i.val + 1) : ℝ) := by
  simp [prefixQuotient]

theorem prefixQuotient_eq_of_weights {n : ℕ} (q : C(Cube n, Simplex n))
    (hq : ∀ u i, (q u).weights i =
      ((if i.val ≤ n then
          (Finset.univ.filter fun j : Fin n => j.val < i.val).inf u else 0 : unitInterval) : ℝ) -
      ((if i.val + 1 ≤ n then
          (Finset.univ.filter fun j : Fin n => j.val < i.val + 1).inf u
        else 0 : unitInterval) : ℝ)) : q = prefixQuotient n := by
  apply ContinuousMap.ext
  intro u
  apply Convexity.StdSimplex.ext
  ext i
  exact hq u i

theorem prefixQuotient_last {n : ℕ} (u : Cube n) :
    (prefixQuotient n u).weights (Fin.last n) = (prefixMinimum u n : ℝ) := by
  simp [extendedMinimum]

theorem prefixQuotient_zero_coordinate {n : ℕ} (u : Cube n) (i : Fin n) (hi : u i = 0) :
    (prefixQuotient n u).weights (Fin.last n) = 0 := by
  rw [prefixQuotient_last]
  have hp : prefixMinimum u n = 0 := by
    apply le_antisymm _ bot_le
    change prefixMinimum u n ≤ 0
    rw [← hi]
    exact Finset.inf_le (Finset.mem_filter.mpr ⟨Finset.mem_univ i, i.isLt⟩)
  rw [hp]
  rfl

theorem prefixQuotient_one_coordinate {n : ℕ} (u : Cube n) (i : Fin n) (hi : u i = 1) :
    (prefixQuotient n u).weights i.castSucc = 0 := by
  rw [prefixQuotient_weights]
  simp only [Fin.val_castSucc, extendedMinimum, ite_eq_left i.isLt.le, ite_eq_left (Nat.succ_le_of_lt i.isLt),
    prefixMinimum_succ u i.val i.isLt, hi, min_eq_left (show prefixMinimum u i.val ≤ 1 from (prefixMinimum u i.val).property.2)]
  exact sub_self (prefixMinimum u i.val : ℝ)

theorem prefixQuotient_boundary {n : ℕ} (u : Cube n)
    (hu : u ∈ _root_.Cube.boundary (Fin n)) : prefixQuotient n u ∈ simplexBoundary n := by
  obtain ⟨i, hi | hi⟩ := hu
  · exact ⟨Fin.last n, prefixQuotient_zero_coordinate u i hi⟩
  · exact ⟨i.castSucc, prefixQuotient_one_coordinate u i hi⟩

def prefixProduct {n : ℕ} (u : Cube n) (k : ℕ) : ℝ :=
  ∏ i ∈ Finset.univ.filter (fun i : Fin n => i.val < k), (u i : ℝ)

@[simp] theorem prefixProduct_zero {n : ℕ} (u : Cube n) : prefixProduct u 0 = 1 := by
  simp [prefixProduct]

theorem prefixProduct_nonneg {n : ℕ} (u : Cube n) (k : ℕ) : 0 ≤ prefixProduct u k :=
  Finset.prod_nonneg fun i _ => (u i).property.1

theorem prefixProduct_succ {n : ℕ} (u : Cube n) (k : ℕ) (hk : k < n) :
    prefixProduct u (k + 1) = prefixProduct u k * (u ⟨k, hk⟩ : ℝ) := by
  have hset : (Finset.univ.filter fun i : Fin n => i.val < k + 1) =
      insert ⟨k, hk⟩ (Finset.univ.filter fun i : Fin n => i.val < k) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
    omega
  unfold prefixProduct
  rw [hset, Finset.prod_insert (by simp), mul_comm]

def extendedProduct {n : ℕ} (u : Cube n) (k : ℕ) : ℝ :=
  if k ≤ n then prefixProduct u k else 0

@[simp] theorem extendedProduct_zero {n : ℕ} (u : Cube n) : extendedProduct u 0 = 1 := by
  simp [extendedProduct]

@[simp] theorem extendedProduct_last {n : ℕ} (u : Cube n) :
    extendedProduct u (n + 1) = 0 := by simp [extendedProduct]

theorem extendedProduct_step {n : ℕ} (u : Cube n) (k : ℕ) :
    extendedProduct u (k + 1) ≤ extendedProduct u k := by
  by_cases hk : k < n
  · simp only [extendedProduct, ite_eq_left hk.le, ite_eq_left (Nat.succ_le_of_lt hk), prefixProduct_succ u k hk]
    exact mul_le_of_le_one_right (prefixProduct_nonneg u k) (u ⟨k, hk⟩).property.2
  · by_cases he : k = n
    · subst k
      simp [extendedProduct, prefixProduct_nonneg]
    · have hkn : ¬ k ≤ n := by omega
      have hkn' : ¬ k + 1 ≤ n := by omega
      simp [extendedProduct, hkn, hkn']

theorem continuous_extendedProduct (n k : ℕ) :
    Continuous (fun u : Cube n => extendedProduct u k) := by
  by_cases hk : k ≤ n
  · simp only [extendedProduct, ite_eq_left hk, prefixProduct]
    exact continuous_finsetProd _ fun i _ => continuous_subtype_val.comp (continuous_apply i)
  · simp only [extendedProduct, ite_eq_right hk]
    exact continuous_const

def duffyQuotient (n : ℕ) : C(Cube n, Simplex n) where
  toFun u := simplexOfWeights
    (fun i => extendedProduct u i.val - extendedProduct u (i.val + 1))
    (fun i => sub_nonneg.mpr (extendedProduct_step u i.val))
    (by
      rw [Fin.sum_univ_eq_sum_range
        (fun k => extendedProduct u k - extendedProduct u (k + 1)), Finset.sum_range_sub']
      simp)
  continuous_toFun := continuous_simplexOfWeights _ _ _ fun i =>
    (continuous_extendedProduct n i.val).sub (continuous_extendedProduct n (i.val + 1))

@[simp] theorem duffyQuotient_weights {n : ℕ} (u : Cube n) (i : Fin (n + 1)) :
    (duffyQuotient n u).weights i = extendedProduct u i.val - extendedProduct u (i.val + 1) := by
  simp [duffyQuotient]

theorem duffyQuotient_last {n : ℕ} (u : Cube n) :
    (duffyQuotient n u).weights (Fin.last n) = prefixProduct u n := by
  simp [extendedProduct]

theorem duffyQuotient_zero_coordinate {n : ℕ} (u : Cube n) (i : Fin n) (hi : u i = 0) :
    (duffyQuotient n u).weights (Fin.last n) = 0 := by
  rw [duffyQuotient_last]
  unfold prefixProduct
  exact Finset.prod_eq_zero (Finset.mem_filter.mpr ⟨Finset.mem_univ i, i.isLt⟩)
    (by rw [hi]; rfl)

theorem duffyQuotient_one_coordinate {n : ℕ} (u : Cube n) (i : Fin n) (hi : u i = 1) :
    (duffyQuotient n u).weights i.castSucc = 0 := by
  simp only [duffyQuotient_weights, Fin.val_castSucc, extendedProduct,
    ite_eq_left i.isLt.le, ite_eq_left (Nat.succ_le_of_lt i.isLt), prefixProduct_succ u i.val i.isLt, hi]
  simp

theorem duffyQuotient_boundary {n : ℕ} (u : Cube n)
    (hu : u ∈ _root_.Cube.boundary (Fin n)) : duffyQuotient n u ∈ simplexBoundary n := by
  obtain ⟨i, hi | hi⟩ := hu
  · exact ⟨Fin.last n, duffyQuotient_zero_coordinate u i hi⟩
  · exact ⟨i.castSucc, duffyQuotient_one_coordinate u i hi⟩

def simplexTail {n : ℕ} (s : Simplex n) (k : ℕ) : ℝ :=
  ∑ i ∈ Finset.univ.filter (fun i : Fin (n + 1) => k ≤ i.val), s.weights i

theorem simplexTail_nonneg {n : ℕ} (s : Simplex n) (k : ℕ) : 0 ≤ simplexTail s k :=
  Finset.sum_nonneg fun i _ => s.weights_nonneg i

@[simp] theorem simplexTail_zero {n : ℕ} (s : Simplex n) : simplexTail s 0 = 1 := by
  simp [simplexTail]

@[simp] theorem simplexTail_last {n : ℕ} (s : Simplex n) : simplexTail s (n + 1) = 0 := by
  have h : (Finset.univ.filter fun i : Fin (n + 1) => n + 1 ≤ i.val) = ∅ := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false,
      not_le]
    exact i.isLt
  rw [simplexTail, h, Finset.sum_empty]

theorem simplexTail_step {n : ℕ} (s : Simplex n) (k : ℕ) (hk : k < n + 1) :
    simplexTail s k = s.weights ⟨k, hk⟩ + simplexTail s (k + 1) := by
  have hset : (Finset.univ.filter fun i : Fin (n + 1) => k ≤ i.val) =
      insert ⟨k, hk⟩ (Finset.univ.filter fun i : Fin (n + 1) => k + 1 ≤ i.val) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
    omega
  unfold simplexTail
  rw [hset, Finset.sum_insert (by simp)]

theorem simplexTail_step_le {n : ℕ} (s : Simplex n) (k : ℕ) :
    simplexTail s (k + 1) ≤ simplexTail s k := by
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    omega
  · intro i _ _
    exact s.weights_nonneg i

def duffyInverse {n : ℕ} (s : Simplex n) : Cube n := fun i =>
  if h : simplexTail s i.val = 0 then 0 else
    ⟨simplexTail s (i.val + 1) / simplexTail s i.val,
      div_nonneg (simplexTail_nonneg s _) (simplexTail_nonneg s _),
      (div_le_one (lt_of_le_of_ne (simplexTail_nonneg s _) (Ne.symm h))).mpr
        (simplexTail_step_le s _)⟩

theorem prefixProduct_duffyInverse {n : ℕ} (s : Simplex n) (k : ℕ) (hk : k ≤ n) :
    prefixProduct (duffyInverse s) k = simplexTail s k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [prefixProduct_succ _ k (by omega), ih (by omega)]
    dsimp only [duffyInverse]
    by_cases ht : simplexTail s k = 0
    · rw [dite_eq_left ht, ht]
      have ht' : simplexTail s (k + 1) = 0 :=
        le_antisymm ((simplexTail_step_le s k).trans_eq ht) (simplexTail_nonneg s _)
      simp [ht']
    · rw [dite_eq_right ht]
      dsimp only
      exact mul_div_cancel₀ _ ht

theorem duffyQuotient_duffyInverse {n : ℕ} (s : Simplex n) :
    duffyQuotient n (duffyInverse s) = s := by
  have hp (k : ℕ) (hk : k ≤ n + 1) :
      extendedProduct (duffyInverse s) k = simplexTail s k := by
    by_cases hkn : k ≤ n
    · simp only [extendedProduct, ite_eq_left hkn, prefixProduct_duffyInverse s k hkn]
    · have he : k = n + 1 := by omega
      subst k
      simp
  apply Convexity.StdSimplex.ext
  ext i
  rw [duffyQuotient_weights, hp i.val i.isLt.le, hp (i.val + 1) i.isLt]
  linarith [simplexTail_step s i.val i.isLt]

theorem duffyQuotient_surjective (n : ℕ) : Function.Surjective (duffyQuotient n) :=
  fun s => ⟨duffyInverse s, duffyQuotient_duffyInverse s⟩

theorem extendedProduct_eq_of_duffyQuotient_eq {n : ℕ} {u v : Cube n}
    (h : duffyQuotient n u = duffyQuotient n v) (k : ℕ) (hk : k ≤ n + 1) :
    extendedProduct u k = extendedProduct v k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hw := congrArg (fun s : Simplex n => s.weights ⟨k, by omega⟩) h
    simp only [duffyQuotient_weights] at hw
    have := ih (by omega)
    linarith

theorem duffyQuotient_fiber_eq_of_not_boundary {n : ℕ} {u v : Cube n}
    (h : duffyQuotient n u = duffyQuotient n v)
    (hu : u ∉ _root_.Cube.boundary (Fin n)) : u = v := by
  have hprod (k : ℕ) (hk : k ≤ n) : prefixProduct u k = prefixProduct v k := by
    simpa only [extendedProduct, ite_eq_left hk] using
      extendedProduct_eq_of_duffyQuotient_eq h k (hk.trans (Nat.le_succ n))
  funext i
  apply Subtype.ext
  have hne : prefixProduct u i.val ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro j _ hj
    exact hu ⟨j, Or.inl (Subtype.ext hj)⟩
  have hm := hprod (i.val + 1) i.isLt
  rw [prefixProduct_succ u i.val i.isLt, prefixProduct_succ v i.val i.isLt,
    ← hprod i.val i.isLt.le] at hm
  exact mul_left_cancel₀ hne hm

theorem duffyQuotient_fiber {n : ℕ} {u v : Cube n}
    (h : duffyQuotient n u = duffyQuotient n v) :
    u = v ∨ (u ∈ _root_.Cube.boundary (Fin n) ∧ v ∈ _root_.Cube.boundary (Fin n)) := by
  by_cases he : u = v
  · exact Or.inl he
  · right
    constructor
    · by_contra hu
      exact he (duffyQuotient_fiber_eq_of_not_boundary h hu)
    · by_contra hv
      exact he (duffyQuotient_fiber_eq_of_not_boundary h.symm hv).symm

theorem duffyQuotient_isQuotientMap (n : ℕ) : IsQuotientMap (duffyQuotient n) := by
  let : T2Space (Simplex n) :=
    (Convexity.StdSimplex.isEmbedding_toFun_comp_weights ℝ (Fin (n + 1))).t2Space
  exact (duffyQuotient n).continuous.isClosedMap.isQuotientMap
    (duffyQuotient n).continuous (duffyQuotient_surjective n)

theorem duffyQuotient_boundary_iff {n : ℕ} (u : Cube n) :
    duffyQuotient n u ∈ simplexBoundary n ↔ u ∈ _root_.Cube.boundary (Fin n) := by
  refine ⟨?_, duffyQuotient_boundary u⟩
  rintro ⟨i, hi⟩
  by_contra hu
  have hne (k : ℕ) : prefixProduct u k ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro j _ hj
    exact hu ⟨j, Or.inl (Subtype.ext hj)⟩
  by_cases hin : i.val < n
  · simp only [duffyQuotient_weights, extendedProduct, ite_eq_left hin.le,
      ite_eq_left (Nat.succ_le_of_lt hin), prefixProduct_succ u i.val hin] at hi
    have he : (u ⟨i.val, hin⟩ : ℝ) = 1 := by
      apply (mul_left_cancel₀ (hne i.val))
      rw [mul_one]
      linarith
    exact hu ⟨⟨i.val, hin⟩, Or.inr (Subtype.ext he)⟩
  · have he : i = Fin.last n := Fin.ext (by simp; omega)
    rw [he, duffyQuotient_last] at hi
    exact hne n hi

theorem duffyCylinder_isQuotientMap (n : ℕ) :
    IsQuotientMap (fun z : unitInterval × Cube n => (z.1, duffyQuotient n z.2)) := by
  let : T2Space (Simplex n) :=
    (Convexity.StdSimplex.isEmbedding_toFun_comp_weights ℝ (Fin (n + 1))).t2Space
  have hc : Continuous (fun z : unitInterval × Cube n => (z.1, duffyQuotient n z.2)) :=
    continuous_fst.prodMk ((duffyQuotient n).continuous.comp continuous_snd)
  apply hc.isClosedMap.isQuotientMap hc
  rintro ⟨t, s⟩
  exact ⟨(t, duffyInverse s), by simp [duffyQuotient_duffyInverse]⟩

def descendCubeMap {n : ℕ} {Y : Type*} [TopologicalSpace Y] (y : Y)
    (f : C(Cube n, Y)) (hf : ∀ u ∈ _root_.Cube.boundary (Fin n), f u = y) :
    C(Simplex n, Y) where
  toFun s := f (duffyInverse s)
  continuous_toFun := by
    apply (duffyQuotient_isQuotientMap n).continuous_iff.mpr
    have he : (fun s => f (duffyInverse s)) ∘ duffyQuotient n = f := by
      funext u
      rcases duffyQuotient_fiber (duffyQuotient_duffyInverse (duffyQuotient n u)) with
        he | ⟨hi, hu⟩
      · exact congrArg f he
      · exact (hf _ hi).trans (hf _ hu).symm
    rw [he]
    exact f.continuous

theorem descendCubeMap_comp {n : ℕ} {Y : Type*} [TopologicalSpace Y] (y : Y)
    (f : C(Cube n, Y)) (hf : ∀ u ∈ _root_.Cube.boundary (Fin n), f u = y) (u : Cube n) :
    descendCubeMap y f hf (duffyQuotient n u) = f u := by
  rcases duffyQuotient_fiber (duffyQuotient_duffyInverse (duffyQuotient n u)) with
    he | ⟨hi, hu⟩
  · exact congrArg f he
  · exact (hf _ hi).trans (hf _ hu).symm

theorem descendCubeMap_boundary {n : ℕ} {Y : Type*} [TopologicalSpace Y] (y : Y)
    (f : C(Cube n, Y)) (hf : ∀ u ∈ _root_.Cube.boundary (Fin n), f u = y)
    (s : Simplex n) (hs : s ∈ simplexBoundary n) : descendCubeMap y f hf s = y := by
  apply hf
  apply (duffyQuotient_boundary_iff _).mp
  rwa [duffyQuotient_duffyInverse]

def descendCubeCylinder {n : ℕ} {Y : Type*} [TopologicalSpace Y] (y : Y)
    (H : C(unitInterval × Cube n, Y))
    (hH : ∀ t u, u ∈ _root_.Cube.boundary (Fin n) → H (t, u) = y) :
    C(unitInterval × Simplex n, Y) where
  toFun z := H (z.1, duffyInverse z.2)
  continuous_toFun := by
    apply (duffyCylinder_isQuotientMap n).continuous_iff.mpr
    have he : (fun z : unitInterval × Simplex n => H (z.1, duffyInverse z.2)) ∘
        (fun z : unitInterval × Cube n => (z.1, duffyQuotient n z.2)) = H := by
      funext z
      rcases duffyQuotient_fiber (duffyQuotient_duffyInverse (duffyQuotient n z.2)) with
        he | ⟨hi, hu⟩
      · exact congrArg (fun u => H (z.1, u)) he
      · exact (hH _ _ hi).trans (hH _ _ hu).symm
    rw [he]
    exact H.continuous

theorem descendCubeCylinder_boundary {n : ℕ} {Y : Type*} [TopologicalSpace Y] (y : Y)
    (H : C(unitInterval × Cube n, Y))
    (hH : ∀ t u, u ∈ _root_.Cube.boundary (Fin n) → H (t, u) = y)
    (t : unitInterval) (s : Simplex n) (hs : s ∈ simplexBoundary n) :
    descendCubeCylinder y H hH (t, s) = y := by
  apply hH
  apply (duffyQuotient_boundary_iff _).mp
  rwa [duffyQuotient_duffyInverse]

def quotientBlend (n : ℕ) : C(unitInterval × Cube n, Simplex n) where
  toFun z := simplexOfWeights
    (fun i => (1 - (z.1 : ℝ)) * (prefixQuotient n z.2).weights i +
      (z.1 : ℝ) * (duffyQuotient n z.2).weights i)
    (fun i => add_nonneg
      (mul_nonneg (sub_nonneg.mpr z.1.property.2) ((prefixQuotient n z.2).weights_nonneg i))
      (mul_nonneg z.1.property.1 ((duffyQuotient n z.2).weights_nonneg i)))
    (by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      simp only [Convexity.StdSimplex.total_of_fintype, mul_one, sub_add_cancel])
  continuous_toFun := by
    apply continuous_simplexOfWeights
    intro i
    exact ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
      ((Convexity.StdSimplex.continuous_weights_apply ℝ i).comp
        ((prefixQuotient n).continuous.comp continuous_snd))).add
      ((continuous_subtype_val.comp continuous_fst).mul
        ((Convexity.StdSimplex.continuous_weights_apply ℝ i).comp
          ((duffyQuotient n).continuous.comp continuous_snd)))

@[simp] theorem quotientBlend_zero {n : ℕ} (u : Cube n) :
    quotientBlend n (0, u) = prefixQuotient n u := by
  apply Convexity.StdSimplex.ext
  ext i
  simp [quotientBlend]

@[simp] theorem quotientBlend_one {n : ℕ} (u : Cube n) :
    quotientBlend n (1, u) = duffyQuotient n u := by
  apply Convexity.StdSimplex.ext
  ext i
  simp [quotientBlend]

theorem quotientBlend_boundary {n : ℕ} (t : unitInterval) (u : Cube n)
    (hu : u ∈ _root_.Cube.boundary (Fin n)) : quotientBlend n (t, u) ∈ simplexBoundary n := by
  obtain ⟨i, hi | hi⟩ := hu
  · refine ⟨Fin.last n, ?_⟩
    change (1 - (t : ℝ)) * (prefixQuotient n u).weights (Fin.last n) +
      (t : ℝ) * (duffyQuotient n u).weights (Fin.last n) = 0
    rw [prefixQuotient_zero_coordinate u i hi, duffyQuotient_zero_coordinate u i hi]
    simp
  · refine ⟨i.castSucc, ?_⟩
    change (1 - (t : ℝ)) * (prefixQuotient n u).weights i.castSucc +
      (t : ℝ) * (duffyQuotient n u).weights i.castSucc = 0
    rw [prefixQuotient_one_coordinate u i hi, duffyQuotient_one_coordinate u i hi]
    simp

def basedPrefixLoop {n : ℕ} {Y : Type*} [TopologicalSpace Y] (y : Y)
    (σ : C(Simplex n, Y)) (hσ : ∀ s ∈ simplexBoundary n, σ s = y) : GenLoop (Fin n) Y y :=
  ⟨σ.comp (prefixQuotient n), fun u hu => hσ _ (prefixQuotient_boundary u hu)⟩

def basedDuffyLoop {n : ℕ} {Y : Type*} [TopologicalSpace Y] (y : Y)
    (σ : C(Simplex n, Y)) (hσ : ∀ s ∈ simplexBoundary n, σ s = y) : GenLoop (Fin n) Y y :=
  ⟨σ.comp (duffyQuotient n), fun u hu => hσ _ (duffyQuotient_boundary u hu)⟩

def prefixDuffyHomotopy {n : ℕ} {Y : Type*} [TopologicalSpace Y] (y : Y)
    (σ : C(Simplex n, Y)) (hσ : ∀ s ∈ simplexBoundary n, σ s = y) :
    (basedPrefixLoop y σ hσ).val.HomotopyRel (basedDuffyLoop y σ hσ).val
      (_root_.Cube.boundary (Fin n)) where
  toFun z := σ (quotientBlend n z)
  continuous_toFun := σ.continuous.comp (quotientBlend n).continuous
  map_zero_left u := by simp [basedPrefixLoop]
  map_one_left u := by simp [basedDuffyLoop]
  prop' t u hu := (hσ _ (quotientBlend_boundary t u hu)).trans
    (hσ _ (prefixQuotient_boundary u hu)).symm

theorem exists_basedSimplex_representative {n : ℕ} {Y : Type*} [TopologicalSpace Y]
    (y : Y) (p : GenLoop (Fin n) Y y) :
    ∃ (σ : C(Simplex n, Y)) (hσ : ∀ s ∈ simplexBoundary n, σ s = y),
      GenLoop.Homotopic (basedPrefixLoop y σ hσ) p := by
  let σ := descendCubeMap y p.val p.property
  have hσ : ∀ s ∈ simplexBoundary n, σ s = y := descendCubeMap_boundary y p.val p.property
  refine ⟨σ, hσ, ?_⟩
  have he : basedDuffyLoop y σ hσ = p := by
    apply Subtype.ext
    apply ContinuousMap.ext
    intro u
    exact descendCubeMap_comp y p.val p.property u
  rw [← he]
  exact ⟨prefixDuffyHomotopy y σ hσ⟩

def basedSimplexHomotopy {n : ℕ} {Y : Type*} [TopologicalSpace Y]
    (y : Y) (σ τ : C(Simplex n, Y))
    (hσ : ∀ s ∈ simplexBoundary n, σ s = y) (hτ : ∀ s ∈ simplexBoundary n, τ s = y)
    (h : GenLoop.Homotopic (basedPrefixLoop y σ hσ) (basedPrefixLoop y τ hτ)) :
    σ.HomotopyRel τ (simplexBoundary n) := by
  let H := Classical.choice
    ((GenLoop.Homotopic.symm ⟨prefixDuffyHomotopy y σ hσ⟩).trans
      (h.trans ⟨prefixDuffyHomotopy y τ hτ⟩))
  have hH : ∀ t u, u ∈ _root_.Cube.boundary (Fin n) → H.toContinuousMap (t, u) = y :=
    fun t u hu => (H.eq_fst t hu).trans (hσ _ (duffyQuotient_boundary u hu))
  exact {
    toContinuousMap := descendCubeCylinder y H.toContinuousMap hH
    map_zero_left := fun s => by
      change H (0, duffyInverse s) = σ s
      rw [H.apply_zero]
      change σ (duffyQuotient n (duffyInverse s)) = σ s
      rw [duffyQuotient_duffyInverse]
    map_one_left := fun s => by
      change H (1, duffyInverse s) = τ s
      rw [H.apply_one]
      change τ (duffyQuotient n (duffyInverse s)) = τ s
      rw [duffyQuotient_duffyInverse]
    prop' := fun t s hs =>
      (descendCubeCylinder_boundary y H.toContinuousMap hH t s hs).trans (hσ s hs).symm }

def basedSimplexHomotopy_of_class_eq {n : ℕ} {Y : Type*} [TopologicalSpace Y]
    (y : Y) (σ τ : C(Simplex n, Y))
    (hσ : ∀ s ∈ simplexBoundary n, σ s = y) (hτ : ∀ s ∈ simplexBoundary n, τ s = y)
    (h : (Quotient.mk' (basedPrefixLoop y σ hσ) : HomotopyGroup.Pi n Y y) =
      Quotient.mk' (basedPrefixLoop y τ hτ)) : σ.HomotopyRel τ (simplexBoundary n) :=
  basedSimplexHomotopy y σ τ hσ hτ (Quotient.exact h)

def basedSimplexNullHomotopy {n : ℕ} {Y : Type*} [TopologicalSpace Y]
    (y : Y) (σ : C(Simplex n, Y)) (hσ : ∀ s ∈ simplexBoundary n, σ s = y)
    (h : GenLoop.Homotopic (basedPrefixLoop y σ hσ) GenLoop.const) :
    σ.HomotopyRel (ContinuousMap.const (Simplex n) y) (simplexBoundary n) := by
  let H := Classical.choice
    ((GenLoop.Homotopic.symm ⟨prefixDuffyHomotopy y σ hσ⟩).trans h)
  have hH : ∀ t u, u ∈ _root_.Cube.boundary (Fin n) → H.toContinuousMap (t, u) = y :=
    fun t u hu => (H.eq_fst t hu).trans (hσ _ (duffyQuotient_boundary u hu))
  let HH := descendCubeCylinder y H.toContinuousMap hH
  exact {
    toContinuousMap := HH
    map_zero_left := fun s => by
      change H (0, duffyInverse s) = σ s
      rw [H.apply_zero]
      change σ (duffyQuotient n (duffyInverse s)) = σ s
      rw [duffyQuotient_duffyInverse]
    map_one_left := fun s => H.apply_one (duffyInverse s)
    prop' := fun t s hs =>
      (descendCubeCylinder_boundary y H.toContinuousMap hH t s hs).trans (hσ s hs).symm }

def basedSimplexNullHomotopy_of_class_eq {n : ℕ} {Y : Type*} [TopologicalSpace Y]
    (y : Y) (σ : C(Simplex n, Y)) (hσ : ∀ s ∈ simplexBoundary n, σ s = y)
    (h : (Quotient.mk' (basedPrefixLoop y σ hσ) : HomotopyGroup.Pi n Y y) =
      Quotient.mk' GenLoop.const) :
    σ.HomotopyRel (ContinuousMap.const (Simplex n) y) (simplexBoundary n) :=
  basedSimplexNullHomotopy y σ hσ (Quotient.exact h)

theorem exists_basedSimplex_rational_value (n : ℕ) {Y : Type*} [TopologicalSpace Y]
    (y : Y) (e : HomotopyGroup.Pi (n + 1) Y y ≃* Multiplicative ℚ) (a : ℚ) :
    ∃ (σ : C(Simplex (n + 1), Y)) (hσ : ∀ s ∈ simplexBoundary (n + 1), σ s = y),
      Multiplicative.toAdd (e (Quotient.mk' (basedPrefixLoop y σ hσ))) = a := by
  obtain ⟨p, hp⟩ := Quotient.exists_rep (e.symm (Multiplicative.ofAdd a))
  obtain ⟨σ, hσ, h⟩ := exists_basedSimplex_representative y p
  refine ⟨σ, hσ, ?_⟩
  have he : (Quotient.mk' (basedPrefixLoop y σ hσ) : HomotopyGroup.Pi (n + 1) Y y) =
      e.symm (Multiplicative.ofAdd a) := (Quotient.sound h).trans hp
  rw [he, e.apply_symm_apply]
  rfl

def basedSimplexNullHomotopy_of_normalized_zero (n : ℕ) {Y : Type*} [TopologicalSpace Y]
    (y : Y) (e : HomotopyGroup.Pi (n + 1) Y y ≃* Multiplicative ℚ)
    (σ : C(Simplex (n + 1), Y)) (hσ : ∀ s ∈ simplexBoundary (n + 1), σ s = y)
    (a : ℚ) (ha : a = Multiplicative.toAdd (e (Quotient.mk' (basedPrefixLoop y σ hσ))))
    (hz : a = 0) :
    σ.HomotopyRel (ContinuousMap.const (Simplex (n + 1)) y) (simplexBoundary (n + 1)) := by
  apply basedSimplexNullHomotopy_of_class_eq y σ hσ
  apply e.injective
  change e (Quotient.mk' (basedPrefixLoop y σ hσ)) = e 1
  rw [map_one]
  exact ha.symm.trans hz

end

end Submission.Obl.hs304_polyhedral_primary_obstruction
