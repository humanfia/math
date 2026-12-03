import Mathlib

-- Adapted from x0137, LOT parent split s018,
-- Submission/Obl/hs304_gleason_gauge/ChainLength.lean.

/-!
# A length obtained from uniformly controlled finite products

A bound for every finite product, with a constant independent of its number of
factors, makes the infimum of factorization costs linearly comparable to the
original function. The construction uses no quantitative Gleason theorem.
-/

namespace Submission.Obl.hs304_escape_commutators

open Filter Set
open scoped Topology

variable {G : Type*} [Group G]

/-- All costs of finite factorizations of an element. -/
def factorizationCosts (q : G → ℝ) (x : G) : Set ℝ :=
  {a | ∃ L : List G, L.prod = x ∧ (L.map q).sum = a}

/-- The length associated to a cost on group elements. -/
noncomputable def chainLength (q : G → ℝ) (x : G) : ℝ :=
  sInf (factorizationCosts q x)

private theorem costs_nonempty (q : G → ℝ) (x : G) :
    (factorizationCosts q x).Nonempty :=
  ⟨q x, [x], by simp, by simp⟩

private theorem costs_bddBelow (q : G → ℝ) (hq : ∀ x, 0 ≤ q x) (x : G) :
    BddBelow (factorizationCosts q x) := by
  refine ⟨0, ?_⟩
  rintro a ⟨L, _, rfl⟩
  exact List.sum_nonneg (fun a ha => by
    obtain ⟨x, _, rfl⟩ := List.mem_map.mp ha
    exact hq x)

theorem chainLength_nonneg (q : G → ℝ) (hq : ∀ x, 0 ≤ q x) (x : G) :
    0 ≤ chainLength q x := by
  apply le_csInf (costs_nonempty q x)
  rintro a ⟨L, _, rfl⟩
  exact List.sum_nonneg (fun a ha => by
    obtain ⟨x, _, rfl⟩ := List.mem_map.mp ha
    exact hq x)

/-- A one-term factorization bounds the associated length. -/
theorem chainLength_le (q : G → ℝ) (hq : ∀ x, 0 ≤ q x) (x : G) :
    chainLength q x ≤ q x :=
  csInf_le (costs_bddBelow q hq x) ⟨[x], by simp, by simp⟩

/-- Uniform finite-product control gives the reverse comparison. -/
theorem cost_le_chainLength (q : G → ℝ) (A : ℝ) (hA : 0 < A)
    (hprod : ∀ L : List G, q L.prod ≤ A * (L.map q).sum) (x : G) :
    q x ≤ A * chainLength q x := by
  have h : q x / A ≤ chainLength q x := by
    apply le_csInf (costs_nonempty q x)
    rintro a ⟨L, rfl, rfl⟩
    exact (div_le_iff₀ hA).mpr (by simpa [mul_comm] using hprod L)
  exact (div_le_iff₀ hA).mp h |>.trans_eq (mul_comm _ _)

@[simp] theorem chainLength_one (q : G → ℝ) (hq : ∀ x, 0 ≤ q x) :
    chainLength q (1 : G) = 0 := by
  apply le_antisymm _ (chainLength_nonneg q hq 1)
  exact csInf_le (costs_bddBelow q hq 1) ⟨[], by simp, by simp⟩

theorem chainLength_mul (q : G → ℝ) (hq : ∀ x, 0 ≤ q x) (x y : G) :
    chainLength q (x * y) ≤ chainLength q x + chainLength q y := by
  suffices chainLength q (x * y) - chainLength q y ≤ chainLength q x by linarith
  apply le_csInf (costs_nonempty q x)
  rintro a ⟨L, hL, rfl⟩
  suffices chainLength q (x * y) - (L.map q).sum ≤ chainLength q y by linarith
  apply le_csInf (costs_nonempty q y)
  rintro b ⟨M, hM, rfl⟩
  have h : chainLength q (x * y) ≤ (L.map q).sum + (M.map q).sum := by
    apply csInf_le (costs_bddBelow q hq (x * y))
    exact ⟨L ++ M, by simp [hL, hM], by simp⟩
  linarith

private theorem chainLength_inv_le (q : G → ℝ) (hq : ∀ x, 0 ≤ q x)
    (hinv : ∀ x, q x⁻¹ = q x) (x : G) :
    chainLength q x⁻¹ ≤ chainLength q x := by
  apply le_csInf (costs_nonempty q x)
  rintro a ⟨L, hL, rfl⟩
  apply csInf_le (costs_bddBelow q hq x⁻¹)
  refine ⟨(L.map fun z => z⁻¹).reverse, ?_, ?_⟩
  · rw [← List.prod_inv_reverse, hL]
  · simp only [List.map_reverse, List.sum_reverse, List.map_map]
    congr 1
    exact List.map_congr_left fun z _ => hinv z

@[simp] theorem chainLength_inv (q : G → ℝ) (hq : ∀ x, 0 ≤ q x)
    (hinv : ∀ x, q x⁻¹ = q x) (x : G) :
    chainLength q x⁻¹ = chainLength q x := by
  apply le_antisymm (chainLength_inv_le q hq hinv x)
  simpa only [inv_inv] using chainLength_inv_le q hq hinv x⁻¹

theorem chainLength_eq_zero (q : G → ℝ) (hq : ∀ x, 0 ≤ q x)
    (hzero : ∀ x, q x = 0 ↔ x = 1) (A : ℝ) (hA : 0 < A)
    (hprod : ∀ L : List G, q L.prod ≤ A * (L.map q).sum) (x : G) :
    chainLength q x = 0 ↔ x = 1 := by
  refine ⟨fun hx => ?_, fun hx => hx ▸ chainLength_one q hq⟩
  apply (hzero x).mp
  have h := cost_le_chainLength q A hA hprod x
  rw [hx, mul_zero] at h
  exact le_antisymm h (hq x)

/-- The chain construction as a bundled group norm. -/
noncomputable def chainNorm (q : G → ℝ) (hq : ∀ x, 0 ≤ q x)
    (hzero : ∀ x, q x = 0 ↔ x = 1) (hinv : ∀ x, q x⁻¹ = q x)
    (A : ℝ) (hA : 0 < A)
    (hprod : ∀ L : List G, q L.prod ≤ A * (L.map q).sum) : GroupNorm G where
  toFun := chainLength q
  map_one' := chainLength_one q hq
  mul_le' := chainLength_mul q hq
  inv' := chainLength_inv q hq hinv
  eq_one_of_map_eq_zero' x := (chainLength_eq_zero q hq hzero A hA hprod x).mp

section Topology

variable [TopologicalSpace G] [IsTopologicalGroup G]

/-- Continuity at the identity suffices for a group norm's continuity. -/
theorem continuous_groupNorm_of_tendsto_one (l : GroupNorm G)
    (h0 : Tendsto (l : G → ℝ) (𝓝 1) (𝓝 0)) : Continuous (l : G → ℝ) := by
  rw [continuous_iff_continuousAt]
  intro x
  have ht : Tendsto (fun y : G => y / x) (𝓝 x) (𝓝 1) := by
    simpa only [div_eq_mul_inv, id_eq, mul_inv_cancel] using
      (continuous_id.mul_const x⁻¹).tendsto x
  have h := h0.comp ht
  change Tendsto l (𝓝 x) (𝓝 (l x))
  rw [Metric.tendsto_nhds] at h ⊢
  intro ε hε
  filter_upwards [h ε hε] with y hy
  calc
    dist (l y) (l x) = |l y - l x| := Real.dist_eq _ _
    _ ≤ l (y / x) := abs_sub_map_le_div l y x
    _ < ε := by
      simpa only [Function.comp_apply, Real.dist_eq, sub_zero,
        abs_of_nonneg (apply_nonneg l _)] using hy

/-- The chain length is continuous when its cost tends to zero at the identity. -/
theorem chainNorm_continuous (q : G → ℝ) (hq : ∀ x, 0 ≤ q x)
    (hzero : ∀ x, q x = 0 ↔ x = 1) (hinv : ∀ x, q x⁻¹ = q x)
    (A : ℝ) (hA : 0 < A)
    (hprod : ∀ L : List G, q L.prod ≤ A * (L.map q).sum)
    (h0 : Tendsto q (𝓝 1) (𝓝 0)) :
    Continuous (chainNorm q hq hzero hinv A hA hprod : G → ℝ) := by
  apply continuous_groupNorm_of_tendsto_one
  exact squeeze_zero (chainLength_nonneg q hq) (chainLength_le q hq) h0

omit [IsTopologicalGroup G] in
/-- Linear comparability preserves the neighbourhood-basis assertion. -/
theorem chainLength_basis (q : G → ℝ) (A : ℝ) (hA : 0 < A)
    (hprod : ∀ L : List G, q L.prod ≤ A * (L.map q).sum)
    (hbasis : ∀ U : Set G, U ∈ 𝓝 (1 : G) →
      ∃ ε : ℝ, 0 < ε ∧ {x : G | q x < ε} ⊆ U)
    (U : Set G) (hU : U ∈ 𝓝 (1 : G)) :
    ∃ ε : ℝ, 0 < ε ∧ {x : G | chainLength q x < ε} ⊆ U := by
  obtain ⟨ε, hε, hsub⟩ := hbasis U hU
  refine ⟨ε / A, div_pos hε hA, ?_⟩
  intro x hx
  apply hsub
  exact lt_of_le_of_lt (cost_le_chainLength q A hA hprod x)
    (by simpa only [mul_comm] using (lt_div_iff₀ hA).mp hx)

end Topology

end Submission.Obl.hs304_escape_commutators
