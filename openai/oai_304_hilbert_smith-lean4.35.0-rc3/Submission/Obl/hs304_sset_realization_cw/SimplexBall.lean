import Mathlib.Analysis.Convex.GaugeRescale
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Geometry.Convex.ConvexSpace.CompactSpaceStdSimplex
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Closed balls as standard topological simplices, preserving their boundaries. -/

noncomputable section

open Set Metric Topology Convexity

namespace Submission.Obl.hs304_sset_realization_cw

/-- Coordinates on a simplex obtained by omitting its zeroth barycentric coordinate. -/
def simplexRegion (n : ℕ) : Set (Fin n → ℝ) :=
  {x | (∀ i, 0 ≤ x i) ∧ ∑ i, x i ≤ 1}

lemma simplexRegion_isClosed (n : ℕ) : IsClosed (simplexRegion n) := by
  simp only [simplexRegion, ofPred_and, ofPred_forall]
  exact (isClosed_iInter fun _ ↦ isClosed_le continuous_const (by fun_prop)).inter
    (isClosed_le (by fun_prop) continuous_const)

lemma simplexRegion_convex (n : ℕ) : Convex ℝ (simplexRegion n) := by
  intro x hx y hy a b ha hb hab
  constructor
  · intro i
    exact add_nonneg (mul_nonneg ha (hx.1 i)) (mul_nonneg hb (hy.1 i))
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
      ← Finset.mul_sum]
    nlinarith [mul_le_mul_of_nonneg_left hx.2 ha, mul_le_mul_of_nonneg_left hy.2 hb]

lemma simplexRegion_isBounded (n : ℕ) : Bornology.IsBounded (simplexRegion n) := by
  apply (Metric.isBounded_closedBall (x := (0 : Fin n → ℝ)) (r := 1)).subset
  intro x hx
  rw [mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
  intro i
  rw [Real.norm_eq_abs, abs_of_nonneg (hx.1 i)]
  exact (Finset.single_le_sum (fun j _ ↦ hx.1 j) (Finset.mem_univ i)).trans hx.2

lemma simplexRegion_mem_interior_iff (n : ℕ) (x : Fin n → ℝ) :
    x ∈ interior (simplexRegion n) ↔ (∀ i, 0 < x i) ∧ ∑ i, x i < 1 := by
  have hcoord (i : Fin n) :
      interior {x : Fin n → ℝ | 0 ≤ x i} = {x | 0 < x i} := by
    simpa only [interior_Ici, preimage, mem_Ici, mem_Ioi, Function.eval] using
      ((isOpenMap_eval (X := fun _ : Fin n ↦ ℝ) i).preimage_interior_eq_interior_preimage
        (continuous_apply i) (Ici (0 : ℝ))).symm
  have hsum : interior {x : Fin n → ℝ | ∑ i, x i ≤ 1} = {x | ∑ i, x i < 1} := by
    cases n with
    | zero => simp
    | succ n =>
      let L : (Fin (n + 1) → ℝ) →L[ℝ] ℝ := ∑ i, ContinuousLinearMap.proj i
      have hL (y : Fin (n + 1) → ℝ) : L y = ∑ i, y i := by simp [L]
      have hsurj : Function.Surjective L := by
        intro r
        refine ⟨Pi.single 0 r, ?_⟩
        simp [hL]
      simpa only [interior_Iic, preimage, mem_Iic, mem_Iio, hL] using
        ((L.isOpenMap hsurj).preimage_interior_eq_interior_preimage L.continuous
          (Iic (1 : ℝ))).symm
  simp only [simplexRegion, ofPred_and, ofPred_forall, interior_inter,
    interior_iInter_of_finite, hcoord, hsum, mem_inter_iff,
    mem_iInter, mem_ofPred_eq]

lemma simplexRegion_interior_nonempty (n : ℕ) : (interior (simplexRegion n)).Nonempty := by
  refine ⟨fun _ ↦ 1 / (n + 1 : ℝ), (simplexRegion_mem_interior_iff n _).mpr ?_⟩
  have hn : (0 : ℝ) < n + 1 := by positivity
  constructor
  · intro _
    positivity
  · simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [mul_one_div, div_lt_one hn]
    linarith

/-- Restore the omitted barycentric coordinate. -/
def simplexRegionToSimplex (n : ℕ) (x : simplexRegion n) : StdSimplex ℝ (Fin (n + 1)) where
  weights := Finsupp.equivFunOnFinite.symm (Fin.cons (1 - ∑ i, x.1 i) x.1)
  nonneg := by
    intro i
    induction i using Fin.cases with
    | zero => simpa using sub_nonneg.mpr x.2.2
    | succ i => simpa using x.2.1 i
  total := by
    rw [Finsupp.sum_fintype _ _ (by simp)]
    simp [Fin.sum_univ_succ]

@[simp]
lemma simplexRegionToSimplex_weights_zero (n : ℕ) (x : simplexRegion n) :
    (simplexRegionToSimplex n x).weights 0 = 1 - ∑ i, x.1 i := by
  simp [simplexRegionToSimplex]

@[simp]
lemma simplexRegionToSimplex_weights_succ (n : ℕ) (x : simplexRegion n) (i : Fin n) :
    (simplexRegionToSimplex n x).weights i.succ = x.1 i := by
  simp [simplexRegionToSimplex]

/-- The simplex is a compact convex body in the coordinates of `simplexRegion`. -/
def simplexRegionHomeomorph (n : ℕ) : simplexRegion n ≃ₜ StdSimplex ℝ (Fin (n + 1)) where
  toFun := simplexRegionToSimplex n
  invFun t := ⟨fun i ↦ t.weights i.succ, by
    refine ⟨fun i ↦ t.weights_nonneg i.succ, ?_⟩
    have ht := t.total_of_fintype
    rw [Fin.sum_univ_succ] at ht
    linarith [t.weights_nonneg 0]⟩
  left_inv x := by
    ext i
    exact simplexRegionToSimplex_weights_succ n x i
  right_inv t := by
    apply StdSimplex.ext
    ext i
    induction i using Fin.cases with
    | zero =>
      simp only [simplexRegionToSimplex_weights_zero]
      have ht := t.total_of_fintype
      rw [Fin.sum_univ_succ] at ht
      linarith
    | succ i => simp
  continuous_toFun := by
    apply (StdSimplex.isEmbedding_toFun_comp_weights ℝ _).continuous_iff.mpr
    apply continuous_pi
    intro i
    induction i using Fin.cases with
    | zero =>
      change Continuous (fun x : simplexRegion n ↦ (simplexRegionToSimplex n x).weights 0)
      simp only [simplexRegionToSimplex_weights_zero]
      fun_prop
    | succ i =>
      change Continuous (fun x : simplexRegion n ↦ (simplexRegionToSimplex n x).weights i.succ)
      simp only [simplexRegionToSimplex_weights_succ]
      exact (continuous_apply i).comp continuous_subtype_val
  continuous_invFun := by
    apply Continuous.subtype_mk
    apply continuous_pi
    intro i
    exact StdSimplex.continuous_weights_apply ℝ i.succ

lemma simplexRegionHomeomorph_interior (n : ℕ) (x : simplexRegion n) :
    x.1 ∈ interior (simplexRegion n) ↔
      ∀ i, 0 < (simplexRegionHomeomorph n x).weights i := by
  rw [simplexRegion_mem_interior_iff, Fin.forall_fin_succ]
  change ((∀ i, 0 < x.1 i) ∧ ∑ i, x.1 i < 1) ↔
    0 < (simplexRegionToSimplex n x).weights 0 ∧
      ∀ i : Fin n, 0 < (simplexRegionToSimplex n x).weights i.succ
  simp only [simplexRegionToSimplex_weights_zero, simplexRegionToSimplex_weights_succ, sub_pos]
  exact and_comm

/-- A closed ball parametrizes the simplex, with its open ball parametrizing positive weights. -/
theorem exists_simplexBallHomeomorph (n : ℕ) :
    ∃ H : closedBall (0 : Fin n → ℝ) 1 ≃ₜ StdSimplex ℝ (Fin (n + 1)),
      ∀ z, z.1 ∈ ball 0 1 ↔ ∀ i, 0 < (H z).weights i := by
  obtain ⟨h, hi, hc, hf⟩ :=
    exists_homeomorph_image_interior_closure_frontier_eq_unitBall
      (simplexRegion_convex n) (simplexRegion_interior_nonempty n)
      (simplexRegion_isBounded n)
  rw [(simplexRegion_isClosed n).closure_eq] at hc
  let G : simplexRegion n ≃ₜ closedBall (0 : Fin n → ℝ) 1 :=
    (h.image (simplexRegion n)).trans (Homeomorph.setCongr hc)
  refine ⟨G.symm.trans (simplexRegionHomeomorph n), fun z ↦ ?_⟩
  change z.1 ∈ ball 0 1 ↔ ∀ i, 0 < (simplexRegionHomeomorph n (G.symm z)).weights i
  rw [← simplexRegionHomeomorph_interior]
  change z.1 ∈ ball 0 1 ↔ h.symm z.1 ∈ interior (simplexRegion n)
  constructor
  · intro hz
    obtain ⟨x, hx, hxz⟩ : z.1 ∈ h '' interior (simplexRegion n) := by rwa [hi]
    rwa [← hxz, h.symm_apply_apply]
  · intro hz
    rw [← hi]
    exact ⟨h.symm z.1, hz, h.apply_symm_apply z.1⟩

/-- Chosen ball coordinates for the topological standard simplex. -/
def simplexBallHomeomorph (n : ℕ) :
    closedBall (0 : Fin n → ℝ) 1 ≃ₜ StdSimplex ℝ (Fin (n + 1)) :=
  (exists_simplexBallHomeomorph n).choose

lemma simplexBallHomeomorph_pos_iff (n : ℕ) (z : closedBall (0 : Fin n → ℝ) 1) :
    z.1 ∈ ball 0 1 ↔ ∀ i, 0 < (simplexBallHomeomorph n z).weights i :=
  (exists_simplexBallHomeomorph n).choose_spec z

lemma simplexBallHomeomorph_boundary_iff (n : ℕ) (z : closedBall (0 : Fin n → ℝ) 1) :
    z.1 ∈ sphere 0 1 ↔ ∃ i, (simplexBallHomeomorph n z).weights i = 0 := by
  have hz : ‖z.1‖ ≤ 1 := by simpa only [mem_closedBall, dist_zero_right] using z.2
  have hs : z.1 ∈ sphere 0 1 ↔ ¬ z.1 ∈ ball 0 1 := by
    simp only [mem_sphere, mem_ball, dist_zero_right, not_lt]
    exact ⟨fun h ↦ h.ge, fun h ↦ le_antisymm hz h⟩
  rw [hs, simplexBallHomeomorph_pos_iff, not_forall]
  apply exists_congr
  intro i
  have h := (simplexBallHomeomorph n z).weights_nonneg i
  exact ⟨fun hi ↦ le_antisymm (not_lt.mp hi) h, fun hi ↦ by simp [hi]⟩

end Submission.Obl.hs304_sset_realization_cw
