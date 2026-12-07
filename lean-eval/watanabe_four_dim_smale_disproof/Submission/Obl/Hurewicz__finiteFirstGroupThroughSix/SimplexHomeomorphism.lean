/-
Copyright (c) 2026 Boris Alexeev. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import all LeanPool.HopfProblem.HomologyTheory.SingularMayerVietoris
import all LeanPool.HopfProblem.HomologyTheory.FirstHurewicz1
import all LeanPool.HopfProblem.TorusHomology.PeriodTorusHigherHomology4
import all Submission.Obl.Hurewicz__finiteFirstGroupThroughSix.Faces

open Set Function Filter Manifold Topology Mathoverflow1973
open scoped BigOperators CategoryTheory ContinuousMap Pointwise

universe u v

noncomputable section
namespace Submission.Obl.Hurewicz__finiteFirstGroupThroughSix

-- Adapted from LeanPool.HopfProblem, Hurewicz/SecondHurewicz.lean.

private def HigherHurewicz.flatSimplexSet (n : ℕ) : Set (Fin n → ℝ) :=
  {v | (∀ i, 0 ≤ v i) ∧ ∑ i, v i ≤ 1}

private def HigherHurewicz.realCubeSet (n : ℕ) : Set (Fin n → ℝ) :=
  Set.Icc 0 1

private def HigherHurewicz.BasedSimplex (n : ℕ) {X : Type} [TopologicalSpace X] (x : X) :=
  { τ : C(FirstHurewicz.Simplex n, X) //
    ∀ s ∈ SecondHurewicz.SimplyConnected.simplexBoundary n, τ s = x }

private def HigherHurewicz.constantBasedSimplex (n : ℕ) {X : Type} [TopologicalSpace X] (x : X) :
    BasedSimplex n x :=
  ⟨ContinuousMap.const (FirstHurewicz.Simplex n) x, fun _ _ => rfl⟩

private theorem HigherHurewicz.convex_realCubeSet (n : ℕ) : Convex ℝ (realCubeSet n) :=
  convex_Icc 0 1

private theorem HigherHurewicz.isClosed_realCubeSet (n : ℕ) : IsClosed (realCubeSet n) :=
  isClosed_Icc

private theorem HigherHurewicz.isCompact_realCubeSet (n : ℕ) : IsCompact (realCubeSet n) :=
  CompactIccSpace.isCompact_Icc

private theorem HigherHurewicz.mem_interior_realCubeSet (n : ℕ) (v : Fin n → ℝ) :
    v ∈ interior (realCubeSet n) ↔ ∀ i, 0 < v i ∧ v i < 1 := by
  rw [realCubeSet, ← Set.pi_univ_Icc, interior_pi_set (Set.finite_univ)]
  simp only [Set.mem_pi, Set.mem_univ, forall_const, interior_Icc, Pi.zero_apply, Pi.one_apply,
    Set.mem_Ioo]

private theorem HigherHurewicz.interior_realCubeSet_nonempty (n : ℕ) :
    (interior (realCubeSet n)).Nonempty := by
  refine ⟨fun _ => 1 / 2, (mem_interior_realCubeSet n _).mpr ?_⟩
  intro i
  norm_num

private theorem HigherHurewicz.realCubeSet_mem_frontier_iff (n : ℕ) (v : ↥(realCubeSet n)) :
    v.val ∈ frontier (realCubeSet n) ↔ ∃ i, v.val i = 0 ∨ v.val i = 1 := by
  classical
  rw [frontier, (isClosed_realCubeSet n).closure_eq]
  simp only [Set.mem_sdiff, v.property, true_and, mem_interior_realCubeSet]
  constructor
  · intro h
    simp only [Classical.not_forall, not_and_or, not_lt] at h
    obtain ⟨i, h | h⟩ := h
    · exact ⟨i, Or.inl (le_antisymm h (v.property.1 i))⟩
    · exact ⟨i, Or.inr (le_antisymm (v.property.2 i) h)⟩
  · rintro ⟨i, h | h⟩ hi
    · have h0 := (hi i).1
      rw [h] at h0
      exact lt_irrefl _ h0
    · have h1 := (hi i).2
      rw [h] at h1
      exact lt_irrefl _ h1

private def HigherHurewicz.realCubeHomeomorph (n : ℕ) : ↥(realCubeSet n) ≃ₜ (Fin n → (unitInterval))
    where
  toFun v i := ⟨v.val i, v.property.1 i, v.property.2 i⟩
  invFun u := ⟨fun i => (u i : ℝ), fun i => (u i).property.1, fun i => (u i).property.2⟩
  left_inv v := Subtype.ext rfl
  right_inv
    u := by
    funext i
    apply Subtype.ext
    rfl
  continuous_toFun := by
    apply continuous_pi
    intro i
    exact ((continuous_apply i).comp continuous_subtype_val).subtype_mk _
  continuous_invFun := by
    apply Continuous.subtype_mk
    exact continuous_pi fun i => continuous_subtype_val.comp (continuous_apply i)

private theorem HigherHurewicz.realCubeHomeomorph_mem_boundary_iff (n : ℕ) (v : ↥(realCubeSet n)) :
    realCubeHomeomorph n v ∈ Cube.boundary (Fin n) ↔ v.val ∈ frontier (realCubeSet n) := by
  rw [realCubeSet_mem_frontier_iff]
  constructor
  · rintro ⟨i, hi | hi⟩
    · exact ⟨i, Or.inl (congrArg (fun t : (unitInterval) => (t : ℝ)) hi)⟩
    · exact ⟨i, Or.inr (congrArg (fun t : (unitInterval) => (t : ℝ)) hi)⟩
  · rintro ⟨i, hi | hi⟩
    · exact ⟨i, Or.inl (Subtype.ext hi)⟩
    · exact ⟨i, Or.inr (Subtype.ext hi)⟩

private def
    HigherHurewicz.simplexFlat (n : ℕ) (s : FirstHurewicz.Simplex n) : ↥(flatSimplexSet n) :=
  ⟨fun i => s i.succ, by
    refine ⟨fun i => SimplexSet.zero_le s i.succ, ?_⟩
    have hs := SimplexSet.sum_eq_one s
    rw [Fin.sum_univ_succ] at hs
    have h0 := SimplexSet.zero_le s 0
    linarith⟩

private def
    HigherHurewicz.flatSimplex (n : ℕ) (v : ↥(flatSimplexSet n)) : FirstHurewicz.Simplex n :=
  ⟨Fin.cons (1 - ∑ i, v.val i) v.val, by
    constructor
    · intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · exact sub_nonneg.mpr v.property.2
      · exact v.property.1 j
    · simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
      exact sub_add_cancel 1 _⟩

private theorem HigherHurewicz.continuous_simplexFlat (n : ℕ) : Continuous (simplexFlat n) := by
  apply Continuous.subtype_mk
  exact continuous_pi fun i => (continuous_apply i.succ).comp continuous_subtype_val

private theorem HigherHurewicz.continuous_flatSimplex (n : ℕ) : Continuous (flatSimplex n) := by
  apply Continuous.subtype_mk
  apply continuous_pi
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · exact
      continuous_const.sub <|
        continuous_finsetSum _ fun j _ => (continuous_apply j).comp continuous_subtype_val
  · exact (continuous_apply j).comp continuous_subtype_val

@[simp]
private theorem HigherHurewicz.flatSimplex_simplexFlat (n : ℕ) (s : FirstHurewicz.Simplex n) :
    flatSimplex n (simplexFlat n s) = s := by
  apply Subtype.ext
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · change 1 - ∑ j : Fin n, s j.succ = s 0
    have hs := SimplexSet.sum_eq_one s
    rw [Fin.sum_univ_succ] at hs
    linarith
  · rfl

@[simp]
private theorem HigherHurewicz.simplexFlat_flatSimplex (n : ℕ) (v : ↥(flatSimplexSet n)) :
    simplexFlat n (flatSimplex n v) = v := by
  apply Subtype.ext
  rfl

private def
    HigherHurewicz.simplexFlatHomeomorph (n : ℕ) : FirstHurewicz.Simplex n ≃ₜ ↥(flatSimplexSet n)
    where
  toFun := simplexFlat n
  invFun := flatSimplex n
  left_inv := flatSimplex_simplexFlat n
  right_inv := simplexFlat_flatSimplex n
  continuous_toFun := continuous_simplexFlat n
  continuous_invFun := continuous_flatSimplex n

private theorem HigherHurewicz.convex_flatSimplexSet (n : ℕ) : Convex ℝ (flatSimplexSet n) := by
  intro x hx y hy a b ha hb hab
  constructor
  · intro i
    exact add_nonneg (mul_nonneg ha (hx.1 i)) (mul_nonneg hb (hy.1 i))
  · change ∑ i, (a * x i + b * y i) ≤ 1
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    calc
      a * ∑ i, x i + b * ∑ i, y i ≤ a * 1 + b * 1 :=
        add_le_add (mul_le_mul_of_nonneg_left hx.2 ha) (mul_le_mul_of_nonneg_left hy.2 hb)
      _ = 1 := by simpa only [mul_one] using hab

private theorem HigherHurewicz.isClosed_flatSimplexSet (n : ℕ) : IsClosed (flatSimplexSet n) := by
  have he : flatSimplexSet n = (⋂ i : Fin n, {v : Fin n → ℝ | 0 ≤ v i}) ∩ {v | ∑ i, v i ≤ 1} := by
    ext v
    simp only [flatSimplexSet, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter]
  rw [he]
  exact
    (isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)).inter
      (isClosed_le (by fun_prop) continuous_const)

private theorem HigherHurewicz.flatSimplexSet_subset_Icc (n : ℕ) :
    flatSimplexSet n ⊆ Set.Icc (0 : Fin n → ℝ) 1 := by
  intro v hv
  refine ⟨hv.1, fun i => ?_⟩
  exact (Finset.single_le_sum (fun j _ => hv.1 j) (Finset.mem_univ i)).trans hv.2

private theorem HigherHurewicz.isCompact_flatSimplexSet (n : ℕ) : IsCompact (flatSimplexSet n) :=
  CompactIccSpace.isCompact_Icc.of_isClosed_subset (isClosed_flatSimplexSet n)
    (flatSimplexSet_subset_Icc n)

private def HigherHurewicz.flatCoordinateSum_mo1973_5884 (n : ℕ) : (Fin n → ℝ) →L[ℝ] ℝ
    where
  toFun v := ∑ i, v i
  map_add' v w := Finset.sum_add_distrib
  map_smul' a v := by simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum, RingHom.id_apply]
  cont := by fun_prop

private theorem HigherHurewicz.flatCoordinateSum_succ_ne_zero_mo1973_5885 (n : ℕ) :
    flatCoordinateSum_mo1973_5884 (n + 1) ≠ 0 := by
  intro h
  have he := congrArg (fun f : (Fin (n + 1) → ℝ) →L[ℝ] ℝ => f 1) h
  have hn : (n : ℝ) + 1 = 0 := by simpa [flatCoordinateSum_mo1973_5884] using he
  exact (ne_of_gt (Nat.cast_add_one_pos n)) hn

private theorem HigherHurewicz.isOpen_flatSimplexStrict_mo1973_5886 (n : ℕ) :
    IsOpen {v : Fin n → ℝ | (∀ i, 0 < v i) ∧ ∑ i, v i < 1} := by
  have he :
    {v : Fin n → ℝ | (∀ i, 0 < v i) ∧ ∑ i, v i < 1} =
      (⋂ i : Fin n, {v : Fin n → ℝ | 0 < v i}) ∩ {v | ∑ i, v i < 1} := by
    ext v
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter]
  rw [he]
  exact
    (isOpen_iInter_of_finite fun i => isOpen_lt continuous_const (continuous_apply i)).inter
      (isOpen_lt (by fun_prop) continuous_const)

private theorem HigherHurewicz.interior_flatSimplexSet (n : ℕ) :
    interior (flatSimplexSet n) = {v : Fin n → ℝ | (∀ i, 0 < v i) ∧ ∑ i, v i < 1} := by
  apply Set.Subset.antisymm
  · intro v hv
    constructor
    · intro i
      have hi : v ∈ interior ((fun w : Fin n → ℝ => w i) ⁻¹' Set.Ici 0) :=
        interior_mono (s := flatSimplexSet n) (fun w hw => hw.1 i) hv
      have h := (isOpenMap_eval i).interior_preimage_subset_preimage_interior hi
      simpa only [Set.mem_preimage, interior_Ici, Set.mem_Ioi] using h
    · cases n with
      | zero => simp
      | succ
        n =>
        have hs : v ∈ interior (flatCoordinateSum_mo1973_5884 (n + 1) ⁻¹' Set.Iic 1) :=
          interior_mono (s := flatSimplexSet (n + 1)) (fun w hw => hw.2) hv
        have h :=
          ((flatCoordinateSum_mo1973_5884 (n + 1)).isOpenMap_of_ne_zero
                (flatCoordinateSum_succ_ne_zero_mo1973_5885
                  n)).interior_preimage_subset_preimage_interior
            hs
        simpa only [Set.mem_preimage, interior_Iic, Set.mem_Iio, flatCoordinateSum_mo1973_5884,
          ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk] using h
  · exact
      (isOpen_flatSimplexStrict_mo1973_5886 n).subset_interior_iff.mpr
        (fun _ hv => ⟨fun i => (hv.1 i).le, hv.2.le⟩)

private theorem HigherHurewicz.interior_flatSimplexSet_nonempty (n : ℕ) :
    (interior (flatSimplexSet n)).Nonempty := by
  rw [interior_flatSimplexSet]
  have hn : 0 < (n : ℝ) + 1 := Nat.cast_add_one_pos n
  refine ⟨fun _ => 1 / ((n : ℝ) + 1), fun _ => one_div_pos.mpr hn, ?_⟩
  simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    mul_one_div] using (div_lt_one hn).mpr (lt_add_one (n : ℝ))

private theorem HigherHurewicz.simplexFlatHomeomorph_mem_interior_iff (n : ℕ)
    (s : FirstHurewicz.Simplex n) :
    (simplexFlatHomeomorph n s).val ∈ interior (flatSimplexSet n) ↔ ∀ i, 0 < s i := by
  rw [interior_flatSimplexSet]
  change ((∀ i : Fin n, 0 < s i.succ) ∧ ∑ i : Fin n, s i.succ < 1) ↔ _
  have hs := SimplexSet.sum_eq_one s
  rw [Fin.sum_univ_succ] at hs
  constructor
  · rintro ⟨hpos, hsum⟩ i
    refine Fin.cases ?_ (fun j => hpos j) i
    linarith
  · intro hpos
    exact ⟨fun i => hpos i.succ, by linarith [hpos 0]⟩

private theorem HigherHurewicz.simplexFlatHomeomorph_mem_frontier_iff (n : ℕ)
    (s : FirstHurewicz.Simplex n) :
    (simplexFlatHomeomorph n s).val ∈ frontier (flatSimplexSet n) ↔
      s ∈ SecondHurewicz.SimplyConnected.simplexBoundary n := by
  rw [frontier, (isClosed_flatSimplexSet n).closure_eq]
  change (_ ∧ _) ↔ ∃ i : Fin (n + 1), s i = 0
  rw [simplexFlatHomeomorph_mem_interior_iff]
  constructor
  · rintro ⟨_, hnot⟩
    classical
    push Not at hnot
    obtain ⟨i, hi⟩ := hnot
    exact ⟨i, le_antisymm hi (SimplexSet.zero_le s i)⟩
  · rintro ⟨i, hi⟩
    refine ⟨(simplexFlatHomeomorph n s).property, ?_⟩
    intro hpos
    have := hpos i
    rw [hi] at this
    exact (lt_irrefl 0) this

private theorem HigherHurewicz.exists_ambientSimplexCubeHomeomorph (n : ℕ) :
    ∃ e : (Fin n → ℝ) ≃ₜ (Fin n → ℝ),
      e '' flatSimplexSet n = realCubeSet n ∧
        e '' frontier (flatSimplexSet n) = frontier (realCubeSet n) := by
  obtain ⟨e, _, hclosed, hfrontier⟩ :=
    exists_homeomorph_image_eq (convex_flatSimplexSet n) (interior_flatSimplexSet_nonempty n)
      ((isCompact_flatSimplexSet n).isVonNBounded ℝ) (convex_realCubeSet n)
      (interior_realCubeSet_nonempty n) ((isCompact_realCubeSet n).isVonNBounded ℝ)
  refine ⟨e, ?_, hfrontier⟩
  simpa only [(isClosed_flatSimplexSet n).closure_eq, (isClosed_realCubeSet n).closure_eq] using
    hclosed

private def HigherHurewicz.ambientSimplexCubeHomeomorph (n : ℕ) : (Fin n → ℝ) ≃ₜ (Fin n → ℝ) :=
  Classical.choose (exists_ambientSimplexCubeHomeomorph n)

private theorem HigherHurewicz.ambientSimplexCubeHomeomorph_image (n : ℕ) :
    ambientSimplexCubeHomeomorph n '' flatSimplexSet n = realCubeSet n :=
  (Classical.choose_spec (exists_ambientSimplexCubeHomeomorph n)).1

private theorem HigherHurewicz.ambientSimplexCubeHomeomorph_image_frontier (n : ℕ) :
    ambientSimplexCubeHomeomorph n '' frontier (flatSimplexSet n) = frontier (realCubeSet n) :=
  (Classical.choose_spec (exists_ambientSimplexCubeHomeomorph n)).2

private theorem HigherHurewicz.ambientSimplexCubeHomeomorph_mem_iff (n : ℕ) (v : Fin n → ℝ) :
    v ∈ flatSimplexSet n ↔ ambientSimplexCubeHomeomorph n v ∈ realCubeSet n := by
  constructor
  · intro hv
    rw [← ambientSimplexCubeHomeomorph_image]
    exact ⟨v, hv, rfl⟩
  · intro hv
    rw [← ambientSimplexCubeHomeomorph_image] at hv
    obtain ⟨w, hw, he⟩ := hv
    exact (ambientSimplexCubeHomeomorph n).injective he ▸ hw

private theorem
    HigherHurewicz.ambientSimplexCubeHomeomorph_mem_frontier_iff (n : ℕ) (v : Fin n → ℝ) :
    v ∈ frontier (flatSimplexSet n) ↔
      ambientSimplexCubeHomeomorph n v ∈ frontier (realCubeSet n) := by
  constructor
  · intro hv
    rw [← ambientSimplexCubeHomeomorph_image_frontier]
    exact ⟨v, hv, rfl⟩
  · intro hv
    rw [← ambientSimplexCubeHomeomorph_image_frontier] at hv
    obtain ⟨w, hw, he⟩ := hv
    exact (ambientSimplexCubeHomeomorph n).injective he ▸ hw

private def HigherHurewicz.flatCubeHomeomorph (n : ℕ) : ↥(flatSimplexSet n) ≃ₜ ↥(realCubeSet n) :=
  (ambientSimplexCubeHomeomorph n).subtype (ambientSimplexCubeHomeomorph_mem_iff n)

private def HigherHurewicz.simplexCubeHomeomorph (n : ℕ) :
    FirstHurewicz.Simplex n ≃ₜ (Fin n → (unitInterval)) :=
  (simplexFlatHomeomorph n).trans ((flatCubeHomeomorph n).trans (realCubeHomeomorph n))

private theorem
    HigherHurewicz.simplexCubeHomeomorph_boundary_iff (n : ℕ) (s : FirstHurewicz.Simplex n) :
    simplexCubeHomeomorph n s ∈ Cube.boundary (Fin n) ↔
      s ∈ SecondHurewicz.SimplyConnected.simplexBoundary n := by
  change
    realCubeHomeomorph n (flatCubeHomeomorph n (simplexFlatHomeomorph n s)) ∈
        Cube.boundary (Fin n) ↔
      _
  rw [realCubeHomeomorph_mem_boundary_iff]
  change
    ambientSimplexCubeHomeomorph n (simplexFlatHomeomorph n s).val ∈ frontier (realCubeSet n) ↔ _
  rw [← ambientSimplexCubeHomeomorph_mem_frontier_iff, simplexFlatHomeomorph_mem_frontier_iff]

private theorem HigherHurewicz.simplexCubeHomeomorph_symm_boundary_iff (n : ℕ)
    (u : Fin n → (unitInterval)) :
    (simplexCubeHomeomorph n).symm u ∈ SecondHurewicz.SimplyConnected.simplexBoundary n ↔
      u ∈ Cube.boundary (Fin n) := by
  rw [← simplexCubeHomeomorph_boundary_iff, Homeomorph.apply_symm_apply]

private def
    SecondHurewicz.SimplyConnected.VerticesBased {X : Type} [TopologicalSpace X] (x : X) (n : ℕ)
    (smp : C(FirstHurewicz.Simplex n, X)) : Prop :=
  ∀ i : Fin (n + 1), smp (SimplexSet.vertex (S := ℝ) i) = x

private theorem
    SecondHurewicz.SimplyConnected.VerticesBased.face {X : Type} [TopologicalSpace X] {x : X}
    {n : ℕ} {smp : C(FirstHurewicz.Simplex (n + 1), X)}
    (h : SecondHurewicz.SimplyConnected.VerticesBased x (n + 1) smp) (i : Fin (n + 2)) :
    SecondHurewicz.SimplyConnected.VerticesBased x n (smp.comp (FirstHurewicz.simplexFace n i)) :=
  by
  intro j
  change smp (FirstHurewicz.simplexFace n i (SimplexSet.vertex (S := ℝ) j)) = x
  rw [FirstHurewicz.simplexFace_vertex]
  exact h (i.succAbove j)

@[simp]
private theorem
    SecondHurewicz.SimplyConnected.verticesBased_const {X : Type} [TopologicalSpace X] (x : X)
    (n : ℕ) : VerticesBased x n (ContinuousMap.const (FirstHurewicz.Simplex n) x) := fun _ => rfl

private theorem
    SecondHurewicz.SimplyConnected.verticesBased_zero_iff {X : Type} [TopologicalSpace X]
    {x : X} {smp : C(FirstHurewicz.Simplex 0, X)} :
    VerticesBased x 0 smp ↔ smp = ContinuousMap.const (FirstHurewicz.Simplex 0) x := by
  constructor
  · intro h
    apply ContinuousMap.ext
    intro s
    change smp s = x
    rw [FirstHurewicz.simplexZero_eq_vertex s]
    exact h 0
  · rintro rfl
    exact verticesBased_const x 0

end Submission.Obl.Hurewicz__finiteFirstGroupThroughSix
end
