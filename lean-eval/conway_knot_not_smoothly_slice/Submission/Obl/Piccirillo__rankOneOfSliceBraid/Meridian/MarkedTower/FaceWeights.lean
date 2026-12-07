-- Adapted from this LOT tree, o156/dad7e10, Submission/Obl/Piccirillo__plDiskSpanningTetrahedronMeridian/MarkedTower/FaceWeights.lean.
-- Adapted from o150/x0392 at 715ed45, FaceWeights.lean.
import Mathlib
import ChallengeDeps

open Set Function LeanEval.KnotTheory

namespace Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.DoublePoints

private theorem zero_off_span {ι : Type*} (b : AffineBasis ι ℝ R3) {S : Set R3}
    (sub : S ⊆ range b) {i : ι} (hi : b i ∉ S) {x : R3} (hx : x ∈ affineSpan ℝ S) :
    b.coord i x = 0 := by
  apply AffineMap.eqOn_affineSpan (g := AffineMap.const ℝ R3 (0:ℝ)) _ hx
  intro y hy
  obtain ⟨j,rfl⟩ := sub hy
  exact b.coord_apply_ne (fun eq => hi (eq ▸ hy))

private theorem basis_subface {ι : Type*} [Fintype ι] (b : AffineBasis ι ℝ R3)
    {S : Set R3} (sub : S ⊆ range b) (x : R3) :
    x ∈ convexHull ℝ S ↔ (∀ i, 0 ≤ b.coord i x) ∧ (∀ i, b i ∉ S → b.coord i x = 0) := by
  classical
  constructor
  · intro hx
    have pos := convexHull_mono (𝕜 := ℝ) sub hx
    rw [b.convexHull_eq_nonneg_coord] at pos
    exact ⟨pos,
      fun _ h => zero_off_span b sub h (convexHull_subset_affineSpan _ hx)⟩
  · rintro ⟨pos,zero⟩
    let J := Finset.univ.filter (fun i => b i ∈ S)
    have off (i) (hi : i ∉ J) : b.coord i x = 0 := zero i (fun h => hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩))
    have sum : ∑ i ∈ J, b.coord i x = 1 :=
      (Finset.sum_subset J.subset_univ (fun i _ hi => off i hi)).trans (b.sum_coord_apply_eq_one x)
    have val : ∑ i ∈ J, b.coord i x • b i = x :=
      (Finset.sum_subset J.subset_univ (fun i _ hi => by rw [off i hi,zero_smul])).trans
        (b.linear_combination_coord_eq_self x)
    rw [← val]
    exact (convex_convexHull ℝ S).sum_mem (fun i _ => pos i) sum
      (fun i hi => subset_convexHull ℝ S (Finset.mem_filter.mp hi).2)

/-- On the affine span of a simplex, a nonnegative weight at each vertex specifies the
closed simplex; vanishing weights specify each of its closed subfaces. The forms are
defined on the whole physical space. -/
theorem simplex_face_weights (p : R3 → R3) (s : Finset R3)
    (ind : AffineIndependent ℝ (fun i : s => p i)) :
    ∃ B : s → R3 →ᵃ[ℝ] ℝ, ∀ x ∈ affineSpan ℝ (p '' (s : Set R3)), ∀ u : Finset R3, u ⊆ s →
      (x ∈ convexHull ℝ (p '' (u : Set R3)) ↔
        (∀ i : s, 0 ≤ B i x) ∧ ∀ i : s, i.val ∉ u → B i x = 0) := by
  classical
  let q (i : s) := p i
  obtain ⟨T,sub,ti,full⟩ := exists_subset_affineIndependent_affineSpan_eq_top ind.range
  let b : AffineBasis T ℝ R3 := ⟨Subtype.val,ti,by rwa [Subtype.range_coe]⟩
  let := b.finite
  let := Fintype.ofFinite T
  let j (i : s) : T := ⟨q i,sub ⟨i,rfl⟩⟩
  have cov : p '' (s : Set R3) ⊆ range b := by
    rintro _ ⟨i,hi,rfl⟩
    exact ⟨j ⟨i,hi⟩,rfl⟩
  refine ⟨fun i => b.coord (j i),?_⟩
  intro x hx u us
  have covu : p '' (u : Set R3) ⊆ range b := (image_mono (show (u : Set R3) ⊆ s from us)).trans cov
  rw [basis_subface b covu]
  constructor
  · rintro ⟨pos,zero⟩
    refine ⟨fun i => pos (j i),fun i hi => zero (j i) ?_⟩
    rintro ⟨v,hv,eq⟩
    have vi : (⟨v,us hv⟩ : s) = i := ind.injective eq
    exact hi ((congrArg Subtype.val vi) ▸ hv)
  · rintro ⟨pos,zero⟩
    have localize (k : T) : (∃ i : s, j i = k) ∨ b.coord k x = 0 := by
      by_cases h : b k ∈ p '' (s : Set R3)
      · obtain ⟨v,hv,eq⟩ := h
        exact Or.inl ⟨⟨v,hv⟩,Subtype.ext eq⟩
      · exact Or.inr (zero_off_span b cov h hx)
    refine ⟨fun k => ?_,fun k hk => ?_⟩
    · rcases localize k with ⟨i,rfl⟩ | h
      · exact pos i
      · exact h.ge
    · rcases localize k with ⟨i,rfl⟩ | h
      · exact zero i (fun h => hk (mem_image_of_mem p h))
      · exact h

end Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.DoublePoints
