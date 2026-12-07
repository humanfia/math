-- Adapted from o088, Piccirillo__plApproximationOnOpenSet/Interpolation.lean.
-- From this LOT tree, o061/x0175, Interpolation.lean at d928aaa.
import Submission.Lib.PolyhedralPairs

namespace Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage

open Set Filter Geometry LeanEval.KnotTheory
open scoped Topology NNReal

/-- A common Lipschitz bound on a finite closed cover of Euclidean space
holds globally. Along a line segment the estimate propagates to the right
at each point because only pieces containing that point occur nearby. -/
theorem lipschitz_of_finite_closed_cover {ι E : Type*} [Finite ι] [PseudoMetricSpace E]
    (C : ι → Set R3) (hc : ∀ i, IsClosed (C i)) (hcovers : ∀ x, ∃ i, x ∈ C i)
    {f : R3 → E} {k : ℝ≥0} (hf : ∀ i, LipschitzOnWith k f (C i)) : LipschitzWith k f := by
  have hcontinu : Continuous f := (locallyFinite_of_finite C).continuous
    (iUnion_eq_univ_iff.mpr hcovers) hc (fun i => (hf i).continuousOn)
  have hpt (x : R3) : ∀ᶠ y in 𝓝 x, dist (f y) (f x) ≤ k * dist y x := by
    have h (i : ι) : ∀ᶠ y in 𝓝 x, y ∈ C i → x ∈ C i := by
      by_cases hx : x ∈ C i
      · exact Eventually.of_forall fun _ _ => hx
      · filter_upwards [(hc i).isOpen_compl.mem_nhds hx] with y hy
        exact fun h => (hy h).elim
    filter_upwards [eventually_all.mpr h] with y hy
    obtain ⟨i, hi⟩ := hcovers y
    exact (hf i).dist_le_mul y hi x (hy i hi)
  refine LipschitzWith.of_dist_le_mul fun y x => ?_
  let l : ℝ →ᵃ[ℝ] R3 := AffineMap.lineMap x y
  have hl := l.continuous_of_finiteDimensional
  let S := {t : ℝ | dist (f (l t)) (f x) ≤ k * t * dist y x}
  have hS : IsClosed S := isClosed_le ((hcontinu.comp hl).dist continuous_const) (by fun_prop)
  have hz : 0 ∈ S := by simp [S, l]
  have hI := (hS.inter isClosed_Icc).Icc_subset_of_forall_mem_nhdsWithin (b := 1) hz (by
    intro t ht
    have hloc := (hl.continuousAt.tendsto.eventually (hpt (l t))).filter_mono
      (nhdsWithin_le_nhds (s := Ioi t))
    filter_upwards [hloc, self_mem_nhdsWithin] with u hu hut
    have hdist : dist (l u) (l t) = (u - t) * dist y x := by
      rw [dist_lineMap_lineMap, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (le_of_lt hut)), dist_comm x y]
    rw [hdist] at hu
    exact (dist_triangle _ (f (l t)) _).trans <| (add_le_add hu ht.1).trans_eq (by ring))
  simpa [S, l] using hI (right_mem_Icc.mpr (zero_le_one : (0 : ℝ) ≤ 1))

/-- On a simplex, the nodal basis function for p takes value one at p and
zero at every other vertex. Extend its formula to the ambient space. -/
private theorem nodal_formula (s : Finset R3) (hs : AffineIndependent ℝ ((↑) : s → R3)) (p : R3) :
    ∃ A : R3 →ᵃ[ℝ] ℝ, ∀ q ∈ s, A q = if p = q then 1 else 0 := by
  classical
  by_cases hp : p ∈ s
  · obtain ⟨t, ht, hind, hspan⟩ := exists_subset_affineIndependent_affineSpan_eq_top hs
    let b : AffineBasis t ℝ R3 := ⟨Subtype.val, hind, by rwa [Subtype.range_coe]⟩
    refine ⟨b.coord ⟨p, ht hp⟩, fun q hq => ?_⟩
    change b.coord ⟨p, ht hp⟩ (b ⟨q, ht hq⟩) = _
    rw [b.coord_apply]
    simp
  · exact ⟨AffineMap.const ℝ R3 0, fun q hq => by
      have hn : p ≠ q := fun he => hp (he ▸ hq)
      simp [hn]⟩

/-- A nodal function at an interior vertex of a finite triangulated region
extends by zero across the entire outer boundary, with a Lipschitz bound
depending only on the mesh and the vertex. -/
theorem nodal_extension (K B : SimplicialComplex ℝ R3) (hK : K.faces.Finite)
    (hBK : B ≤ K) (hB : B.space = frontier K.space) (p : R3) (hp : p ∈ interior K.space) :
    ∃ (w : R3 → ℝ) (c : ℝ≥0), LipschitzWith c w ∧
      (∀ x ∉ interior K.space, w x = 0) ∧ ∀ s ∈ K.faces,
        ∃ A : R3 →ᵃ[ℝ] ℝ, EqOn w A (convexHull ℝ (s : Set R3)) ∧
          ∀ q ∈ s, A q = if p = q then 1 else 0 := by
  classical
  let := hK.to_subtype
  choose A hA using fun s : K.faces => nodal_formula s.val (K.indep s.2) p
  have hI (s t : K.faces) {x : R3}
      (hs : x ∈ convexHull ℝ (s.val : Set R3)) (ht : x ∈ convexHull ℝ (t.val : Set R3)) :
      A s x = A t x := by
    have he : EqOn (A s) (A t) ((s.val : Set R3) ∩ (t.val : Set R3)) :=
      fun q hq => (hA s q hq.1).trans (hA t q hq.2).symm
    exact AffineMap.eqOn_affineSpan he (convexHull_subset_affineSpan _
      (K.inter_subset_convexHull s.2 t.2 ⟨hs, ht⟩))
  have hchoose (x : R3) (hx : x ∈ K.space) : ∃ s : K.faces, x ∈ convexHull ℝ (s.val : Set R3) := by
    obtain ⟨s, hs, h⟩ := SimplicialComplex.mem_space_iff.mp hx
    exact ⟨⟨s, hs⟩, h⟩
  let w (x : R3) := if hx : x ∈ K.space then A (hchoose x hx).choose x else 0
  have hw (s : K.faces) : EqOn w (A s) (convexHull ℝ (s.val : Set R3)) := by
    intro x hx
    have hxK := K.convexHull_subset_space s.2 hx
    simp only [w, dite_eq_left hxK]
    exact hI _ s (hchoose x hxK).choose_spec hx
  have hzero (x : R3) (hx : x ∉ interior K.space) : w x = 0 := by
    by_cases hxK : x ∈ K.space
    · have hxB : x ∈ B.space := hB.symm ▸ ⟨subset_closure hxK, hx⟩
      obtain ⟨t, ht, hxt⟩ := SimplicialComplex.mem_space_iff.mp hxB
      let s : K.faces := ⟨t, hBK ht⟩
      have he : EqOn (A s) (AffineMap.const ℝ R3 (0 : ℝ)) (t : Set R3) := by
        intro q hq
        have hqB := B.subset_space ht hq
        rw [hB] at hqB
        have hn : p ≠ q := fun he => hqB.2 (he ▸ hp)
        change A s q = 0
        rw [hA s q hq, ite_eq_right hn]
      exact (hw s hxt).trans (AffineMap.eqOn_affineSpan he (convexHull_subset_affineSpan _ hxt))
    · simp [w, hxK]
  let C : Option K.faces → Set R3
    | none => (interior K.space)ᶜ
    | some s => convexHull ℝ (s.val : Set R3)
  have hc (i) : IsClosed (C i) := by
    cases i with
    | none => exact isOpen_interior.isClosed_compl
    | some s => exact (s.val.finite_toSet.isCompact_convexHull ℝ).isClosed
  have hcov (x : R3) : ∃ i, x ∈ C i := by
    by_cases hx : x ∈ interior K.space
    · obtain ⟨s, hs⟩ := hchoose x (interior_subset hx)
      exact ⟨some s, hs⟩
    · exact ⟨none, hx⟩
  have hl (i) : ∃ k : ℝ≥0, LipschitzOnWith k w (C i) := by
    cases i with
    | none => exact ⟨0, LipschitzOnWith.of_dist_le_mul fun x hx y hy => by
        simp [hzero x hx, hzero y hy]⟩
    | some s =>
      obtain ⟨k, hk⟩ := (A s).lipschitzWith_of_finiteDimensional
      exact ⟨k, LipschitzOnWith.of_dist_le_mul fun x hx y hy => by
        rw [hw s hx, hw s hy]; exact hk.dist_le_mul x y⟩
  choose k hk using hl
  obtain ⟨c, hmax⟩ := (finite_range k).bddAbove
  exact ⟨w, c, lipschitz_of_finite_closed_cover C hc hcov
    (fun i => (hk i).weaken (hmax (mem_range_self i))), hzero,
    fun s hs => ⟨A ⟨s, hs⟩, hw ⟨s, hs⟩, hA ⟨s, hs⟩⟩⟩

end Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage
