import Submission.Algebra

open LeanEval.KnotTheory MeasureTheory
open Submission.Helpers Submission.Invariant

namespace Submission.Topology

noncomputable section

private abbrev coord (i : Fin 3) : R3 →L[ℝ] ℝ := EuclideanSpace.proj i

/-- The ruled cone of lines through `a` and points of `c`. -/
def coneMap (c : ℝ → R3) (a q : R3) : R3 :=
  a + coord 1 q • (c (coord 0 q) - a)

theorem cone_hasFDerivAt {c dc : ℝ → R3} (hc : ∀ t, HasDerivAt c (dc t) t)
    (a q : R3) :
    HasFDerivAt
      (fun x : R3 => a + coord 1 x • (c (coord 0 x) - a))
      (0 + (coord 1 q •
          ((ContinuousLinearMap.toSpanSingleton ℝ (dc (coord 0 q))).comp (coord 0) - 0) +
        (coord 1).smulRight (c (coord 0 q) - a))) q := by
  have hcurve := (hc (coord 0 q)).hasFDerivAt.comp q (coord 0).hasFDerivAt
  exact (hasFDerivAt_const a q).add
    ((coord 1).hasFDerivAt.smul (hcurve.sub (hasFDerivAt_const a q)))

theorem cone_differential_det (c dc : ℝ → R3) (a q : R3) :
    (0 + (coord 1 q •
          ((ContinuousLinearMap.toSpanSingleton ℝ (dc (coord 0 q))).comp (coord 0) - 0) +
        (coord 1).smulRight (c (coord 0 q) - a))).det = 0 := by
  rw [ContinuousLinearMap.det, LinearMap.det_eq_zero_iff_ker_ne_bot,
    Submodule.ne_bot_iff]
  refine ⟨r3 0 0 1, ?_, ?_⟩
  · simp [r3]
  · intro h
    have h2 := congrArg (fun p : R3 => p.ofLp 2) h
    norm_num at h2

theorem cone_range_volume_zero {c dc : ℝ → R3}
    (hc : ∀ t, HasDerivAt c (dc t) t) (a : R3) :
    volume (Set.range (coneMap c a)) = 0 := by
  change volume (Set.range (fun x : R3 => a + coord 1 x • (c (coord 0 x) - a))) = 0
  have hzero := addHaar_image_eq_zero_of_det_fderivWithin_eq_zero
    (μ := volume) (s := Set.univ)
    (f := fun x : R3 => a + coord 1 x • (c (coord 0 x) - a))
    (f' := fun q =>
      0 + (coord 1 q •
          ((ContinuousLinearMap.toSpanSingleton ℝ (dc (coord 0 q))).comp (coord 0) - 0) +
        (coord 1).smulRight (c (coord 0 q) - a)))
    (fun q _ => (cone_hasFDerivAt hc a q).hasFDerivWithinAt)
    (fun q _ => cone_differential_det c dc a q)
  simpa only [Set.image_univ] using hzero

theorem exists_outside_two_cones {c dc : ℝ → R3}
    (hc : ∀ t, HasDerivAt c (dc t) t) (a b : R3) :
    ∃ z : R3, z ∉ Set.range (coneMap c a) ∧ z ∉ Set.range (coneMap c b) := by
  have ha := cone_range_volume_zero hc a
  have hb := cone_range_volume_zero hc b
  have hab : volume (Set.range (coneMap c a) ∪ Set.range (coneMap c b)) = 0 :=
    measure_union_null ha hb
  have hne : Set.range (coneMap c a) ∪ Set.range (coneMap c b) ≠ Set.univ := by
    intro h
    rw [h] at hab
    exact (Measure.measure_univ_ne_zero.mpr (NeZero.ne volume)) hab
  rcases Set.nonempty_compl.mpr hne with ⟨z, hz⟩
  simp only [Set.mem_compl_iff] at hz
  exact ⟨z, fun h => hz (Or.inl h), fun h => hz (Or.inr h)⟩

theorem curve_range_subset_cone (c : ℝ → R3) (a : R3) :
    Set.range c ⊆ Set.range (coneMap c a) := by
  rintro p ⟨t, rfl⟩
  refine ⟨r3 t 1 0, ?_⟩
  simp [coneMap, r3]

theorem segment_avoids_curve {c : ℝ → R3} {a z : R3}
    (ha : a ∉ Set.range c) (hz : z ∉ Set.range (coneMap c a))
    (u : Set.Icc (0 : ℝ) 1) : Path.segment a z u ∉ Set.range c := by
  rintro ⟨t, ht⟩
  by_cases hu : (u : ℝ) = 0
  · apply ha
    refine ⟨t, ?_⟩
    rw [ht, Path.segment_apply, AffineMap.lineMap_apply, hu]
    simp
  · apply hz
    refine ⟨r3 t (u : ℝ)⁻¹ 0, ?_⟩
    rw [show coneMap c a (r3 t (u : ℝ)⁻¹ 0) =
      a + (u : ℝ)⁻¹ • (c t - a) by simp [coneMap, r3]]
    rw [ht, Path.segment_apply, AffineMap.lineMap_apply]
    simp [smul_smul, hu]

def segmentInComplement {c : ℝ → R3} {a z : R3}
    (ha : a ∉ Set.range c) (hz : z ∉ Set.range (coneMap c a)) :
    Path (⟨a, ha⟩ : {p : R3 // p ∉ Set.range c})
      (⟨z, fun h => hz (curve_range_subset_cone c a h)⟩ :
        {p : R3 // p ∉ Set.range c}) where
  toFun u := ⟨Path.segment a z u, segment_avoids_curve ha hz u⟩
  continuous_toFun := Continuous.subtype_mk (Path.segment a z).continuous _
  source' := by
    apply Subtype.ext
    exact (Path.segment a z).source
  target' := by
    apply Subtype.ext
    exact (Path.segment a z).target

theorem complement_pathConnected {c dc : ℝ → R3}
    (hc : ∀ t, HasDerivAt c (dc t) t) :
    PathConnectedSpace {p : R3 // p ∉ Set.range c} := by
  let z0 := Classical.choose (exists_outside_two_cones hc 0 0)
  have hz0 := Classical.choose_spec (exists_outside_two_cones hc 0 0)
  have hzcurve : z0 ∉ Set.range c := fun h => hz0.1 (curve_range_subset_cone c 0 h)
  refine ⟨⟨⟨z0, hzcurve⟩⟩, ?_⟩
  intro a b
  rcases exists_outside_two_cones hc a b with ⟨z, hza, hzb⟩
  have hzc : z ∉ Set.range c := fun h => hza (curve_range_subset_cone c a h)
  let az : Path a ⟨z, hzc⟩ := segmentInComplement a.property hza
  let bz : Path b ⟨z, hzc⟩ := segmentInComplement b.property hzb
  exact ⟨az.trans bz.symm⟩

noncomputable instance roundKnotComplementPathConnected :
    PathConnectedSpace (KnotComplement roundKnot) := by
  exact complement_pathConnected roundCurve_hasDerivAt

noncomputable instance torusKnotComplementPathConnected :
    PathConnectedSpace (KnotComplement torusKnot) := by
  exact complement_pathConnected torusCurve_hasDerivAt

theorem repCount_basepoint_independent (K : Knot) [PathConnectedSpace (KnotComplement K)]
    (x y : KnotComplement K) : repCount K x = repCount K y := by
  exact repCount_eq_of_mulEquiv
    (FundamentalGroup.fundamentalGroupMulEquivOfPathConnected x y)

end

end Submission.Topology
