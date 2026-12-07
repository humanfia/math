import Mathlib
import Submission.Lib.HS304Averaging

/-!
Adapted from: here:o028

# Close sphere pairs

The projection homotopy for the compact test used in Proposition 6.6 of the
supplied paper. Nonnegative inner product makes the normalized midpoint
simultaneously close to both endpoints.
-/

namespace Submission.Lib.HS304TestTopology

open scoped RealInnerProductSpace

/-- Sphere maps with pointwise nonnegative inner product are homotopic. -/
theorem sphere_homotopic_of_nonneg_inner {X E : Type*} [TopologicalSpace X]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (f g : C(X, Metric.sphere (0 : E) 1))
    (hfg : ∀ x : X, 0 ≤ inner ℝ (f x : E) (g x : E)) : f.Homotopic g := by
  let v : C(X, E) :=
    ⟨fun x => (1 / 2 : ℝ) • ((f x : E) + (g x : E)), by fun_prop⟩
  have hnorm (x : X) : ‖(f x : E) - (g x : E)‖ < 2 := by
    have hsq := norm_sub_sq_real (f x : E) (g x : E)
    have hf : ‖(f x : E)‖ = 1 := mem_sphere_zero_iff_norm.mp (f x).property
    have hg : ‖(g x : E)‖ = 1 := mem_sphere_zero_iff_norm.mp (g x).property
    rw [hf, hg] at hsq
    nlinarith [hfg x, norm_nonneg ((f x : E) - (g x : E))]
  have hclosef (x : X) : ‖v x - (f x : E)‖ < 1 := by
    have heq : v x - (f x : E) = (1 / 2 : ℝ) • ((g x : E) - (f x : E)) := by
      dsimp [v]
      module
    rw [heq, norm_smul, Real.norm_of_nonneg (by norm_num), norm_sub_rev]
    linarith [hnorm x]
  have hcloseg (x : X) : ‖v x - (g x : E)‖ < 1 := by
    have heq : v x - (g x : E) = (1 / 2 : ℝ) • ((f x : E) - (g x : E)) := by
      dsimp [v]
      module
    rw [heq, norm_smul, Real.norm_of_nonneg (by norm_num)]
    linarith [hnorm x]
  have hv (x : X) : v x ≠ 0 := by
    intro hz
    have h := hclosef x
    rw [hz, zero_sub, norm_neg, mem_sphere_zero_iff_norm.mp (f x).property] at h
    exact lt_irrefl _ h
  have hf := Submission.Lib.HS304Averaging.normalizeMap_homotopyRel f v hclosef hv
    ∅ (by simp)
  have hg := Submission.Lib.HS304Averaging.normalizeMap_homotopyRel g v hcloseg hv
    ∅ (by simp)
  exact (ContinuousMap.HomotopicRel.homotopic hf).trans
    (ContinuousMap.HomotopicRel.homotopic hg).symm

/-- Pairs of sphere points in a common closed hemisphere. -/
def ClosePair (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] :=
  {xy : Metric.sphere (0 : E) 1 × Metric.sphere (0 : E) 1 |
    0 ≤ inner ℝ (xy.1 : E) (xy.2 : E)}

/-- The first projection from the close-pair test. -/
def closePairFst {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] :
    C(ClosePair E, Metric.sphere (0 : E) 1) :=
  ⟨fun z => z.1.1, continuous_fst.comp continuous_subtype_val⟩

/-- The second projection from the close-pair test. -/
def closePairSnd {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] :
    C(ClosePair E, Metric.sphere (0 : E) 1) :=
  ⟨fun z => z.1.2, continuous_snd.comp continuous_subtype_val⟩

/-- The two projections used to compare close stages of a sphere homotopy
are themselves homotopic. -/
theorem closePair_projections_homotopic {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] :
    (closePairFst (E := E)).Homotopic closePairSnd :=
  sphere_homotopic_of_nonneg_inner closePairFst closePairSnd (fun z => z.property)

/-- In finite dimension, the close-pair test is compact. -/
theorem closePair_isCompact {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] :
    IsCompact {xy : Metric.sphere (0 : E) 1 × Metric.sphere (0 : E) 1 |
      0 ≤ inner ℝ (xy.1 : E) (xy.2 : E)} := by
  apply IsClosed.isCompact
  exact isClosed_le continuous_const
    ((continuous_subtype_val.comp continuous_fst).inner
      (continuous_subtype_val.comp continuous_snd))

/-- The equally spaced subdivision of the unit interval into `n+1` pieces. -/
noncomputable def intervalGrid (n : ℕ) (i : Fin (n + 2)) : unitInterval :=
  ⟨(i.val : ℝ) / (n + 1 : ℝ), by
    constructor
    · positivity
    · apply (div_le_one (by positivity : (0 : ℝ) < n + 1)).mpr
      exact_mod_cast (show i.val ≤ n + 1 by omega)⟩

/-- Consecutive subdivision points are separated by exactly one mesh. -/
theorem intervalGrid_step (n : ℕ) (i : Fin (n + 1)) :
    dist (intervalGrid n i.castSucc) (intervalGrid n i.succ) =
      1 / (n + 1 : ℝ) := by
  rw [Subtype.dist_eq, Real.dist_eq]
  change |(i.val : ℝ) / (n + 1 : ℝ) - ((i.val + 1 : ℕ) : ℝ) / (n + 1 : ℝ)| = _
  rw [Nat.cast_add, Nat.cast_one, ← sub_div]
  have h : (i.val : ℝ) - (i.val + 1 : ℝ) = -1 := by ring
  rw [h, neg_div, abs_neg, abs_of_pos (by positivity)]

/-- Uniformly subdivide a compact-source homotopy with any prescribed
positive bound on the distance between consecutive stages. -/
theorem exists_uniform_subdivision {Y Z : Type*} [TopologicalSpace Y]
    [CompactSpace Y] [PseudoMetricSpace Z] (H : C(unitInterval × Y, Z))
    (ε : ℝ) (hε : 0 < ε) :
    ∃ (N : ℕ) (_hN : 0 < N) (s : Fin (N + 1) → unitInterval),
      s 0 = 0 ∧ s (Fin.last N) = 1 ∧
      ∀ (i : Fin N) (y : Y), dist (H (s i.castSucc, y)) (H (s i.succ, y)) < ε := by
  obtain ⟨δ, hδ, hclose⟩ := H.curry.uniform_continuity ε hε
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hδ
  refine ⟨n + 1, by omega, intervalGrid n, ?_, ?_, ?_⟩
  · apply Subtype.ext
    simp [intervalGrid]
  · apply Subtype.ext
    simp [intervalGrid, Nat.cast_add, Nat.cast_one, show (n : ℝ) + 1 ≠ 0 by positivity]
  · intro i y
    have hdist := hclose (x := intervalGrid n i.castSucc) (y := intervalGrid n i.succ)
      (by rw [intervalGrid_step]; exact hn)
    exact (ContinuousMap.dist_apply_le_dist y).trans_lt hdist

/-- A sphere-valued homotopy on a compact space has a finite subdivision
whose consecutive stages factor through the close-pair test. -/
theorem exists_finite_close_subdivision {Y E : Type*} [TopologicalSpace Y]
    [CompactSpace Y] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (H : C(unitInterval × Y, Metric.sphere (0 : E) 1)) :
    ∃ (N : ℕ) (_hN : 0 < N) (s : Fin (N + 1) → unitInterval),
      s 0 = 0 ∧ s (Fin.last N) = 1 ∧
      ∀ (i : Fin N) (y : Y),
        0 ≤ inner ℝ (H (s i.castSucc, y) : E) (H (s i.succ, y) : E) := by
  obtain ⟨N, hN, s, hs0, hs1, hsclose⟩ := exists_uniform_subdivision H 1 zero_lt_one
  refine ⟨N, hN, s, hs0, hs1, ?_⟩
  intro i y
  have hpoint := hsclose i y
  rw [Subtype.dist_eq, dist_eq_norm] at hpoint
  have hsq := norm_sub_sq_real (H (s i.castSucc, y) : E) (H (s i.succ, y) : E)
  have hnorm (t : unitInterval) : ‖(H (t, y) : E)‖ = 1 :=
    mem_sphere_zero_iff_norm.mp (H (t, y)).property
  rw [hnorm, hnorm] at hsq
  nlinarith [norm_nonneg ((H (s i.castSucc, y) : E) - (H (s i.succ, y) : E))]

/-- To establish homotopy invariance of a sphere-test invariant, it suffices
to compare its values on the two projections of every close-pair test. -/
theorem homotopy_invariant_of_close_pairs {Y E A : Type*} [TopologicalSpace Y]
    [CompactSpace Y] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (v : C(Y, Metric.sphere (0 : E) 1) → A)
    (hclose : ∀ h : C(Y, ClosePair E), v (closePairFst.comp h) = v (closePairSnd.comp h))
    {f g : C(Y, Metric.sphere (0 : E) 1)} (hfg : f.Homotopic g) : v f = v g := by
  obtain ⟨H⟩ := hfg
  obtain ⟨N, hN, s, hs0, hs1, hsclose⟩ :=
    exists_finite_close_subdivision H.toContinuousMap
  let stage (i : Fin (N + 1)) : C(Y, Metric.sphere (0 : E) 1) := H.curry (s i)
  have hstep (i : Fin N) : v (stage i.castSucc) = v (stage i.succ) := by
    let pair : C(Y, ClosePair E) :=
      ⟨fun y => ⟨(stage i.castSucc y, stage i.succ y), hsclose i y⟩,
        (ContinuousMap.continuous (stage i.castSucc)).prodMk
          (ContinuousMap.continuous (stage i.succ)) |>.subtype_mk _⟩
    exact hclose pair
  have hall (i : Fin (N + 1)) : v (stage 0) = v (stage i) := by
    induction i using Fin.induction with
    | zero => rfl
    | succ i hi => exact hi.trans (hstep i)
  simpa only [stage, hs0, hs1, ContinuousMap.Homotopy.curry_zero,
    ContinuousMap.Homotopy.curry_one] using hall (Fin.last N)

end Submission.Lib.HS304TestTopology
