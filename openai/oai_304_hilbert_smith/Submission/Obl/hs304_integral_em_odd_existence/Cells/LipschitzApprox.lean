import Mathlib

/-!
# Lipschitz approximation and Hausdorff dimension

This file collects metric facts for general position arguments: a continuous map from a compact
metric space into `EuclideanSpace ℝ (Fin m)` is uniformly close to a Lipschitz map, and a
Lipschitz map from a space of Hausdorff dimension `< m` misses a point of every nonempty open
subset of `EuclideanSpace ℝ (Fin m)`.

## Main results

* `exists_lipschitz_approx`: Lipschitz maps are uniformly dense among the continuous maps from a
  compact metric space to `EuclideanSpace ℝ (Fin m)`. The proof applies the Stone–Weierstrass
  theorem to the subalgebra `lipschitzSubalgebra P` of Lipschitz functions in `C(P, ℝ)`,
  coordinatewise.
* `exists_mem_open_not_mem_range`: if `dimH P < m`, the range of a Lipschitz map
  `P → EuclideanSpace ℝ (Fin m)` misses a point of every nonempty open set.
* `dimH_univ_cube_le`, `dimH_univ_interval_prod_cube_le`: the cubes `I^d` and `I × I^d` (with
  their sup metrics) have Hausdorff dimension at most `d` and `d + 1`.
-/

namespace Submission.Obl.hs304_integral_em_odd_existence

open Set

/-! ### Lipschitz functions on a compact metric space form a subalgebra -/

/-- The product of two bounded Lipschitz real functions is Lipschitz. -/
theorem lipschitzWith_mul_of_abs_le {α : Type*} [PseudoMetricSpace α] {f g : α → ℝ}
    {Kf Kg Mf Mg : NNReal} (hf : LipschitzWith Kf f) (hg : LipschitzWith Kg g)
    (hMf : ∀ x, |f x| ≤ Mf) (hMg : ∀ x, |g x| ≤ Mg) :
    LipschitzWith (Mf * Kg + Kf * Mg) fun x => f x * g x := by
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  have hfxy : |f x - f y| ≤ Kf * dist x y := by
    simpa only [Real.dist_eq] using hf.dist_le_mul x y
  have hgxy : |g x - g y| ≤ Kg * dist x y := by
    simpa only [Real.dist_eq] using hg.dist_le_mul x y
  have hfx := hMf x
  have hgy := hMg y
  rw [Real.dist_eq]
  calc |f x * g x - f y * g y| = |f x * (g x - g y) + (f x - f y) * g y| := by
        congr 1; ring
    _ ≤ |f x| * |g x - g y| + |f x - f y| * |g y| := by
        rw [← abs_mul, ← abs_mul]; exact abs_add_le _ _
    _ ≤ Mf * (Kg * dist x y) + Kf * dist x y * Mg := by gcongr
    _ = ↑(Mf * Kg + Kf * Mg) * dist x y := by push_cast; ring

section LipschitzSubalgebra

variable (P : Type*) [MetricSpace P] [CompactSpace P]

/-- The subalgebra of `C(P, ℝ)` made of the Lipschitz functions, for a compact metric space `P`.
Compactness makes these functions bounded, so that the subalgebra is closed under
multiplication. -/
def lipschitzSubalgebra : Subalgebra ℝ C(P, ℝ) where
  carrier := {f | ∃ K, LipschitzWith K f}
  mul_mem' := by
    rintro f g ⟨Kf, hf⟩ ⟨Kg, hg⟩
    refine ⟨‖f‖₊ * Kg + Kf * ‖g‖₊, ?_⟩
    rw [ContinuousMap.coe_mul]
    exact lipschitzWith_mul_of_abs_le hf hg (fun x => by simpa using f.norm_coe_le_norm x)
      (fun x => by simpa using g.norm_coe_le_norm x)
  add_mem' := by
    rintro f g ⟨Kf, hf⟩ ⟨Kg, hg⟩
    exact ⟨Kf + Kg, hf.add hg⟩
  algebraMap_mem' r := ⟨0, LipschitzWith.of_dist_le_mul fun x y => by simp⟩

variable {P} in
theorem mem_lipschitzSubalgebra {f : C(P, ℝ)} :
    f ∈ lipschitzSubalgebra P ↔ ∃ K, LipschitzWith K f :=
  Iff.rfl

/-- The Lipschitz functions separate the points of a metric space: `fun z => dist z y` takes
different values at `x` and `y` when `x ≠ y`. -/
theorem lipschitzSubalgebra_separatesPoints : (lipschitzSubalgebra P).SeparatesPoints := by
  intro x y hxy
  let g : C(P, ℝ) := ⟨fun z => dist z y, by fun_prop⟩
  exact ⟨g, ⟨g, mem_lipschitzSubalgebra.2 ⟨1, LipschitzWith.dist_left y⟩, rfl⟩, by simpa [g]⟩

/-! ### Lipschitz approximation -/

variable {P}

/-- Lipschitz functions are uniformly dense in `C(P, ℝ)` for a compact metric space `P`
(Stone–Weierstrass). -/
theorem exists_lipschitz_approx_real (f : C(P, ℝ)) {ε : ℝ} (hε : 0 < ε) :
    ∃ (K : NNReal) (g : P → ℝ), LipschitzWith K g ∧ ∀ p, dist (g p) (f p) < ε := by
  obtain ⟨g, hg⟩ := ContinuousMap.exists_mem_subalgebra_near_continuous_of_separatesPoints
    (lipschitzSubalgebra P) (lipschitzSubalgebra_separatesPoints P) f f.continuous ε hε
  obtain ⟨K, hK⟩ := mem_lipschitzSubalgebra.1 g.2
  exact ⟨K, g, hK, fun p => by simpa only [dist_eq_norm] using hg p⟩

/-- Lipschitz maps are uniformly dense among the continuous maps from a compact metric space to
a finite product of copies of `ℝ` (with the sup metric). -/
theorem exists_lipschitz_approx_pi {ι : Type*} [Fintype ι] (f : C(P, ι → ℝ)) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ (K : NNReal) (g : P → ι → ℝ), LipschitzWith K g ∧ ∀ p, dist (g p) (f p) < ε := by
  -- approximate each coordinate, then bound the Lipschitz constants by their sum
  have key : ∀ i, ∃ (K : NNReal) (g : P → ℝ), LipschitzWith K g ∧
      ∀ p, dist (g p) (f p i) < ε := fun i =>
    exists_lipschitz_approx_real ⟨fun p => f p i, (continuous_apply i).comp f.continuous⟩ hε
  choose K g hK hg using key
  refine ⟨∑ i, K i, fun p i => g i p, LipschitzWith.of_dist_le_mul fun x y => ?_,
    fun p => (dist_pi_lt_iff hε).2 fun i => hg i p⟩
  refine (dist_pi_le_iff (by positivity)).2 fun i => ?_
  have hKi : K i ≤ ∑ j, K j := Finset.single_le_sum (fun j _ => zero_le) (Finset.mem_univ i)
  calc dist (g i x) (g i y) ≤ K i * dist x y := (hK i).dist_le_mul x y
    _ ≤ ↑(∑ j, K j) * dist x y := by gcongr

end LipschitzSubalgebra

/-- Lipschitz maps are uniformly dense among continuous maps from a compact metric space. -/
theorem exists_lipschitz_approx {P : Type*} [MetricSpace P] [CompactSpace P] {m : ℕ}
    (h : C(P, EuclideanSpace ℝ (Fin m))) {ε : ℝ} (hε : 0 < ε) :
    ∃ (K : NNReal) (ψ : P → EuclideanSpace ℝ (Fin m)),
      LipschitzWith K ψ ∧ ∀ p, dist (ψ p) (h p) < ε := by
  -- Work in `Fin m → ℝ` with the sup metric, then go back along the linear equivalence `e`,
  -- which is Lipschitz, hence uniformly continuous.
  let e := EuclideanSpace.equiv (Fin m) ℝ
  obtain ⟨δ, hδ, hδε⟩ :=
    Metric.uniformContinuous_iff.1 e.symm.lipschitzWith.uniformContinuous ε hε
  obtain ⟨K, g, hg, hgh⟩ :=
    exists_lipschitz_approx_pi ⟨fun p => e (h p), e.continuous.comp h.continuous⟩ hδ
  refine ⟨_, fun p => e.symm (g p), e.symm.lipschitzWith.comp hg, fun p => ?_⟩
  simpa using hδε (hgh p)

/-! ### Hausdorff dimension -/

/-- A Lipschitz map from a space of small Hausdorff dimension misses a point of every
nonempty open subset of `EuclideanSpace ℝ (Fin m)`. -/
theorem exists_mem_open_not_mem_range {P : Type*} [MetricSpace P] {m : ℕ} {K : NNReal}
    {ψ : P → EuclideanSpace ℝ (Fin m)} (hψ : LipschitzWith K ψ)
    (hP : dimH (Set.univ : Set P) < m)
    {U : Set (EuclideanSpace ℝ (Fin m))} (hU : IsOpen U) (hne : U.Nonempty) :
    ∃ u ∈ U, u ∉ Set.range ψ := by
  have hdim : dimH (range ψ) < Module.finrank ℝ (EuclideanSpace ℝ (Fin m)) := by
    rw [finrank_euclideanSpace_fin]
    exact hψ.dimH_range_le.trans_lt hP
  obtain ⟨u, hu, huU⟩ := (dense_compl_of_dimH_lt_finrank hdim).exists_mem_open hU hne
  exact ⟨u, huU, hu⟩

/-- The coordinatewise inclusion of the cube `I^d` into `Fin d → ℝ` is an isometry for the sup
metrics. -/
theorem isometry_cube_coe (d : ℕ) :
    Isometry (Pi.map fun _ : Fin d => ((↑) : unitInterval → ℝ)) :=
  Isometry.piMap _ fun _ => isometry_subtype_coe

/-- The cube `I^d`, with the sup metric, has Hausdorff dimension at most `d`. -/
theorem dimH_univ_cube_le (d : ℕ) :
    dimH (Set.univ : Set (Fin d → unitInterval)) ≤ d :=
  calc dimH (Set.univ : Set (Fin d → unitInterval))
      = dimH (Pi.map (fun _ : Fin d => ((↑) : unitInterval → ℝ)) '' univ) :=
        ((isometry_cube_coe d).dimH_image _).symm
    _ ≤ dimH (univ : Set (Fin d → ℝ)) := dimH_mono (subset_univ _)
    _ = d := Real.dimH_univ_pi_fin d

/-- The product `I × I^d`, with the max metric, has Hausdorff dimension at most `d + 1`. -/
theorem dimH_univ_interval_prod_cube_le (d : ℕ) :
    dimH (Set.univ : Set (unitInterval × (Fin d → unitInterval))) ≤ (d + 1 : ℕ) := by
  have hiso : Isometry (Prod.map ((↑) : unitInterval → ℝ)
      (Pi.map fun _ : Fin d => ((↑) : unitInterval → ℝ))) :=
    isometry_subtype_coe.prodMap (isometry_cube_coe d)
  calc dimH (Set.univ : Set (unitInterval × (Fin d → unitInterval)))
      = dimH (Prod.map ((↑) : unitInterval → ℝ)
          (Pi.map fun _ : Fin d => ((↑) : unitInterval → ℝ)) '' univ) :=
        (hiso.dimH_image _).symm
    _ ≤ dimH (univ : Set (ℝ × (Fin d → ℝ))) := dimH_mono (subset_univ _)
    _ = Module.finrank ℝ (ℝ × (Fin d → ℝ)) := Real.dimH_univ_eq_finrank _
    _ = (d + 1 : ℕ) := by
        rw [Module.finrank_prod, Module.finrank_self, Module.finrank_fin_fun, add_comm]

end Submission.Obl.hs304_integral_em_odd_existence
