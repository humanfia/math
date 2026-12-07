import Mathlib
import Submission.Obl.SphereFlow__Ricci__short_time_classical_flow.Sys.Basic
import Submission.Obl.SphereFlow__Ricci__short_time_classical_flow.Sys.Integral
import Submission.Obl.SphereFlow__Ricci__short_time_classical_flow.Sys.CoreA
import Submission.Obl.SphereFlow__Ricci__short_time_classical_flow.Sys.B1Defs
import Submission.Obl.SphereFlow__SurfaceParabolic__short_time.An.Bootstrap

/-!
# Lemmas on the atlas and the energies, for `CoreB2` (dimension `d`)

`d`-dimensional port of the generic (operator-independent) part of o071's `An/CoreB2Man.lean`
(same names, namespace `Sys.CoreB2`): smoothness and continuity on `M`, chart derivatives of
differences, the energy of a difference, sup bounds from the energies (the Sobolev embedding now
costs `d` derivatives: `sup_le_energy` uses `energy d`, `deriv_le_energy j` uses
`energy (j + d)`, `deriv_le_interp j` uses `energy (2 * (j + d))`).

The operator-specific lemmas of o071 (`loc_eq`, `loc_sub`, `op_sub`, `op_eq_loc`,
`loc_continuousOn`, `op_continuous`, `Fop_continuous`, `Fop_sub_le`, `coeff_bound`, `loc_bound`,
`op_bound`) are not ported here: they need vector versions for `QOp`.
o071's generic `CoreB2.continuousOn_iteratedFDeriv_of_isOpen` is replaced by Mathlib's
`ContinuousOn.continuousOn_iteratedFDeriv`.

Added for tuples `u : Fin N → M → ℝ`: `energy_le_venergy`, `venergy_nonneg`, `venergy_mono`,
`integral_sq_le_sum`, `vsup_le_venergy`, `vderiv_le_venergy`; generic Euclidean helpers
`fderiv_fderiv_apply` (second derivative as `iteratedFDeriv ℝ 2`), `fderiv_fderiv_apply'`;
for vector-valued functions, `iteratedFDeriv_pi_apply`, `continuousOn_iteratedFDeriv_pi`, and
the time-smoothness bootstrap `main_generic_vec` (o071's `BootstrapAux.main_generic` with values
in a complete normed space `G`, e.g. `G = Fin N → ℝ`, reusing o071's generic `BootstrapAux`
lemmas).
-/

open Set Filter Topology MeasureTheory
open scoped ContDiff

namespace Submission.Obl.SphereFlow__Ricci__short_time_classical_flow.Sys

namespace CoreB2

section Atlas

variable {d : ℕ} {M : Type*} [TopologicalSpace M] (A : Atlas d M)

lemma exists_sigma_ne (x : M) : ∃ i, A.σ i x ≠ 0 := by
  by_contra h
  simp only [not_exists, not_not] at h
  have := A.σ_sum x
  simp [h] at this

lemma mem_tsupport_of_ne {i : A.ι} {x : M} (h : A.σ i x ≠ 0) : x ∈ tsupport (A.σ i) :=
  subset_tsupport _ h

lemma mem_source_of_tsupport {i : A.ι} {x : M} (h : x ∈ tsupport (A.σ i)) :
    x ∈ (A.ch i).source :=
  A.σ_supp i h

lemma sigma_eq_zero_of_notMem {i : A.ι} {x : M} (h : x ∉ (A.ch i).source) : A.σ i x = 0 := by
  by_contra h'
  exact h (A.σ_supp i (subset_tsupport _ h'))

lemma sigma_sq_le_one (i : A.ι) (x : M) : A.σ i x ^ 2 ≤ 1 := by
  rw [← A.σ_sum x]
  exact Finset.single_le_sum (f := fun i => A.σ i x ^ 2) (fun j _ => sq_nonneg _)
    (Finset.mem_univ i)

lemma hat_apply_ch {i : A.ι} (f : M → ℝ) {x : M} (hx : x ∈ (A.ch i).source) :
    A.hat i f (A.ch i x) = f x := by
  simp [Atlas.hat, (A.ch i).left_inv hx]

lemma ch_mem_target {i : A.ι} {x : M} (hx : x ∈ tsupport (A.σ i)) : A.ch i x ∈ (A.ch i).target :=
  (A.ch i).map_source (A.σ_supp i hx)

lemma smooth_contDiffAt {f : M → ℝ} (hf : A.Smooth f) {i : A.ι} {z : Rn d}
    (hz : z ∈ (A.ch i).target) : ContDiffAt ℝ ∞ (A.hat i f) z :=
  (hf i).contDiffAt ((A.ch i).open_target.mem_nhds hz)

lemma smooth_contDiffAt_nat {f : M → ℝ} (hf : A.Smooth f) {i : A.ι} {z : Rn d}
    (hz : z ∈ (A.ch i).target) (m : ℕ) : ContDiffAt ℝ m (A.hat i f) z :=
  (smooth_contDiffAt A hf hz).of_le (by exact_mod_cast le_top)

lemma smooth_continuous {f : M → ℝ} (hf : A.Smooth f) : Continuous f := by
  rw [continuous_iff_continuousAt]
  intro x
  obtain ⟨i, hi⟩ := exists_sigma_ne A x
  have hx := mem_source_of_tsupport A (mem_tsupport_of_ne A hi)
  have h1 : ContinuousAt (A.hat i f ∘ A.ch i) x :=
    ContinuousAt.comp (f := A.ch i)
      ((smooth_contDiffAt A hf ((A.ch i).map_source hx)).continuousAt) ((A.ch i).continuousAt hx)
  refine h1.congr ?_
  filter_upwards [(A.ch i).open_source.mem_nhds hx] with y hy
  simp [Atlas.hat, (A.ch i).left_inv hy]

lemma sigma_smooth (i : A.ι) : A.Smooth (A.σ i) := fun j => A.σ_smooth j i

lemma sigma_continuous (i : A.ι) : Continuous (A.σ i) :=
  smooth_continuous A (sigma_smooth A i)

lemma smooth_sub {f g : M → ℝ} (hf : A.Smooth f) (hg : A.Smooth g) : A.Smooth (f - g) :=
  fun i => (hf i).sub (hg i)

lemma smooth_add {f g : M → ℝ} (hf : A.Smooth f) (hg : A.Smooth g) : A.Smooth (f + g) :=
  fun i => (hf i).add (hg i)

lemma hat_sub (i : A.ι) (f g : M → ℝ) : A.hat i (f - g) = A.hat i f - A.hat i g := rfl

lemma hat_add (i : A.ι) (f g : M → ℝ) : A.hat i (f + g) = A.hat i f + A.hat i g := rfl

lemma iteratedFDeriv_hat_sub {f g : M → ℝ} (hf : A.Smooth f) (hg : A.Smooth g) {i : A.ι}
    {z : Rn d} (hz : z ∈ (A.ch i).target) (m : ℕ) :
    iteratedFDeriv ℝ m (A.hat i (f - g)) z =
      iteratedFDeriv ℝ m (A.hat i f) z - iteratedFDeriv ℝ m (A.hat i g) z := by
  rw [hat_sub]
  exact iteratedFDeriv_sub_apply (smooth_contDiffAt_nat A hf hz m) (smooth_contDiffAt_nat A hg hz m)

lemma iteratedFDeriv_hat_add {f g : M → ℝ} (hf : A.Smooth f) (hg : A.Smooth g) {i : A.ι}
    {z : Rn d} (hz : z ∈ (A.ch i).target) (m : ℕ) :
    iteratedFDeriv ℝ m (A.hat i (f + g)) z =
      iteratedFDeriv ℝ m (A.hat i f) z + iteratedFDeriv ℝ m (A.hat i g) z := by
  rw [hat_add]
  exact iteratedFDeriv_add_apply (smooth_contDiffAt_nat A hf hz m) (smooth_contDiffAt_nat A hg hz m)

lemma contOn_iter {f : M → ℝ} (hf : A.Smooth f) (i : A.ι) (q : ℕ) :
    ContinuousOn (iteratedFDeriv ℝ q (A.hat i f)) (A.ch i).target :=
  ContinuousOn.continuousOn_iteratedFDeriv (hf i) (A.ch i).open_target (by exact_mod_cast le_top)

lemma contOn_iter_ch {f : M → ℝ} (hf : A.Smooth f) (i : A.ι) (q : ℕ) :
    ContinuousOn (fun x => iteratedFDeriv ℝ q (A.hat i f) (A.ch i x)) (A.ch i).source :=
  (contOn_iter A hf i q).comp (A.ch i).continuousOn (fun _ hx => (A.ch i).map_source hx)

lemma continuous_sigma_mul {i : A.ι} {u : M → ℝ} (hu : ContinuousOn u (A.ch i).source) :
    Continuous (fun x => A.σ i x * u x) := by
  rw [continuous_iff_continuousAt]
  intro x
  by_cases hx : x ∈ (A.ch i).source
  · exact ((sigma_continuous A i).continuousAt).mul
      (hu.continuousAt ((A.ch i).open_source.mem_nhds hx))
  · have hx' : x ∉ tsupport (A.σ i) := fun h => hx (A.σ_supp i h)
    have : (fun x => A.σ i x * u x) =ᶠ[𝓝 x] fun _ => 0 := by
      have := (isClosed_tsupport (A.σ i)).isOpen_compl.mem_nhds hx'
      filter_upwards [this] with y hy
      simp [image_eq_zero_of_notMem_tsupport hy]
    exact continuousAt_const.congr this.symm

lemma dpart_continuous {f : M → ℝ} (hf : A.Smooth f) (i : A.ι) {j : ℕ} (wd : Fin j → Fin d) :
    Continuous (A.dpart i wd f) :=
  continuous_sigma_mul A ((continuous_eval_const _).comp_continuousOn (contOn_iter_ch A hf i j))

lemma dpart_sub {f g : M → ℝ} (hf : A.Smooth f) (hg : A.Smooth g) (i : A.ι) {j : ℕ}
    (wd : Fin j → Fin d) : A.dpart i wd (f - g) = A.dpart i wd f - A.dpart i wd g := by
  funext x
  simp only [Atlas.dpart, Pi.sub_apply]
  by_cases hx : x ∈ (A.ch i).source
  · rw [iteratedFDeriv_hat_sub A hf hg ((A.ch i).map_source hx)]
    simp [mul_sub]
  · simp [sigma_eq_zero_of_notMem A hx]

lemma dpart_add {f g : M → ℝ} (hf : A.Smooth f) (hg : A.Smooth g) (i : A.ι) {j : ℕ}
    (wd : Fin j → Fin d) : A.dpart i wd (f + g) = A.dpart i wd f + A.dpart i wd g := by
  funext x
  simp only [Atlas.dpart, Pi.add_apply]
  by_cases hx : x ∈ (A.ch i).source
  · rw [iteratedFDeriv_hat_add A hf hg ((A.ch i).map_source hx)]
    simp [mul_add]
  · simp [sigma_eq_zero_of_notMem A hx]

end Atlas

section Compact

variable {d : ℕ} {M : Type*} [TopologicalSpace M] [CompactSpace M] [T2Space M] (A : Atlas d M)

lemma integral_sq_sub_le {u v : M → ℝ} (hu : Continuous u) (hv : Continuous v) :
    A.integral ((u - v) ^ 2) ≤ 2 * A.integral (u ^ 2) + 2 * A.integral (v ^ 2) := by
  have hu2 : Continuous ((2 : ℝ) • u ^ 2) := (hu.pow 2).const_smul 2
  have hv2 : Continuous ((2 : ℝ) • v ^ 2) := (hv.pow 2).const_smul 2
  have h1 : A.integral ((u - v) ^ 2) ≤ A.integral ((2 : ℝ) • u ^ 2 + (2 : ℝ) • v ^ 2) :=
    integral_mono A _ _ ((hu.sub hv).pow 2) (hu2.add hv2)
      (fun x => by
        simp only [Pi.sub_apply, Pi.pow_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        nlinarith [sq_nonneg (u x + v x)])
  rwa [integral_add A _ _ hu2 hv2, integral_smul, integral_smul] at h1

lemma integral_sq_add_le {u v : M → ℝ} (hu : Continuous u) (hv : Continuous v) :
    A.integral ((u + v) ^ 2) ≤ 2 * A.integral (u ^ 2) + 2 * A.integral (v ^ 2) := by
  have hu2 : Continuous ((2 : ℝ) • u ^ 2) := (hu.pow 2).const_smul 2
  have hv2 : Continuous ((2 : ℝ) • v ^ 2) := (hv.pow 2).const_smul 2
  have h1 : A.integral ((u + v) ^ 2) ≤ A.integral ((2 : ℝ) • u ^ 2 + (2 : ℝ) • v ^ 2) :=
    integral_mono A _ _ ((hu.add hv).pow 2) (hu2.add hv2)
      (fun x => by
        simp only [Pi.add_apply, Pi.pow_apply, Pi.smul_apply, smul_eq_mul]
        nlinarith [sq_nonneg (u x - v x)])
  rwa [integral_add A _ _ hu2 hv2, integral_smul, integral_smul] at h1

lemma energy_sub_le (k : ℕ) {f g : M → ℝ} (hf : A.Smooth f) (hg : A.Smooth g) :
    A.energy k (f - g) ≤ 2 * A.energy k f + 2 * A.energy k g := by
  rw [energy_eq A k _ (smooth_sub A hf hg), energy_eq A k f hf, energy_eq A k g hg]
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  gcongr with i _ j _ wd _
  rw [dpart_sub A hf hg]
  exact integral_sq_sub_le A (dpart_continuous A hf i wd) (dpart_continuous A hg i wd)

lemma energy_add_le (k : ℕ) {f g : M → ℝ} (hf : A.Smooth f) (hg : A.Smooth g) :
    A.energy k (f + g) ≤ 2 * A.energy k f + 2 * A.energy k g := by
  rw [energy_eq A k _ (smooth_add A hf hg), energy_eq A k f hf, energy_eq A k g hg]
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  gcongr with i _ j _ wd _
  rw [dpart_add A hf hg]
  exact integral_sq_add_le A (dpart_continuous A hf i wd) (dpart_continuous A hg i wd)

/-- Sup bound by the energy of order `d`. -/
lemma sup_le_energy (hd : 0 < d) : ∃ C, 0 ≤ C ∧ ∀ f : M → ℝ, A.Smooth f → ∀ x,
    |f x| ≤ C * Real.sqrt (A.energy d f) := by
  obtain ⟨C, hC⟩ := sup_deriv_le_energy A hd 0
  refine ⟨|C|, abs_nonneg C, fun f hf x => ?_⟩
  obtain ⟨i, hi⟩ := exists_sigma_ne A x
  have hxt := mem_tsupport_of_ne A hi
  have := hC f hf i x hxt
  rw [norm_iteratedFDeriv_zero, hat_apply_ch A f (mem_source_of_tsupport A hxt),
    Real.norm_eq_abs, zero_add] at this
  exact this.trans (mul_le_mul_of_nonneg_right (le_abs_self C) (Real.sqrt_nonneg _))

/-- Chart derivatives bounded by the energy, with nonnegative constant. -/
lemma deriv_le_energy (hd : 0 < d) (j : ℕ) : ∃ C, 0 ≤ C ∧ ∀ f : M → ℝ, A.Smooth f → ∀ i,
    ∀ x ∈ tsupport (A.σ i),
    ‖iteratedFDeriv ℝ j (A.hat i f) (A.ch i x)‖ ≤ C * Real.sqrt (A.energy (j + d) f) := by
  obtain ⟨C, hC⟩ := sup_deriv_le_energy A hd j
  exact ⟨|C|, abs_nonneg C, fun f hf i x hx => (hC f hf i x hx).trans
    (mul_le_mul_of_nonneg_right (le_abs_self C) (Real.sqrt_nonneg _))⟩

/-- Chart derivatives bounded through interpolation between `L²` and a higher energy. -/
lemma deriv_le_interp (hd : 0 < d) (j : ℕ) : ∃ C, 0 ≤ C ∧ ∀ f : M → ℝ, A.Smooth f → Continuous f → ∀ i,
    ∀ x ∈ tsupport (A.σ i),
    ‖iteratedFDeriv ℝ j (A.hat i f) (A.ch i x)‖ ≤
      C * Real.sqrt (Real.sqrt (A.integral (f ^ 2))) *
        Real.sqrt (Real.sqrt (A.energy (2 * (j + d)) f)) := by
  obtain ⟨C1, hC10, hC1⟩ := deriv_le_energy A hd j
  obtain ⟨C2, hC2⟩ := energy_interp A (j + d)
  refine ⟨C1 * Real.sqrt |C2|, mul_nonneg hC10 (Real.sqrt_nonneg _), fun f hf hfc i x hx => ?_⟩
  have h2 := hC2 f hf
  rw [energy_zero A f hfc] at h2
  have hE0 : 0 ≤ A.integral (f ^ 2) := integral_nonneg A _ (fun x => sq_nonneg (f x))
  have h2' : A.energy (j + d) f ≤
      |C2| * Real.sqrt (A.integral (f ^ 2)) * Real.sqrt (A.energy (2 * (j + d)) f) :=
    h2.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self C2)
      (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _))
  calc ‖iteratedFDeriv ℝ j (A.hat i f) (A.ch i x)‖ ≤ C1 * Real.sqrt (A.energy (j + d) f) :=
        hC1 f hf i x hx
    _ ≤ C1 * Real.sqrt (|C2| * Real.sqrt (A.integral (f ^ 2)) *
          Real.sqrt (A.energy (2 * (j + d)) f)) := by gcongr
    _ = _ := by
        rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (abs_nonneg _)]
        ring

end Compact

section OpBound

variable {d : ℕ} {M : Type*} [TopologicalSpace M] [CompactSpace M] (A : Atlas d M)

lemma image_tsupport_compact (i : A.ι) : IsCompact (A.ch i '' tsupport (A.σ i)) :=
  (isClosed_tsupport _).isCompact.image_of_continuousOn ((A.ch i).continuousOn.mono (A.σ_supp i))

omit [CompactSpace M] in
lemma image_tsupport_subset (i : A.ι) : A.ch i '' tsupport (A.σ i) ⊆ (A.ch i).target := by
  rintro _ ⟨x, hx, rfl⟩
  exact (A.ch i).map_source (A.σ_supp i hx)

/-- A bound on a continuous function on the compact space. -/
lemma bound_of_continuous {f : M → ℝ} (hf : Continuous f) : ∃ R, 0 ≤ R ∧ ∀ x, |f x| ≤ R := by
  obtain ⟨R, hR⟩ := isCompact_univ.exists_bound_of_continuousOn hf.continuousOn
  refine ⟨max R 0, le_max_right _ _, fun x => ?_⟩
  have := hR x (mem_univ x)
  rw [Real.norm_eq_abs] at this
  exact this.trans (le_max_left _ _)

end OpBound

section Vec

variable {d : ℕ} {M : Type*} [TopologicalSpace M] [CompactSpace M] [T2Space M] (A : Atlas d M)
  {N : ℕ}

lemma venergy_nonneg (k : ℕ) (u : Fin N → M → ℝ) : 0 ≤ A.venergy k u := by
  unfold Atlas.venergy
  exact Finset.sum_nonneg fun α _ => energy_nonneg A k (u α)

/-- The energy of a component is bounded by the energy of the tuple. -/
lemma energy_le_venergy (k : ℕ) (u : Fin N → M → ℝ) (α : Fin N) :
    A.energy k (u α) ≤ A.venergy k u := by
  unfold Atlas.venergy
  exact Finset.single_le_sum (f := fun β => A.energy k (u β))
    (fun β _ => energy_nonneg A k (u β)) (Finset.mem_univ α)

lemma venergy_mono {k k' : ℕ} (h : k ≤ k') (u : Fin N → M → ℝ) (hu : ∀ α, A.Smooth (u α)) :
    A.venergy k u ≤ A.venergy k' u := by
  unfold Atlas.venergy
  exact Finset.sum_le_sum fun α _ => energy_mono A h (u α) (hu α)

/-- The `L²` distance of a component is bounded by the `L²` distance of the tuples. -/
lemma integral_sq_le_sum (u v : Fin N → M → ℝ) (α : Fin N) :
    A.integral ((u α - v α) ^ 2) ≤ ∑ β, A.integral ((u β - v β) ^ 2) :=
  Finset.single_le_sum (f := fun β => A.integral ((u β - v β) ^ 2))
    (fun _ _ => integral_nonneg A _ fun _ => sq_nonneg _) (Finset.mem_univ α)

/-- Sup bound of the components of a tuple by its energy of order `d`. -/
lemma vsup_le_venergy (hd : 0 < d) : ∃ C, 0 ≤ C ∧ ∀ u : Fin N → M → ℝ,
    (∀ α, A.Smooth (u α)) → ∀ α x, |u α x| ≤ C * Real.sqrt (A.venergy d u) := by
  obtain ⟨C, hC0, hC⟩ := sup_le_energy A hd
  exact ⟨C, hC0, fun u hu α x => (hC (u α) (hu α) x).trans
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (energy_le_venergy A d u α)) hC0)⟩

/-- Chart derivatives of the components of a tuple bounded by its energy. -/
lemma vderiv_le_venergy (hd : 0 < d) (j : ℕ) : ∃ C, 0 ≤ C ∧ ∀ u : Fin N → M → ℝ,
    (∀ α, A.Smooth (u α)) → ∀ α i, ∀ x ∈ tsupport (A.σ i),
    ‖iteratedFDeriv ℝ j (A.hat i (u α)) (A.ch i x)‖ ≤ C * Real.sqrt (A.venergy (j + d) u) := by
  obtain ⟨C, hC0, hC⟩ := deriv_le_energy A hd j
  exact ⟨C, hC0, fun u hu α i x hx => (hC (u α) (hu α) i x hx).trans
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (energy_le_venergy A (j + d) u α)) hC0)⟩

end Vec

section Euclid

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F]

/-- A second derivative, written as an iterated derivative. -/
lemma fderiv_fderiv_apply {g : E → F} {z : E} (hg : ContDiffAt ℝ 2 g z) (u v : E) :
    fderiv ℝ (fun y => fderiv ℝ g y v) z u = iteratedFDeriv ℝ 2 g z ![u, v] := by
  rw [iteratedFDeriv_two_apply]
  have hd : DifferentiableAt ℝ (fderiv ℝ g) z :=
    (hg.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  rw [fderiv_clm_apply hd (differentiableAt_const v)]
  simp

/-- A second derivative, written with `fderiv ℝ (fderiv ℝ g)`. -/
lemma fderiv_fderiv_apply' {g : E → F} {z : E} (hg : ContDiffAt ℝ 2 g z) (u v : E) :
    fderiv ℝ (fun y => fderiv ℝ g y v) z u = fderiv ℝ (fderiv ℝ g) z u v := by
  have hd : DifferentiableAt ℝ (fderiv ℝ g) z :=
    (hg.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  rw [fderiv_clm_apply hd (differentiableAt_const v)]
  simp

variable {N : ℕ}

/-- The components of the iterated derivative of a vector-valued function are the iterated
derivatives of the components. -/
lemma iteratedFDeriv_pi_apply {Φ : E → Fin N → ℝ} {x : E} {m : ℕ} (hΦ : ContDiffAt ℝ m Φ x)
    (v : Fin m → E) (α : Fin N) :
    iteratedFDeriv ℝ m Φ x v α = iteratedFDeriv ℝ m (fun y => Φ y α) x v := by
  have h := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N => ℝ) α).iteratedFDeriv_comp_left
    hΦ (i := m) le_rfl
  have h2 := congrArg (fun T => T v) h
  simp only [ContinuousLinearMap.compContinuousMultilinearMap_coe, Function.comp_apply,
    ContinuousLinearMap.proj_apply] at h2
  exact h2.symm

/-- Joint continuity of the iterated derivatives of a vector-valued function, from that of its
components. -/
lemma continuousOn_iteratedFDeriv_pi {X : Type*} [TopologicalSpace X] (w : X → E → Fin N → ℝ)
    (S : Set (X × E)) (m : ℕ) (hw : ∀ p ∈ S, ContDiffAt ℝ m (w p.1) p.2)
    (hc : ∀ α, ContinuousOn (fun p : X × E => iteratedFDeriv ℝ m (fun z => w p.1 z α) p.2) S) :
    ContinuousOn (fun p : X × E => iteratedFDeriv ℝ m (w p.1) p.2) S := by
  have hcL : ContinuousOn (fun p : X × E => ContinuousMultilinearMap.piₗᵢ ℝ (fun _ : Fin m => E)
      (fun α => iteratedFDeriv ℝ m (fun z => w p.1 z α) p.2)) S :=
    (ContinuousMultilinearMap.piₗᵢ ℝ (fun _ : Fin m => E)).continuous.comp_continuousOn
      (continuousOn_pi.2 hc)
  refine hcL.congr fun p hp => ?_
  ext v α
  rw [iteratedFDeriv_pi_apply (hw p hp)]
  rfl

end Euclid

section BootstrapVec

open Submission.Obl.SphereFlow__SurfaceParabolic__short_time.BootstrapAux
  (Good good_iff good_mono good_prod good_comp' integral_rep_iter
    hasDerivWithinAt_of_integral_rep hasFDerivWithinAt_of_partials
    differentiableAt_iteratedFDeriv contDiff_curryLeft natCast_ne_infty natCast_ne_omega)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

set_option maxHeartbeats 20000000 in
/-- The time-smoothness bootstrap (o071's `BootstrapAux.main_generic`) for functions with values in
a complete normed space `G` (e.g. `G = Fin N → ℝ` for systems): if `w t` is smooth on `U` for
`t ∈ [0,T]`, all spatial derivatives are jointly continuous on `[0,T] × U`, and `w` satisfies an
integral equation whose integrand is a smooth function of the 2-jet, then `w` is jointly smooth
on `[0,T) × U`. -/
theorem main_generic_vec [FiniteDimensional ℝ E] {G : Type} [NormedAddCommGroup G]
    [NormedSpace ℝ G] [CompleteSpace G] {U : Set E} (hU : IsOpen U) {T : ℝ}
    (w : ℝ → E → G)
    (Φ : E → G → (E →L[ℝ] G) → (E →L[ℝ] E →L[ℝ] G) → G)
    (hΦ : ContDiffOn ℝ ∞
      (fun p : E × G × (E →L[ℝ] G) × (E →L[ℝ] E →L[ℝ] G) => Φ p.1 p.2.1 p.2.2.1 p.2.2.2)
      (U ×ˢ univ))
    (hsm : ∀ t ∈ Icc 0 T, ContDiffOn ℝ ∞ (w t) U)
    (hcont : ∀ m : ℕ, ContinuousOn (fun p : ℝ × E => iteratedFDeriv ℝ m (w p.1) p.2)
      (Icc 0 T ×ˢ U))
    (heq : ∀ t ∈ Icc 0 T, ∀ z ∈ U, w t z = w 0 z +
      ∫ s in (0 : ℝ)..t, Φ z (w s z) (fderiv ℝ (w s) z) (fderiv ℝ (fderiv ℝ (w s)) z)) :
    ContDiffOn ℝ ∞ (fun p : ℝ × E => w p.1 p.2) (Ico 0 T ×ˢ U) := by
  have hSI : Ico 0 T ×ˢ U ⊆ Icc 0 T ×ˢ U := prod_mono Ico_subset_Icc_self subset_rfl
  have hsm1 : ∀ t ∈ Icc (0:ℝ) T, ContDiffOn ℝ ∞ (fun z => fderiv ℝ (w t) z) U := fun t ht =>
    ((contDiffOn_infty_iff_fderiv_of_isOpen hU).1 (hsm t ht)).2
  have hsm2 : ∀ t ∈ Icc (0:ℝ) T, ContDiffOn ℝ ∞ (fun z => fderiv ℝ (fderiv ℝ (w t)) z) U :=
    fun t ht => ((contDiffOn_infty_iff_fderiv_of_isOpen hU).1 (hsm1 t ht)).2
  let u : ℝ → E → G × (E →L[ℝ] G) × (E →L[ℝ] E →L[ℝ] G) := fun t z =>
    (w t z, fderiv ℝ (w t) z, fderiv ℝ (fderiv ℝ (w t)) z)
  have hsmu : ∀ t ∈ Icc (0:ℝ) T, ContDiffOn ℝ ∞ (u t) U := fun t ht =>
    (hsm t ht).prodMk ((hsm1 t ht).prodMk (hsm2 t ht))
  let Ψ : E × (G × (E →L[ℝ] G) × (E →L[ℝ] E →L[ℝ] G)) → G := fun p =>
    Φ p.1 p.2.1 p.2.2.1 p.2.2.2
  let F : ℝ → E → G := fun t z => Ψ (z, u t z)
  have hsmF : ∀ t ∈ Icc (0:ℝ) T, ContDiffOn ℝ ∞ (F t) U := fun t ht =>
    hΦ.comp (contDiffOn_id.prodMk (hsmu t ht)) (fun z hz => ⟨hz, mem_univ _⟩)
  have goodu : ∀ (n : ℕ) (S' : Set (ℝ × E)), S' ⊆ Icc 0 T ×ˢ U → Good n S' w →
      Good n S' u := by
    intro n S' hS' hw
    have hw1 := ((good_iff w).1 hw).2
    have hw2 := ((good_iff _).1 hw1).2
    exact good_prod hU hS' hsm (fun t ht => (hsm1 t ht).prodMk (hsm2 t ht)) hw
      (good_prod hU hS' hsm1 hsm2 hw1 hw2)
  have goodF : ∀ (n : ℕ) (S' : Set (ℝ × E)), S' ⊆ Icc 0 T ×ˢ U → Good n S' w →
      Good n S' F :=
    fun n S' hS' hw => good_comp' hU hS' Ψ u hΦ hsmu (goodu n S' hS' hw)
  have g0 : Good 0 (Icc 0 T ×ˢ U) w := fun m => contDiffOn_zero.2 (hcont m)
  have gF0 : Good 0 (Icc 0 T ×ˢ U) F := goodF 0 _ subset_rfl g0
  have hrep := integral_rep_iter hU w F hsm hsmF gF0 heq
  have htd : ∀ m : ℕ, ∀ t ∈ Icc (0:ℝ) T, ∀ z ∈ U,
      HasDerivWithinAt (fun s => iteratedFDeriv ℝ m (w s) z)
      (iteratedFDeriv ℝ m (F t) z) (Icc 0 T) t := by
    intro m t ht z hz
    refine hasDerivWithinAt_of_integral_rep (fun s => iteratedFDeriv ℝ m (w s) z)
      (fun s => iteratedFDeriv ℝ m (F s) z) ?_ (fun s hs => hrep m s hs z hz) ht
    exact (gF0 m).continuousOn.comp (continuousOn_id.prodMk continuousOn_const)
      (fun s hs => ⟨hs, hz⟩)
  have hjd : ∀ m : ℕ, ∀ p ∈ Icc (0:ℝ) T ×ˢ U,
      HasFDerivWithinAt (fun p : ℝ × E => iteratedFDeriv ℝ m (w p.1) p.2)
      ((ContinuousLinearMap.fst ℝ ℝ E).smulRight (iteratedFDeriv ℝ m (F p.1) p.2) +
        (fderiv ℝ (iteratedFDeriv ℝ m (w p.1)) p.2).comp (ContinuousLinearMap.snd ℝ ℝ E))
      (Icc 0 T ×ˢ U) p := by
    intro m p hp
    exact hasFDerivWithinAt_of_partials (convex_Icc 0 T) hU
      (fun t z => iteratedFDeriv ℝ m (w t) z)
      (fun t z => iteratedFDeriv ℝ m (F t) z) (fun t z => fderiv ℝ (iteratedFDeriv ℝ m (w t)) z)
      (fun t ht z hz => (differentiableAt_iteratedFDeriv hU (hsm t ht) m hz).hasFDerivAt)
      (htd m)
      ((contDiff_curryLeft (E := E) (G := G) m (k := 0)).continuous.comp_continuousOn
        (hcont (m + 1)))
      (gF0 m).continuousOn hp.1 hp.2
  have main : ∀ n : ℕ, Good n (Ico 0 T ×ˢ U) w := by
    intro n
    induction n with
    | zero => exact good_mono g0 hSI
    | succ n ih =>
      intro m
      rw [Nat.cast_succ, contDiffOn_succ_iff_hasFDerivWithinAt (natCast_ne_infty n)]
      intro p hp
      refine ⟨Ico 0 T ×ˢ U, ?_, ?_, fun p =>
        (ContinuousLinearMap.fst ℝ ℝ E).smulRight (iteratedFDeriv ℝ m (F p.1) p.2) +
        (fderiv ℝ (iteratedFDeriv ℝ m (w p.1)) p.2).comp (ContinuousLinearMap.snd ℝ ℝ E),
        ?_, ?_⟩
      · rw [insert_eq_of_mem hp]; exact self_mem_nhdsWithin
      · intro h; exact absurd h (natCast_ne_omega n)
      · intro q hq
        exact (hjd m q (hSI hq)).mono hSI
      · have hH : ContDiffOn ℝ n (fun p : ℝ × E => iteratedFDeriv ℝ m (F p.1) p.2)
            (Ico 0 T ×ˢ U) := goodF n _ hSI ih m
        have hV' : ContDiffOn ℝ n
            (fun p : ℝ × E => fderiv ℝ (iteratedFDeriv ℝ m (w p.1)) p.2) (Ico 0 T ×ˢ U) :=
          (contDiff_curryLeft (E := E) (G := G) m).comp_contDiffOn (ih (m + 1))
        exact ((ContinuousLinearMap.smulRightL ℝ (ℝ × E) (E [×m]→L[ℝ] G)
          (ContinuousLinearMap.fst ℝ ℝ E)).contDiff.comp_contDiffOn hH).add
          (hV'.clm_comp contDiffOn_const)
  exact contDiffOn_infty.2 (fun n => ((good_iff w).1 (main n)).1)

end BootstrapVec

end CoreB2

end Submission.Obl.SphereFlow__Ricci__short_time_classical_flow.Sys
