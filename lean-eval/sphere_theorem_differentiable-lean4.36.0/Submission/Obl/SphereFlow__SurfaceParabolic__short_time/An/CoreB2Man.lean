import Mathlib
import Submission.Obl.SphereFlow__SurfaceParabolic__short_time.Interface
import Submission.Obl.SphereFlow__SurfaceParabolic__short_time.An.Basic
import Submission.Obl.SphereFlow__SurfaceParabolic__short_time.An.Integral
import Submission.Obl.SphereFlow__SurfaceParabolic__short_time.An.CoreA
import Submission.Obl.SphereFlow__SurfaceParabolic__short_time.An.CoreB1
import Submission.Obl.SphereFlow__SurfaceParabolic__short_time.An.CoreB2Gen

/-!
# Lemmas on the atlas, the energies and the operator, for `CoreB2`

Smoothness and continuity on `M`, chart derivatives of differences, the energy of a difference,
sup bounds from the energies, linearity, bounds and continuity of `P.loc`, `P.op`, `Fop`.
-/

open Set Filter Topology MeasureTheory
open scoped ContDiff

namespace Submission.Obl.SphereFlow__SurfaceParabolic__short_time

namespace CoreB2

section Atlas

variable {M : Type*} [TopologicalSpace M] (A : Atlas M)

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

lemma smooth_contDiffAt {f : M → ℝ} (hf : A.Smooth f) {i : A.ι} {z : R2}
    (hz : z ∈ (A.ch i).target) : ContDiffAt ℝ ∞ (A.hat i f) z :=
  (hf i).contDiffAt ((A.ch i).open_target.mem_nhds hz)

lemma smooth_contDiffAt_nat {f : M → ℝ} (hf : A.Smooth f) {i : A.ι} {z : R2}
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
    {z : R2} (hz : z ∈ (A.ch i).target) (m : ℕ) :
    iteratedFDeriv ℝ m (A.hat i (f - g)) z =
      iteratedFDeriv ℝ m (A.hat i f) z - iteratedFDeriv ℝ m (A.hat i g) z := by
  rw [hat_sub]
  exact iteratedFDeriv_sub_apply (smooth_contDiffAt_nat A hf hz m) (smooth_contDiffAt_nat A hg hz m)

lemma iteratedFDeriv_hat_add {f g : M → ℝ} (hf : A.Smooth f) (hg : A.Smooth g) {i : A.ι}
    {z : R2} (hz : z ∈ (A.ch i).target) (m : ℕ) :
    iteratedFDeriv ℝ m (A.hat i (f + g)) z =
      iteratedFDeriv ℝ m (A.hat i f) z + iteratedFDeriv ℝ m (A.hat i g) z := by
  rw [hat_add]
  exact iteratedFDeriv_add_apply (smooth_contDiffAt_nat A hf hz m) (smooth_contDiffAt_nat A hg hz m)

/-- Iterated derivatives of a function smooth on an open set are continuous there. -/
lemma continuousOn_iteratedFDeriv_of_isOpen {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} {s : Set E}
    (hf : ContDiffOn ℝ ∞ f s) (hs : IsOpen s) (q : ℕ) :
    ContinuousOn (iteratedFDeriv ℝ q f) s :=
  (hf.continuousOn_iteratedFDerivWithin (m := q) (by exact_mod_cast le_top) hs.uniqueDiffOn).congr
    (fun z hz => (iteratedFDerivWithin_of_isOpen q hs hz).symm)

lemma contOn_iter {f : M → ℝ} (hf : A.Smooth f) (i : A.ι) (q : ℕ) :
    ContinuousOn (iteratedFDeriv ℝ q (A.hat i f)) (A.ch i).target :=
  continuousOn_iteratedFDeriv_of_isOpen (hf i) (A.ch i).open_target q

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

lemma dpart_continuous {f : M → ℝ} (hf : A.Smooth f) (i : A.ι) {j : ℕ} (wd : Fin j → Fin 2) :
    Continuous (A.dpart i wd f) :=
  continuous_sigma_mul A ((continuous_eval_const _).comp_continuousOn (contOn_iter_ch A hf i j))

lemma dpart_sub {f g : M → ℝ} (hf : A.Smooth f) (hg : A.Smooth g) (i : A.ι) {j : ℕ}
    (wd : Fin j → Fin 2) : A.dpart i wd (f - g) = A.dpart i wd f - A.dpart i wd g := by
  funext x
  simp only [Atlas.dpart, Pi.sub_apply]
  by_cases hx : x ∈ (A.ch i).source
  · rw [iteratedFDeriv_hat_sub A hf hg ((A.ch i).map_source hx)]
    simp [mul_sub]
  · simp [sigma_eq_zero_of_notMem A hx]

lemma dpart_add {f g : M → ℝ} (hf : A.Smooth f) (hg : A.Smooth g) (i : A.ι) {j : ℕ}
    (wd : Fin j → Fin 2) : A.dpart i wd (f + g) = A.dpart i wd f + A.dpart i wd g := by
  funext x
  simp only [Atlas.dpart, Pi.add_apply]
  by_cases hx : x ∈ (A.ch i).source
  · rw [iteratedFDeriv_hat_add A hf hg ((A.ch i).map_source hx)]
    simp [mul_add]
  · simp [sigma_eq_zero_of_notMem A hx]

end Atlas

section Compact

variable {M : Type*} [TopologicalSpace M] [CompactSpace M] [T2Space M] (A : Atlas M)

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

/-- Sup bound by the energy of order 2. -/
lemma sup_le_energy : ∃ C, 0 ≤ C ∧ ∀ f : M → ℝ, A.Smooth f → ∀ x,
    |f x| ≤ C * Real.sqrt (A.energy 2 f) := by
  obtain ⟨C, hC⟩ := sup_deriv_le_energy A 0
  refine ⟨|C|, abs_nonneg C, fun f hf x => ?_⟩
  obtain ⟨i, hi⟩ := exists_sigma_ne A x
  have hxt := mem_tsupport_of_ne A hi
  have := hC f hf i x hxt
  rw [norm_iteratedFDeriv_zero, hat_apply_ch A f (mem_source_of_tsupport A hxt),
    Real.norm_eq_abs] at this
  exact this.trans (mul_le_mul_of_nonneg_right (le_abs_self C) (Real.sqrt_nonneg _))

/-- Chart derivatives bounded by the energy, with nonnegative constant. -/
lemma deriv_le_energy (j : ℕ) : ∃ C, 0 ≤ C ∧ ∀ f : M → ℝ, A.Smooth f → ∀ i,
    ∀ x ∈ tsupport (A.σ i),
    ‖iteratedFDeriv ℝ j (A.hat i f) (A.ch i x)‖ ≤ C * Real.sqrt (A.energy (j + 2) f) := by
  obtain ⟨C, hC⟩ := sup_deriv_le_energy A j
  exact ⟨|C|, abs_nonneg C, fun f hf i x hx => (hC f hf i x hx).trans
    (mul_le_mul_of_nonneg_right (le_abs_self C) (Real.sqrt_nonneg _))⟩

/-- Chart derivatives bounded through interpolation between `L²` and a higher energy. -/
lemma deriv_le_interp (j : ℕ) : ∃ C, 0 ≤ C ∧ ∀ f : M → ℝ, A.Smooth f → Continuous f → ∀ i,
    ∀ x ∈ tsupport (A.σ i),
    ‖iteratedFDeriv ℝ j (A.hat i f) (A.ch i x)‖ ≤
      C * Real.sqrt (Real.sqrt (A.integral (f ^ 2))) *
        Real.sqrt (Real.sqrt (A.energy (2 * (j + 2)) f)) := by
  obtain ⟨C1, hC10, hC1⟩ := deriv_le_energy A j
  obtain ⟨C2, hC2⟩ := energy_interp A (j + 2)
  refine ⟨C1 * Real.sqrt |C2|, mul_nonneg hC10 (Real.sqrt_nonneg _), fun f hf hfc i x hx => ?_⟩
  have h2 := hC2 f hf
  rw [energy_zero A f hfc] at h2
  have hE0 : 0 ≤ A.integral (f ^ 2) := integral_nonneg A _ (fun x => sq_nonneg (f x))
  have h2' : A.energy (j + 2) f ≤
      |C2| * Real.sqrt (A.integral (f ^ 2)) * Real.sqrt (A.energy (2 * (j + 2)) f) :=
    h2.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self C2)
      (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _))
  calc ‖iteratedFDeriv ℝ j (A.hat i f) (A.ch i x)‖ ≤ C1 * Real.sqrt (A.energy (j + 2) f) :=
        hC1 f hf i x hx
    _ ≤ C1 * Real.sqrt (|C2| * Real.sqrt (A.integral (f ^ 2)) *
          Real.sqrt (A.energy (2 * (j + 2)) f)) := by gcongr
    _ = _ := by
        rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (abs_nonneg _)]
        ring

end Compact

section Op

variable {M : Type*} [TopologicalSpace M] (A : Atlas M)

lemma fderiv_fderiv_apply {g : R2 → ℝ} {z : R2} (hg : ContDiffAt ℝ 2 g z) (u v : R2) :
    fderiv ℝ (fun y => fderiv ℝ g y v) z u = iteratedFDeriv ℝ 2 g z ![u, v] := by
  rw [iteratedFDeriv_two_apply]
  have hd : DifferentiableAt ℝ (fderiv ℝ g) z :=
    (hg.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  rw [fderiv_clm_apply hd (differentiableAt_const v)]
  simp

lemma loc_eq (P : EllOp A) {f : M → ℝ} (hf : A.Smooth f) (i : A.ι) {x : M}
    (hx : x ∈ (A.ch i).source) :
    P.loc i f x = ∑ j, ∑ l, P.a i (A.ch i x) j l *
        iteratedFDeriv ℝ 2 (A.hat i f) (A.ch i x) ![eb j, eb l] +
      ∑ j, P.b i (A.ch i x) j * iteratedFDeriv ℝ 1 (A.hat i f) (A.ch i x) ![eb j] := by
  have hc : ContDiffAt ℝ 2 (f ∘ (A.ch i).symm) (A.ch i x) :=
    smooth_contDiffAt_nat A hf ((A.ch i).map_source hx) 2
  simp only [EllOp.loc]
  congr 1
  · refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => ?_
    rw [fderiv_fderiv_apply hc]
    rfl
  · refine Finset.sum_congr rfl fun j _ => ?_
    rw [iteratedFDeriv_one_apply]
    rfl

lemma loc_sub (P : EllOp A) {f g : M → ℝ} (hf : A.Smooth f) (hg : A.Smooth g) (i : A.ι)
    {x : M} (hx : x ∈ (A.ch i).source) : P.loc i (f - g) x = P.loc i f x - P.loc i g x := by
  rw [loc_eq A P (smooth_sub A hf hg) i hx, loc_eq A P hf i hx, loc_eq A P hg i hx,
    iteratedFDeriv_hat_sub A hf hg ((A.ch i).map_source hx) 2,
    iteratedFDeriv_hat_sub A hf hg ((A.ch i).map_source hx) 1]
  simp only [sub_apply, mul_sub, Finset.sum_sub_distrib]
  ring

lemma op_sub (P : EllOp A) {f g : M → ℝ} (hf : A.Smooth f) (hg : A.Smooth g) (x : M) :
    P.op (f - g) x = P.op f x - P.op g x := by
  simp only [EllOp.op, ← Finset.sum_sub_distrib, ← mul_sub]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hx : x ∈ (A.ch i).source
  · rw [loc_sub A P hf hg i hx]
  · simp [sigma_eq_zero_of_notMem A hx]

/-- On the source of a chart, the glued operator is the operator read in that chart. -/
lemma op_eq_loc (P : EllOp A) (hP : P.Compatible) {f : M → ℝ} (hf : A.Smooth f) {i : A.ι}
    {x : M} (hx : x ∈ (A.ch i).source) : P.op f x = P.loc i f x := by
  have : ∀ l, A.σ l x ^ 2 * P.loc l f x = A.σ l x ^ 2 * P.loc i f x := by
    intro l
    by_cases hl : x ∈ (A.ch l).source
    · rw [hP f hf l i x ⟨hl, hx⟩]
    · simp [sigma_eq_zero_of_notMem A hl]
  simp only [EllOp.op, this, ← Finset.sum_mul, A.σ_sum x, one_mul]

lemma loc_continuousOn (P : EllOp A) {f : M → ℝ} (hf : A.Smooth f) (i : A.ι) :
    ContinuousOn (P.loc i f) (A.ch i).source := by
  have hch : ContinuousOn (A.ch i) (A.ch i).source := (A.ch i).continuousOn
  have hmaps : MapsTo (A.ch i) (A.ch i).source (A.ch i).target :=
    fun _ hx => (A.ch i).map_source hx
  have ha : ∀ j l, ContinuousOn (fun x => P.a i (A.ch i x) j l) (A.ch i).source :=
    fun j l => (P.a_smooth i j l).continuousOn.comp hch hmaps
  have hb : ∀ j, ContinuousOn (fun x => P.b i (A.ch i x) j) (A.ch i).source :=
    fun j => (P.b_smooth i j).continuousOn.comp hch hmaps
  have : ContinuousOn (fun x => ∑ j, ∑ l, P.a i (A.ch i x) j l *
        iteratedFDeriv ℝ 2 (A.hat i f) (A.ch i x) ![eb j, eb l] +
      ∑ j, P.b i (A.ch i x) j * iteratedFDeriv ℝ 1 (A.hat i f) (A.ch i x) ![eb j])
      (A.ch i).source := by
    apply ContinuousOn.fun_add
    · exact continuousOn_finsetSum _ fun j _ => continuousOn_finsetSum _ fun l _ =>
        (ha j l).fun_mul ((continuous_eval_const _).comp_continuousOn (contOn_iter_ch A hf i 2))
    · exact continuousOn_finsetSum _ fun j _ =>
        (hb j).fun_mul ((continuous_eval_const _).comp_continuousOn (contOn_iter_ch A hf i 1))
  exact this.congr fun x hx => loc_eq A P hf i hx

lemma op_continuous (P : EllOp A) {f : M → ℝ} (hf : A.Smooth f) : Continuous (P.op f) := by
  have : P.op f = fun x => ∑ i, A.σ i x * (A.σ i x * P.loc i f x) := by
    funext x
    simp only [EllOp.op]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [this]
  exact continuous_finsetSum _ fun i _ => continuous_sigma_mul A
    ((sigma_continuous A i).continuousOn.mul (loc_continuousOn A P hf i))

lemma Fop_continuous (P : EllOp A) {K : M → ℝ} (hK : A.Smooth K) (k : ℝ) {f : M → ℝ}
    (hf : A.Smooth f) : Continuous (A.Fop P K k f) := by
  unfold Atlas.Fop
  exact continuous_const.add ((Real.continuous_exp.comp
    (continuous_const.mul (smooth_continuous A hf))).mul
    ((op_continuous A P hf).sub (smooth_continuous A hK)))

/-- The pointwise difference of `Fop`. -/
lemma Fop_sub_le (P : EllOp A) (K : M → ℝ) (k : ℝ) {f g : M → ℝ} {R Q δ0 δ1 : ℝ} (x : M)
    (hf : |f x| ≤ R) (hg : |g x| ≤ R) (hQ : |P.op g x - K x| ≤ Q) (h0 : |f x - g x| ≤ δ0)
    (h1 : |P.op f x - P.op g x| ≤ δ1) :
    |A.Fop P K k f x - A.Fop P K k g x| ≤ Real.exp (2 * R) * (2 * δ0 * (Q + δ1) + δ1) := by
  unfold Atlas.Fop
  have hf' := neg_abs_le (f x)
  have hg' := neg_abs_le (g x)
  have e1 : |Real.exp (-2 * f x) - Real.exp (-2 * g x)| ≤ Real.exp (2 * R) * (2 * δ0) := by
    refine (abs_exp_sub_exp_le (R := 2 * R) (by linarith) (by linarith)).trans ?_
    gcongr
    calc |-2 * f x - -2 * g x| = 2 * |f x - g x| := by
          rw [show -2 * f x - -2 * g x = -2 * (f x - g x) by ring, abs_mul]; norm_num
      _ ≤ 2 * δ0 := by linarith
  have e2 : Real.exp (-2 * g x) ≤ Real.exp (2 * R) := Real.exp_le_exp.mpr (by linarith)
  have e3 : |P.op f x - K x| ≤ Q + δ1 := by
    calc |P.op f x - K x| = |(P.op g x - K x) + (P.op f x - P.op g x)| := by ring_nf
      _ ≤ |P.op g x - K x| + |P.op f x - P.op g x| := abs_add_le _ _
      _ ≤ Q + δ1 := add_le_add hQ h1
  have hQ0 : 0 ≤ Q + δ1 := (abs_nonneg _).trans e3
  have hδ1 : 0 ≤ δ1 := (abs_nonneg _).trans h1
  have hδ0 : 0 ≤ δ0 := (abs_nonneg _).trans h0
  calc |k + Real.exp (-2 * f x) * (P.op f x - K x) - (k + Real.exp (-2 * g x) * (P.op g x - K x))|
      = |(Real.exp (-2 * f x) - Real.exp (-2 * g x)) * (P.op f x - K x) +
          Real.exp (-2 * g x) * (P.op f x - P.op g x)| := by ring_nf
    _ ≤ |Real.exp (-2 * f x) - Real.exp (-2 * g x)| * |P.op f x - K x| +
          Real.exp (-2 * g x) * |P.op f x - P.op g x| := by
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
    _ ≤ Real.exp (2 * R) * (2 * δ0) * (Q + δ1) + Real.exp (2 * R) * δ1 :=
        add_le_add (mul_le_mul e1 e3 (abs_nonneg _) (mul_nonneg (Real.exp_pos _).le (by linarith)))
          (mul_le_mul e2 h1 (abs_nonneg _) (Real.exp_pos _).le)
    _ = Real.exp (2 * R) * (2 * δ0 * (Q + δ1) + δ1) := by ring

end Op

section OpBound

variable {M : Type*} [TopologicalSpace M] [CompactSpace M] (A : Atlas M)

lemma image_tsupport_compact (i : A.ι) : IsCompact (A.ch i '' tsupport (A.σ i)) :=
  (isClosed_tsupport _).isCompact.image_of_continuousOn ((A.ch i).continuousOn.mono (A.σ_supp i))

omit [CompactSpace M] in
lemma image_tsupport_subset (i : A.ι) : A.ch i '' tsupport (A.σ i) ⊆ (A.ch i).target := by
  rintro _ ⟨x, hx, rfl⟩
  exact (A.ch i).map_source (A.σ_supp i hx)

lemma coeff_bound (P : EllOp A) : ∃ C, 0 ≤ C ∧ ∀ i, ∀ x ∈ tsupport (A.σ i), ∀ j l,
    |P.a i (A.ch i x) j l| ≤ C ∧ |P.b i (A.ch i x) j| ≤ C := by
  have ha : ∀ i j l, ∃ C, ∀ z ∈ A.ch i '' tsupport (A.σ i), ‖P.a i z j l‖ ≤ C := fun i j l =>
    (image_tsupport_compact A i).exists_bound_of_continuousOn
      ((P.a_smooth i j l).continuousOn.mono (image_tsupport_subset A i))
  have hb : ∀ i j, ∃ C, ∀ z ∈ A.ch i '' tsupport (A.σ i), ‖P.b i z j‖ ≤ C := fun i j =>
    (image_tsupport_compact A i).exists_bound_of_continuousOn
      ((P.b_smooth i j).continuousOn.mono (image_tsupport_subset A i))
  choose Ca hCa using ha
  choose Cb hCb using hb
  refine ⟨∑ i, ∑ j, (∑ l, |Ca i j l| + |Cb i j|), by positivity, fun i x hx j l => ⟨?_, ?_⟩⟩
  · have h1 := hCa i j l (A.ch i x) ⟨x, hx, rfl⟩
    rw [Real.norm_eq_abs] at h1
    refine h1.trans ((le_abs_self _).trans ?_)
    calc |Ca i j l| ≤ ∑ l, |Ca i j l| :=
          Finset.single_le_sum (f := fun l => |Ca i j l|) (fun _ _ => abs_nonneg _)
            (Finset.mem_univ l)
      _ ≤ ∑ l, |Ca i j l| + |Cb i j| := le_add_of_nonneg_right (abs_nonneg _)
      _ ≤ ∑ j, (∑ l, |Ca i j l| + |Cb i j|) :=
          Finset.single_le_sum (f := fun j => ∑ l, |Ca i j l| + |Cb i j|)
            (fun _ _ => by positivity) (Finset.mem_univ j)
      _ ≤ _ := Finset.single_le_sum (f := fun i => ∑ j, (∑ l, |Ca i j l| + |Cb i j|))
            (fun _ _ => by positivity) (Finset.mem_univ i)
  · have h1 := hCb i j (A.ch i x) ⟨x, hx, rfl⟩
    rw [Real.norm_eq_abs] at h1
    refine h1.trans ((le_abs_self _).trans ?_)
    calc |Cb i j| ≤ ∑ l, |Ca i j l| + |Cb i j| :=
          le_add_of_nonneg_left (Finset.sum_nonneg fun _ _ => abs_nonneg _)
      _ ≤ ∑ j, (∑ l, |Ca i j l| + |Cb i j|) :=
          Finset.single_le_sum (f := fun j => ∑ l, |Ca i j l| + |Cb i j|)
            (fun _ _ => by positivity) (Finset.mem_univ j)
      _ ≤ _ := Finset.single_le_sum (f := fun i => ∑ j, (∑ l, |Ca i j l| + |Cb i j|))
            (fun _ _ => by positivity) (Finset.mem_univ i)

lemma loc_bound (P : EllOp A) : ∃ C, 0 ≤ C ∧ ∀ f : M → ℝ, A.Smooth f → ∀ i,
    ∀ x ∈ tsupport (A.σ i), |P.loc i f x| ≤
      C * (‖iteratedFDeriv ℝ 1 (A.hat i f) (A.ch i x)‖ +
        ‖iteratedFDeriv ℝ 2 (A.hat i f) (A.ch i x)‖) := by
  obtain ⟨C, hC0, hC⟩ := coeff_bound A P
  refine ⟨4 * C, by positivity, fun f hf i x hx => ?_⟩
  rw [loc_eq A P hf i (A.σ_supp i hx)]
  set D1 := ‖iteratedFDeriv ℝ 1 (A.hat i f) (A.ch i x)‖
  set D2 := ‖iteratedFDeriv ℝ 2 (A.hat i f) (A.ch i x)‖
  have hD1 : 0 ≤ D1 := norm_nonneg _
  have hD2 : 0 ≤ D2 := norm_nonneg _
  have e2 : ∀ j l, |iteratedFDeriv ℝ 2 (A.hat i f) (A.ch i x) ![eb j, eb l]| ≤ D2 := by
    intro j l
    have := ContinuousMultilinearMap.le_opNorm (iteratedFDeriv ℝ 2 (A.hat i f) (A.ch i x))
      ![eb j, eb l]
    rw [show ∏ i : Fin 2, ‖(![eb j, eb l] : Fin 2 → R2) i‖ = 1 by
      simp [Fin.prod_univ_two], mul_one] at this
    rw [← Real.norm_eq_abs]
    exact this
  have e1 : ∀ j, |iteratedFDeriv ℝ 1 (A.hat i f) (A.ch i x) ![eb j]| ≤ D1 := by
    intro j
    have := ContinuousMultilinearMap.le_opNorm (iteratedFDeriv ℝ 1 (A.hat i f) (A.ch i x))
      ![eb j]
    rw [show ∏ i : Fin 1, ‖(![eb j] : Fin 1 → R2) i‖ = 1 by
      simp, mul_one] at this
    rw [← Real.norm_eq_abs]
    exact this
  have key : ∀ (a X D : ℝ), |a| ≤ C → |X| ≤ D → |a * X| ≤ C * D := fun a X D ha hX => by
    rw [abs_mul]
    exact mul_le_mul ha hX (abs_nonneg _) hC0
  calc _ ≤ |∑ j, ∑ l, P.a i (A.ch i x) j l *
          iteratedFDeriv ℝ 2 (A.hat i f) (A.ch i x) ![eb j, eb l]| +
        |∑ j, P.b i (A.ch i x) j * iteratedFDeriv ℝ 1 (A.hat i f) (A.ch i x) ![eb j]| :=
        abs_add_le _ _
    _ ≤ ∑ j : Fin 2, ∑ l : Fin 2, C * D2 + ∑ j : Fin 2, C * D1 := by
        gcongr
        · exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ =>
            (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun l _ =>
              key _ _ _ (hC i x hx j l).1 (e2 j l)))
        · exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ =>
            key _ _ _ (hC i x hx j 0).2 (e1 j))
    _ = 4 * C * D2 + 2 * C * D1 := by simp; ring
    _ ≤ 4 * C * (D1 + D2) := by nlinarith

lemma op_bound (P : EllOp A) : ∃ C, 0 ≤ C ∧ ∀ f : M → ℝ, A.Smooth f → ∀ β : ℝ,
    (∀ i, ∀ x ∈ tsupport (A.σ i), ‖iteratedFDeriv ℝ 1 (A.hat i f) (A.ch i x)‖ ≤ β ∧
      ‖iteratedFDeriv ℝ 2 (A.hat i f) (A.ch i x)‖ ≤ β) → ∀ x, |P.op f x| ≤ C * β := by
  obtain ⟨C, hC0, hC⟩ := loc_bound A P
  refine ⟨Fintype.card A.ι * (2 * C), by positivity, fun f hf β hβ x => ?_⟩
  have hβ0 : 0 ≤ β := by
    obtain ⟨i, hi⟩ := exists_sigma_ne A x
    exact (norm_nonneg _).trans (hβ i x (mem_tsupport_of_ne A hi)).1
  have hterm : ∀ i, |A.σ i x ^ 2 * P.loc i f x| ≤ 2 * C * β := by
    intro i
    by_cases hi : A.σ i x = 0
    · simp only [hi]
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul, abs_zero]
      positivity
    · have hxt := mem_tsupport_of_ne A hi
      have hl := hC f hf i x hxt
      obtain ⟨h1, h2⟩ := hβ i x hxt
      rw [abs_mul, abs_of_nonneg (sq_nonneg _)]
      calc A.σ i x ^ 2 * |P.loc i f x| ≤ 1 * (C * (β + β)) :=
            mul_le_mul (sigma_sq_le_one A i x) (hl.trans (by gcongr)) (abs_nonneg _) zero_le_one
        _ = 2 * C * β := by ring
  calc |P.op f x| = |∑ i, A.σ i x ^ 2 * P.loc i f x| := rfl
    _ ≤ ∑ i, |A.σ i x ^ 2 * P.loc i f x| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : A.ι, 2 * C * β := Finset.sum_le_sum fun i _ => hterm i
    _ = _ := by simp [Finset.sum_const, Finset.card_univ]; ring

/-- A bound on a continuous function on the compact space. -/
lemma bound_of_continuous {f : M → ℝ} (hf : Continuous f) : ∃ R, 0 ≤ R ∧ ∀ x, |f x| ≤ R := by
  obtain ⟨R, hR⟩ := isCompact_univ.exists_bound_of_continuousOn hf.continuousOn
  refine ⟨max R 0, le_max_right _ _, fun x => ?_⟩
  have := hR x (mem_univ x)
  rw [Real.norm_eq_abs] at this
  exact this.trans (le_max_left _ _)

end OpBound

end CoreB2

end Submission.Obl.SphereFlow__SurfaceParabolic__short_time
