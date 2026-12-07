import Mathlib
import Submission.Lib.BR3CharacteristicTools
import Submission.Obl.br3_inward_smooth_realization_of_averaged_trace.SmoothingDerivative

/-!
# The nonsmooth slice estimate

The assumed transverse estimate for globally `C²` functions is passed to the
Lipschitz profile `f`. We smooth `f` by the normalized bumps `bump n m`; at
points with kernel clearance in the depth domain the smoothings have the
coordinate and mixed-Hessian signs, so the transverse estimate applies to them
along any segment of strictly inward offsets. The smoothed coordinate
derivatives converge to `fderiv f` almost everywhere in the ambient space; by
Fubini this convergence holds almost everywhere on the parallel plane through
almost every offset (`goodOffsets`), and dominated convergence then gives the
estimate for `f` itself between any two good inward offsets with the same
coordinate.
-/

namespace Submission.Obl.br3_essential_gradient_offset_trace

open MeasureTheory Set Filter Topology Metric
open Submission.Lib.BR3CharacteristicTools
open Submission.Obl.br3_inward_smooth_realization_of_averaged_trace

/-- If a property holds almost everywhere in the ambient group, then for almost
every offset it holds almost everywhere on the translated image of any
measurable parameter map. -/
theorem ae_ae_add_of_ae {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [AddGroup X] [MeasurableAdd₂ X] {μ : Measure X} [μ.IsAddLeftInvariant] [SFinite μ]
    {ν : Measure Y} [SFinite ν] {L : Y → X} (hL : Measurable L) {p : X → Prop}
    (hp : ∀ᵐ z ∂μ, p z) : ∀ᵐ η ∂μ, ∀ᵐ q ∂ν, p (L q + η) := by
  set N := toMeasurable μ {z | ¬ p z} with hN
  have hN0 : μ N = 0 := by
    rw [hN, measure_toMeasurable]
    exact ae_iff.mp hp
  have hNm : MeasurableSet N := measurableSet_toMeasurable _ _
  let S : Set (X × Y) := {x | L x.2 + x.1 ∈ N}
  have hSm : MeasurableSet S := hNm.preimage ((hL.comp measurable_snd).add measurable_fst)
  have hS0 : (μ.prod ν) S = 0 := by
    rw [Measure.prod_apply_symm hSm]
    have h0 : ∀ y, μ ((fun x => (x, y)) ⁻¹' S) = 0 := by
      intro y
      change μ ((fun x => L y + x) ⁻¹' N) = 0
      rw [measure_preimage_add]
      exact hN0
    simp [h0]
  have hS : ∀ᵐ x ∂(μ.prod ν), x ∉ S := ae_iff.mpr (by simpa using hS0)
  filter_upwards [Measure.ae_ae_of_ae_prod hS] with η hη
  filter_upwards [hη] with q hq
  by_contra h
  exact hq (subset_toMeasurable μ {z | ¬ p z} h)

/-- The smoothing kernels: `rIn = 1/(m+2)` and `rOut = 2/(m+2)`. -/
noncomputable def bump (n m : ℕ) : ContDiffBump (0 : Fin (n + 1) → ℝ) where
  rIn := 1 / ((m : ℝ) + 2)
  rOut := 2 / ((m : ℝ) + 2)
  rIn_pos := by positivity
  rIn_lt_rOut := by
    have h : (0 : ℝ) < (m : ℝ) + 2 := by positivity
    rw [div_lt_div_iff_of_pos_right h]
    norm_num

theorem bump_rOut (n m : ℕ) : (bump n m).rOut = 2 / ((m : ℝ) + 2) := rfl

theorem tendsto_bump_rOut (n : ℕ) : Tendsto (fun m => (bump n m).rOut) atTop (𝓝 0) := by
  simp only [bump_rOut]
  exact tendsto_const_nhds.div_atTop
    (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)

theorem bump_rOut_le (n m : ℕ) : (bump n m).rOut ≤ 2 * (bump n m).rIn := by
  change 2 / ((m : ℝ) + 2) ≤ 2 * (1 / ((m : ℝ) + 2))
  rw [mul_one_div]

/-- Offsets on whose parallel plane all smoothed coordinate derivatives
converge almost everywhere to the coordinate derivatives of `f`. -/
def goodOffsets {n : ℕ} (c : Fin n → ℝ) (f : (Fin (n + 1) → ℝ) → ℝ) :
    Set (Fin (n + 1) → ℝ) :=
  {η | ∀ α : Fin (n + 1), ∀ᵐ q : ℝ × ℝ,
    Tendsto (fun m => fderiv ℝ (smooth (bump n m) f) (planeMap c q + η) (Pi.single α 1))
      atTop (𝓝 (fderiv ℝ f (planeMap c q + η) (Pi.single α 1)))}

/-- Almost every offset is good. -/
theorem ae_mem_goodOffsets {n : ℕ} (c : Fin n → ℝ) {K : NNReal}
    {f : (Fin (n + 1) → ℝ) → ℝ} (hf : LipschitzWith K f) :
    ∀ᵐ η : Fin (n + 1) → ℝ, η ∈ goodOffsets c f := by
  simp only [goodOffsets, mem_ofPred_eq]
  rw [ae_all_iff]
  intro α
  exact ae_ae_add_of_ae (planeMap c).continuous.measurable
    (ae_tendsto_fderiv_smooth (tendsto_bump_rOut n)
      (Eventually.of_forall fun m => bump_rOut_le n m) hf (Pi.single α 1))

/-- Good offsets are invariant under translation along the plane. -/
theorem planeMap_add_mem_goodOffsets {n : ℕ} (c : Fin n → ℝ)
    {f : (Fin (n + 1) → ℝ) → ℝ} {η : Fin (n + 1) → ℝ} (hη : η ∈ goodOffsets c f)
    (τ : ℝ × ℝ) : planeMap c τ + η ∈ goodOffsets c f := by
  intro α
  have h := (measurePreserving_add_right (volume : Measure (ℝ × ℝ)) τ).quasiMeasurePreserving.ae
    (hη α)
  filter_upwards [h] with q hq
  simpa only [map_add, add_assoc] using hq

/-- Every point of a small ball around a convex combination of two inward
offsets, translated along the plane over a compact patch of the strip, lies in
the depth domain. -/
theorem ball_subset_depthDomain {n : ℕ} {c : Fin n → ℝ} {E : Finset (Fin n × Fin n)}
    {Q' : Set (ℝ × ℝ)} {δ : ℝ} (hthick : thickening δ Q' ⊆ planeStrip)
    {η θ : Fin (n + 1) → ℝ} {r₁ r₂ : ℝ}
    (hb₁ : ball η r₁ ⊆ interior (depthCone c E)) (hb₂ : ball θ r₂ ⊆ interior (depthCone c E))
    (hηδ : ‖η‖ < δ / 2) (hθδ : ‖θ‖ < δ / 2) {ρ : ℝ} (hρ₁ : ρ ≤ r₁) (hρ₂ : ρ ≤ r₂)
    (hρδ : ρ ≤ δ / 2) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) {q : ℝ × ℝ} (hq : q ∈ Q') :
    ball (planeMap c q + ((1 - s) • η + s • θ)) ρ ⊆ depthDomain c E := by
  intro x hx
  set y := x - (planeMap c q + ((1 - s) • η + s • θ)) with hy
  have hyρ : ‖y‖ < ρ := by
    rw [hy, ← dist_eq_norm]
    exact mem_ball.mp hx
  have hηy : η + y ∈ depthCone c E := by
    apply interior_subset
    apply hb₁
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left]
    exact hyρ.trans_le hρ₁
  have hθy : θ + y ∈ depthCone c E := by
    apply interior_subset
    apply hb₂
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left]
    exact hyρ.trans_le hρ₂
  have hcomb : (1 - s) • (η + y) + s • (θ + y) ∈ depthCone c E :=
    convex_depthCone c E hηy hθy (by linarith [hs.2]) hs.1 (by ring)
  have hxeq : x = planeMap c q + ((1 - s) • (η + y) + s • (θ + y)) := by
    have h1 : (1 - s) • (η + y) + s • (θ + y) = ((1 - s) • η + s • θ) + y := by
      module
    rw [h1, hy]
    abel
  refine ⟨?_, ?_⟩
  · rw [hxeq, planeMap_add_mem_depthCone_iff]
    exact hcomb
  · -- the label coordinate stays in the open strip
    have hcoord : x (Fin.last n) = q.2 + (((1 - s) • η + s • θ) (Fin.last n) + y (Fin.last n)) := by
      rw [hy]
      simp only [Pi.sub_apply, Pi.add_apply, planeMap_last]
      ring
    have hw : ‖(1 - s) • η + s • θ‖ < δ / 2 := by
      calc
        _ ≤ ‖(1 - s) • η‖ + ‖s • θ‖ := norm_add_le _ _
        _ = (1 - s) * ‖η‖ + s * ‖θ‖ := by
          rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
            abs_of_nonneg (by linarith [hs.2]), abs_of_nonneg hs.1]
        _ < δ / 2 := by
          rcases eq_or_lt_of_le hs.1 with h0 | h0
          · subst h0
            simpa using hηδ
          · nlinarith [hs.2, norm_nonneg η, norm_nonneg θ]
    have hw' : |((1 - s) • η + s • θ) (Fin.last n)| < δ / 2 := by
      have := norm_le_pi_norm ((1 - s) • η + s • θ) (Fin.last n)
      rw [Real.norm_eq_abs] at this
      linarith
    have hy' : |y (Fin.last n)| < δ / 2 := by
      have := norm_le_pi_norm y (Fin.last n)
      rw [Real.norm_eq_abs] at this
      linarith
    have hmem : ((q.1, x (Fin.last n)) : ℝ × ℝ) ∈ planeStrip := by
      apply hthick
      rw [mem_thickening_iff]
      refine ⟨q, hq, ?_⟩
      rw [Prod.dist_eq]
      simp only [dist_self, Real.dist_eq]
      rw [hcoord]
      have : |q.2 + (((1 - s) • η + s • θ) (Fin.last n) + y (Fin.last n)) - q.2| < δ := by
        rw [add_sub_cancel_left]
        calc
          _ ≤ |((1 - s) • η + s • θ) (Fin.last n)| + |y (Fin.last n)| := abs_add_le _ _
          _ < δ / 2 + δ / 2 := add_lt_add hw' hy'
          _ = δ := by ring
      exact max_lt (by linarith [this, abs_nonneg (q.2 + (((1 - s) • η + s • θ) (Fin.last n)
        + y (Fin.last n)) - q.2)]) this
    exact hmem

/-- A unit coordinate vector has sup norm one. -/
theorem norm_single_one {n : ℕ} (α : Fin (n + 1)) :
    ‖(Pi.single α (1 : ℝ) : Fin (n + 1) → ℝ)‖ = 1 := by
  simp [Pi.norm_single]

/-- The smoothed coordinate derivatives are bounded by the Lipschitz constant. -/
theorem abs_fderiv_smooth_single_le {n : ℕ} {K : NNReal} {f : (Fin (n + 1) → ℝ) → ℝ}
    (hf : LipschitzWith K f) (m : ℕ) (x : Fin (n + 1) → ℝ) (α : Fin (n + 1)) :
    |fderiv ℝ (smooth (bump n m) f) x (Pi.single α 1)| ≤ K := by
  have h := norm_fderiv_smooth_le (bump n m) hf x (Pi.single α 1)
  rwa [norm_single_one, mul_one, Real.norm_eq_abs] at h

/-- The slice estimate for the Lipschitz profile itself, between two good
strictly inward offsets with the same `α` coordinate, from the transverse
estimate for smooth functions on one compact patch. -/
theorem slice_estimate_of_transverse {n : ℕ} {c : Fin n → ℝ} {E : Finset (Fin n × Fin n)}
    {d : Fin (n + 1) → ℝ} (hd : ∀ j, 0 ≤ d j) {K : NNReal} {f : (Fin (n + 1) → ℝ) → ℝ}
    (hf : LipschitzWith K f)
    (hinc : ∀ (z : Fin (n + 1) → ℝ) (j : Fin (n + 1)) (t : ℝ), z ∈ depthDomain c E → 0 ≤ t →
      z + t • Pi.single j 1 ∈ depthDomain c E →
      0 ≤ f (z + t • Pi.single j 1) - f z ∧ f (z + t • Pi.single j 1) - f z ≤ d j * t)
    (hrect : ∀ (z : Fin (n + 1) → ℝ) (j k : Fin (n + 1)) (t s : ℝ), j ≠ k → 0 ≤ t → 0 ≤ s →
      z ∈ depthDomain c E → z + t • Pi.single j 1 ∈ depthDomain c E →
      z + s • Pi.single k 1 ∈ depthDomain c E →
      z + t • Pi.single j 1 + s • Pi.single k 1 ∈ depthDomain c E →
      f (z + t • Pi.single j 1 + s • Pi.single k 1) - f (z + t • Pi.single j 1) -
        f (z + s • Pi.single k 1) + f z ≤ 0)
    {Q Q' : Set (ℝ × ℝ)} {M : ℝ} (hQ : IsCompact Q) (hQ'c : IsCompact Q')
    (hQ'W : Q' ⊆ planeStrip)
    (hest : ∀ (u : (Fin (n + 1) → ℝ) → ℝ), ContDiff ℝ 2 u →
      ∀ (α : Fin (n + 1)) (η θ : Fin (n + 1) → ℝ), η α = θ α →
      (∀ s : ℝ, s ∈ Set.Icc (0 : ℝ) 1 → ∀ q ∈ Q',
        (∀ β, 0 ≤ (fderiv ℝ u (planeMap c q + ((1 - s) • η + s • θ))) (Pi.single β 1) ∧
          (fderiv ℝ u (planeMap c q + ((1 - s) • η + s • θ))) (Pi.single β 1) ≤ d β) ∧
        (∀ β γ : Fin (n + 1), β ≠ γ →
          (fderiv ℝ (fun z => (fderiv ℝ u z) (Pi.single β 1))
            (planeMap c q + ((1 - s) • η + s • θ))) (Pi.single γ 1) ≤ 0)) →
      (∫ q in Q, |(fderiv ℝ u (planeMap c q + η)) (Pi.single α 1) -
        (fderiv ℝ u (planeMap c q + θ)) (Pi.single α 1)|) ≤ M * ‖η - θ‖) :
    ∃ δ₀ > 0, ∀ (α : Fin (n + 1)), ∀ η ∈ goodOffsets c f, ∀ θ ∈ goodOffsets c f,
      η ∈ interior (depthCone c E) → θ ∈ interior (depthCone c E) →
      ‖η‖ < δ₀ → ‖θ‖ < δ₀ → η α = θ α →
      (∫ q in Q, |fderiv ℝ f (planeMap c q + η) (Pi.single α 1) -
        fderiv ℝ f (planeMap c q + θ) (Pi.single α 1)|) ≤ M * ‖η - θ‖ := by
  obtain ⟨δ, hδ, hthick⟩ := hQ'c.exists_thickening_subset_open isOpen_planeStrip hQ'W
  refine ⟨δ / 2, half_pos hδ, ?_⟩
  intro α η hη θ hθ hηC hθC hηδ hθδ hηθ
  obtain ⟨r₁, hr₁, hb₁⟩ := Metric.isOpen_iff.mp isOpen_interior η hηC
  obtain ⟨r₂, hr₂, hb₂⟩ := Metric.isOpen_iff.mp isOpen_interior θ hθC
  set ρ := min (min r₁ r₂) (δ / 2) with hρ
  have hρpos : 0 < ρ := lt_min (lt_min hr₁ hr₂) (half_pos hδ)
  have hsmall : ∀ᶠ m in atTop, 2 * (bump n m).rOut ≤ ρ := by
    have h := (tendsto_bump_rOut n).const_mul 2
    rw [mul_zero] at h
    exact (h.eventually (gt_mem_nhds hρpos)).mono fun m hm => hm.le
  -- the smoothed functions satisfy the estimate eventually
  have hev : ∀ᶠ m in atTop,
      (∫ q in Q, |fderiv ℝ (smooth (bump n m) f) (planeMap c q + η) (Pi.single α 1) -
        fderiv ℝ (smooth (bump n m) f) (planeMap c q + θ) (Pi.single α 1)|) ≤ M * ‖η - θ‖ := by
    filter_upwards [hsmall] with m hm
    apply hest _ ((contDiff_smooth (bump n m) hf.continuous).of_le (by simp)) α η θ hηθ
    intro s hs q hq
    apply smooth_coordinate_signs (bump n m) hf.continuous hd hinc hrect
    exact ball_subset_depthDomain hthick hb₁ hb₂ hηδ hθδ
      (hm.trans ((min_le_left _ _).trans (min_le_left _ _)))
      (hm.trans ((min_le_left _ _).trans (min_le_right _ _)))
      (hm.trans (min_le_right _ _)) hs hq
  -- and converge to the integral for `f`
  have : IsFiniteMeasure (volume.restrict Q) :=
    isFiniteMeasure_restrict.mpr hQ.measure_lt_top.ne
  have hmeas (x : Fin (n + 1) → ℝ) (g : (Fin (n + 1) → ℝ) → ℝ) :
      Measurable (fun q : ℝ × ℝ => fderiv ℝ g (planeMap c q + x) (Pi.single α 1)) :=
    (measurable_fderiv_apply_const ℝ g (Pi.single α 1)).comp
      ((planeMap c).continuous.measurable.add_const x)
  have hlim : Tendsto (fun m => ∫ q in Q,
      |fderiv ℝ (smooth (bump n m) f) (planeMap c q + η) (Pi.single α 1) -
        fderiv ℝ (smooth (bump n m) f) (planeMap c q + θ) (Pi.single α 1)|) atTop
      (𝓝 (∫ q in Q, |fderiv ℝ f (planeMap c q + η) (Pi.single α 1) -
        fderiv ℝ f (planeMap c q + θ) (Pi.single α 1)|)) := by
    apply tendsto_integral_of_dominated_convergence (fun _ => 2 * (K : ℝ))
    · intro m
      exact (((hmeas η _).sub (hmeas θ _)).abs).aestronglyMeasurable
    · exact integrable_const _
    · intro m
      refine Eventually.of_forall fun q => ?_
      rw [Real.norm_eq_abs, abs_abs]
      calc
        _ ≤ |fderiv ℝ (smooth (bump n m) f) (planeMap c q + η) (Pi.single α 1)| +
            |fderiv ℝ (smooth (bump n m) f) (planeMap c q + θ) (Pi.single α 1)| :=
          abs_sub _ _
        _ ≤ (K : ℝ) + K := add_le_add (abs_fderiv_smooth_single_le hf m _ α)
            (abs_fderiv_smooth_single_le hf m _ α)
        _ = 2 * K := by ring
    · filter_upwards [ae_restrict_of_ae (hη α), ae_restrict_of_ae (hθ α)] with q h₁ h₂
      exact (h₁.sub h₂).abs
  exact le_of_tendsto hlim hev

/-- The slice estimate in the form used by the trace construction: one conull
set of good offsets, invariant under plane translations, such that over every
compact patch of the strip the coordinate derivatives of `f` on the parallel
planes through good strictly inward offsets are `L¹`-Lipschitz along each
coordinate hyperplane. -/
theorem exists_good_offsets_slice_estimate {n : ℕ} (c : Fin n → ℝ)
    (E : Finset (Fin n × Fin n)) {d : Fin (n + 1) → ℝ} (hd : ∀ j, 0 ≤ d j) {K : NNReal}
    {f : (Fin (n + 1) → ℝ) → ℝ} (hf : LipschitzWith K f)
    (hinc : ∀ (z : Fin (n + 1) → ℝ) (j : Fin (n + 1)) (t : ℝ), z ∈ depthDomain c E → 0 ≤ t →
      z + t • Pi.single j 1 ∈ depthDomain c E →
      0 ≤ f (z + t • Pi.single j 1) - f z ∧ f (z + t • Pi.single j 1) - f z ≤ d j * t)
    (hrect : ∀ (z : Fin (n + 1) → ℝ) (j k : Fin (n + 1)) (t s : ℝ), j ≠ k → 0 ≤ t → 0 ≤ s →
      z ∈ depthDomain c E → z + t • Pi.single j 1 ∈ depthDomain c E →
      z + s • Pi.single k 1 ∈ depthDomain c E →
      z + t • Pi.single j 1 + s • Pi.single k 1 ∈ depthDomain c E →
      f (z + t • Pi.single j 1 + s • Pi.single k 1) - f (z + t • Pi.single j 1) -
        f (z + s • Pi.single k 1) + f z ≤ 0)
    (htrans : ∀ (Q : Set (ℝ × ℝ)), IsCompact Q → Q ⊆ planeStrip →
      ∃ (Q' : Set (ℝ × ℝ)) (M : ℝ), IsCompact Q' ∧ Q ⊆ interior Q' ∧ Q' ⊆ planeStrip ∧
        0 ≤ M ∧ ∀ (u : (Fin (n + 1) → ℝ) → ℝ), ContDiff ℝ 2 u →
        ∀ (α : Fin (n + 1)) (η θ : Fin (n + 1) → ℝ), η α = θ α →
        (∀ s : ℝ, s ∈ Set.Icc (0 : ℝ) 1 → ∀ q ∈ Q',
          (∀ β, 0 ≤ (fderiv ℝ u (planeMap c q + ((1 - s) • η + s • θ))) (Pi.single β 1) ∧
            (fderiv ℝ u (planeMap c q + ((1 - s) • η + s • θ))) (Pi.single β 1) ≤ d β) ∧
          (∀ β γ : Fin (n + 1), β ≠ γ →
            (fderiv ℝ (fun z => (fderiv ℝ u z) (Pi.single β 1))
              (planeMap c q + ((1 - s) • η + s • θ))) (Pi.single γ 1) ≤ 0)) →
        (∫ q in Q, |(fderiv ℝ u (planeMap c q + η)) (Pi.single α 1) -
          (fderiv ℝ u (planeMap c q + θ)) (Pi.single α 1)|) ≤ M * ‖η - θ‖) :
    ∃ G : Set (Fin (n + 1) → ℝ), (∀ᵐ η, η ∈ G) ∧
      (∀ η ∈ G, ∀ τ : ℝ × ℝ, planeMap c τ + η ∈ G) ∧
      ∀ (Q : Set (ℝ × ℝ)), IsCompact Q → Q ⊆ planeStrip → ∃ δ₀ > 0, ∃ M ≥ 0,
        ∀ (α : Fin (n + 1)), ∀ η ∈ G, ∀ θ ∈ G,
        η ∈ interior (depthCone c E) → θ ∈ interior (depthCone c E) →
        ‖η‖ < δ₀ → ‖θ‖ < δ₀ → η α = θ α →
        (∫ q in Q, |fderiv ℝ f (planeMap c q + η) (Pi.single α 1) -
          fderiv ℝ f (planeMap c q + θ) (Pi.single α 1)|) ≤ M * ‖η - θ‖ := by
  refine ⟨goodOffsets c f, ae_mem_goodOffsets c hf,
    fun η hη τ => planeMap_add_mem_goodOffsets c hη τ, ?_⟩
  intro Q hQ hQW
  obtain ⟨Q', M, hQ'c, -, hQ'W, hM, hest⟩ := htrans Q hQ hQW
  obtain ⟨δ₀, hδ₀, h⟩ :=
    slice_estimate_of_transverse hd hf hinc hrect hQ hQ'c hQ'W hest
  exact ⟨δ₀, hδ₀, M, hM, h⟩

end Submission.Obl.br3_essential_gradient_offset_trace
