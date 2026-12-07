import Mathlib

set_option maxSynthPendingDepth 3

namespace Submission.Obl.SphereFlow__ThreeD__type_one_roundness
namespace LengthAnalysis

open MeasureTheory Set intervalIntegral Filter Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- Cauchy–Schwarz for a positive semidefinite symmetric bilinear form. -/
theorem abs_apply_le_sqrt_mul (B : E →L[ℝ] E →L[ℝ] ℝ) (hsymm : ∀ v w, B v w = B w v)
    (hpsd : ∀ v, 0 ≤ B v v) (v w : E) : |B v w| ≤ √(B v v) * √(B w w) := by
  have h : ∀ x : ℝ, 0 ≤ B w w * (x * x) + (2 * B v w) * x + B v v := by
    intro x
    have := hpsd (v + x • w)
    simp only [map_add, map_smul, _root_.add_apply, _root_.smul_apply,
      smul_eq_mul] at this
    rw [hsymm w v] at this
    linarith
  have hd := discrim_le_zero h
  unfold discrim at hd
  rw [← Real.sqrt_mul (hpsd v)]
  apply Real.abs_le_sqrt
  nlinarith [hd]

omit [FiniteDimensional ℝ E] in
lemma sqrt_apply_le (B : E →L[ℝ] E →L[ℝ] ℝ) (x : E) : √(B x x) ≤ √‖B‖ * ‖x‖ := by
  have h1 : B x x ≤ ‖B‖ * ‖x‖ * ‖x‖ :=
    (le_abs_self _).trans (by simpa [Real.norm_eq_abs] using B.le_opNorm₂ x x)
  calc √(B x x) ≤ √(‖B‖ * ‖x‖ ^ 2) := Real.sqrt_le_sqrt (by nlinarith [h1])
    _ = √‖B‖ * ‖x‖ := by rw [Real.sqrt_mul (norm_nonneg _), Real.sqrt_sq (norm_nonneg _)]

omit [FiniteDimensional ℝ E] in
lemma continuous_sqrt_apply (B : E →L[ℝ] E →L[ℝ] ℝ) : Continuous (fun x => √(B x x)) := by
  fun_prop

omit [FiniteDimensional ℝ E] in
lemma intervalIntegrable_sqrt_apply (B : E →L[ℝ] E →L[ℝ] ℝ) {f : ℝ → E} {a b : ℝ}
    (hf : IntervalIntegrable f volume a b) :
    IntervalIntegrable (fun s => √(B (f s) (f s))) volume a b := by
  refine (hf.norm.const_mul (√‖B‖)).mono_fun' ?_ ?_
  · exact (continuous_sqrt_apply B).comp_aestronglyMeasurable hf.def'.aestronglyMeasurable
  · refine Filter.Eventually.of_forall (fun s => ?_)
    show ‖√(B (f s) (f s))‖ ≤ √‖B‖ * ‖f s‖
    rw [Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    exact sqrt_apply_le B (f s)

/-- The `B`-seminorm of an integral is at most the integral of the `B`-seminorm. -/
theorem sqrt_integral_le (B : E →L[ℝ] E →L[ℝ] ℝ) (hsymm : ∀ v w, B v w = B w v)
    (hpsd : ∀ v, 0 ≤ B v v) {f : ℝ → E} {a b : ℝ} (hab : a ≤ b)
    (hf : IntervalIntegrable f volume a b) :
    √(B (∫ s in a..b, f s) (∫ s in a..b, f s)) ≤ ∫ s in a..b, √(B (f s) (f s)) := by
  have hI0 : 0 ≤ ∫ s in a..b, √(B (f s) (f s)) :=
    intervalIntegral.integral_nonneg hab (fun s _ => Real.sqrt_nonneg _)
  rcases (Real.sqrt_nonneg (B (∫ s in a..b, f s) (∫ s in a..b, f s))).eq_or_lt with h0 | hpos
  · rw [← h0]; exact hI0
  · have key : B (∫ s in a..b, f s) (∫ s in a..b, f s) ≤
        √(B (∫ s in a..b, f s) (∫ s in a..b, f s)) * ∫ s in a..b, √(B (f s) (f s)) := by
      calc B (∫ s in a..b, f s) (∫ s in a..b, f s)
          = ∫ s in a..b, B (∫ s in a..b, f s) (f s) :=
            ((B (∫ s in a..b, f s)).intervalIntegral_comp_comm hf).symm
        _ ≤ ∫ s in a..b, √(B (∫ s in a..b, f s) (∫ s in a..b, f s)) * √(B (f s) (f s)) := by
            apply intervalIntegral.integral_mono_on hab
            · exact ⟨(B (∫ s in a..b, f s)).integrable_comp hf.1,
                (B (∫ s in a..b, f s)).integrable_comp hf.2⟩
            · exact (intervalIntegrable_sqrt_apply B hf).const_mul _
            · intro s _
              exact (le_abs_self _).trans
                (abs_apply_le_sqrt_mul B hsymm hpsd (∫ s in a..b, f s) (f s))
        _ = √(B (∫ s in a..b, f s) (∫ s in a..b, f s)) * ∫ s in a..b, √(B (f s) (f s)) :=
            intervalIntegral.integral_const_mul _ _
    have h2 : √(B (∫ s in a..b, f s) (∫ s in a..b, f s)) *
        √(B (∫ s in a..b, f s) (∫ s in a..b, f s)) ≤
        √(B (∫ s in a..b, f s) (∫ s in a..b, f s)) * ∫ s in a..b, √(B (f s) (f s)) := by
      rw [Real.mul_self_sqrt (hpsd _)]; exact key
    exact le_of_mul_le_mul_left h2 hpos

/-! ### Lipschitz curves: a.e. differentiability, bounded derivative, FTC -/

lemma ae_differentiableAt_of_lipschitzOn {z : ℝ → E} {a b : ℝ} {Kz : NNReal}
    (hz : LipschitzOnWith Kz z (Icc a b)) :
    ∀ᵐ x, x ∈ Ioo a b → DifferentiableAt ℝ z x := by
  filter_upwards [hz.ae_differentiableWithinAt_of_mem_real] with x hx hxIoo
  exact (hx (Ioo_subset_Icc_self hxIoo)).differentiableAt (Icc_mem_nhds hxIoo.1 hxIoo.2)

omit [FiniteDimensional ℝ E] in
lemma norm_deriv_le_of_mem_Ioo {z : ℝ → E} {a b : ℝ} {Kz : NNReal}
    (hz : LipschitzOnWith Kz z (Icc a b)) {x : ℝ} (hx : x ∈ Ioo a b) : ‖deriv z x‖ ≤ Kz :=
  norm_deriv_le_of_lipschitzOn (Icc_mem_nhds hx.1 hx.2) hz

lemma intervalIntegrable_deriv_of_lipschitzOn {z : ℝ → E} {a b : ℝ} (hab : a ≤ b) {Kz : NNReal}
    (hz : LipschitzOnWith Kz z (Icc a b)) : IntervalIntegrable (deriv z) volume a b := by
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hab]
  refine IntegrableOn.of_bound measure_Ioo_lt_top (aestronglyMeasurable_deriv z _) Kz ?_
  rw [ae_restrict_iff' measurableSet_Ioo]
  exact Eventually.of_forall (fun x hx => norm_deriv_le_of_mem_Ioo hz hx)

/-- Fundamental theorem of calculus for a Lipschitz curve in a finite-dimensional space. -/
lemma integral_deriv_eq_sub_of_lipschitzOn {z : ℝ → E} {a b : ℝ} {Kz : NNReal}
    (hz : LipschitzOnWith Kz z (Icc a b)) {s t : ℝ} (hs : s ∈ Icc a b) (ht : t ∈ Icc a b)
    (hst : s ≤ t) : ∫ r in s..t, deriv z r = z t - z s := by
  have hsub : Icc s t ⊆ Icc a b := Icc_subset_Icc hs.1 ht.2
  have hz' : LipschitzOnWith Kz z (Icc s t) := hz.mono hsub
  have hint : IntervalIntegrable (deriv z) volume s t :=
    intervalIntegrable_deriv_of_lipschitzOn hst hz'
  have hdiff : ∀ᵐ x, x ∈ Ioo s t → DifferentiableAt ℝ z x := ae_differentiableAt_of_lipschitzOn hz'
  refine (SeparatingDual.eq_iff_forall_dual_eq (R := ℝ)).2 fun g => ?_
  rw [← g.intervalIntegral_comp_comm hint, map_sub]
  have hgz : LipschitzOnWith (‖g‖₊ * Kz) (g ∘ z) (uIcc s t) := by
    rw [uIcc_of_le hst]; exact g.lipschitzWith.comp_lipschitzOnWith hz'
  have hAC := hgz.absolutelyContinuousOnInterval
  have h1 : ∀ᵐ x ∂volume, x ≠ t := by simp [ae_iff, measure_singleton]
  calc ∫ x in s..t, g (deriv z x) = ∫ x in s..t, deriv (g ∘ z) x := by
        apply intervalIntegral.integral_congr_ae
        filter_upwards [hdiff, h1] with x hx hxt hxI
        rw [uIoc_of_le hst] at hxI
        have hxIoo : x ∈ Ioo s t := ⟨hxI.1, lt_of_le_of_ne hxI.2 hxt⟩
        exact ((g.hasFDerivAt.comp_hasDerivAt x (hx hxIoo).hasDerivAt).deriv).symm
    _ = g (z t) - g (z s) := hAC.integral_deriv_eq_sub

/-- Integrability of continuous expressions in `G (z s)` and `deriv z s`. -/
lemma intervalIntegrable_comp_deriv (G : E → E →L[ℝ] E →L[ℝ] ℝ) {K : Set E} (hKc : IsCompact K)
    (hG : ContinuousOn G K) {z : ℝ → E} {a b : ℝ} (hab : a ≤ b) {Kz : NNReal}
    (hz : LipschitzOnWith Kz z (Icc a b)) (hzK : ∀ s ∈ Icc a b, z s ∈ K)
    {g : (E →L[ℝ] E →L[ℝ] ℝ) × E → ℝ} (hg : Continuous g) :
    IntervalIntegrable (fun s => g (G (z s), deriv z s)) volume a b := by
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hab]
  have hGz : ContinuousOn (fun s => G (z s)) (Ioo a b) :=
    (hG.comp hz.continuousOn (fun s hs => hzK s hs)).mono Ioo_subset_Icc_self
  have hmeas : AEStronglyMeasurable (fun s => g (G (z s), deriv z s))
      (volume.restrict (Ioo a b)) :=
    hg.comp_aestronglyMeasurable ((hGz.aestronglyMeasurable measurableSet_Ioo).prodMk
      (aestronglyMeasurable_deriv z _))
  have hcpt : IsCompact ((G '' K) ×ˢ Metric.closedBall (0 : E) Kz) :=
    (hKc.image_of_continuousOn hG).prod (isCompact_closedBall _ _)
  obtain ⟨C, hC⟩ := hcpt.exists_bound_of_continuousOn hg.continuousOn
  refine IntegrableOn.of_bound measure_Ioo_lt_top hmeas C ?_
  rw [ae_restrict_iff' measurableSet_Ioo]
  refine Eventually.of_forall (fun s hs => hC _ ?_)
  refine ⟨mem_image_of_mem G (hzK s (Ioo_subset_Icc_self hs)), ?_⟩
  simpa using norm_deriv_le_of_mem_Ioo hz hs

/-! ### Local estimates -/

omit [FiniteDimensional ℝ E] in
/-- Perturbation of the `B`-speed. -/
lemma sqrt_le_sqrt_add_of_norm_sub_le (B B' : E →L[ℝ] E →L[ℝ] ℝ) (hpsd : ∀ v, 0 ≤ B' v v)
    {θ : ℝ} (hθ : 0 ≤ θ) (hBB : ‖B - B'‖ ≤ θ ^ 2) (v : E) :
    √(B v v) ≤ √(B' v v) + θ * ‖v‖ := by
  have h1 : B v v ≤ B' v v + θ ^ 2 * ‖v‖ ^ 2 := by
    have h2 : |(B - B') v v| ≤ ‖B - B'‖ * ‖v‖ * ‖v‖ := by
      simpa [Real.norm_eq_abs] using (B - B').le_opNorm₂ v v
    have h3 : (B - B') v v = B v v - B' v v := by simp
    rw [h3] at h2
    have h4 : ‖B - B'‖ * ‖v‖ * ‖v‖ ≤ θ ^ 2 * ‖v‖ ^ 2 := by
      rw [sq ‖v‖, ← mul_assoc]; gcongr
    linarith [le_abs_self (B v v - B' v v)]
  rw [Real.sqrt_le_left (by positivity)]
  have h5 : 0 ≤ √(B' v v) * (θ * ‖v‖) := by positivity
  nlinarith [Real.sq_sqrt (hpsd v)]

omit [FiniteDimensional ℝ E] in
/-- The segment bound, perturbed to a constant metric. -/
lemma dist_le_of_seg (G : E → E →L[ℝ] E →L[ℝ] ℝ) {K : Set E} (hK : Convex ℝ K)
    (hpsd : ∀ u ∈ K, ∀ v, 0 ≤ G u v v) (d : E → E → ℝ)
    (hseg : ∀ u ∈ K, ∀ w ∈ K,
      d u w ≤ ∫ τ in (0:ℝ)..1, √(G (u + τ • (w - u)) (w - u) (w - u)))
    {θ δ : ℝ} (hθ : 0 ≤ θ)
    (hUC : ∀ p ∈ K, ∀ q ∈ K, dist p q < δ → dist (G p) (G q) < θ ^ 2)
    {u w : E} (hu : u ∈ K) (hw : w ∈ K) (huw : ‖w - u‖ < δ) :
    d u w ≤ √(G u (w - u) (w - u)) + θ * ‖w - u‖ := by
  refine (hseg u hu w hw).trans ?_
  have hbound : ∀ τ ∈ Set.uIoc (0:ℝ) 1, ‖√(G (u + τ • (w - u)) (w - u) (w - u))‖ ≤
      √(G u (w - u) (w - u)) + θ * ‖w - u‖ := by
    intro τ hτ
    rw [uIoc_of_le zero_le_one] at hτ
    rw [Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    have hmem : u + τ • (w - u) ∈ K := hK.add_smul_sub_mem hu hw ⟨hτ.1.le, hτ.2⟩
    have hdist : dist (u + τ • (w - u)) u < δ := by
      rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hτ.1.le]
      calc τ * ‖w - u‖ ≤ 1 * ‖w - u‖ := by gcongr; exact hτ.2
        _ < δ := by rw [one_mul]; exact huw
    have hG := hUC _ hmem u hu hdist
    rw [dist_eq_norm] at hG
    exact sqrt_le_sqrt_add_of_norm_sub_le _ _ (hpsd u hu) hθ hG.le _
  have := intervalIntegral.norm_integral_le_of_norm_le_const hbound
  rw [sub_zero, abs_one, mul_one] at this
  exact (le_abs_self _).trans (by rwa [← Real.norm_eq_abs])

/-- Chaining local estimates along a uniform partition. -/
lemma partition_bound {a b c δ : ℝ} (hab : a ≤ b) (hδ : 0 < δ) (φ : ℝ → ℝ → ℝ) (F : ℝ → ℝ)
    (htri : ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, ∀ u ∈ Icc a b, φ s u ≤ φ s t + φ t u)
    (hloc : ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, s ≤ t → t - s < δ →
      φ s t ≤ F t - F s + c * (t - s)) :
    φ a b ≤ F b - F a + c * (b - a) := by
  obtain ⟨n, hn⟩ := exists_nat_gt ((b - a) / δ)
  have hn0 : (0 : ℝ) < n := lt_of_le_of_lt (div_nonneg (sub_nonneg.2 hab) hδ.le) hn
  set h := (b - a) / n with hh
  have hh0 : 0 ≤ h := div_nonneg (sub_nonneg.2 hab) hn0.le
  have hnh : (n : ℝ) * h = b - a := by rw [hh]; field_simp
  have hhδ : h < δ := by
    rw [hh, div_lt_iff₀ hn0]; rw [div_lt_iff₀ hδ] at hn; linarith
  have hmem : ∀ k : ℕ, k ≤ n → a + k * h ∈ Icc a b := by
    intro k hk
    constructor
    · have : 0 ≤ (k : ℝ) * h := mul_nonneg (Nat.cast_nonneg k) hh0
      linarith
    · have : (k : ℝ) * h ≤ n * h := mul_le_mul_of_nonneg_right (by exact_mod_cast hk) hh0
      linarith
  have key : ∀ k : ℕ, k ≤ n → φ a (a + k * h) ≤ F (a + k * h) - F a + c * (k * h) := by
    intro k
    induction k with
    | zero =>
      intro _
      have := hloc a ⟨le_rfl, hab⟩ a ⟨le_rfl, hab⟩ le_rfl (by simpa using hδ)
      simpa using this
    | succ k ih =>
      intro hk
      have hk' : k ≤ n := Nat.le_of_succ_le hk
      have h1 := htri a ⟨le_rfl, hab⟩ (a + k * h) (hmem k hk') (a + ((k + 1 : ℕ) : ℝ) * h)
        (hmem (k + 1) hk)
      have h2 := hloc (a + k * h) (hmem k hk') (a + ((k + 1 : ℕ) : ℝ) * h) (hmem (k + 1) hk)
        (by push_cast; nlinarith) (by push_cast; linarith)
      have h3 := ih hk'
      push_cast at h1 h2 h3 ⊢
      linarith
  have := key n le_rfl
  rw [hnh, show a + (b - a) = b by ring] at this
  exact this

/-- Local estimate along a Lipschitz curve. -/
lemma local_estimate (G : E → E →L[ℝ] E →L[ℝ] ℝ) {K : Set E}
    (hK : Convex ℝ K) (hKc : IsCompact K) (hG : ContinuousOn G K)
    (hsymm : ∀ u ∈ K, ∀ v w, G u v w = G u w v) (hpsd : ∀ u ∈ K, ∀ v, 0 ≤ G u v v)
    (d : E → E → ℝ)
    (hseg : ∀ u ∈ K, ∀ w ∈ K,
      d u w ≤ ∫ τ in (0:ℝ)..1, √(G (u + τ • (w - u)) (w - u) (w - u)))
    {z : ℝ → E} {a b : ℝ} {Kz : NNReal} (hz : LipschitzOnWith Kz z (Icc a b))
    (hzK : ∀ s ∈ Icc a b, z s ∈ K)
    {θ δ : ℝ} (hθ : 0 ≤ θ)
    (hUC : ∀ p ∈ K, ∀ q ∈ K, dist p q < δ → dist (G p) (G q) < θ ^ 2)
    {s t : ℝ} (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) (hst : s ≤ t) (hδ : Kz * (t - s) < δ) :
    d (z s) (z t) ≤
      (∫ r in s..t, √(G (z r) (deriv z r) (deriv z r))) + 2 * θ * Kz * (t - s) := by
  have hsub : Icc s t ⊆ Icc a b := Icc_subset_Icc hs.1 ht.2
  have hzs := hzK s hs
  have hzt := hzK t ht
  have hΔ : ‖z t - z s‖ ≤ Kz * (t - s) := by
    have := hz.dist_le_mul t ht s hs
    rwa [dist_eq_norm, Real.dist_eq, abs_of_nonneg (sub_nonneg.2 hst)] at this
  have h1 := dist_le_of_seg G hK hpsd d hseg hθ hUC hzs hzt (hΔ.trans_lt hδ)
  have hint : IntervalIntegrable (deriv z) volume s t :=
    intervalIntegrable_deriv_of_lipschitzOn hst (hz.mono hsub)
  have h2 : √(G (z s) (z t - z s) (z t - z s)) ≤
      ∫ r in s..t, √(G (z s) (deriv z r) (deriv z r)) := by
    rw [← integral_deriv_eq_sub_of_lipschitzOn hz hs ht hst]
    exact sqrt_integral_le (G (z s)) (hsymm _ hzs) (hpsd _ hzs) hst hint
  have hφint : IntervalIntegrable (fun r => √(G (z r) (deriv z r) (deriv z r))) volume s t :=
    intervalIntegrable_comp_deriv G hKc hG hst (hz.mono hsub) (fun r hr => hzK r (hsub hr))
      (g := fun p => √(p.1 p.2 p.2)) (by fun_prop)
  have h3 : ∫ r in s..t, √(G (z s) (deriv z r) (deriv z r)) ≤
      ∫ r in s..t, (√(G (z r) (deriv z r) (deriv z r)) + θ * Kz) := by
    apply intervalIntegral.integral_mono_on_of_le_Ioo hst (intervalIntegrable_sqrt_apply _ hint)
      (hφint.add intervalIntegrable_const)
    intro r hr
    have hrab : r ∈ Ioo a b := ⟨lt_of_le_of_lt hs.1 hr.1, lt_of_lt_of_le hr.2 ht.2⟩
    have hrI : r ∈ Icc a b := Ioo_subset_Icc_self hrab
    have hdist : dist (z s) (z r) < δ := by
      have := hz.dist_le_mul s hs r hrI
      rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (by linarith [hr.1])] at this
      calc dist (z s) (z r) ≤ Kz * (r - s) := this
        _ ≤ Kz * (t - s) := by gcongr; exact hr.2.le
        _ < δ := hδ
    have hGG := hUC _ hzs _ (hzK r hrI) hdist
    rw [dist_eq_norm] at hGG
    have := sqrt_le_sqrt_add_of_norm_sub_le (G (z s)) (G (z r)) (hpsd _ (hzK r hrI)) hθ hGG.le
      (deriv z r)
    have hd : ‖deriv z r‖ ≤ Kz := norm_deriv_le_of_mem_Ioo hz hrab
    calc √(G (z s) (deriv z r) (deriv z r))
        ≤ √(G (z r) (deriv z r) (deriv z r)) + θ * ‖deriv z r‖ := this
      _ ≤ √(G (z r) (deriv z r) (deriv z r)) + θ * Kz := by gcongr
  rw [intervalIntegral.integral_add hφint intervalIntegrable_const, intervalIntegral.integral_const,
    smul_eq_mul] at h3
  have h4 : θ * ‖z t - z s‖ ≤ θ * (Kz * (t - s)) := mul_le_mul_of_nonneg_left hΔ hθ
  linarith

/-- Length of a Lipschitz curve bounds a distance with the segment property. -/
theorem dist_le_length_of_lipschitz (G : E → E →L[ℝ] E →L[ℝ] ℝ) {K : Set E}
    (hK : Convex ℝ K) (hKc : IsCompact K) (hG : ContinuousOn G K)
    (hsymm : ∀ u ∈ K, ∀ v w, G u v w = G u w v) (hpsd : ∀ u ∈ K, ∀ v, 0 ≤ G u v v)
    (d : E → E → ℝ) (htri : ∀ u ∈ K, ∀ v ∈ K, ∀ w ∈ K, d u w ≤ d u v + d v w)
    (hseg : ∀ u ∈ K, ∀ w ∈ K,
      d u w ≤ ∫ τ in (0:ℝ)..1, √(G (u + τ • (w - u)) (w - u) (w - u)))
    {z : ℝ → E} {a b : ℝ} (hab : a ≤ b) {Kz : NNReal} (hz : LipschitzOnWith Kz z (Icc a b))
    (hzK : ∀ s ∈ Icc a b, z s ∈ K) :
    d (z a) (z b) ≤ ∫ s in a..b, √(G (z s) (deriv z s) (deriv z s)) := by
  have hφint : IntervalIntegrable (fun r => √(G (z r) (deriv z r) (deriv z r))) volume a b :=
    intervalIntegrable_comp_deriv G hKc hG hab hz hzK (g := fun p => √(p.1 p.2 p.2))
      (by fun_prop)
  refine le_of_forall_pos_le_add (fun ε hε => ?_)
  have hKab : 0 ≤ (Kz : ℝ) * (b - a) := mul_nonneg Kz.2 (sub_nonneg.2 hab)
  set θ : ℝ := ε / (2 * (Kz * (b - a) + 1)) with hθdef
  have hθ : 0 < θ := by positivity
  have hθε : 2 * θ * Kz * (b - a) ≤ ε := by
    have hpos : (0 : ℝ) < Kz * (b - a) + 1 := by linarith
    have : 2 * θ * Kz * (b - a) = ε * (Kz * (b - a) / (Kz * (b - a) + 1)) := by
      rw [hθdef]; field_simp
    rw [this]
    have h1 : Kz * (b - a) / (Kz * (b - a) + 1) ≤ 1 := by
      rw [div_le_one hpos]; linarith
    nlinarith
  obtain ⟨δ, hδ, hUC⟩ := Metric.uniformContinuousOn_iff.1
    (hKc.uniformContinuousOn_of_continuous hG) (θ ^ 2) (by positivity)
  have hδ' : 0 < δ / (Kz + 1) := by positivity
  let F : ℝ → ℝ := fun t => ∫ r in a..t, √(G (z r) (deriv z r) (deriv z r))
  have hloc : ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, s ≤ t → t - s < δ / (Kz + 1) →
      d (z s) (z t) ≤ F t - F s + 2 * θ * Kz * (t - s) := by
    intro s hs t ht hst hts
    have hKts : (Kz : ℝ) * (t - s) < δ := by
      rw [lt_div_iff₀ (by positivity)] at hts
      nlinarith [Kz.2]
    have := local_estimate G hK hKc hG hsymm hpsd d hseg hz hzK hθ.le hUC hs ht hst hKts
    have hFts : F t - F s = ∫ r in s..t, √(G (z r) (deriv z r) (deriv z r)) :=
      intervalIntegral.integral_interval_sub_left
        (hφint.mono_set (uIcc_subset_uIcc left_mem_uIcc (Icc_subset_uIcc ht)))
        (hφint.mono_set (uIcc_subset_uIcc left_mem_uIcc (Icc_subset_uIcc hs)))
    rw [hFts]; exact this
  have htri' : ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, ∀ u ∈ Icc a b,
      d (z s) (z u) ≤ d (z s) (z t) + d (z t) (z u) :=
    fun s hs t ht u hu => htri _ (hzK s hs) _ (hzK t ht) _ (hzK u hu)
  have := partition_bound hab hδ' (fun s t => d (z s) (z t)) F htri' hloc
  simp only [F, intervalIntegral.integral_same, sub_zero] at this
  linarith

omit [FiniteDimensional ℝ E] in
lemma sqrt_apply_smul (B : E →L[ℝ] E →L[ℝ] ℝ) (c : ℝ) (v : E) :
    √(B (c • v) (c • v)) = |c| * √(B v v) := by
  have : B (c • v) (c • v) = c ^ 2 * B v v := by
    simp only [map_smul, _root_.smul_apply, smul_eq_mul]; ring
  rw [this, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs]

lemma sqrt_apply_add_le (B : E →L[ℝ] E →L[ℝ] ℝ) (hsymm : ∀ v w, B v w = B w v)
    (hpsd : ∀ v, 0 ≤ B v v) (x y : E) : √(B (x + y) (x + y)) ≤ √(B x x) + √(B y y) := by
  rw [Real.sqrt_le_left (by positivity)]
  have h1 := abs_apply_le_sqrt_mul B hsymm hpsd x y
  have hexp : B (x + y) (x + y) = B x x + 2 * B x y + B y y := by
    simp only [map_add, _root_.add_apply]; rw [hsymm y x]; ring
  rw [hexp]
  nlinarith [Real.sq_sqrt (hpsd x), Real.sq_sqrt (hpsd y), le_abs_self (B x y)]

/-- A sharp local lower bound on the distance bounds the speed. -/
theorem sqrt_le_of_dist (B : E →L[ℝ] E →L[ℝ] ℝ) (hsymm : ∀ v w, B v w = B w v)
    (hpsd : ∀ v, 0 ≤ B v v) (d : E → E → ℝ) {u₀ : E}
    (hlow : ∀ ε > 0, ∃ r > 0, ∀ u ∈ Metric.ball u₀ r, ∀ w ∈ Metric.ball u₀ r,
      (1 - ε) * √(B (w - u) (w - u)) ≤ d u w)
    {y : ℝ → E} {s : ℝ} {v : E} (hy : HasDerivAt y v s) (hys : y s = u₀) {L : ℝ}
    (hd : ∀ᶠ t in 𝓝 s, d (y s) (y t) ≤ L * |t - s|) :
    √(B v v) ≤ L := by
  have key : ∀ p : ℝ, 0 < p → p < 1 → (1 - p) * (√(B v v) - √‖B‖ * p) ≤ L := by
    intro p hp0 hp1
    obtain ⟨r, hr, hlow'⟩ := hlow p hp0
    have hlo := (hasDerivAt_iff_isLittleO.1 hy).def hp0
    have hball : ∀ᶠ t in 𝓝 s, y t ∈ Metric.ball u₀ r :=
      hy.continuousAt.eventually_mem (hys ▸ Metric.ball_mem_nhds _ hr)
    have hev : ∀ᶠ t in 𝓝[≠] s, (‖y t - y s - (t - s) • v‖ ≤ p * ‖t - s‖ ∧
        y t ∈ Metric.ball u₀ r ∧ d (y s) (y t) ≤ L * |t - s|) ∧ t ∈ ({s}ᶜ : Set ℝ) :=
      ((hlo.and (hball.and hd)).filter_mono nhdsWithin_le_nhds).and self_mem_nhdsWithin
    obtain ⟨t, ⟨hlo_t, hball_t, hd_t⟩, hts⟩ := hev.exists
    have hts' : 0 < |t - s| := abs_pos.2 (sub_ne_zero.2 hts)
    have hys_ball : y s ∈ Metric.ball u₀ r := by rw [hys]; exact Metric.mem_ball_self hr
    have hlow_t := hlow' (y s) hys_ball (y t) hball_t
    have hN : |t - s| * √(B v v) ≤ √(B (y t - y s) (y t - y s)) + √‖B‖ * (p * |t - s|) := by
      have h1 := sqrt_apply_add_le B hsymm hpsd (y t - y s) ((t - s) • v - (y t - y s))
      have heq : (y t - y s) + ((t - s) • v - (y t - y s)) = (t - s) • v := by abel
      rw [heq, sqrt_apply_smul] at h1
      have h2 := sqrt_apply_le B ((t - s) • v - (y t - y s))
      rw [norm_sub_rev] at h2
      have h3 : √‖B‖ * ‖y t - y s - (t - s) • v‖ ≤ √‖B‖ * (p * |t - s|) := by
        rw [Real.norm_eq_abs] at hlo_t
        exact mul_le_mul_of_nonneg_left hlo_t (Real.sqrt_nonneg _)
      linarith
    have h4 : (1 - p) * (|t - s| * √(B v v)) ≤
        (1 - p) * (√(B (y t - y s) (y t - y s)) + √‖B‖ * (p * |t - s|)) :=
      mul_le_mul_of_nonneg_left hN (by linarith)
    have h5 : |t - s| * ((1 - p) * (√(B v v) - √‖B‖ * p)) ≤ |t - s| * L := by
      have := mul_comm L |t - s|
      linarith
    exact le_of_mul_le_mul_left h5 hts'
  have hlim : Tendsto (fun p : ℝ => (1 - p) * (√(B v v) - √‖B‖ * p)) (𝓝[>] 0)
      (𝓝 ((1 - 0) * (√(B v v) - √‖B‖ * 0))) :=
    ((Continuous.tendsto (by fun_prop) 0).mono_left nhdsWithin_le_nhds)
  simp only [sub_zero, one_mul, mul_zero] at hlim
  apply le_of_tendsto hlim
  filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ) < 1 by norm_num)] with p hp
  exact key p hp.1 hp.2

/-- A unit-speed segment minimizes the energy among Lipschitz competitors. -/
theorem energy_le_of_unit_segment (G : E → E →L[ℝ] E →L[ℝ] ℝ) {K : Set E}
    (hK : Convex ℝ K) (hKc : IsCompact K) (hG : ContinuousOn G K)
    (hsymm : ∀ u ∈ K, ∀ v w, G u v w = G u w v) (hpsd : ∀ u ∈ K, ∀ v, 0 ≤ G u v v)
    (d : E → E → ℝ) (htri : ∀ u ∈ K, ∀ v ∈ K, ∀ w ∈ K, d u w ≤ d u v + d v w)
    (hseg : ∀ u ∈ K, ∀ w ∈ K,
      d u w ≤ ∫ τ in (0:ℝ)..1, √(G (u + τ • (w - u)) (w - u) (w - u)))
    {y : ℝ → E} {a b : ℝ} (hab : a < b) {Ky : NNReal} (hy : LipschitzOnWith Ky y (Icc a b))
    (hyK : ∀ s ∈ Icc a b, y s ∈ K)
    (hdy : ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, d (y s) (y t) = |s - t|)
    (hspeed : ∀ s ∈ Ioo a b, ∀ v, HasDerivAt y v s → G (y s) v v ≤ 1)
    (z : ℝ → E) (Kz : NNReal) (hz : LipschitzOnWith Kz z (Icc a b)) (hza : z a = y a)
    (hzb : z b = y b) (hzK : ∀ s ∈ Icc a b, z s ∈ K) :
    ∫ s in a..b, G (y s) (deriv y s) (deriv y s) ≤ ∫ s in a..b, G (z s) (deriv z s) (deriv z s) := by
  have hL : ∫ s in a..b, G (y s) (deriv y s) (deriv y s) ≤ b - a := by
    by_cases hint : IntervalIntegrable (fun s => G (y s) (deriv y s) (deriv y s)) volume a b
    · have hle : (fun s => G (y s) (deriv y s) (deriv y s)) ≤ᵐ[volume.restrict (Icc a b)]
          (fun _ => (1:ℝ)) := by
        rw [EventuallyLE, ae_restrict_iff' measurableSet_Icc]
        have h1 : ∀ᵐ x ∂volume, x ≠ a := by simp [ae_iff, measure_singleton]
        have h2 : ∀ᵐ x ∂volume, x ≠ b := by simp [ae_iff, measure_singleton]
        filter_upwards [ae_differentiableAt_of_lipschitzOn hy, h1, h2] with x hx hxa hxb hxI
        have hxIoo : x ∈ Ioo a b :=
          ⟨lt_of_le_of_ne hxI.1 (Ne.symm hxa), lt_of_le_of_ne hxI.2 hxb⟩
        exact hspeed x hxIoo _ (hx hxIoo).hasDerivAt
      have := intervalIntegral.integral_mono_ae_restrict hab.le hint intervalIntegrable_const hle
      rw [intervalIntegral.integral_const, smul_eq_mul, mul_one] at this
      exact this
    · rw [intervalIntegral.integral_undef hint]; linarith
  have hφ : IntervalIntegrable (fun s => √(G (z s) (deriv z s) (deriv z s))) volume a b :=
    intervalIntegrable_comp_deriv G hKc hG hab.le hz hzK (g := fun p => √(p.1 p.2 p.2))
      (by fun_prop)
  have hφ2 : IntervalIntegrable (fun s => G (z s) (deriv z s) (deriv z s)) volume a b :=
    intervalIntegrable_comp_deriv G hKc hG hab.le hz hzK (g := fun p => p.1 p.2 p.2)
      (by fun_prop)
  have h1 : b - a ≤ ∫ s in a..b, √(G (z s) (deriv z s) (deriv z s)) := by
    have := dist_le_length_of_lipschitz G hK hKc hG hsymm hpsd d htri hseg hab.le hz hzK
    rw [hza, hzb, hdy a ⟨le_rfl, hab.le⟩ b ⟨hab.le, le_rfl⟩, abs_sub_comm,
      abs_of_pos (sub_pos.2 hab)] at this
    exact this
  have h2 : ∫ s in a..b, (2 * √(G (z s) (deriv z s) (deriv z s)) - 1) ≤
      ∫ s in a..b, G (z s) (deriv z s) (deriv z s) := by
    apply intervalIntegral.integral_mono_on hab.le ((hφ.const_mul 2).sub intervalIntegrable_const)
      hφ2
    intro s hs
    have hnn := hpsd (z s) (hzK s hs) (deriv z s)
    nlinarith [Real.sq_sqrt hnn, sq_nonneg (√(G (z s) (deriv z s) (deriv z s)) - 1)]
  rw [intervalIntegral.integral_sub (hφ.const_mul 2) intervalIntegrable_const,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul,
    mul_one] at h2
  linarith

end LengthAnalysis
end Submission.Obl.SphereFlow__ThreeD__type_one_roundness
