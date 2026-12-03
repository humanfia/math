import Submission.Obl.hs304_escape_cutoff_decay.L2Euler
import Submission.Obl.hs304_escape_cutoff_decay.PositivePartKernels

/-!
# From an `L²` maximizer to a continuous positive-part solution

This is the realization and recentering step of the variational construction
(x0228, `Variational.md`).  A maximizer `u` of the kernel energy on the `L²`
probability simplex of `μ.restrict B` satisfies the Euler equation
`u = max (T u - c) 0 / λ` almost everywhere on `B` (x0280, `L2Euler.lean`).
Its convolution `F` with the kernel `v` (supported in `S`) has its superlevel
set `{F > c}`, `c > 1/2`, inside a single translate `y * (S * S)`.  Translating
by `y⁻¹` gives another maximizer whose positive-part equation holds on all of
`G`, and `u⋆ = max 0 (F (y * ·) - c) / λ` is a continuous compactly supported
solution of `u⋆ = max 0 (u⋆ ⋆ v - c) / λ` with `u⋆ 1 > 0`.
-/

namespace Submission.Obl.hs304_escape_cutoff_decay

open MeasureTheory MeasureTheory.Measure Set Filter Topology
open scoped Pointwise InnerProductSpace RealInnerProductSpace

section Localization

/-- Two sets each carrying more than half of a probability density intersect. -/
lemma nonempty_inter_of_half_lt_integral {X : Type*} [MeasurableSpace X] (μ : Measure X)
    {f : X → ℝ} (hf : Integrable f μ) (hf0 : ∀ t, 0 ≤ f t) (hf1 : ∫ t, f t ∂μ = 1)
    {P Q : Set X} (hQ : MeasurableSet Q)
    (hPm : 1 / 2 < ∫ t in P, f t ∂μ) (hQm : 1 / 2 < ∫ t in Q, f t ∂μ) :
    (P ∩ Q).Nonempty := by
  by_contra h
  have hd : Disjoint P Q := Set.disjoint_left.mpr fun x hx hy => h ⟨x, hx, hy⟩
  have hU := setIntegral_union hd hQ hf.integrableOn hf.integrableOn
  have hle : ∫ t in P ∪ Q, f t ∂μ ≤ ∫ t, f t ∂μ :=
    setIntegral_le_integral hf (ae_of_all _ hf0)
  linarith


variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G]

/-- The fibre `{t | t⁻¹ * x ∈ S}` is measurable. -/
lemma measurableSet_fibre {S : Set G} (hS : MeasurableSet S) (x : G) :
    MeasurableSet {t : G | t⁻¹ * x ∈ S} :=
  hS.preimage (continuous_inv.mul_const x).measurable

/-- A kernel bounded by `1` and supported in `S` averages a nonnegative density to at
most the mass of the fibre `{t | t⁻¹ * x ∈ S}`. -/
lemma kernelConvolution_le_fibre_mass (μ : Measure G) {S : Set G} (hS : MeasurableSet S)
    {f v : G → ℝ} (hf : Integrable f μ) (hf0 : ∀ t, 0 ≤ f t)
    (hv0 : ∀ t, 0 ≤ v t) (hv1 : ∀ t, v t ≤ 1)
    (hvS : Function.support v ⊆ S) (x : G) :
    kernelConvolution μ f v x ≤ ∫ t in {t : G | t⁻¹ * x ∈ S}, f t ∂μ := by
  have hP := measurableSet_fibre hS x
  rw [kernelConvolution, ← integral_indicator hP]
  apply integral_mono_of_nonneg
  · exact ae_of_all _ fun t => mul_nonneg (hf0 t) (hv0 _)
  · exact hf.indicator hP
  · refine ae_of_all _ fun t => ?_
    by_cases ht : t ∈ {t : G | t⁻¹ * x ∈ S}
    · rw [indicator_of_mem ht]
      calc f t * v (t⁻¹ * x) ≤ f t * 1 := mul_le_mul_of_nonneg_left (hv1 _) (hf0 t)
        _ = f t := mul_one _
    · have hz : v (t⁻¹ * x) = 0 := by
        by_contra h
        exact ht (hvS h)
      rw [indicator_of_notMem ht]
      show f t * v (t⁻¹ * x) ≤ 0
      rw [hz, mul_zero]

/-- **Half-mass localization.**  If `c > 1/2` and `F = f ⋆ v`, then any two points of
`{F > c}` differ by an element of `S⁻¹ * S`. -/
lemma superlevel_mem_inv_mul (μ : Measure G) {S : Set G} (hS : MeasurableSet S)
    {f v : G → ℝ} (hf : Integrable f μ) (hf0 : ∀ t, 0 ≤ f t) (hf1 : ∫ t, f t ∂μ = 1)
    (hv0 : ∀ t, 0 ≤ v t) (hv1 : ∀ t, v t ≤ 1)
    (hvS : Function.support v ⊆ S) {c : ℝ} (hc : 1 / 2 < c) {x y : G}
    (hx : c < kernelConvolution μ f v x) (hy : c < kernelConvolution μ f v y) :
    y⁻¹ * x ∈ S⁻¹ * S := by
  have hmx := hx.trans_le (kernelConvolution_le_fibre_mass μ hS hf hf0 hv0 hv1 hvS x)
  have hmy := hy.trans_le (kernelConvolution_le_fibre_mass μ hS hf hf0 hv0 hv1 hvS y)
  obtain ⟨t, htx, hty⟩ := nonempty_inter_of_half_lt_integral μ hf hf0 hf1
    (measurableSet_fibre hS y) (hc.trans hmx) (hc.trans hmy)
  exact ⟨(t⁻¹ * y)⁻¹, Set.inv_mem_inv.mpr hty, t⁻¹ * x, htx, by group⟩

end Localization

section Energy

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G]

/-- The `G`-side energy of a function `g` against the kernel `v`. -/
noncomputable def groupEnergy (μ : Measure G) (v : G → ℝ) (lam : ℝ) (g : G → ℝ) : ℝ :=
  (∫ x, g x * kernelConvolution μ g v x ∂μ) - lam * ∫ x, g x * g x ∂μ

/-- Convolution of a left translate is the translate of the convolution. -/
lemma kernelConvolution_comp_mul_left (μ : Measure G) [IsMulLeftInvariant μ]
    (g v : G → ℝ) (y x : G) :
    kernelConvolution μ (fun t => g (y * t)) v x = kernelConvolution μ g v (y * x) := by
  unfold kernelConvolution
  have h := integral_mul_left_eq_self (μ := μ)
    (fun s => g s * v ((y⁻¹ * s)⁻¹ * x)) y
  simp only [inv_mul_cancel_left] at h
  rw [h]
  congr 1
  funext s
  congr 2
  group

/-- The `G`-side energy is invariant under left translation. -/
lemma groupEnergy_comp_mul_left (μ : Measure G) [IsMulLeftInvariant μ]
    (v : G → ℝ) (lam : ℝ) (g : G → ℝ) (y : G) :
    groupEnergy μ v lam (fun t => g (y * t)) = groupEnergy μ v lam g := by
  unfold groupEnergy
  simp only [kernelConvolution_comp_mul_left]
  rw [integral_mul_left_eq_self (μ := μ) (fun x => g x * kernelConvolution μ g v x) y,
    integral_mul_left_eq_self (μ := μ) (fun x => g x * g x) y]

omit [TopologicalSpace G] [IsTopologicalGroup G] [BorelSpace G] in
/-- The quadratic form of `T` through a representative vanishing off `B`. -/
lemma kernelEnergy_eq_groupEnergy (μ : Measure G) {B : Set G}
    {v : G → ℝ} (T : Lp ℝ 2 (μ.restrict B) →L[ℝ] Lp ℝ 2 (μ.restrict B))
    (hTdef : ∀ w : Lp ℝ 2 (μ.restrict B), (T w : G → ℝ) =ᵐ[μ.restrict B]
      fun x => ∫ t, w t * v (t⁻¹ * x) ∂(μ.restrict B))
    (lam : ℝ) {w : Lp ℝ 2 (μ.restrict B)} {g : G → ℝ}
    (hg : (w : G → ℝ) =ᵐ[μ.restrict B] g) (hg0 : ∀ᵐ x ∂μ, x ∉ B → g x = 0) :
    kernelEnergy T lam w = groupEnergy μ v lam g := by
  have hconv : ∀ x, (∫ t, w t * v (t⁻¹ * x) ∂(μ.restrict B)) =
      kernelConvolution μ g v x := by
    intro x
    rw [kernelConvolution, ← setIntegral_eq_integral_of_ae_compl_eq_zero
      (hg0.mono fun t ht htB => by rw [ht htB, zero_mul])]
    apply integral_congr_ae
    filter_upwards [hg] with t ht
    rw [ht]
  have h1 : ⟪w, T w⟫_ℝ = ∫ x, g x * kernelConvolution μ g v x ∂μ := by
    rw [MeasureTheory.L2.inner_def, ← setIntegral_eq_integral_of_ae_compl_eq_zero
      (hg0.mono fun t ht htB => by rw [ht htB, zero_mul])]
    apply integral_congr_ae
    filter_upwards [hg, hTdef w] with x hx hTx
    rw [Real.inner_apply, hx, hTx, hconv]
  have h2 : ⟪w, w⟫_ℝ = ∫ x, g x * g x ∂μ := by
    rw [MeasureTheory.L2.inner_def, ← setIntegral_eq_integral_of_ae_compl_eq_zero
      (hg0.mono fun t ht htB => by rw [ht htB, zero_mul])]
    apply integral_congr_ae
    filter_upwards [hg] with x hx
    rw [Real.inner_apply, hx]
  rw [kernelEnergy, groupEnergy, h1, h2]

variable [SecondCountableTopology G]

/-- Convolution of an integrable density with a bounded continuous kernel is continuous. -/
lemma kernelConvolution_continuous_of_integrable (μ : Measure G) {g v : G → ℝ}
    (hg : Integrable g μ) (hv : Continuous v) (hv1 : ∀ t, |v t| ≤ 1) :
    Continuous (kernelConvolution μ g v) := by
  unfold kernelConvolution
  apply continuous_of_dominated (bound := fun t => |g t|)
  · intro x
    exact hg.aestronglyMeasurable.mul
      (hv.comp (continuous_inv.mul_const x)).aestronglyMeasurable
  · intro x
    refine ae_of_all _ fun t => ?_
    rw [Real.norm_eq_abs, abs_mul]
    calc |g t| * |v (t⁻¹ * x)| ≤ |g t| * 1 := mul_le_mul_of_nonneg_left (hv1 _) (abs_nonneg _)
      _ = |g t| := mul_one _
  · exact hg.abs
  · exact ae_of_all _ fun t => continuous_const.mul (hv.comp (continuous_const_mul t⁻¹))

end Energy

section Realization

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [SecondCountableTopology G] [T2Space G]
  [MeasurableSpace G] [BorelSpace G]

/-- **Realization and recentering.**  A maximizer of the kernel energy on the `L²`
probability simplex of `μ.restrict B`, with energy above `1/2`, yields a continuous
compactly supported solution of the global positive-part equation that is positive at
the identity.  `T` enters only through its kernel formula and its symmetry. -/
theorem positive_part_solution_of_L2_maximizer (μ : Measure G) [IsHaarMeasure μ]
    {S B : Set G} (hS : IsCompact S) (hSinv : S⁻¹ = S) (hSB : S * S ⊆ B)
    (hBc : IsCompact B)
    {v : G → ℝ} (hv : Continuous v) (hv0 : ∀ t, 0 ≤ v t) (hv1 : ∀ t, v t ≤ 1)
    (hvS : Function.support v ⊆ S)
    (T : Lp ℝ 2 (μ.restrict B) →L[ℝ] Lp ℝ 2 (μ.restrict B))
    (hTsymm : ∀ x y : Lp ℝ 2 (μ.restrict B), ⟪x, T y⟫_ℝ = ⟪T x, y⟫_ℝ)
    (hTdef : ∀ w : Lp ℝ 2 (μ.restrict B), (T w : G → ℝ) =ᵐ[μ.restrict B]
      fun x => ∫ t, w t * v (t⁻¹ * x) ∂(μ.restrict B))
    {lam : ℝ} (hlam : 0 < lam) (u : Lp ℝ 2 (μ.restrict B))
    (hu : u ∈ probabilityDensities (μ.restrict B))
    (hmax : ∀ w ∈ probabilityDensities (μ.restrict B),
      kernelEnergy T lam w ≤ kernelEnergy T lam u)
    (hc : 1 / 2 < kernelEnergy T lam u) :
    ∃ ustar : G → ℝ, Continuous ustar ∧ HasCompactSupport ustar ∧
      (∀ x, ustar x ≠ 0 → x ∈ S * S) ∧
      (∀ t, ustar t = max 0 (kernelConvolution μ ustar v t - kernelEnergy T lam u) / lam) ∧
      0 < ustar 1 := by
  obtain ⟨c, hcdef⟩ : ∃ c, c = kernelEnergy T lam u := ⟨_, rfl⟩
  rw [← hcdef] at hc ⊢
  have hSm : MeasurableSet S := hS.isClosed.measurableSet
  have hB : MeasurableSet B := hBc.isClosed.measurableSet
  have hfin : IsFiniteMeasure (μ.restrict B) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hBc.measure_lt_top⟩
  have hvabs : ∀ t, |v t| ≤ 1 := fun t => by rw [abs_of_nonneg (hv0 t)]; exact hv1 t
  -- A measurable nonnegative representative of `u`, vanishing off `B`.
  have hm := Lp.aestronglyMeasurable u
  set u0 : G → ℝ := hm.mk (u : G → ℝ) with hu0def
  have hu0m : StronglyMeasurable u0 := hm.stronglyMeasurable_mk
  have hu0e : (u : G → ℝ) =ᵐ[(μ.restrict B)] u0 := hm.ae_eq_mk
  set ut : G → ℝ := B.indicator (fun x => max (u0 x) 0) with hutdef
  have hutm : Measurable ut :=
    (hu0m.measurable.max measurable_const).indicator hB
  have hut0 : ∀ x, 0 ≤ ut x := fun x => by
    simp only [hutdef]
    exact indicator_nonneg (fun _ _ => le_max_right _ _) x
  have hutoff : ∀ x, x ∉ B → ut x = 0 := fun x hx => by
    simp only [hutdef, indicator_of_notMem hx]
  have hutu : (u : G → ℝ) =ᵐ[(μ.restrict B)] ut := by
    filter_upwards [hu0e, hu.1, ae_restrict_mem hB] with x hx hx0 hxB
    simp only [hutdef, indicator_of_mem hxB]
    rw [← hx, max_eq_left hx0]
  have huint : Integrable (u : G → ℝ) (μ.restrict B) :=
    (Lp.memLp u).integrable (by norm_num)
  have hu0int : Integrable u0 (μ.restrict B) := huint.congr hu0e
  have hmaxint : Integrable (fun x => max (u0 x) 0) (μ.restrict B) :=
    hu0int.norm.mono' (hu0m.aestronglyMeasurable.sup aestronglyMeasurable_const)
      (ae_of_all _ fun x => by
        rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
        exact max_le (le_abs_self _) (abs_nonneg _))
  have hutint : Integrable ut μ := by
    rw [hutdef, integrable_indicator_iff hB]
    exact hmaxint
  have hut1 : ∫ x, ut x ∂μ = 1 := by
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hutoff, ← hu.2]
    exact (integral_congr_ae hutu).symm
  set F : G → ℝ := kernelConvolution μ ut v with hFdef
  have hFc : Continuous F := kernelConvolution_continuous_of_integrable μ hutint hv hvabs
  -- The Euler equation for `u`, on the `G` side.
  have heuler := L2_kernelEnergy_positive_part (μ := μ.restrict B) T hTsymm lam hlam u hu hmax
  rw [← hcdef] at heuler
  have hTu : ∀ w : Lp ℝ 2 (μ.restrict B), ∀ g : G → ℝ, (w : G → ℝ) =ᵐ[(μ.restrict B)] g →
      (∀ᵐ x ∂μ, x ∉ B → g x = 0) → (T w : G → ℝ) =ᵐ[(μ.restrict B)] kernelConvolution μ g v := by
    intro w g hg hg0
    filter_upwards [hTdef w] with x hx
    rw [hx, kernelConvolution, ← setIntegral_eq_integral_of_ae_compl_eq_zero
      (hg0.mono fun t ht htB => by rw [ht htB, zero_mul])]
    apply integral_congr_ae
    filter_upwards [hg] with t ht
    rw [ht]
  have heulerG : ∀ᵐ x ∂(μ.restrict B), ut x = max (F x - c) 0 / lam := by
    filter_upwards [heuler, hutu, hTu u ut hutu (ae_of_all _ hutoff)] with x hx hxu hxT
    rw [← hxu, hx, hxT]
  -- Some point lies above the threshold.
  obtain ⟨y, hy⟩ : ∃ y, c < F y := by
    by_contra hneg
    push Not at hneg
    have hzero : ∀ᵐ x ∂(μ.restrict B), ut x = 0 := by
      filter_upwards [heulerG] with x hx
      rw [hx, max_eq_right (sub_nonpos.mpr (hneg x)), zero_div]
    have : ∫ x, ut x ∂(μ.restrict B) = 0 := by
      rw [integral_congr_ae hzero]; simp
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero hutoff, hut1] at this
    exact one_ne_zero this
  -- Half-mass localization of the superlevel set.
  have hloc : ∀ x, c < F x → y⁻¹ * x ∈ S * S := by
    intro x hx
    have := superlevel_mem_inv_mul μ hSm hutint hut0 hut1 hv0 hv1 hvS
      (by linarith : 1 / 2 < c) hx hy
    rwa [hSinv] at this
  -- The recentered density.
  set u1 : G → ℝ := fun x => ut (y * x) with hu1def
  have hu1m : Measurable u1 := hutm.comp (measurable_const_mul y)
  have hu10 : ∀ x, 0 ≤ u1 x := fun x => hut0 _
  have hu1one : ∫ x, u1 x ∂μ = 1 := by
    rw [hu1def, integral_mul_left_eq_self (μ := μ) ut y, hut1]
  have heulerT : ∀ᵐ x ∂μ, y * x ∈ B → u1 x = max (F (y * x) - c) 0 / lam := by
    have h1 : ∀ᵐ z ∂μ, z ∈ B → ut z = max (F z - c) 0 / lam :=
      (ae_restrict_iff' hB).mp heulerG
    exact (measurePreserving_mul_left μ y).quasiMeasurePreserving.ae h1
  have hlocF : ∀ x, x ∉ S * S → F (y * x) ≤ c := by
    intro x hxS
    by_contra h
    push Not at h
    apply hxS
    simpa using hloc (y * x) h
  have hu1off : ∀ᵐ x ∂μ, x ∉ S * S → u1 x = 0 := by
    filter_upwards [heulerT] with x hx hxS
    by_cases hyx : y * x ∈ B
    · rw [hx hyx, max_eq_right (sub_nonpos.mpr (hlocF x hxS)), zero_div]
    · exact hutoff _ hyx
  have hu1offB : ∀ᵐ x ∂μ, x ∉ B → u1 x = 0 :=
    hu1off.mono fun x hx hxB => hx fun h => hxB (hSB h)
  -- `u1` is an `L²` probability density on `B`.
  have hutsq : Integrable (fun x => ut x ^ 2) μ := by
    have hsq : Integrable (fun x => (u : G → ℝ) x ^ 2) (μ.restrict B) :=
      (Lp.memLp u).integrable_sq
    have hsq0 : Integrable (fun x => u0 x ^ 2) (μ.restrict B) :=
      hsq.congr (hu0e.mono fun x hx => by simp only [hx])
    have hfun : (fun x => ut x ^ 2) = B.indicator (fun x => max (u0 x) 0 ^ 2) := by
      funext x
      by_cases hx : x ∈ B
      · simp only [hutdef, indicator_of_mem hx]
      · simp only [hutdef, indicator_of_notMem hx]; norm_num
    rw [hfun, integrable_indicator_iff hB]
    refine hsq0.mono' ((hu0m.aestronglyMeasurable.sup aestronglyMeasurable_const).pow 2)
      (ae_of_all _ fun x => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    rcases le_total (u0 x) 0 with h | h
    · rw [max_eq_right h]; nlinarith [sq_nonneg (u0 x)]
    · rw [max_eq_left h]
  have hu1sq : Integrable (fun x => u1 x ^ 2) μ := hutsq.comp_mul_left y
  have hu1L : MemLp u1 2 (μ.restrict B) :=
    (memLp_two_iff_integrable_sq hu1m.aestronglyMeasurable).mpr hu1sq.integrableOn
  set w1 : Lp ℝ 2 (μ.restrict B) := hu1L.toLp u1 with hw1def
  have hw1e : (w1 : G → ℝ) =ᵐ[μ.restrict B] u1 := hu1L.coeFn_toLp
  have hw1D : w1 ∈ probabilityDensities (μ.restrict B) := by
    constructor
    · filter_upwards [hw1e] with x hx
      rw [hx]
      exact hu10 x
    · rw [integral_congr_ae hw1e, setIntegral_eq_integral_of_ae_compl_eq_zero hu1offB,
        hu1one]
  -- `w1` has the same energy, hence is again a maximizer.
  have hEu : kernelEnergy T lam u = groupEnergy μ v lam ut :=
    kernelEnergy_eq_groupEnergy μ T hTdef lam hutu (ae_of_all _ hutoff)
  have hEw : kernelEnergy T lam w1 = groupEnergy μ v lam u1 :=
    kernelEnergy_eq_groupEnergy μ T hTdef lam hw1e hu1offB
  have hEeq : kernelEnergy T lam w1 = kernelEnergy T lam u := by
    rw [hEw, hEu, hu1def, groupEnergy_comp_mul_left]
  have hmax1 : ∀ w ∈ probabilityDensities (μ.restrict B),
      kernelEnergy T lam w ≤ kernelEnergy T lam w1 := fun w hw => hEeq ▸ hmax w hw
  have heuler1 := L2_kernelEnergy_positive_part (μ := μ.restrict B) T hTsymm lam hlam
    w1 hw1D hmax1
  rw [hEeq, ← hcdef] at heuler1
  have hTw1 : (T w1 : G → ℝ) =ᵐ[μ.restrict B] fun x => F (y * x) := by
    filter_upwards [hTu w1 u1 hw1e hu1offB] with x hx
    rw [hx, hu1def, kernelConvolution_comp_mul_left]
  have heuler1G : ∀ᵐ x ∂(μ.restrict B), u1 x = max (F (y * x) - c) 0 / lam := by
    filter_upwards [heuler1, hw1e, hTw1] with x hx hxe hxT
    rw [← hxe, hx, hxT]
  -- The positive-part equation holds almost everywhere on `G`.
  have hglob : ∀ᵐ x ∂μ, u1 x = max 0 (F (y * x) - c) / lam := by
    have hB' := (ae_restrict_iff' hB).mp heuler1G
    filter_upwards [hB', hu1off] with x hxB hxoff
    by_cases hx : x ∈ B
    · rw [hxB hx, max_comm]
    · have hxS : x ∉ S * S := fun h => hx (hSB h)
      rw [hxoff hxS, max_eq_left (sub_nonpos.mpr (hlocF x hxS)), zero_div]
  -- The continuous solution.
  have hconv : ∀ t, kernelConvolution μ (fun x => max 0 (F (y * x) - c) / lam) v t =
      F (y * t) := by
    intro t
    have h1 : kernelConvolution μ (fun x => max 0 (F (y * x) - c) / lam) v t =
        kernelConvolution μ u1 v t := by
      unfold kernelConvolution
      apply integral_congr_ae
      filter_upwards [hglob] with s hs
      rw [hs]
    rw [h1, hu1def, kernelConvolution_comp_mul_left]
  refine ⟨fun x => max 0 (F (y * x) - c) / lam, ?_, ?_, ?_, ?_, ?_⟩
  · exact (continuous_const.max ((hFc.comp (continuous_const_mul y)).sub
      continuous_const)).div_const lam
  · refine HasCompactSupport.intro (hS.mul hS) fun x hx => ?_
    simp only [max_eq_left (sub_nonpos.mpr (hlocF x hx)), zero_div]
  · intro x hx
    by_contra hxS
    exact hx (by simp only [max_eq_left (sub_nonpos.mpr (hlocF x hxS)), zero_div])
  · intro t
    simp only [hconv t]
  · simp only [mul_one]
    apply div_pos _ hlam
    exact lt_max_of_lt_right (sub_pos.mpr hy)

end Realization

end Submission.Obl.hs304_escape_cutoff_decay
