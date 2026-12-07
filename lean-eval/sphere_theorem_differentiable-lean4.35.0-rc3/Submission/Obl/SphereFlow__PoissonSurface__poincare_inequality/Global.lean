import Mathlib

open Set Filter MeasureTheory MeasureTheory.Measure
open scoped Topology

namespace Submission.Obl.SphereFlow__PoissonSurface__poincare_inequality

variable {X J : Type*} [TopologicalSpace X] [MeasurableSpace X]
  [OpensMeasurableSpace X] [CompactSpace X] {μ : Measure X} [IsFiniteMeasure μ]

lemma continuous_integrable {f : X → ℝ} (hf : Continuous f) : Integrable f μ :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

/-- A uniform estimate about one prescribed family of centers. -/
def CenterControl (μ : Measure X) (u : J → X → ℝ) (energy center : J → ℝ)
    (U : Set X) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ j, ∫ x in U, (u j x - center j) ^ 2 ∂μ ≤ C * energy j

lemma centerControl_transfer {u : J → X → ℝ} (hu : ∀ j, Continuous (u j))
    {energy a b : J → ℝ} {U V : Set X}
    (ha : CenterControl μ u energy a U) (hb : CenterControl μ u energy b V)
    (hUV : 0 < μ.real (U ∩ V)) : CenterControl μ u energy a V := by
  rcases ha with ⟨C, hC, ha⟩
  rcases hb with ⟨D, hD, hb⟩
  let K := 2 * (C + D) / μ.real (U ∩ V)
  have hK : 0 < K := by dsimp [K]; positivity
  have hint (j : J) (c : ℝ) : Integrable (fun x => (u j x - c) ^ 2) μ :=
    continuous_integrable ((hu j).sub continuous_const |>.pow 2)
  have hd (j : J) : (a j - b j) ^ 2 ≤ K * energy j := by
    have hmono : μ.real (U ∩ V) * (a j - b j) ^ 2 ≤
        2 * (∫ x in U ∩ V, (u j x - a j) ^ 2 ∂μ) +
        2 * (∫ x in U ∩ V, (u j x - b j) ^ 2 ∂μ) := by
      calc
        _ = ∫ x in U ∩ V, (a j - b j) ^ 2 ∂μ := by simp
        _ ≤ ∫ x in U ∩ V, 2 * (u j x - a j) ^ 2 + 2 * (u j x - b j) ^ 2 ∂μ := by
          apply integral_mono (integrable_const _) (((hint j _).const_mul 2).add
            ((hint j _).const_mul 2)).restrict
          intro x
          dsimp only [Pi.add_apply]
          nlinarith [sq_nonneg (2 * u j x - a j - b j)]
        _ = _ := by rw [integral_add ((hint j _).const_mul 2).restrict
            ((hint j _).const_mul 2).restrict, integral_const_mul, integral_const_mul]
    have hU : (∫ x in U ∩ V, (u j x - a j) ^ 2 ∂μ) ≤
        ∫ x in U, (u j x - a j) ^ 2 ∂μ :=
      setIntegral_mono_set (hint j _).restrict (Eventually.of_forall fun x => sq_nonneg _)
        (Eventually.of_forall inter_subset_left)
    have hV : (∫ x in U ∩ V, (u j x - b j) ^ 2 ∂μ) ≤
        ∫ x in V, (u j x - b j) ^ 2 ∂μ :=
      setIntegral_mono_set (hint j _).restrict (Eventually.of_forall fun x => sq_nonneg _)
        (Eventually.of_forall inter_subset_right)
    have htotal : μ.real (U ∩ V) * (a j - b j) ^ 2 ≤
        2 * (C + D) * energy j := by
      nlinarith [ha j, hb j]
    have hdiv := (le_div_iff₀ hUV).2 (by simpa [mul_comm] using htotal)
    convert hdiv using 1
    dsimp [K]
    ring
  refine ⟨2 * D + 2 * μ.real V * K, by positivity, fun j => ?_⟩
  calc
    (∫ x in V, (u j x - a j) ^ 2 ∂μ) ≤
        ∫ x in V, 2 * (u j x - b j) ^ 2 + 2 * (a j - b j) ^ 2 ∂μ := by
      apply integral_mono (hint j _).restrict
        (((hint j _).const_mul 2).restrict.add (integrable_const _))
      intro x
      dsimp only [Pi.add_apply]
      nlinarith [sq_nonneg (u j x + a j - 2 * b j)]
    _ = 2 * (∫ x in V, (u j x - b j) ^ 2 ∂μ) + 2 * μ.real V * (a j - b j) ^ 2 := by
      rw [integral_add ((hint j _).const_mul 2).restrict (integrable_const _),
        integral_const_mul]
      simp [mul_left_comm, mul_assoc]
    _ ≤ 2 * (D * energy j) + 2 * μ.real V * (K * energy j) := by
      exact add_le_add (mul_le_mul_of_nonneg_left (hb j) (by norm_num))
        (mul_le_mul_of_nonneg_left (hd j) (by positivity))
    _ = (2 * D + 2 * μ.real V * K) * energy j := by ring

omit [TopologicalSpace X] [OpensMeasurableSpace X] [CompactSpace X] [IsFiniteMeasure μ] in
/-- The integral over a finite cover is bounded by the sum of the local integrals. -/
lemma integral_le_sum_of_cover {ι : Type*} (s : Finset ι) (U : ι → Set X)
    (hU : ∀ i, MeasurableSet (U i)) (hcover : univ ⊆ ⋃ i ∈ s, U i)
    {f : X → ℝ} (hf : Integrable f μ) (hpos : ∀ x, 0 ≤ f x) :
    ∫ x, f x ∂μ ≤ ∑ i ∈ s, ∫ x in U i, f x ∂μ := by
  classical
  calc
    _ ≤ ∫ x, ∑ i ∈ s, (U i).indicator f x ∂μ := by
      apply integral_mono hf (integrable_finsetSum _ fun i hi => hf.indicator (hU i))
      intro x
      obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.mp (hcover (mem_univ x))
      calc
        f x = (U i).indicator f x := by rw [indicator_of_mem hxi]
        _ ≤ ∑ i ∈ s, (U i).indicator f x := by
          exact Finset.single_le_sum (fun k hk => indicator_nonneg (fun y hy => hpos y) _) hi
    _ = _ := by
      rw [integral_finsetSum _ (fun i hi => hf.indicator (hU i))]
      exact Finset.sum_congr rfl (fun i hi => integral_indicator (hU i))

/-- Local control up to constants on a compact connected space implies global Poincare. -/
theorem poincare_of_local_control [ConnectedSpace X] [IsOpenPosMeasure μ]
    {u : J → X → ℝ} (hu : ∀ j, Continuous (u j))
    {energy : J → ℝ} (he : ∀ j, 0 ≤ energy j)
    (hloc : ∀ x : X, ∃ U : Set X, IsOpen U ∧ x ∈ U ∧
      ∃ center : J → ℝ, CenterControl μ u energy center U) :
    ∃ C : ℝ, 0 < C ∧ ∀ j, (∫ x, u j x ∂μ) = 0 →
      ∫ x, u j x ^ 2 ∂μ ≤ C * energy j := by
  classical
  obtain ⟨x₀⟩ := (inferInstance : Nonempty X)
  obtain ⟨U₀, hU₀, hx₀, a, ha⟩ := hloc x₀
  let S : Set X := {x | ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ CenterControl μ u energy a U}
  have hSopen : IsOpen S := by
    rw [isOpen_iff_forall_mem_open]
    rintro x ⟨U, hU, hx, hc⟩
    exact ⟨U, fun y hy => ⟨U, hU, hy, hc⟩, hU, hx⟩
  have hSclosed : IsClosed S := by
    rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]
    intro x hx
    obtain ⟨V, hV, hxV, b, hb⟩ := hloc x
    refine ⟨V, ?_, hV, hxV⟩
    intro y hyV hyS
    obtain ⟨U, hU, hyU, hc⟩ := hyS
    have hUV : 0 < μ.real (U ∩ V) :=
      ENNReal.toReal_pos ((hU.inter hV).measure_pos μ ⟨y, hyU, hyV⟩).ne'
        (measure_ne_top _ _)
    exact hx ⟨V, hV, hxV, centerControl_transfer hu hc hb hUV⟩
  have hSuniv : S = univ := (show IsClopen S from ⟨hSclosed, hSopen⟩).eq_univ
    ⟨x₀, U₀, hU₀, hx₀, ha⟩
  have hall (x : X) : ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ CenterControl μ u energy a U := by
    have : x ∈ S := by rw [hSuniv]; trivial
    exact this
  choose U hU hxU C hC hbound using hall
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover U hU
    (fun x hx => mem_iUnion.mpr ⟨x, hxU x⟩)
  have hsum : 0 ≤ ∑ i ∈ s, C i := Finset.sum_nonneg (fun i hi => (hC i).le)
  refine ⟨1 + ∑ i ∈ s, C i, by linarith, fun j hj => ?_⟩
  have hint (c : ℝ) : Integrable (fun x => (u j x - c) ^ 2) μ :=
    continuous_integrable ((hu j).sub continuous_const |>.pow 2)
  have hsq : Integrable (fun x => u j x ^ 2) μ := continuous_integrable ((hu j).pow 2)
  have hmean : (∫ x, u j x ^ 2 ∂μ) ≤ ∫ x, (u j x - a j) ^ 2 ∂μ := by
    have hid : (fun x => (u j x - a j) ^ 2) =
        (fun x => u j x ^ 2 - (2 * a j) * u j x + (a j) ^ 2) := by funext x; ring
    have hlin : Integrable (fun x => (2 * a j) * u j x) μ :=
      (continuous_integrable (hu j)).const_mul _
    have hsub : Integrable (fun x => u j x ^ 2 - (2 * a j) * u j x) μ := hsq.sub hlin
    rw [hid, integral_add hsub (integrable_const ((a j) ^ 2)),
      integral_sub hsq hlin, integral_const_mul, hj]
    simp only [mul_zero, sub_zero, integral_const, smul_eq_mul]
    exact le_add_of_nonneg_right (by positivity)
  calc
    _ ≤ ∫ x, (u j x - a j) ^ 2 ∂μ := hmean
    _ ≤ ∑ i ∈ s, ∫ x in U i, (u j x - a j) ^ 2 ∂μ :=
      integral_le_sum_of_cover s U (fun i => (hU i).measurableSet) hs (hint _) (fun x => sq_nonneg _)
    _ ≤ ∑ i ∈ s, C i * energy j := Finset.sum_le_sum (fun i hi => hbound i j)
    _ = (∑ i ∈ s, C i) * energy j := (Finset.sum_mul _ _ _).symm
    _ ≤ (1 + ∑ i ∈ s, C i) * energy j := by nlinarith [he j]

end Submission.Obl.SphereFlow__PoissonSurface__poincare_inequality
