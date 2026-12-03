import Mathlib

/-!
# Averaging nearly invariant sphere maps

Adapted from: here:root

Haar averaging followed by radial normalization gives an invariant sphere map.
The normalized straight segment provides a homotopy relative to the invariant locus.
This proves the averaging clause of the local Hilbert–Smith toolkit (paper Lemma 5.3).
-/

set_option autoImplicit false

open Set Topology TopologicalSpace MeasureTheory

namespace Submission.Lib.HS304Averaging

variable {X E : Type*} [TopologicalSpace X] [NormedAddCommGroup E] [NormedSpace ℝ E]

noncomputable def normalizeMap (v : C(X, E)) (hv : ∀ x, v x ≠ 0) :
    C(X, ↥(Metric.sphere (0 : E) 1)) where
  toFun x := ⟨(‖v x‖⁻¹ : ℝ) • v x, by
    rw [mem_sphere_zero_iff_norm]
    exact norm_smul_inv_norm (𝕜 := ℝ) (hv x)⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    exact (v.continuous.norm.inv₀ (fun x => norm_ne_zero_iff.mpr (hv x))).smul v.continuous

/-- A sphere map and the normalization of a map less than distance one away are homotopic
relative to any subset on which the two maps agree. -/
theorem normalizeMap_homotopyRel (f : C(X, ↥(Metric.sphere (0 : E) 1))) (v : C(X, E))
    (hclose : ∀ x, ‖v x - (f x : E)‖ < 1)
    (hv : ∀ x, v x ≠ 0) (S : Set X) (hS : ∀ x ∈ S, v x = f x) :
    Nonempty (ContinuousMap.HomotopyRel f (normalizeMap v hv) S) := by
  let H : C(↥unitInterval × X, E) :=
    ⟨fun q => (f q.2 : E) + (q.1 : ℝ) • (v q.2 - (f q.2 : E)), by fun_prop⟩
  have hf (x : X) : ‖(f x : E)‖ = 1 := mem_sphere_zero_iff_norm.mp (f x).property
  have hH (q : ↥unitInterval × X) : H q ≠ 0 := by
    have hb : ‖(q.1 : ℝ) • (v q.2 - (f q.2 : E))‖ < 1 := by
      rw [norm_smul, Real.norm_of_nonneg q.1.property.1]
      calc
        (q.1 : ℝ) * ‖v q.2 - (f q.2 : E)‖ ≤ 1 * ‖v q.2 - (f q.2 : E)‖ :=
          mul_le_mul_of_nonneg_right q.1.property.2 (norm_nonneg _)
        _ < 1 := by simpa using hclose q.2
    intro hz
    have heq : (q.1 : ℝ) • (v q.2 - (f q.2 : E)) = -(f q.2 : E) := by
      have hz' := congrArg (fun z : E => z - (f q.2 : E)) hz
      simpa [H] using hz'
    rw [heq, norm_neg, hf] at hb
    exact lt_irrefl 1 hb
  refine ⟨{
    toFun := normalizeMap H hH
    continuous_toFun := (normalizeMap H hH).continuous
    map_zero_left := ?_
    map_one_left := ?_
    prop' := ?_
  }⟩
  · intro x
    apply Subtype.ext
    simp [normalizeMap, H, hf]
  · intro x
    apply Subtype.ext
    simp [normalizeMap, H, smul_sub]
  · intro t x hx
    apply Subtype.ext
    simp [normalizeMap, H, hS x hx, hf]


section Averaging

variable {K X E : Type*} [AddCommGroup K] [TopologicalSpace K] [IsTopologicalAddGroup K]
  [CompactSpace K] [TopologicalSpace X] [CompactSpace X]
  [TopologicalSpace.MetrizableSpace X] [AddAction K X] [ContinuousVAdd K X]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [SecondCountableTopology E]

theorem exists_close_invariant_average (f : C(X, E))
    (hclose : ∀ (a : K) (x : X), ‖f (a +ᵥ x) - f x‖ < 1) :
    ∃ v : C(X, E), (∀ (a : K) (x : X), v (a +ᵥ x) = v x) ∧
      (∀ x, ‖v x - f x‖ < 1) ∧
      (∀ x, (∀ a : K, f (a +ᵥ x) = f x) → v x = f x) := by
  let : MeasurableSpace K := borel K
  have : BorelSpace K := ⟨rfl⟩
  let μ : Measure K := Measure.addHaarMeasure (⊤ : PositiveCompacts K)
  have : IsProbabilityMeasure μ := ⟨by
    exact Measure.addHaarMeasure_self⟩
  have hF : Continuous (fun q : X × K => f (q.2 +ᵥ q.1)) := by fun_prop
  have hv : Continuous (fun x => ∫ a, f (a +ᵥ x) ∂μ) := by
    simpa using continuous_parametric_integral_of_continuous (μ := μ) hF
      (isCompact_univ : IsCompact (Set.univ : Set K))
  have hfi (x : X) : Integrable (fun a : K => f (a +ᵥ x)) μ := by
    exact (show Continuous (fun a : K => f (a +ᵥ x)) by fun_prop).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  let v : C(X, E) := ⟨_, hv⟩
  refine ⟨v, ?_, ?_, ?_⟩
  · intro a x
    change (∫ b, f (b +ᵥ (a +ᵥ x)) ∂μ) = ∫ b, f (b +ᵥ x) ∂μ
    simp_rw [← add_vadd, add_comm _ a]
    exact integral_add_left_eq_self (μ := μ) (fun b : K => f (b +ᵥ x)) a
  · intro x
    obtain ⟨a, ha, hmax⟩ := isCompact_univ.exists_isMaxOn (Set.univ_nonempty :
      (Set.univ : Set K).Nonempty)
      (show ContinuousOn (fun a : K => ‖f (a +ᵥ x) - f x‖) Set.univ by fun_prop)
    have hb : ‖∫ b : K, (f (b +ᵥ x) - f x) ∂μ‖ ≤ ‖f (a +ᵥ x) - f x‖ := by
      simpa using norm_integral_le_of_norm_le_const (μ := μ)
        (Filter.Eventually.of_forall (fun b => hmax (Set.mem_univ b)))
    have he : (∫ b : K, (f (b +ᵥ x) - f x) ∂μ) = v x - f x := by
      rw [integral_sub (hfi x) (integrable_const _), integral_const]
      simp [v]
    rw [he] at hb
    exact hb.trans_lt (hclose a x)
  · intro x hx
    change (∫ a, f (a +ᵥ x) ∂μ) = f x
    exact integral_eq_const (Filter.Eventually.of_forall hx)

/-- A nearly invariant sphere map can be deformed to an invariant sphere map,
fixing every point at which the original map was already constant on the orbit. -/
theorem invariant_sphereMap_homotopyRel (f : C(X, ↥(Metric.sphere (0 : E) 1)))
    (hclose : ∀ (a : K) (x : X), ‖(f (a +ᵥ x) : E) - (f x : E)‖ < 1) :
    ∃ g : C(X, ↥(Metric.sphere (0 : E) 1)),
      (∀ (a : K) (x : X), g (a +ᵥ x) = g x) ∧
      Nonempty (ContinuousMap.HomotopyRel f g {x : X | ∀ a : K, f (a +ᵥ x) = f x}) := by
  let f' : C(X, E) := ⟨fun x => (f x : E), continuous_subtype_val.comp f.continuous⟩
  obtain ⟨v, hinv, hcl, hfix⟩ := exists_close_invariant_average (K := K) f' hclose
  have hf (x : X) : ‖(f x : E)‖ = 1 := mem_sphere_zero_iff_norm.mp (f x).property
  have hv (x : X) : v x ≠ 0 := by
    intro hz
    have hh : ‖v x - (f x : E)‖ < 1 := hcl x
    rw [hz, zero_sub, norm_neg, hf] at hh
    exact lt_irrefl 1 hh
  refine ⟨normalizeMap v hv, ?_, ?_⟩
  · intro a x
    apply Subtype.ext
    simp only [normalizeMap, ContinuousMap.coe_mk, hinv a x]
  · apply normalizeMap_homotopyRel f v hcl hv
    intro x hx
    exact hfix x (fun a => congrArg Subtype.val (hx a))

end Averaging

/-- Haar averaging and a relative homotopy, in the form needed by the local toolkit. -/
theorem sphere_averaging (K X : Type) [AddCommGroup K] [TopologicalSpace K]
    [IsTopologicalAddGroup K] [CompactSpace K] [T2Space K] [TopologicalSpace X]
    [CompactSpace X] [TopologicalSpace.MetrizableSpace X] [AddAction K X]
    [ContinuousVAdd K X] (d : ℕ)
    (f : C(X, ↥(Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1)))
    (hclose : ∀ (a : K) (x : X), dist (f (a +ᵥ x) : EuclideanSpace ℝ (Fin (d + 1)))
      (f x : EuclideanSpace ℝ (Fin (d + 1))) < 1 / 2) :
    ∃ g : C(X, ↥(Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1)),
      (∀ (a : K) (x : X), g (a +ᵥ x) = g x) ∧
      Nonempty (ContinuousMap.HomotopyRel f g {x : X | ∀ a : K, f (a +ᵥ x) = f x}) := by
  apply invariant_sphereMap_homotopyRel (K := K) f
  intro a x
  rw [← dist_eq_norm]
  exact (hclose a x).trans (by norm_num)

end Submission.Lib.HS304Averaging
