import Submission.Obl.hs304_escape_cutoff_decay.ConvolutionRegularization
import Submission.Obl.hs304_escape_cutoff_decay.PositivePartKernels
import Submission.Obl.hs304_escape_cutoff_decay.RelativeDifferences
import Submission.Obl.hs304_escape_cutoff_decay.WindowTransfer
import Submission.Obl.hs304_escape_window_topology

/-!
# The cutoff from no-loss convolution kernels

The final assembly of o068 from kernel data: a convolution `F = u * v` of
continuous compactly supported kernels whose output displacement controls the
`L¹` size of the input displacement (`I g ≤ C * |F (g * y) - F y|` for some
`y`).  The relative equicontinuity of `ConvolutionRegularization`, the power
string telescoping of `RelativeDifferences` and the window refinement of the
accepted o067 give the frozen decay estimate.

The argument is x0264's split glue for o068 (commit 3b41be0), with the kernel
selection child replaced by an explicit hypothesis.
-/

namespace Submission.Obl.hs304_escape_cutoff_decay

open MeasureTheory MeasureTheory.Measure Set Filter Topology

/-- The accepted reciprocal-window topology gives a positive finite window
inside every identity neighbourhood. -/
theorem finite_window_refines {G : Type*} [Group G] [TopologicalSpace G]
    {K : Set G} {q : G → ℝ}
    (hwindow : ∀ (x : G) (n : ℕ), (∀ i : ℕ, i ≤ n → x ^ i ∈ K) ↔
      ((n : ℝ) + 1) * q x ≤ 1)
    (hrefines : ∀ U : Set G, U ∈ nhds (1 : G) →
      ∃ ε : ℝ, 0 < ε ∧ {x : G | q x < ε} ⊆ U)
    (V : Set G) (hV : V ∈ nhds (1 : G)) :
    ∃ N : ℕ, 1 ≤ N ∧ ∀ x : G, (∀ i : ℕ, i ≤ N → x ^ i ∈ K) → x ∈ V := by
  obtain ⟨ε, hε, hsub⟩ := hrefines V hV
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
  refine ⟨n + 1, by omega, ?_⟩
  intro x hx
  apply hsub
  have hw := (hwindow x n).mp (fun i hi => hx i (by omega))
  have hden : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hle : q x ≤ 1 / ((n : ℝ) + 1) := by
    apply (le_div_iff₀ hden).mpr
    simpa only [mul_comm] using hw
  exact hle.trans_lt hn

/-- Enlarging a finite escape window costs one fixed multiplicative factor. -/
theorem transfer_window_estimate {G : Type*} [Group G] {K V : Set G} {N : ℕ}
    (hN : 1 ≤ N)
    (hKV : ∀ z : G, (∀ i : ℕ, i ≤ N → z ^ i ∈ K) → z ∈ V)
    {F : G → ℝ} {D : ℝ}
    (hdec : ∀ (x y : G) (n : ℕ), (∀ i : ℕ, i ≤ n → x ^ i ∈ V) →
      ((n : ℝ) + 1) * |F (x * y) - F y| ≤ D) :
    ∀ (x y : G) (n : ℕ), (∀ i : ℕ, i ≤ n → x ^ i ∈ K) →
      ((n : ℝ) + 1) * |F (x * y) - F y| ≤ (N : ℝ) * D := by
  intro x y n hx
  have hshort := hdec x y (n / N) (window_transfer hKV hx)
  have hnn : n + 1 ≤ N * (n / N + 1) := by
    have hm := Nat.mod_lt n (by omega : 0 < N)
    have he := Nat.mod_add_div n N
    rw [Nat.mul_add, Nat.mul_one]
    omega
  have hnr : (n : ℝ) + 1 ≤ (N : ℝ) * ((n / N : ℕ) + 1 : ℝ) := by
    exact_mod_cast hnn
  calc
    ((n : ℝ) + 1) * |F (x * y) - F y| ≤
        ((N : ℝ) * ((n / N : ℕ) + 1 : ℝ)) * |F (x * y) - F y| :=
      mul_le_mul_of_nonneg_right hnr (abs_nonneg _)
    _ = (N : ℝ) * (((n / N : ℕ) + 1 : ℝ) * |F (x * y) - F y|) := by ring
    _ ≤ (N : ℝ) * D := mul_le_mul_of_nonneg_left hshort (Nat.cast_nonneg _)

/-- o068 from no-loss kernel data. -/
theorem escape_cutoff_decay_of_kernel_data
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [LocallyCompactSpace G] [SecondCountableTopology G] [T2Space G]
    [MeasurableSpace G] [BorelSpace G]
    (μ : Measure G) [IsHaarMeasure μ] (K : Set G) (hK : IsCompact K)
    (hKnhds : K ∈ nhds (1 : G)) (hKsym : ∀ x : G, x ∈ K ↔ x⁻¹ ∈ K)
    (hKnss : ∀ H : Subgroup G, (H : Set G) ⊆ K → H = ⊥)
    (hdata : ∃ (u v F I : G → ℝ) (A : Set G) (C : ℝ),
      (∀ z : G, F z = ∫ t, u t * v (t⁻¹ * z) ∂μ) ∧
      (∀ g : G, I g = ∫ t, |u (g * t) - u t| ∂μ) ∧
      Continuous u ∧ HasCompactSupport u ∧ Continuous v ∧ HasCompactSupport v ∧
      (∀ z : G, |v z| ≤ 1) ∧
      (∀ a b : G, u a ≠ 0 → v b ≠ 0 → a * b ∈ K) ∧
      IsCompact A ∧ A ∈ nhds (1 : G) ∧ 1 ≤ C ∧ 0 < F 1 ∧
      (∀ g : G, g ∈ A → ∃ y : G, I g ≤ C * |F (g * y) - F y|)) :
    ∃ (f : G → ℝ) (D : ℝ), f 1 = 1 ∧ (∀ x : G, x ∉ K → f x = 0) ∧ 1 ≤ D ∧
      Continuous f ∧
      (∀ (x y : G) (n : ℕ), (∀ i : ℕ, i ≤ n → x ^ i ∈ K) →
        ((n : ℝ) + 1) * |f (x * y) - f y| ≤ D) := by
  obtain ⟨u, v, F, I, A, C, hFdef, hIdef, hu, huc, hv, hvc, hvbound,
      hsupport, hAc, hAnhds, hC, hFone, hwitness⟩ := hdata
  obtain ⟨hFcont, hFc, hmajor, hsupportF, hstable⟩ :=
    convolution_regularization μ u v F I hFdef hIdef hu huc hv hvc hvbound
  have hCpos : 0 < C := by linarith
  obtain ⟨B, hB⟩ := (hFc.isCompact_range hFcont).image continuous_abs |>.bddAbove
  let M : ℝ := max 1 B
  have hM : 1 ≤ M := le_max_left _ _
  have hbound : ∀ z : G, |F z| ≤ M := by
    intro z
    exact (hB (Set.mem_image_of_mem abs (Set.mem_range_self z))).trans (le_max_right _ _)
  obtain ⟨V, hV, hrelative⟩ := hstable A hAc (1 / (2 * C)) (by positivity)
  let W : Set G := V ∩ A
  have hW : W ∈ nhds (1 : G) := inter_mem hV hAnhds
  have hWdec : ∀ (x y : G) (n : ℕ), (∀ i : ℕ, i ≤ n → x ^ i ∈ W) →
      ((n : ℝ) + 1) * |F (x * y) - F y| ≤ 4 * C * M := by
    intro x y n hx
    by_cases hn : n = 0
    · subst n
      have hb : |F (x * y) - F y| ≤ 2 * M :=
        (abs_sub _ _).trans (by linarith [hbound (x * y), hbound y])
      have hh : 2 * M ≤ 4 * C * M := by nlinarith
      simpa using hb.trans hh
    · have hxA : x ∈ A := by simpa using (hx 1 (by omega)).2
      apply decay_of_relative_stability
        W F x (I x) C M hCpos hbound (hmajor x) (hwitness x hxA) ?_ n hx y
      intro h hh z
      have hr := hrelative x hxA h hh.1 z
      simpa only [one_div_mul_eq_div] using hr
  obtain ⟨q, hqnonneg, hqzero, hqinv, hqwindow, hqcont, hqrefines⟩ :=
    Submission.hs304_escape_window_topology K hK hKnhds hKsym hKnss
  obtain ⟨N, hN, hNV⟩ := finite_window_refines hqwindow hqrefines W hW
  have hKdec := transfer_window_estimate hN hNV hWdec
  let D : ℝ := (N : ℝ) * (4 * C * M) / F 1
  refine ⟨(fun z => F z / F 1), max 1 D, ?_, ?_, le_max_left _ _, ?_, ?_⟩
  · exact div_self hFone.ne'
  · intro z hz
    change F z / F 1 = 0
    rw [hsupportF K hsupport z hz, zero_div]
  · exact hFcont.div_const _
  · intro x y n hx
    apply le_trans _ (le_max_right 1 D)
    change ((n : ℝ) + 1) * |F (x * y) / F 1 - F y / F 1| ≤ D
    rw [← sub_div, abs_div, abs_of_pos hFone, ← mul_div_assoc]
    exact (div_le_div_iff_of_pos_right hFone).mpr (hKdec x y n hx)

/-- o068 from a compactly supported positive solution of the nonlinear
convolution equation `u = max 0 (u * v - c) / η` (the output of the variational
construction). -/
theorem escape_cutoff_decay_of_positive_part
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [LocallyCompactSpace G] [SecondCountableTopology G] [T2Space G]
    [MeasurableSpace G] [BorelSpace G]
    (μ : Measure G) [IsHaarMeasure μ] (K : Set G) (hK : IsCompact K)
    (hKnhds : K ∈ nhds (1 : G)) (hKsym : ∀ x : G, x ∈ K ↔ x⁻¹ ∈ K)
    (hKnss : ∀ H : Subgroup G, (H : Set G) ⊆ K → H = ⊥)
    (u v : G → ℝ) (hu : Continuous u) (hcu : HasCompactSupport u)
    (hv : Continuous v) (hcv : HasCompactSupport v)
    (hvbound : ∀ z : G, |v z| ≤ 1)
    (hprod : ∀ a b : G, u a ≠ 0 → v b ≠ 0 → a * b ∈ K)
    {η c : ℝ} (hη : 0 < η) (hc : 0 < c)
    (heq : ∀ t : G, u t = max 0 (kernelConvolution μ u v t - c) / η)
    (hu1 : 0 < u 1) :
    ∃ (f : G → ℝ) (D : ℝ), f 1 = 1 ∧ (∀ x : G, x ∉ K → f x = 0) ∧ 1 ≤ D ∧
      Continuous f ∧
      (∀ (x y : G) (n : ℕ), (∀ i : ℕ, i ≤ n → x ^ i ∈ K) →
        ((n : ℝ) + 1) * |f (x * y) - f y| ≤ D) :=
  escape_cutoff_decay_of_kernel_data μ K hK hKnhds hKsym hKnss
    (kernel_data_of_positive_part_equation μ K u v hu hcu hv hcv hvbound hprod hη hc heq hu1)

end Submission.Obl.hs304_escape_cutoff_decay
