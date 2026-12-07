import Mathlib

/-!
# A finite chain of charts along a curve

Piece (M1) of the Myers backup inside o083: for a continuous curve `γ` and `L > 0` there are
`N > 0`, the uniform nodes `t i = i L / N` and points `p i` with `γ (Icc (t i) (t (i + 1)))`
inside the source of the extended chart at `p i` (Lebesgue number of the cover of `[0, L]` by the
preimages of chart sources).
-/

namespace Submission.Obl.SphereFlow__ThreeD__type_one_roundness

namespace ParallelTransport

open Set Filter Metric
open scoped Topology Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- Uniform nodes of `[0, L]`. -/
noncomputable def node (L : ℝ) (N : ℕ) (i : ℕ) : ℝ := i * L / N

theorem node_zero (L : ℝ) (N : ℕ) : node L N 0 = 0 := by simp [node]

theorem node_N (L : ℝ) {N : ℕ} (hN : 0 < N) : node L N N = L := by
  simp only [node]
  field_simp

theorem node_succ_sub (L : ℝ) (N : ℕ) (i : ℕ) : node L N (i + 1) - node L N i = L / N := by
  simp only [node]
  push_cast
  ring

theorem node_mono {L : ℝ} (hL : 0 ≤ L) (N : ℕ) (i : ℕ) : node L N i ≤ node L N (i + 1) := by
  have := node_succ_sub L N i
  have : 0 ≤ L / N := by positivity
  linarith

theorem node_mem {L : ℝ} (hL : 0 ≤ L) {N : ℕ} (hN : 0 < N) {i : ℕ} (hi : i ≤ N) :
    node L N i ∈ Icc 0 L := by
  simp only [node, mem_Icc]
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  constructor
  · positivity
  · rw [div_le_iff₀ hN']
    have : (i : ℝ) ≤ N := by exact_mod_cast hi
    nlinarith

/-- A chain of extended charts along a continuous curve. -/
theorem exists_chart_chain {γ : ℝ → M} (hγ : Continuous γ) {L : ℝ} (hL : 0 < L) :
    ∃ (N : ℕ) (p : ℕ → M), 0 < N ∧ ∀ i < N, ∀ s ∈ Icc (node L N i) (node L N (i + 1)),
      γ s ∈ (extChartAt I (p i)).source := by
  -- the cover of `[0, L]` by preimages of chart sources
  have hcover : Icc (0 : ℝ) L ⊆ ⋃ q : M, γ ⁻¹' (extChartAt I q).source := by
    intro s _
    exact mem_iUnion.mpr ⟨γ s, mem_extChartAt_source (γ s)⟩
  obtain ⟨δ, hδ, hleb⟩ := lebesgue_number_lemma_of_metric isCompact_Icc
    (fun q => (isOpen_extChartAt_source (I := I) q).preimage hγ) hcover
  haveI : Nonempty M := ⟨γ 0⟩
  choose! P hP using hleb
  obtain ⟨N, hN⟩ := exists_nat_gt (L / δ)
  have hNpos : 0 < N := by
    have : (0 : ℝ) < L / δ := by positivity
    exact_mod_cast this.trans hN
  refine ⟨N, fun i => P (node L N i), hNpos, ?_⟩
  intro i hi s hs
  have hmem : node L N i ∈ Icc 0 L := node_mem hL.le hNpos hi.le
  apply hP (node L N i) hmem
  rw [Real.ball_eq_Ioo]
  have hstep := node_succ_sub L N i
  have hNr : (0 : ℝ) < N := by exact_mod_cast hNpos
  have hsmall : L / N < δ := by
    rw [div_lt_iff₀ hNr]
    rw [div_lt_iff₀ hδ] at hN
    linarith
  constructor <;> linarith [hs.1, hs.2]

end ParallelTransport

end Submission.Obl.SphereFlow__ThreeD__type_one_roundness
