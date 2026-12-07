import Submission.Obl.Weinstein__vortexDiskCompactness.Packing

namespace Submission.Obl.Weinstein__vortexDiskCompactness

open Submission.Lib.MonopoleVortices Complex Real Metric MeasureTheory Filter Set
open scoped ContDiff Topology

/-- A choice of witnesses to the slice bounds, with projections for the individual estimates. -/
structure SliceData (r : ℕ → ℝ) (u : ℕ → ℂ → ℂ) where
  K : ℝ
  e : ℂ → ℂ
  f : ℂ → ℂ
  A : ℕ → ℂ → ℂ →L[ℝ] ℝ
  pos : 0 < K
  ce : ContinuousOn e disk
  cf : ContinuousOn f disk
  orient : ∀ p ∈ disk, 0 < area (e p) (f p)
  smoothU : ∀ n, ContDiffOn ℝ ∞ (u n) disk
  smoothA : ∀ n, ContDiffOn ℝ ∞ (A n) disk
  sublevels : ∀ c : ℝ, c < 1 → ∃ B : ℝ, ∀ n, r n * volume.real {z ∈ disk | ‖u n z‖ ≤ c} ≤ B
  modulus : ∀ n p, p ∈ disk → ‖u n p‖ ≤ 1 + K/r n
  gradient : ∀ n p, p ∈ disk → ∀ v, ‖cov (A n) (u n) p v‖ ≤ K * Real.sqrt (r n) * ‖v‖
  cr : ∀ n p, p ∈ disk → ‖cov (A n) (u n) p (e p) + I*cov (A n) (u n) p (f p)‖ ≤ K
  curvature : ∀ n p, p ∈ disk →
    curv (A n) p (e p) (f p) - r n * (‖u n p‖^2-1) ≤ K * Real.sqrt (r n)

theorem sliceData_nonempty {r : ℕ → ℝ} {u : ℕ → ℂ → ℂ} (h : SliceBounds r u) :
    Nonempty (SliceData r u) := by
  obtain ⟨K,e,f,A,hK,he,hf,ho,hs,ha,h⟩ := h
  exact ⟨⟨K,e,f,A,hK,he,hf,ho,fun n ↦ (hs n).1,fun n ↦ (hs n).2,ha,
    fun n p hp ↦ (h n p hp).1, fun n p hp ↦ (h n p hp).2.1, fun n p hp ↦ (h n p hp).2.2.1,
    fun n p hp ↦ (le_abs_self _).trans (h n p hp).2.2.2⟩⟩

def PackBound (r : ℕ → ℝ) (u : ℕ → ℂ → ℂ) (d : ℝ) (N : ℕ) : Prop :=
  ∀ n (S : Finset ℂ), (∀ x ∈ S, ‖x‖ ≤ 3/8 ∧ ‖u n x‖ ≤ 1/2) →
    (∀ x ∈ S, ∀ y ∈ S, x ≠ y → 2*d / Real.sqrt (r n) ≤ dist x y) → S.card ≤ N

variable {r : ℕ → ℝ} {u : ℕ → ℂ → ℂ}

noncomputable def SliceData.variationConstant (h : SliceData r u) : ℝ := 2*(1+h.K)*h.K

theorem SliceData.variationConstant_pos (h : SliceData r u) : 0 < h.variationConstant := by
  have := h.pos
  dsimp [SliceData.variationConstant]; positivity

theorem SliceData.variation (h : SliceData r u) (hr : LargeScale r) (n) (x y : ℂ)
    (hx : x ∈ disk) (hy : y ∈ disk) :
    |‖u n y‖^2 - ‖u n x‖^2| ≤ h.variationConstant * Real.sqrt (r n) * dist y x := by
  have hK := h.pos
  have hhi (p) (hp : p ∈ disk) : ‖u n p‖ ≤ 1 + h.K := (h.modulus n p hp).trans
    (add_le_add_right (div_le_self hK.le (hr.1 n)) 1)
  simpa only [SliceData.variationConstant, mul_assoc] using
    normSq_variation (h.smoothU n) (by positivity) (by positivity) hhi (h.gradient n) hx hy

theorem SliceData.packing (h : SliceData r u) (hr : LargeScale r) : ∃ d > 0, ∃ N, PackBound r u d N :=
  microscopic_packing hr h.variationConstant_pos (h.variation hr) h.sublevels

theorem pack_macroscopic {d : ℝ} {N : ℕ} (hpack : PackBound r u d N) (hr : LargeScale r) :
    ∀ ε > (0:ℝ), ∀ᶠ n in atTop, ∀ S : Finset ℂ,
      (∀ z ∈ S, z ∈ innerDisk ∧ ‖u n z‖ ≤ 1/2) →
      (∀ z ∈ S, ∀ w ∈ S, z ≠ w → ε ≤ dist z w) → S.card ≤ N := by
  intro ε hε
  have ht : Tendsto (fun n ↦ 2*d / Real.sqrt (r n)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp hr.2)
  filter_upwards [ht.eventually_lt_const hε] with n hn S hS hsep
  apply hpack n S (fun z hz ↦ ⟨?_, (hS z hz).2⟩) (fun z hz w hw hne ↦ hn.le.trans (hsep z hz w hw hne))
  have := mem_ball_zero_iff.mp (hS z hz).1
  change ‖z‖ < 1/4 at this
  linarith

end Submission.Obl.Weinstein__vortexDiskCompactness
