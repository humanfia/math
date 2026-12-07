import Submission.Obl.Weinstein__smallCurvaturePrimitive.PatchEstimate

/-! # Oscillation of gauge differences on coordinate balls -/

namespace Submission.Obl.Weinstein__smallCurvaturePrimitive

open LeanEval.Geometry.WeinsteinConjecture3DProblem
open Submission.Lib.ContactMonopole Submission.Lib.MonopoleVortices
open Set Metric Function
open scoped Topology Manifold ContDiff

private theorem gauge_oscillation {s : Set BoxSpace} (hs : Convex ℝ s) (hbox : s ⊆ box)
    {f g : BoxSpace → ℝ} (hf : ∀ z ∈ s, DifferentiableAt ℝ f z)
    (hg : ∀ z ∈ s, DifferentiableAt ℝ g z) (P : BoxSpace → BoxSpace →L[ℝ] ℝ)
    {A : ℝ} (hA : 0 ≤ A) (h₁ : ∀ z ∈ s, ‖P z - fderiv ℝ f z‖ ≤ A)
    (h₂ : ∀ z ∈ s, ‖P z - fderiv ℝ g z‖ ≤ A) {p q : BoxSpace} (hp : p ∈ s) (hq : q ∈ s) :
    |(f q - g q) - (f p - g p)| ≤ 4 * A := by
  have bound (z : BoxSpace) (hz : z ∈ s) : ‖fderiv ℝ (fun x ↦ f x - g x) z‖ ≤ 2 * A := by
    rw [fderiv_fun_sub (hf z hz) (hg z hz), two_mul]
    exact (norm_sub_le_norm_sub_add_norm_sub _ (P z) _).trans
      (add_le_add ((norm_sub_rev _ _).le.trans (h₁ z hz)) (h₂ z hz))
  have hmv := hs.norm_image_sub_le_of_norm_fderiv_le
    (fun z hz ↦ (hf z hz).sub (hg z hz)) bound hp hq
  have hn (z) (hz : z ∈ s) : ‖z‖ < 1 := by
    simpa only [box_ball, mem_ball_zero_iff] using hbox hz
  have hd : ‖q - p‖ ≤ 2 := (norm_sub_le ..).trans (by linarith [hn q hq, hn p hp])
  exact hmv.trans <| (mul_le_mul_of_nonneg_left hd (by positivity : 0 ≤ 2 * A)).trans_eq (by ring)

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M] {I : ModelWithCorners ℝ E H}
  [IsManifold I ∞ M] [T2Space M] [I.Boundaryless]

/-- On convex subpatches in the original charts the overlap estimates themselves
control the oscillations required for patching. -/
theorem primitive_of_convex_patches (c : BoxCover I M)
    (ρ : SmoothPartitionOfUnity (Fin c.size) I M univ) (hρ : ρ.IsSubordinate (region c))
    {κ : Type*} [Fintype κ] (t : κ → Fin c.size) (s : κ → Set BoxSpace)
    (hs : ∀ k, Convex ℝ (s k)) (ho : ∀ k, IsOpen (s k)) (hbox : ∀ k, s k ⊆ box)
    (hcover : ∀ x, ∃ k, x ∈ c.chart (t k) '' s k)
    (active : κ → Finset (Fin c.size))
    (ha : ∀ k x, x ∈ c.chart (t k) '' s k → ∀ i, ρ i x ≠ 0 → i ∈ active k)
    (hdom : ∀ k i, i ∈ active k → c.chart (t k) '' s k ⊆ region c i) :
    ∃ C > (0 : ℝ), ∀ (P : OneForm I (M := M)) (F : TwoForm I (M := M))
      (g : Fin c.size → M → ℝ) (A : ℝ), 0 ≤ A → IsExteriorDerivative I P F →
      (∀ i, ContMDiffOn I 𝓘(ℝ) ∞ (g i) (region c i)) →
      (∀ i j p, p ∈ box → c.chart j p ∈ region c i →
        ‖pullOne I (c.chart j) P p - fderiv ℝ (g i ∘ c.chart j) p‖ ≤ A) →
      ∃ Q : OneForm I (M := M), IsExteriorDerivative I Q F ∧ PrimitiveBound I c Q (C * A) := by
  classical
  let U k := c.chart (t k) '' s k
  have hU (k : κ) : IsOpen (U k) := (c.chart (t k)).isOpen_image_of_subset_source (ho k)
    (fun p hp ↦ (c.smooth (t k) _ (box_in_double (hbox k hp))).1)
  obtain ⟨C, hC, hpatch⟩ := primitive_of_patch_estimates c ρ hρ U hU hcover active ha hdom
  refine ⟨1 + C * 4, by positivity, ?_⟩
  intro P F g A hA hPF hg hres
  let z (k : κ) := if h : (s k).Nonempty then h.choose else 0
  let a (k : κ) (i : Fin c.size) := g i (c.chart (t k) (z k))
  have hosc (k : κ) (x : M) (hx : x ∈ U k) (i : Fin c.size) (hi : i ∈ active k)
      (j : Fin c.size) (hj : j ∈ active k) : |(g i x - g j x) - (a k i - a k j)| ≤ 4 * A := by
    obtain ⟨q, hq, rfl⟩ := hx
    have hne : (s k).Nonempty := ⟨q, hq⟩
    have hz : z k ∈ s k := by simpa only [z, dite_eq_left hne] using hne.choose_spec
    let e := c.chart (t k)
    have hdiff (l) (hl : l ∈ active k) (w : BoxSpace) (hw : w ∈ s k) :
        DifferentiableAt ℝ (g l ∘ e) w := by
      have hgw := (hg l).contMDiffAt ((region_open c l).mem_nhds (hdom k l hl ⟨w,hw,rfl⟩))
      exact (hgw.comp w (c.smooth (t k) w (box_in_double (hbox k hw))).2.1).contDiffAt.differentiableAt
        (by simp)
    have hbound (l) (hl : l ∈ active k) (w) (hw : w ∈ s k) :=
      hres l (t k) w (hbox k hw) (hdom k l hl ⟨w,hw,rfl⟩)
    exact gauge_oscillation (hs k) (hbox k) (hdiff i hi) (hdiff j hj)
      (pullOne I e P) hA (hbound i hi) (hbound j hj) hz hq
  rw [show (1 + C * 4) * A = A + C * (4 * A) by ring]
  exact hpatch P F g a A (4 * A) (by positivity) hPF hg hres hosc

end Submission.Obl.Weinstein__smallCurvaturePrimitive
