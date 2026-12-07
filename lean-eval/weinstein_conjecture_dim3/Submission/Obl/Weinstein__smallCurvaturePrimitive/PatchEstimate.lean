import Submission.Lib.GaugePatching
import Submission.Obl.Weinstein__smallCurvaturePrimitive.ChartGauges

/-! # Patching local gauges with controlled oscillation -/

noncomputable section

namespace Submission.Obl.Weinstein__smallCurvaturePrimitive

open LeanEval.Geometry.WeinsteinConjecture3DProblem
open Submission.Lib.ContactMonopole Submission.Lib.MonopoleVortices Submission.Lib.GaugePatching
open Set Filter Metric Function
open scoped Topology Manifold ContDiff

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M] {I : ModelWithCorners ℝ E H}
  [IsManifold I ∞ M]

omit [FiniteDimensional ℝ E] in
private theorem partition_derivative_bound (c : BoxCover I M)
    (ρ : SmoothPartitionOfUnity (Fin c.size) I M univ) :
    ∃ H₀ : ℝ, 0 ≤ H₀ ∧ ∀ i j p, p ∈ box → ‖fderiv ℝ (ρ i ∘ c.chart j) p‖ ≤ H₀ := by
  have key (i j : Fin c.size) : ContinuousOn (fderiv ℝ (ρ i ∘ c.chart j))
      (closedBall (0 : BoxSpace) 1) := by
    intro p hp
    have he := (c.smooth j p (closedBall_subset_closedBall (by norm_num : (1:ℝ) ≤ 2) hp)).2.1
    exact ((((ρ i).contMDiff _).comp p he).contDiffAt.fderiv_right
      (m := 0) (by simp)).continuousAt.continuousWithinAt
  choose D hD using fun i j ↦ (isCompact_closedBall (0 : BoxSpace) 1).exists_bound_of_continuousOn
    (key i j)
  obtain ⟨K, hK⟩ := Finite.bddAbove_range fun q : Fin c.size × Fin c.size ↦ D q.1 q.2
  refine ⟨max K 0, le_max_right _ _, fun i j p hp ↦ ?_⟩
  rw [box_ball] at hp
  exact (hD i j p (ball_subset_closedBall hp)).trans
    ((hK (mem_range_self (i, j))).trans (le_max_left _ _))

/-- Given bounds for the gauge residuals in overlapping charts and the oscillations on
a finite refinement, the corrected blends give a single bounded primitive. -/
theorem primitive_of_patch_estimates [T2Space M] [I.Boundaryless]
    (c : BoxCover I M) (ρ : SmoothPartitionOfUnity (Fin c.size) I M univ)
    (hρ : ρ.IsSubordinate (region c)) {κ : Type*} [Fintype κ] (U : κ → Set M)
    (hopen : ∀ k, IsOpen (U k)) (hcover : ∀ x, ∃ k, x ∈ U k)
    (s : κ → Finset (Fin c.size))
    (hactive : ∀ k x, x ∈ U k → ∀ i, ρ i x ≠ 0 → i ∈ s k)
    (hdomain : ∀ k i, i ∈ s k → U k ⊆ region c i) :
    ∃ C > (0 : ℝ), ∀ (P : OneForm I (M := M)) (F : TwoForm I (M := M))
      (g : Fin c.size → M → ℝ) (a : κ → Fin c.size → ℝ) (A O : ℝ), 0 ≤ O →
      IsExteriorDerivative I P F → (∀ i, ContMDiffOn I 𝓘(ℝ) ∞ (g i) (region c i)) →
      (∀ i j p, p ∈ box → c.chart j p ∈ region c i →
        ‖pullOne I (c.chart j) P p - fderiv ℝ (g i ∘ c.chart j) p‖ ≤ A) →
      (∀ k x, x ∈ U k → ∀ i ∈ s k, ∀ j ∈ s k,
        |(g i x - g j x) - (a k i - a k j)| ≤ O) →
      ∃ Q : OneForm I (M := M), IsExteriorDerivative I Q F ∧ PrimitiveBound I c Q (A + C * O) := by
  classical
  obtain ⟨K, hK, hadjust⟩ := correct_patch_constants U (fun k ↦ (s k : Set (Fin c.size)))
  obtain ⟨H₀, hH, hρbound⟩ := partition_derivative_bound c ρ
  refine ⟨1 + c.size * K * H₀, by positivity, ?_⟩
  intro P F g a A O hO hPF hg hres hosc
  obtain ⟨b, hb, hoscb⟩ := hadjust g a O hO hosc
  have hgAt (i : Fin c.size) {x : M} (hx : x ∈ region c i) : ContMDiffAt I 𝓘(ℝ) ∞ (g i) x :=
    (hg i).contMDiffAt ((region_open c i).mem_nhds hx)
  have hgs (i : Fin c.size) (x : M) (hx : x ∈ tsupport (ρ i)) := hgAt i (hρ i hx)
  let G k := blendGauge ρ g (b k)
  have hG (k : κ) : ContMDiff I 𝓘(ℝ) ∞ (G k) := blendGauge_smooth ρ g hgs _
  have hglue := blendGauge_differential_eq U hopen (fun k ↦ (s k : Set (Fin c.size)))
    ρ hactive g hgs b hb
  obtain ⟨Q, hQF, hQ⟩ := exists_primitive_of_compatible_gauges U hopen hcover hPF G hG hglue
  refine ⟨Q, hQF, ?_⟩
  intro t z hz
  let e := c.chart t
  have he := (c.smooth t z (box_in_double hz)).2.1
  obtain ⟨k, hk⟩ := hcover (e z)
  have hs : ∀ᶠ y in 𝓝 z, ∀ i ∉ s k, ρ i (e y) = 0 := by
    filter_upwards [he.continuousAt ((hopen k).mem_nhds hk)] with y hy i hi
    exact not_ne_iff.mp (fun hn ↦ hi (hactive k _ hy i hn))
  have hprobe := blendGauge_probe_bound ρ g (b k) e z he (s k) hs
    (fun i hi ↦ hgAt i (hdomain k i hi hk)) (pullOne I e P z)
    (fun i hi ↦ hres i t z hz (hdomain k i hi hk)) (D := K * O)
    (fun i hi j hj ↦ by
      rw [show (g i (e z) - b k i) - (g j (e z) - b k j) =
        (g i (e z) - g j (e z)) - (b k i - b k j) by ring]
      exact hoscb k _ hk i hi j hj)
    (fun i _ ↦ hρbound i t z hz)
  have heq : pullOne I e Q z =
      pullOne I e P z - pullOne I e (mfderiv I 𝓘(ℝ) (G k)) z := by
    unfold pullOne
    rw [hQ k _ hk]
    rfl
  change ‖pullOne I e Q z‖ ≤ _
  rw [heq, pullOne_differential he (hG k _)]
  have hcard : ((s k).card : ℝ) ≤ c.size := by
    exact_mod_cast (Finset.card_le_univ (s k)).trans_eq (Fintype.card_fin _)
  refine hprobe.trans (add_le_add_right ?_ A)
  calc
    _ ≤ (c.size : ℝ) * ((K * O) * H₀) := by gcongr
    _ ≤ (1 + c.size * K * H₀) * O := by linarith only [hO]

end Submission.Obl.Weinstein__smallCurvaturePrimitive
