/-
Adapted from: here:o032
Finite conditioning begun by session x0226; arbitrary observations and
countable retained profiles developed by session x0295.
-/

import Submission.Lib.BR3Homogenization.ProfileSelection

/-!
Entropy profiles have bounded grid ambiguities rather than continuity at
each precision.  A uniform additive error tending to zero suffices to
extract a Lipschitz limit and convergence uniform on every compact set.
-/

namespace Submission.Lib.BR3Homogenization
namespace ProfileSelection

open Filter Topology
open scoped NNReal

variable {T : Type*} [PseudoMetricSpace T]

theorem cauchy_of_dense_cauchy (F : ℕ → T → ℝ) (r : ℕ → T) (hr : DenseRange r)
    (K : ℝ≥0) (error : ℕ → ℝ) (herror : Tendsto error atTop (𝓝 0))
    (hmod : ∀ n x y, dist (F n x) (F n y) ≤ (K : ℝ) * dist x y + error n)
    (hdense : ∀ j, CauchySeq (fun n => F n (r j))) (x : T) :
    CauchySeq (fun n => F n x) := by
  apply Metric.cauchySeq_iff.mpr
  intro ε hε
  have hK : 0 ≤ (K : ℝ) := K.coe_nonneg
  have hδ : 0 < ε / (8 * ((K : ℝ) + 1)) := by positivity
  obtain ⟨j, hj⟩ := hr.exists_dist_lt x hδ
  have hjK : (K : ℝ) * dist x (r j) < ε / 8 := by
    have hmul := (lt_div_iff₀ (by positivity : 0 < 8 * ((K : ℝ) + 1))).mp hj
    nlinarith [dist_nonneg (x := x) (y := r j)]
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp
    (herror.eventually (eventually_lt_nhds (by positivity : (0 : ℝ) < ε / 8)))
  obtain ⟨N₂, hN₂⟩ := Metric.cauchySeq_iff.mp (hdense j) (ε / 2) (by positivity)
  refine ⟨max N₁ N₂, fun m hm n hn => ?_⟩
  have hm₁ := hN₁ m ((le_max_left _ _).trans hm)
  have hn₁ := hN₁ n ((le_max_left _ _).trans hn)
  have hmid := hN₂ m ((le_max_right _ _).trans hm) n ((le_max_right _ _).trans hn)
  have hleft := hmod m x (r j)
  have hright := hmod n (r j) x
  rw [dist_comm (r j) x] at hright
  have htri := dist_triangle (F m x) (F m (r j)) (F n x)
  have htri' := dist_triangle (F m (r j)) (F n (r j)) (F n x)
  linarith

theorem lipschitz_of_near_lipschitz_limit (F : ℕ → T → ℝ) (f : T → ℝ)
    (K : ℝ≥0) (error : ℕ → ℝ) (herror : Tendsto error atTop (𝓝 0))
    (hmod : ∀ n x y, dist (F n x) (F n y) ≤ (K : ℝ) * dist x y + error n)
    (hlim : ∀ x, Tendsto (fun n => F n x) atTop (𝓝 (f x))) :
    LipschitzWith K f := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  have hright : Tendsto (fun n => (K : ℝ) * dist x y + error n) atTop
      (𝓝 ((K : ℝ) * dist x y)) := by
    simpa only [add_zero] using tendsto_const_nhds.add herror
  exact le_of_tendsto_of_tendsto ((hlim x).dist (hlim y)) hright
    (Eventually.of_forall (fun n => hmod n x y))

theorem uniformlyOn_of_near_lipschitz_limit (F : ℕ → T → ℝ) (f : T → ℝ)
    (K : ℝ≥0) (error : ℕ → ℝ) (herror : Tendsto error atTop (𝓝 0))
    (hmod : ∀ n x y, dist (F n x) (F n y) ≤ (K : ℝ) * dist x y + error n)
    (hlim : ∀ x, Tendsto (fun n => F n x) atTop (𝓝 (f x)))
    {S : Set T} (hS : IsCompact S) : TendstoUniformlyOn F f atTop S := by
  classical
  have hlip := lipschitz_of_near_lipschitz_limit F f K error herror hmod hlim
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  let δ := ε / (4 * ((K : ℝ) + 1))
  have hδ : 0 < δ := by dsimp [δ]; positivity
  obtain ⟨net, hnet⟩ := hS.elim_finite_subcover (fun y : T => Metric.ball y δ)
    (fun _ => Metric.isOpen_ball) (fun x _ => Set.mem_iUnion.mpr ⟨x, Metric.mem_ball_self hδ⟩)
  have hpoints : ∀ y : T, ∀ᶠ n in atTop, dist (f y) (F n y) < ε / 4 := by
    intro y
    have hd : Tendsto (fun n => dist (f y) (F n y)) atTop (𝓝 (dist (f y) (f y))) :=
      tendsto_const_nhds.dist (hlim y)
    exact hd.eventually (eventually_lt_nhds (by simpa only [dist_self] using
      (show (0 : ℝ) < ε / 4 by positivity)))
  filter_upwards [herror.eventually (eventually_lt_nhds (by positivity : (0 : ℝ) < ε / 4)),
    (eventually_all_finset net).mpr (fun y _ => hpoints y)] with n herr hn
  intro x hx
  obtain ⟨y, hy, hxy⟩ := Set.mem_iUnion₂.mp (hnet hx)
  have hxy' : dist x y < δ := hxy
  have hxyK : (K : ℝ) * dist x y < ε / 4 := by
    have hmul := (lt_div_iff₀ (by positivity : 0 < 4 * ((K : ℝ) + 1))).mp hxy'
    nlinarith [dist_nonneg (x := x) (y := y), K.coe_nonneg]
  have hleft := hlip.dist_le_mul x y
  have hright := hmod n y x
  rw [dist_comm y x] at hright
  have hmid := hn y hy
  have htri := dist_triangle (f x) (f y) (F n x)
  have htri' := dist_triangle (f y) (F n y) (F n x)
  linarith

/-- Dense profile compactness plus vanishing ambiguities gives one
Lipschitz profile on every depth and locally uniform convergence. -/
theorem exists_lipschitz_profile (F : ℕ → T → ℝ) (r : ℕ → T) (hr : DenseRange r)
    (K : ℝ≥0) (error : ℕ → ℝ) (herror : Tendsto error atTop (𝓝 0))
    (hmod : ∀ n x y, dist (F n x) (F n y) ≤ (K : ℝ) * dist x y + error n)
    (H : ℕ → ℝ) (hbound : ∀ n j, F n (r j) ∈ Set.Icc 0 (H j)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ f : T → ℝ, LipschitzWith K f ∧
      (∀ x, Tendsto (fun n => F (φ n) x) atTop (𝓝 (f x))) ∧
      ∀ S : Set T, IsCompact S → TendstoUniformlyOn (fun n => F (φ n)) f atTop S := by
  classical
  obtain ⟨d, _, φ, hφ, hd⟩ := exists_profile_subsequence (fun n j => F n (r j)) H hbound
  have hc (x : T) : CauchySeq (fun n => F (φ n) x) :=
    cauchy_of_dense_cauchy (fun n => F (φ n)) r hr K (fun n => error (φ n))
      (herror.comp hφ.tendsto_atTop) (fun n => hmod (φ n))
      (fun j => (hd j).cauchySeq) x
  choose f hf using fun x => cauchySeq_tendsto_of_complete (hc x)
  refine ⟨φ, hφ, f, ?_, hf, ?_⟩
  · exact lipschitz_of_near_lipschitz_limit (fun n => F (φ n)) f K (fun n => error (φ n))
      (herror.comp hφ.tendsto_atTop) (fun n => hmod (φ n)) hf
  · intro S hS
    exact uniformlyOn_of_near_lipschitz_limit (fun n => F (φ n)) f K (fun n => error (φ n))
      (herror.comp hφ.tendsto_atTop) (fun n => hmod (φ n)) hf hS

end ProfileSelection
end Submission.Lib.BR3Homogenization
