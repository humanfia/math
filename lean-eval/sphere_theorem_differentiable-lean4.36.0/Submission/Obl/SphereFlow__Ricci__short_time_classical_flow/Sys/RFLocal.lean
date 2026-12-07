import Mathlib
import Submission.Obl.SphereFlow__Ricci__short_time_classical_flow.Sys.RFBase

/-!
# Regularized family: chart derivatives of `J ε f` on the whole chart target (dimension `d`)

`d`-dimensional port of o071's `An/RegFamilyLocal.lean` (same names, namespace `Sys.RF`), with a
componentwise version for tuples (`continuousOn_iteratedFDeriv_vJ`).

`J_deriv_le` bounds the chart derivatives of `J ε f` only over the support of the partition
function; reading them through another chart gives local bounds on the whole chart target, and
hence joint continuity in time and space of the chart derivatives of `φ + J ε (H t)`.
-/

open Set Filter Topology MeasureTheory
open scoped ContDiff

namespace Submission.Obl.SphereFlow__Ricci__short_time_classical_flow.Sys

namespace RF

variable {d : ℕ} {M : Type*} [TopologicalSpace M] [CompactSpace M] [T2Space M] (A : Atlas d M)

/-- Local bound on the chart derivatives of `J ε f`, near any point of the chart target. -/
theorem J_deriv_local {ε : ℝ} (hε : 0 < ε) (i : A.ι) (m : ℕ) {z₀ : Rn d}
    (hz₀ : z₀ ∈ (A.ch i).target) :
    ∃ r > (0 : ℝ), ∃ C : ℝ, 0 ≤ C ∧ ∀ f : C(M, ℝ), ∀ z ∈ Metric.ball z₀ r,
      ‖iteratedFDeriv ℝ m (A.hat i (A.J ε f)) z‖ ≤ C * ‖f‖ := by
  classical
  -- the constants of `J_deriv_le'` for the orders `j ≤ m`
  choose Cj hCj0 hCj using fun j : ℕ => J_deriv_le' A hε j
  set Cs : ℝ := ∑ j ∈ Finset.range (m + 1), Cj j
  have hCs0 : 0 ≤ Cs := Finset.sum_nonneg (fun j _ => hCj0 j)
  have hCjCs : ∀ j ≤ m, Cj j ≤ Cs := fun j hj =>
    Finset.single_le_sum (f := Cj) (fun k _ => hCj0 k)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))
  -- a chart `l` whose partition function does not vanish at the point
  obtain ⟨l, hl⟩ := exists_sigma_ne A ((A.ch i).symm z₀)
  set O : Set M := Function.support (A.σ l)
  have hOopen : IsOpen O := (sigma_continuous A l).isOpen_support
  have hOsub : O ⊆ tsupport (A.σ l) := subset_tsupport _
  have hOsrc : O ⊆ (A.ch l).source := fun x hx => A.σ_supp l (hOsub hx)
  set V : Set (Rn d) := (A.ch i).target ∩ (A.ch i).symm ⁻¹' O
  have hVopen : IsOpen V :=
    (A.ch i).continuousOn_symm.isOpen_inter_preimage (A.ch i).open_target hOopen
  have hz₀V : z₀ ∈ V := ⟨hz₀, hl⟩
  -- the transition map
  set T : Rn d → Rn d := A.ch l ∘ (A.ch i).symm
  have hTsm : ContDiffOn ℝ ∞ T V :=
    (A.trans_smooth i l).mono (fun z hz => ⟨hz.1, hOsrc hz.2⟩)
  have hTcont : ∀ j : ℕ, ContinuousAt (iteratedFDeriv ℝ j T) z₀ := fun j =>
    (hTsm.contDiffAt (hVopen.mem_nhds hz₀V)).continuousAt_iteratedFDeriv (nat_le_infty j)
  set D : ℝ := 1 + ∑ j ∈ Finset.range (m + 1), (‖iteratedFDeriv ℝ j T z₀‖ + 1)
  have hD1 : 1 ≤ D := by
    have : 0 ≤ ∑ j ∈ Finset.range (m + 1), (‖iteratedFDeriv ℝ j T z₀‖ + 1) :=
      Finset.sum_nonneg (fun j _ => by positivity)
    linarith
  have hev : ∀ᶠ z in 𝓝 z₀, z ∈ V ∧
      ∀ j ∈ Finset.range (m + 1), ‖iteratedFDeriv ℝ j T z‖ ≤ D := by
    refine Filter.Eventually.and (hVopen.mem_nhds hz₀V) ?_
    rw [Filter.eventually_all_finset]
    intro j hj
    have h1 : ∀ᶠ z in 𝓝 z₀, ‖iteratedFDeriv ℝ j T z‖ < ‖iteratedFDeriv ℝ j T z₀‖ + 1 :=
      (hTcont j).norm.eventually (gt_mem_nhds (lt_add_one _))
    filter_upwards [h1] with z hz
    have : ‖iteratedFDeriv ℝ j T z₀‖ + 1 ≤
        ∑ k ∈ Finset.range (m + 1), (‖iteratedFDeriv ℝ k T z₀‖ + 1) :=
      Finset.single_le_sum (f := fun k => ‖iteratedFDeriv ℝ k T z₀‖ + 1)
        (fun k _ => by positivity) hj
    linarith
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.mp hev
  have hsV : Metric.ball z₀ r ⊆ V := fun z hz => (hball z hz).1
  refine ⟨r, hr, (m.factorial : ℝ) * Cs * D ^ m, by positivity, fun f z hz => ?_⟩
  have hTz : T z ∈ (A.ch l).target := (A.ch l).map_source (hOsrc (hsV hz).2)
  have key := norm_iteratedFDerivWithin_comp_le (𝕜 := ℝ) (g := A.hat l (A.J ε f)) (f := T)
    (n := m) (s := Metric.ball z₀ r) (t := (A.ch l).target) (N := ∞)
    ((J_smooth A hε f f.continuous) l) (hTsm.mono hsV) (nat_le_infty m)
    (A.ch l).open_target.uniqueDiffOn Metric.isOpen_ball.uniqueDiffOn
    (fun y hy => (A.ch l).map_source (hOsrc (hsV hy).2)) hz (C := Cs * ‖f‖) (D := D)
    (fun j hj => by
      rw [iteratedFDerivWithin_of_isOpen j (A.ch l).open_target hTz]
      calc ‖iteratedFDeriv ℝ j (A.hat l (A.J ε f)) (T z)‖
          ≤ Cj j * ‖f‖ := hCj j f l _ (hOsub (hsV hz).2)
        _ ≤ Cs * ‖f‖ := mul_le_mul_of_nonneg_right (hCjCs j hj) (norm_nonneg _))
    (fun j hj1 hjm => by
      rw [iteratedFDerivWithin_of_isOpen j Metric.isOpen_ball hz]
      have h1 := (hball z hz).2 j (Finset.mem_range.mpr (by omega))
      exact h1.trans (le_self_pow₀ hD1 (by omega)))
  rw [iteratedFDerivWithin_of_isOpen m Metric.isOpen_ball hz] at key
  have heq : A.hat l (A.J ε f) ∘ T =ᶠ[𝓝 z] A.hat i (A.J ε f) := by
    filter_upwards [hVopen.mem_nhds (hsV hz)] with y hy
    simp only [Function.comp_apply, Atlas.hat, T]
    rw [(A.ch l).left_inv (hOsrc hy.2)]
  rw [← (heq.iteratedFDeriv (𝕜 := ℝ) m).eq_of_nhds]
  calc _ ≤ _ := key
    _ = _ := by ring

/-- Joint continuity of the chart derivatives of `φ + J ε (H t)`, for `H` continuous. -/
theorem continuousOn_iteratedFDeriv_J {ε : ℝ} (hε : 0 < ε) (φ : M → ℝ) (hφ : A.Smooth φ)
    (H : ℝ → C(M, ℝ)) (S : Set ℝ) (hH : ContinuousOn H S) (i : A.ι) (m : ℕ) :
    ContinuousOn (fun p : ℝ × (Rn d) => iteratedFDeriv ℝ m (A.hat i (φ + A.J ε (H p.1))) p.2)
      (S ×ˢ (A.ch i).target) := by
  rintro ⟨t₀, z₀⟩ ⟨ht₀, hz₀⟩
  obtain ⟨r, hr, C, -, hC⟩ := J_deriv_local A hε i m hz₀
  -- continuity in space at the time `t₀`
  have h1 : ContinuousAt (iteratedFDeriv ℝ m (A.hat i (φ + A.J ε (H t₀)))) z₀ :=
    (smooth_contDiffAt A (smooth_add A hφ (J_smooth A hε _ (H t₀).continuous)) i hz₀ ∞
      le_rfl).continuousAt_iteratedFDeriv (nat_le_infty m)
  have h1' : ContinuousWithinAt
      (fun p : ℝ × (Rn d) => iteratedFDeriv ℝ m (A.hat i (φ + A.J ε (H t₀))) p.2)
      (S ×ˢ (A.ch i).target) (t₀, z₀) :=
    (h1.comp (f := Prod.snd) (x := (t₀, z₀)) continuousAt_snd).continuousWithinAt
  -- the difference in time is controlled by `J_deriv_local`
  have hHt : Tendsto (fun p : ℝ × (Rn d) => H p.1) (𝓝[S ×ˢ (A.ch i).target] (t₀, z₀))
      (𝓝 (H t₀)) :=
    ((hH t₀ ht₀).comp (f := Prod.fst) continuousWithinAt_fst (fun p (hp : p ∈ S ×ˢ (A.ch i).target) => hp.1)).tendsto
  have hHt' : Tendsto (fun p : ℝ × (Rn d) => C * ‖H p.1 - H t₀‖)
      (𝓝[S ×ˢ (A.ch i).target] (t₀, z₀)) (𝓝 0) := by
    have := ((hHt.sub_const (H t₀)).norm).const_mul C
    simpa using this
  have hev : ∀ᶠ p : ℝ × (Rn d) in 𝓝[S ×ˢ (A.ch i).target] (t₀, z₀),
      p.2 ∈ Metric.ball z₀ r ∧ p.2 ∈ (A.ch i).target := by
    refine Filter.Eventually.and ?_ ?_
    · exact mem_nhdsWithin_of_mem_nhds
        (continuousAt_snd.preimage_mem_nhds (Metric.ball_mem_nhds z₀ hr))
    · filter_upwards [self_mem_nhdsWithin] with p hp
      exact hp.2
  have h2 : Tendsto (fun p : ℝ × (Rn d) =>
      iteratedFDeriv ℝ m (A.hat i (φ + A.J ε (H p.1))) p.2 -
        iteratedFDeriv ℝ m (A.hat i (φ + A.J ε (H t₀))) p.2)
      (𝓝[S ×ˢ (A.ch i).target] (t₀, z₀)) (𝓝 0) := by
    refine squeeze_zero_norm' ?_ hHt'
    filter_upwards [hev] with p hp
    rw [hat_add, iteratedFDeriv_add_apply (smooth_contDiffAt A hφ i hp.2 _ (nat_le_infty m))
        (J_contDiffAt A hε (H p.1) i hp.2 _ (nat_le_infty m)),
      hat_add, iteratedFDeriv_add_apply (smooth_contDiffAt A hφ i hp.2 _ (nat_le_infty m))
        (J_contDiffAt A hε (H t₀) i hp.2 _ (nat_le_infty m)),
      add_sub_add_left_eq_sub, ← iteratedFDeriv_J_sub A hε i m (H p.1) (H t₀) hp.2]
    exact hC (H p.1 - H t₀) p.2 hp.1
  have h3 := h1'.tendsto.add h2
  rw [add_zero] at h3
  show Tendsto _ _ _
  exact h3.congr (fun p => add_sub_cancel _ _)

/-- Componentwise version of `continuousOn_iteratedFDeriv_J`, for a curve `H` of `N`-tuples of
continuous functions (continuous for the sup norm of `Fin N → C(M, ℝ)`). -/
theorem continuousOn_iteratedFDeriv_vJ {N : ℕ} {ε : ℝ} (hε : 0 < ε) (φ : Fin N → M → ℝ)
    (hφ : ∀ α, A.Smooth (φ α)) (H : ℝ → Fin N → C(M, ℝ)) (S : Set ℝ) (hH : ContinuousOn H S)
    (i : A.ι) (m : ℕ) (α : Fin N) :
    ContinuousOn
      (fun p : ℝ × Rn d => iteratedFDeriv ℝ m (A.hat i (φ α + A.J ε (H p.1 α))) p.2)
      (S ×ˢ (A.ch i).target) :=
  continuousOn_iteratedFDeriv_J A hε (φ α) (hφ α) (fun t => H t α) S
    ((continuous_apply α).comp_continuousOn hH) i m

end RF

end Submission.Obl.SphereFlow__Ricci__short_time_classical_flow.Sys
