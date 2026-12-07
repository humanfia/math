/-
Adapted from: here:o032
Finite conditioning begun by session x0226; arbitrary observations and
countable retained profiles developed by session x0295.
-/

import Submission.Lib.BR3Homogenization.ObservationHomogenization

/-!
Countable profile extraction and inheritance.  Compactness is applied to
bin centers, after uniform bins have been chosen on retained support.  The
subsequence therefore works for all later laws with a subpower density loss.
-/

namespace Submission.Lib.BR3Homogenization
namespace ProfileSelection

open Filter Topology Finset FiniteObservations
open scoped Classical

/-- Choose a slowly increasing finite stage so that every requirement of
that stage holds eventually. This fixes a single deterministic envelope. -/
theorem exists_slow_stage (P : ℕ → ℕ → Prop)
    (hP : ∀ k, ∀ᶠ n in atTop, P k n) :
    ∃ stage : ℕ → ℕ, Tendsto stage atTop atTop ∧
      (∀ n, stage n ≤ n) ∧ ∀ᶠ n in atTop, P (stage n) n := by
  classical
  choose N hN using fun k => eventually_atTop.mp (hP k)
  let stage : ℕ → ℕ := fun n => Nat.findGreatest (fun k => N k ≤ n) n
  refine ⟨stage, ?_, fun n => Nat.findGreatest_le n, ?_⟩
  · apply tendsto_atTop.2
    intro k
    filter_upwards [eventually_ge_atTop (max k (N k))] with n hn
    exact Nat.le_findGreatest (le_trans (le_max_left _ _) hn)
      (le_trans (le_max_right _ _) hn)
  · filter_upwards [eventually_ge_atTop (N 0)] with n hn
    exact hN (stage n) n (Nat.findGreatest_spec (P := fun k => N k ≤ n) (Nat.zero_le n) hn)

theorem exists_slow_stage_all (P : ℕ → ℕ → Prop)
    (hP : ∀ k, ∀ᶠ n in atTop, P k n) (hP0 : ∀ n, P 0 n) :
    ∃ stage : ℕ → ℕ, Tendsto stage atTop atTop ∧
      (∀ n, stage n ≤ n) ∧ ∀ n, P (stage n) n := by
  classical
  let stage : ℕ → ℕ := fun n => Nat.findGreatest (fun k => P k n) n
  refine ⟨stage, ?_, fun n => Nat.findGreatest_le n, ?_⟩
  · apply tendsto_atTop.2
    intro k
    filter_upwards [hP k, eventually_ge_atTop k] with n hPn hkn
    exact Nat.le_findGreatest hkn hPn
  · intro n
    exact Nat.findGreatest_spec (P := fun k => P k n) (Nat.zero_le n) (hP0 n)

/-- All bounded countable bin centers have a common convergent subsequence. -/
theorem exists_profile_subsequence (center : ℕ → ℕ → ℝ) (H : ℕ → ℝ)
    (hcenter : ∀ n j, center n j ∈ Set.Icc 0 (H j)) :
    ∃ d : ℕ → ℝ, (∀ j, d j ∈ Set.Icc 0 (H j)) ∧
      ∃ φ : ℕ → ℕ, StrictMono φ ∧
        ∀ j, Tendsto (fun n => center (φ n) j) atTop (𝓝 (d j)) := by
  let S : Set (ℕ → ℝ) := {f | ∀ j, f j ∈ Set.Icc 0 (H j)}
  have hS : IsCompact S := isCompact_pi_infinite (fun _ => isCompact_Icc)
  obtain ⟨d, hd, φ, hφ, hlim⟩ := hS.tendsto_subseq (fun n j => hcenter n j)
  refine ⟨d, hd, φ, hφ, ?_⟩
  exact fun j => (tendsto_pi_nhds.mp hlim) j

variable {Ω Parent Child : ℕ → Type*}
  [∀ n, Fintype (Ω n)] [∀ n, Fintype (Parent n)] [∀ n, Fintype (Child n)]

/-- Homogeneity requires convergence of both entropy and sampled surprise. -/
def Homogeneous (e : ℕ → ℝ) (q : (n : ℕ) → Ω n → ℝ)
    (X : (n : ℕ) → Ω n → Parent n) (Y : (n : ℕ) → Ω n → Child n)
    (d : ℝ) : Prop :=
  Tendsto (fun n => entropy (q n) (X n) (Y n) / Real.log (1 / e n)) atTop (𝓝 d) ∧
    ∀ δ : ℝ, 0 < δ → Tendsto (fun n =>
      ∑ ω, if δ < |surprise (e n) (q n) (X n) (Y n) ω - d| then q n ω else 0)
      atTop (𝓝 0)

/-- Uniform original bins imply homogeneity after any density change whose
normalized logarithmic cost tends to zero. No parent size occurs. -/
theorem homogeneous_of_bins (e width center K : ℕ → ℝ)
    (p q : (n : ℕ) → Ω n → ℝ)
    (X : (n : ℕ) → Ω n → Parent n) (Y : (n : ℕ) → Ω n → Child n)
    (hp : ∀ n ω, 0 ≤ p n ω) (hq : ∀ n ω, 0 ≤ q n ω)
    (hp1 : ∀ n, ∑ ω, p n ω = 1) (hq1 : ∀ n, ∑ ω, q n ω = 1)
    (he : ∀ n, 0 < e n) (he1 : ∀ n, e n < 1) (hK : ∀ n, 0 < K n)
    (hell : Tendsto (fun n => Real.log (1 / e n)) atTop atTop)
    (hwidth : Tendsto width atTop (𝓝 0))
    {d : ℝ} (hcenter : Tendsto center atTop (𝓝 d))
    (hcost : Tendsto (fun n => Real.log (K n) / Real.log (1 / e n)) atTop (𝓝 0))
    (hdom : ∀ n ω, q n ω ≤ K n * p n ω)
    (hbin : ∀ᶠ n in atTop, ∀ ω, 0 < q n ω →
      center n ≤ surprise (e n) (p n) (X n) (Y n) ω ∧
        surprise (e n) (p n) (X n) (Y n) ω ≤ center n + width n) :
    Homogeneous e q X Y d := by
  let ell : ℕ → ℝ := fun n => Real.log (1 / e n)
  have hellpos (n : ℕ) : 0 < ell n := Real.log_pos ((one_lt_div (he n)).mpr (he1 n))
  have hent : ∀ᶠ n in atTop,
      center n - Real.log (K n) / ell n ≤ entropy (q n) (X n) (Y n) / ell n ∧
        entropy (q n) (X n) (Y n) / ell n ≤ center n + width n := by
    filter_upwards [hbin] with n hbin
    exact entropy_bounds_of_surprise_bin (hp n) (hq n) (hp1 n) (hq1 n)
      (he n) (he1 n) (hK n) (X n) (Y n) (hdom n) hbin
  constructor
  · have hl : Tendsto (fun n => center n - Real.log (K n) / ell n) atTop (𝓝 d) := by
      simpa only [sub_zero] using hcenter.sub hcost
    have hu : Tendsto (fun n => center n + width n) atTop (𝓝 d) := by
      simpa only [add_zero] using hcenter.add hwidth
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hl hu (hent.mono fun _ h => h.1)
      (hent.mono fun _ h => h.2)
  · intro δ hδ
    let η : ℕ → ℝ := fun n => 1 / ell n
    have hη (n : ℕ) : 0 < η n := one_div_pos.mpr (hellpos n)
    have hηlim : Tendsto η atTop (𝓝 0) := tendsto_const_nhds.div_atTop hell
    have hlogell : Tendsto (fun n => Real.log (ell n) / ell n) atTop (𝓝 0) := by
      have h := (Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp hell
      simpa only [ell, Function.comp_def, pow_one, one_mul, add_zero] using h
    have hηlog (n : ℕ) : Real.log (1 / η n) = Real.log (ell n) := by
      simp only [η, one_div_one_div]
    have hKηlog (n : ℕ) : Real.log (K n / η n) / ell n =
        Real.log (K n) / ell n + Real.log (ell n) / ell n := by
      rw [Real.log_div (hK n).ne' (hη n).ne']
      simp only [η, one_div, Real.log_inv]
      ring
    let lower : ℕ → ℝ := fun n => center n - Real.log (K n / η n) / ell n
    let upper : ℕ → ℝ := fun n => center n + width n + Real.log (1 / η n) / ell n
    have hlower : Tendsto lower atTop (𝓝 d) := by
      have hh : Tendsto (fun n => Real.log (K n / η n) / ell n) atTop (𝓝 0) := by
        simp_rw [hKηlog]
        simpa only [zero_add] using hcost.add hlogell
      simpa only [sub_zero] using hcenter.sub hh
    have hupper : Tendsto upper atTop (𝓝 d) := by
      simp only [upper, hηlog]
      simpa only [add_zero] using (hcenter.add hwidth).add hlogell
    have hl : ∀ᶠ n in atTop, d - δ < lower n :=
      hlower.eventually (eventually_gt_nhds (by linarith : d - δ < d))
    have hu : ∀ᶠ n in atTop, upper n < d + δ :=
      hupper.eventually (eventually_lt_nhds (by linarith : d < d + δ))
    have hbound : ∀ᶠ n in atTop,
        (∑ ω, if δ < |surprise (e n) (q n) (X n) (Y n) ω - d| then q n ω else 0) ≤
          2 * η n := by
      filter_upwards [hbin, hl, hu] with n hb hl hu
      have ht := FiniteObservations.surprise_concentration
        (hp n) (hq n) (hp1 n) (hq1 n) (he n) (he1 n) (hK n) (hη n)
        (X n) (Y n) (hdom n) hb
      apply le_trans (sum_le_sum (s := univ) (fun ω _ => ?_)) ht
      by_cases hbad : δ < |surprise (e n) (q n) (X n) (Y n) ω - d|
      · rw [ite_eq_left hbad]
        have htail : surprise (e n) (q n) (X n) (Y n) ω < lower n ∨
            upper n < surprise (e n) (q n) (X n) (Y n) ω := by
          by_contra! hnot
          have habs : |surprise (e n) (q n) (X n) (Y n) ω - d| ≤ δ := by
            apply abs_le.mpr
            constructor <;> linarith [hnot.1, hnot.2]
          exact (not_lt_of_ge habs) hbad
        rw [ite_eq_left htail]
      · rw [ite_eq_right hbad]
        split_ifs
        · exact hq n ω
        · exact le_rfl
    apply squeeze_zero' (Eventually.of_forall fun n => sum_nonneg fun ω _ => ?_) hbound
      (by simpa only [mul_zero] using tendsto_const_nhds.mul hηlim)
    split_ifs
    · exact hq n ω
    · exact le_rfl

end ProfileSelection
end Submission.Lib.BR3Homogenization
