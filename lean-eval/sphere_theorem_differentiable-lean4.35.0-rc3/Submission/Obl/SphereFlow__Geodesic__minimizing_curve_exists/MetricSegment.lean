import Mathlib

open Set Filter Metric
open scoped Topology

namespace Submission.Obl.SphereFlow__Geodesic__minimizing_curve_exists

variable {X : Type*} [MetricSpace X]

/-- Exact distance splitting supplies arbitrarily fine, equally spaced finite chains. -/
theorem exists_equidistant_chain
    (hsplit : ∀ (x y : X) (r : ℝ), 0 ≤ r → r ≤ dist x y →
      ∃ z : X, dist x z = r ∧ dist z y = dist x y - r)
    (n : ℕ) (x y : X) :
    ∃ f : ℕ → X, f 0 = x ∧ f (n + 1) = y ∧
      ∀ k ≤ n, dist (f k) (f (k + 1)) ≤ dist x y / (n + 1 : ℕ) := by
  induction n generalizing x y with
  | zero =>
      refine ⟨fun k => if k = 0 then x else y, by simp, by simp, ?_⟩
      intro k hk
      have : k = 0 := by omega
      subst k
      simp
  | succ n ih =>
      let r : ℝ := dist x y * (n + 1 : ℕ) / (n + 2 : ℕ)
      have hn1 : (0 : ℝ) < (n + 1 : ℕ) := by positivity
      have hn2 : (0 : ℝ) < (n + 2 : ℕ) := by positivity
      have hr : 0 ≤ r := by dsimp [r]; positivity
      have hrd : r ≤ dist x y := by
        dsimp [r]
        rw [div_le_iff₀ hn2]
        have hd := dist_nonneg (x := x) (y := y)
        norm_num only [Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]
        nlinarith
      obtain ⟨z, hzx, hzy⟩ := hsplit x y r hr hrd
      obtain ⟨f, hf0, hfn, hstep⟩ := ih x z
      let g : ℕ → X := fun k => if k ≤ n + 1 then f k else y
      refine ⟨g, by simp [g, hf0], by simp [g], ?_⟩
      intro k hk
      by_cases hk' : k ≤ n
      · have hk1 : k + 1 ≤ n + 1 := by omega
        have hk0 : k ≤ n + 1 := by omega
        simp only [g, ite_eq_left hk0, ite_eq_left hk1]
        calc
          dist (f k) (f (k + 1)) ≤ dist x z / (n + 1 : ℕ) := hstep k hk'
          _ = dist x y / (n + 1 + 1 : ℕ) := by
            rw [hzx]
            dsimp [r]
            have hn : n + 1 + 1 = n + 2 := by omega
            rw [hn]
            field_simp
      · have hk1 : k = n + 1 := by omega
        subst k
        simp only [g, le_refl, ite_true, Nat.add_one_le_iff, lt_self_iff_false, ite_false, hfn]
        rw [hzy]
        dsimp [r]
        apply le_of_eq
        have hn : n + 1 + 1 = n + 2 := by omega
        rw [hn]
        field_simp
        norm_num only [Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]
        ring

/-- Chaining bounds the distance between any two mesh points. -/
theorem chain_dist_le {f : ℕ → X} {N i j : ℕ} {δ : ℝ}
    (hstep : ∀ k < N, dist (f k) (f (k + 1)) ≤ δ)
    (hij : i ≤ j) (hj : j ≤ N) :
    dist (f i) (f j) ≤ ((j : ℝ) - i) * δ := by
  calc
    dist (f i) (f j) ≤ ∑ _k ∈ Finset.Ico i j, δ :=
      dist_le_Ico_sum_of_dist_le hij (fun _hki hkj => hstep _ (hkj.trans_le hj))
    _ = ((j : ℝ) - i) * δ := by simp [Nat.cast_sub hij]

/-- The step functions associated to a fine chain have vanishing additive Lipschitz error. -/
theorem chain_floor_dist_le {f : ℕ → X} {N : ℕ} (hN : 0 < N) {d : ℝ} (hd : 0 ≤ d)
    (hstep : ∀ k < N, dist (f k) (f (k + 1)) ≤ d / N)
    {s t : ℝ} (hs : s ∈ Icc 0 1) (ht : t ∈ Icc 0 1) :
    dist (f ⌊(N : ℝ) * s⌋₊) (f ⌊(N : ℝ) * t⌋₊) ≤ d * |s - t| + d / N := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  suffices hordered : ∀ {u v : ℝ}, u ∈ Icc 0 1 → v ∈ Icc 0 1 → u ≤ v →
      dist (f ⌊(N : ℝ) * u⌋₊) (f ⌊(N : ℝ) * v⌋₊) ≤ d * (v - u) + d / N by
    rcases le_total s t with hst | hts
    · simpa [abs_of_nonpos (sub_nonpos.mpr hst)] using hordered hs ht hst
    · simpa [dist_comm, abs_of_nonneg (sub_nonneg.mpr hts)] using hordered ht hs hts
  intro u v hu hv huv
  have hij : ⌊(N : ℝ) * u⌋₊ ≤ ⌊(N : ℝ) * v⌋₊ := Nat.floor_mono (by gcongr)
  have hj : ⌊(N : ℝ) * v⌋₊ ≤ N := Nat.floor_le_of_le (by nlinarith [hv.2])
  have hfloor : (⌊(N : ℝ) * v⌋₊ : ℝ) - ⌊(N : ℝ) * u⌋₊ ≤ (N : ℝ) * (v - u) + 1 := by
    have hv' := Nat.floor_le (mul_nonneg hN'.le hv.1)
    have hu' := Nat.lt_floor_add_one ((N : ℝ) * u)
    nlinarith
  calc
    dist (f ⌊(N : ℝ) * u⌋₊) (f ⌊(N : ℝ) * v⌋₊)
        ≤ ((⌊(N : ℝ) * v⌋₊ : ℝ) - ⌊(N : ℝ) * u⌋₊) * (d / N) :=
      chain_dist_le hstep hij hj
    _ ≤ ((N : ℝ) * (v - u) + 1) * (d / N) :=
      mul_le_mul_of_nonneg_right hfloor (div_nonneg hd hN'.le)
    _ = d * (v - u) + d / N := by field_simp

end Submission.Obl.SphereFlow__Geodesic__minimizing_curve_exists
