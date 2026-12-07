import Submission.Port.RealIrreducible
import Mathlib
import Submission.Obl.root_characteristic_loop_common_access.Chain

open Set Filter Topology Function Metric

namespace Submission.Obl.root_characteristic_loop_common_access

lemma circle_exp_pow (t : ℝ) (n : ℕ) : Circle.exp t ^ n = Circle.exp (n * t) := by
  induction n with
  | zero => simp [Circle.exp_zero]
  | succ n ih => rw [pow_succ, ih, ← Circle.exp_add]; push_cast; ring_nf

lemma circle_exists_exp_Ico (ζ : Circle) : ∃ t ∈ Ico 0 (2 * Real.pi), Circle.exp t = ζ := by
  set a := (ζ : ℂ).arg
  have ha := Complex.arg_mem_Ioc (ζ : ℂ)
  by_cases h0 : 0 ≤ a
  · exact ⟨a, ⟨h0, by linarith [ha.2, Real.pi_pos]⟩, Circle.exp_arg ζ⟩
  · refine ⟨a + 2 * Real.pi, ⟨by linarith [ha.1], by linarith⟩, ?_⟩
    rw [Circle.exp_add, Circle.exp_two_pi, mul_one, Circle.exp_arg]

/-- **Four arcs.** Let `β` be a continuous parametrization (by the circle) whose fiber over `z`
is exactly `{ξA, ξB}`, equivariant under `g` and `ξ ↦ ξ⁻¹ ^ 32` which exchanges `ξA` and `ξB`.
Let `σ` be a set such that preconnected subsets near `z` lie on one side of it, and which is
`g`-invariant near `z`. If `u, v` split `K \ {z}` and both meet the range of `β` off `z`, then
points of the range near `z` on different sides of `σ` lie in different parts. -/
theorem landing_sides {K : Set ℂ} {z : ℂ} {β : Circle → ℂ} {g : ℂ → ℂ} {σ u v : Set ℂ}
    {ξA ξB : Circle} {r : ℝ} (hr : 0 < r)
    (hβc : Continuous β) (hβK : ∀ ξ, β ξ ∈ K)
    (hfib : ∀ ξ, β ξ = z ↔ ξ = ξA ∨ ξ = ξB) (hAB : ξA ≠ ξB)
    (hBA : ξB = ξA⁻¹ ^ 32) (hg : ∀ ξ, g (β ξ) = β (ξ⁻¹ ^ 32))
    (hσ : ∀ S : Set ℂ, IsPreconnected S → S ⊆ K → S ⊆ ball z r → z ∉ S →
      S ⊆ σ ∨ Disjoint S σ)
    (hσg : ∀ k ∈ K, dist k z < r → (k ∈ σ ↔ g k ∈ σ))
    (hu : IsOpen u) (hv : IsOpen v) (huv : K \ {z} ⊆ u ∪ v) (hdisj : (K \ {z}) ∩ (u ∩ v) = ∅)
    (hu' : ∃ k ∈ range β, k ≠ z ∧ k ∈ u) (hv' : ∃ k ∈ range β, k ≠ z ∧ k ∈ v) :
    ∃ r₀ : ℝ, 0 < r₀ ∧ ∀ k₀ ∈ range β, ∀ k₁ ∈ range β, dist k₀ z < r₀ → dist k₁ z < r₀ →
      k₀ ≠ z → k₁ ≠ z → k₀ ∉ σ → k₁ ∈ σ → (k₀ ∈ u ↔ k₁ ∈ v) := by
  -- the angle of `ξB` relative to `ξA`
  obtain ⟨θ₀, hθ₀, hθ₀B⟩ := circle_exists_exp_Ico (ξA⁻¹ * ξB)
  have hθ₀pos : 0 < θ₀ := by
    rcases hθ₀.1.lt_or_eq with h | h
    · exact h
    · exfalso; apply hAB
      rw [← h, Circle.exp_zero] at hθ₀B
      have := congrArg (ξA * ·) hθ₀B
      simpa using this
  have hθ₀2 : θ₀ < 2 * Real.pi := hθ₀.2
  set e : ℝ → Circle := fun t => ξA * Circle.exp t with he
  have heθ : e θ₀ = ξB := by simp only [he, hθ₀B, mul_inv_cancel_left]
  have he0 : e 0 = ξA := by simp [he, Circle.exp_zero]
  set bt : ℝ → ℂ := fun t => β (e t) with hbt
  have hbtc : Continuous bt := hβc.comp (continuous_const.mul Circle.exp.continuous)
  have hper : ∀ t, bt (t + 2 * Real.pi) = bt t := by
    intro t; simp only [hbt, he, Circle.exp_add, Circle.exp_two_pi, mul_one]
  have hbtK : ∀ t, bt t ∈ K := fun t => hβK _
  -- zeros of `bt` on `[0, 2π]`
  have hzero : ∀ t ∈ Icc 0 (2 * Real.pi), bt t = z → t = 0 ∨ t = θ₀ ∨ t = 2 * Real.pi := by
    intro t ht hz
    rcases (hfib _).mp hz with h | h
    · have h1 : Circle.exp t = 1 := by
        have := congrArg (ξA⁻¹ * ·) h; simpa [he] using this
      obtain ⟨n, hn⟩ := Circle.exp_eq_one.mp h1
      have hn0 : 0 ≤ (n : ℝ) := by
        by_contra hneg; push Not at hneg
        have : (n : ℝ) ≤ -1 := by exact_mod_cast Int.cast_le_neg_one_of_neg (by exact_mod_cast hneg)
        nlinarith [ht.1, Real.pi_pos]
      have hn1 : (n : ℝ) ≤ 1 := by
        by_contra hbig; push Not at hbig
        have : (2 : ℝ) ≤ n := by
          have : (1 : ℤ) < n := by exact_mod_cast hbig
          exact_mod_cast this
        nlinarith [ht.2, Real.pi_pos]
      have : n = 0 ∨ n = 1 := by
        have h0 : (0 : ℤ) ≤ n := by exact_mod_cast hn0
        have h1' : n ≤ 1 := by exact_mod_cast hn1
        omega
      rcases this with rfl | rfl
      · left; simpa using hn
      · right; right; simpa using hn
    · have h1 : Circle.exp t = Circle.exp θ₀ := by
        have := congrArg (ξA⁻¹ * ·) (h.trans heθ.symm); simpa [he] using this
      obtain ⟨n, hn⟩ := Circle.exp_eq_exp.mp h1
      have : n = 0 := by
        have h1' : (n : ℝ) * (2 * Real.pi) = t - θ₀ := by linarith
        have hlo : -(2 * Real.pi) < (n : ℝ) * (2 * Real.pi) := by rw [h1']; linarith [ht.1]
        have hhi : (n : ℝ) * (2 * Real.pi) < 2 * Real.pi := by rw [h1']; linarith [ht.2]
        have hpi : 0 < 2 * Real.pi := by positivity
        have a1 : (-1 : ℝ) < n := by nlinarith
        have a2 : (n : ℝ) < 1 := by nlinarith
        have b1 : (-1 : ℤ) < n := by exact_mod_cast a1
        have b2 : n < 1 := by exact_mod_cast a2
        omega
      subst this
      right; left; simpa using hn
  -- the half-return acts on the parameter
  have hgbt : ∀ t, g (bt t) = bt (θ₀ - 32 * t) := by
    intro t
    simp only [hbt]
    rw [hg]
    congr 1
    have h1 : (ξA * Circle.exp t)⁻¹ ^ 32 = ξA⁻¹ ^ 32 * Circle.exp (-32 * t) := by
      rw [mul_inv, mul_pow, ← Circle.exp_neg, circle_exp_pow]
      congr 2; push_cast; ring
    have h2 : e (θ₀ - 32 * t) = ξB * Circle.exp (-32 * t) := by
      simp only [he]
      rw [sub_eq_add_neg, Circle.exp_add, ← mul_assoc, show ξA * Circle.exp θ₀ = ξB from heθ]
      congr 2; ring
    rw [h1, ← hBA, h2]
  have hrange : ∀ k ∈ range β, ∃ t ∈ Ico 0 (2 * Real.pi), bt t = k := by
    rintro _ ⟨ξ, rfl⟩
    obtain ⟨t, ht, hte⟩ := circle_exists_exp_Ico (ξA⁻¹ * ξ)
    exact ⟨t, ht, by simp only [hbt, he, hte, mul_inv_cancel_left]⟩
  have hne : ∀ t ∈ Icc 0 (2 * Real.pi), t ≠ 0 → t ≠ θ₀ → t ≠ 2 * Real.pi → bt t ≠ z := by
    intro t ht h1 h2 h3 hz
    rcases hzero t ht hz with h | h | h <;> contradiction
  -- the two arcs lie in different parts
  set A₁ := bt '' Ioo 0 θ₀
  set A₂ := bt '' Ioo θ₀ (2 * Real.pi)
  have hA₁K : A₁ ⊆ K \ {z} := by
    rintro _ ⟨t, ht, rfl⟩
    exact ⟨hbtK t, hne t ⟨ht.1.le, by linarith [ht.2]⟩ ht.1.ne' ht.2.ne (by linarith [ht.2])⟩
  have hA₂K : A₂ ⊆ K \ {z} := by
    rintro _ ⟨t, ht, rfl⟩
    exact ⟨hbtK t, hne t ⟨by linarith [ht.1], ht.2.le⟩ (by linarith [ht.1]) ht.1.ne' ht.2.ne⟩
  have hA₁c : IsPreconnected A₁ := isPreconnected_Ioo.image _ hbtc.continuousOn
  have hA₂c : IsPreconnected A₂ := isPreconnected_Ioo.image _ hbtc.continuousOn
  have hcover : ∀ k ∈ range β, k ≠ z → k ∈ A₁ ∨ k ∈ A₂ := by
    intro k hk hkz
    obtain ⟨t, ht, rfl⟩ := hrange k hk
    have ht0 : t ≠ 0 := by
      intro h0; apply hkz; rw [h0]
      show β (e 0) = z
      rw [he0]; exact (hfib ξA).mpr (Or.inl rfl)
    rcases lt_trichotomy t θ₀ with h | h | h
    · left; exact ⟨t, ⟨lt_of_le_of_ne ht.1 (Ne.symm ht0), h⟩, rfl⟩
    · exfalso; apply hkz; rw [h]
      show β (e θ₀) = z
      rw [heθ]; exact (hfib ξB).mpr (Or.inr rfl)
    · right; exact ⟨t, ⟨h, ht.2⟩, rfl⟩
  have hparts : (A₁ ⊆ u ∧ A₂ ⊆ v) ∨ (A₁ ⊆ v ∧ A₂ ⊆ u) := by
    have hdisj' : (K \ {z}) ∩ (v ∩ u) = ∅ := by rw [inter_comm v u]; exact hdisj
    rcases preconnected_subset_part huv hdisj hA₁c hA₁K hu hv with h1 | h1 <;>
    rcases preconnected_subset_part huv hdisj hA₂c hA₂K hu hv with h2 | h2
    · exfalso
      obtain ⟨k, hk, hkz, hkv⟩ := hv'
      have hku : k ∈ u := (hcover k hk hkz).elim (fun h => h1 h) (fun h => h2 h)
      have : k ∈ (K \ {z}) ∩ (u ∩ v) := ⟨(hcover k hk hkz).elim (fun h => hA₁K h)
        (fun h => hA₂K h), hku, hkv⟩
      rw [hdisj] at this; exact this
    · exact Or.inl ⟨h1, h2⟩
    · exact Or.inr ⟨h1, h2⟩
    · exfalso
      obtain ⟨k, hk, hkz, hku⟩ := hu'
      have hkv : k ∈ v := (hcover k hk hkz).elim (fun h => h1 h) (fun h => h2 h)
      have : k ∈ (K \ {z}) ∩ (u ∩ v) := ⟨(hcover k hk hkz).elim (fun h => hA₁K h)
        (fun h => hA₂K h), hku, hkv⟩
      rw [hdisj] at this; exact this
  -- small parameter intervals around the zeros
  have hb0 : bt 0 = z := by show β (e 0) = z; rw [he0]; exact (hfib ξA).mpr (Or.inl rfl)
  have hbθ : bt θ₀ = z := by show β (e θ₀) = z; rw [heθ]; exact (hfib ξB).mpr (Or.inr rfl)
  obtain ⟨ε₁, hε₁, hε₁b⟩ := Metric.continuous_iff.mp hbtc 0 r hr
  obtain ⟨ε₂, hε₂, hε₂b⟩ := Metric.continuous_iff.mp hbtc θ₀ r hr
  rw [hb0] at hε₁b
  rw [hbθ] at hε₂b
  set ε := min (min ε₁ ε₂) (min (θ₀ / 2) ((2 * Real.pi - θ₀) / 2)) with hεdef
  have hεpos : 0 < ε := by
    apply lt_min (lt_min hε₁ hε₂) (lt_min (by linarith) (by linarith))
  have hε1 : ε ≤ ε₁ := (min_le_left _ _).trans (min_le_left _ _)
  have hε2 : ε ≤ ε₂ := (min_le_left _ _).trans (min_le_right _ _)
  have hε3 : ε ≤ θ₀ / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hε4 : ε ≤ (2 * Real.pi - θ₀) / 2 := (min_le_right _ _).trans (min_le_right _ _)
  set I : Set ℝ := Ioo 0 ε ∪ Ioo (θ₀ - ε) θ₀ ∪ Ioo θ₀ (θ₀ + ε) ∪
    Ioo (2 * Real.pi - ε) (2 * Real.pi) with hIdef
  have hball : ∀ t ∈ I, dist (bt t) z < r := by
    intro t ht
    rcases ht with ((h | h) | h) | h
    · apply hε₁b t
      rw [Real.dist_eq, sub_zero, abs_lt]
      constructor <;> linarith [h.1, h.2]
    · apply hε₂b t
      rw [Real.dist_eq, abs_lt]
      constructor <;> linarith [h.1, h.2]
    · apply hε₂b t
      rw [Real.dist_eq, abs_lt]
      constructor <;> linarith [h.1, h.2]
    · have hd : dist (t - 2 * Real.pi) 0 < ε₁ := by
        rw [Real.dist_eq, sub_zero, abs_lt]
        constructor <;> linarith [h.1, h.2]
      have := hε₁b (t - 2 * Real.pi) hd
      have hp : bt (t - 2 * Real.pi) = bt t := by
        rw [← hper (t - 2 * Real.pi), sub_add_cancel]
      rwa [hp] at this
  have hIcc : ∀ t ∈ I, t ∈ Icc 0 (2 * Real.pi) ∧ t ≠ 0 ∧ t ≠ θ₀ ∧ t ≠ 2 * Real.pi := by
    intro t ht
    rcases ht with ((h | h) | h) | h
    · exact ⟨⟨h.1.le, by linarith [h.2]⟩, h.1.ne', by linarith [h.2], by linarith [h.2]⟩
    · exact ⟨⟨by linarith [h.1], by linarith [h.2]⟩, by linarith [h.1], h.2.ne,
        by linarith [h.2]⟩
    · exact ⟨⟨by linarith [h.1], by linarith [h.2]⟩, by linarith [h.1], h.1.ne',
        by linarith [h.2]⟩
    · exact ⟨⟨by linarith [h.1], h.2.le⟩, by linarith [h.1], by linarith [h.1], h.2.ne⟩
  have hIne : ∀ t ∈ I, bt t ≠ z := fun t ht => by
    obtain ⟨h1, h2, h3, h4⟩ := hIcc t ht; exact hne t h1 h2 h3 h4
  -- σ is constant on each of the four pieces
  have hpiece : ∀ J : Set ℝ, J ⊆ I → IsPreconnected J → ∀ t ∈ J, ∀ t' ∈ J,
      (bt t ∈ σ ↔ bt t' ∈ σ) := by
    intro J hJ hJc t ht t' ht'
    rcases hσ (bt '' J) (hJc.image _ hbtc.continuousOn) (fun _ ⟨s, _, hs⟩ => hs ▸ hbtK s)
      (fun _ ⟨s, hs, hs'⟩ => hs' ▸ mem_ball.mpr (hball s (hJ hs)))
      (fun ⟨s, hs, hs'⟩ => hIne s (hJ hs) hs') with h | h
    · exact ⟨fun _ => h ⟨t', ht', rfl⟩, fun _ => h ⟨t, ht, rfl⟩⟩
    · exact ⟨fun h1 => absurd h1 (Set.disjoint_left.mp h ⟨t, ht, rfl⟩),
        fun h1 => absurd h1 (Set.disjoint_left.mp h ⟨t', ht', rfl⟩)⟩
  have hI1 : Ioo 0 ε ⊆ I := fun t h => Or.inl (Or.inl (Or.inl h))
  have hI2 : Ioo (θ₀ - ε) θ₀ ⊆ I := fun t h => Or.inl (Or.inl (Or.inr h))
  have hI3 : Ioo θ₀ (θ₀ + ε) ⊆ I := fun t h => Or.inl (Or.inr h)
  have hI4 : Ioo (2 * Real.pi - ε) (2 * Real.pi) ⊆ I := fun t h => Or.inr h
  -- the half-return relates the pieces
  have hperZ : ∀ (n : ℕ) (t : ℝ), bt (t + n * (2 * Real.pi)) = bt t := by
    intro n
    induction n with
    | zero => intro t; simp
    | succ n ih => intro t; rw [show t + ((n + 1 : ℕ) : ℝ) * (2 * Real.pi) =
        (t + n * (2 * Real.pi)) + 2 * Real.pi by push_cast; ring, hper, ih]
  have hg12 : bt (ε / 64) ∈ σ ↔ bt (θ₀ - ε / 2) ∈ σ := by
    have h1 := hσg (bt (ε / 64)) (hbtK _) (hball _ (hI1 ⟨by positivity, by linarith⟩))
    rwa [hgbt, show θ₀ - 32 * (ε / 64) = θ₀ - ε / 2 by ring] at h1
  have hg43 : bt (2 * Real.pi - ε / 64) ∈ σ ↔ bt (θ₀ + ε / 2) ∈ σ := by
    have h1 := hσg (bt (2 * Real.pi - ε / 64)) (hbtK _)
      (hball _ (hI4 ⟨by linarith, by linarith⟩))
    rw [hgbt] at h1
    have h2 : bt (θ₀ - 32 * (2 * Real.pi - ε / 64)) = bt (θ₀ + ε / 2) := by
      rw [← hperZ 32 (θ₀ - 32 * (2 * Real.pi - ε / 64))]
      congr 1; push_cast; ring
    rwa [h2] at h1
  -- the status of a parameter depends only on its side of `θ₀`
  have hstatus : ∀ t ∈ I, ∀ t' ∈ I, (t < θ₀ ↔ t' < θ₀) → (bt t ∈ σ ↔ bt t' ∈ σ) := by
    have hA : ∀ t ∈ I, t < θ₀ → (bt t ∈ σ ↔ bt (ε / 64) ∈ σ) := by
      intro t ht hlt
      rcases ht with ((h | h) | h) | h
      · exact hpiece _ hI1 isPreconnected_Ioo t h _ ⟨by positivity, by linarith⟩
      · exact (hpiece _ hI2 isPreconnected_Ioo t h _ ⟨by linarith, by linarith⟩).trans hg12.symm
      · exact absurd h.1 (not_lt.mpr hlt.le)
      · exfalso; linarith [h.1]
    have hB : ∀ t ∈ I, ¬ t < θ₀ → (bt t ∈ σ ↔ bt (θ₀ + ε / 2) ∈ σ) := by
      intro t ht hlt
      rcases ht with ((h | h) | h) | h
      · exfalso; exact hlt (by linarith [h.2])
      · exact absurd h.2 hlt
      · exact hpiece _ hI3 isPreconnected_Ioo t h _ ⟨by linarith, by linarith⟩
      · exact (hpiece _ hI4 isPreconnected_Ioo t h _ ⟨by linarith, by linarith⟩).trans hg43
    intro t ht t' ht' hiff
    by_cases h : t < θ₀
    · exact (hA t ht h).trans (hA t' ht' (hiff.mp h)).symm
    · exact (hB t ht h).trans (hB t' ht' (fun h' => h (hiff.mpr h'))).symm
  have hside : ∀ t ∈ I, (t < θ₀ → bt t ∈ A₁) ∧ (¬ t < θ₀ → bt t ∈ A₂) := by
    intro t ht
    obtain ⟨h1, h2, h3, h4⟩ := hIcc t ht
    refine ⟨fun hlt => ⟨t, ⟨lt_of_le_of_ne h1.1 (Ne.symm h2), hlt⟩, rfl⟩,
      fun hlt => ⟨t, ⟨lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm h3), lt_of_le_of_ne h1.2 h4⟩, rfl⟩⟩
  -- away from the four pieces the parameter is mapped away from `z`
  set T := Icc ε (θ₀ - ε) ∪ Icc (θ₀ + ε) (2 * Real.pi - ε) with hTdef
  have hTc : IsCompact T := isCompact_Icc.union isCompact_Icc
  have hTne : ∀ t ∈ T, bt t ≠ z := by
    intro t ht
    rcases ht with h | h
    · exact hne t ⟨by linarith [h.1], by linarith [h.2]⟩ (by linarith [h.1]) (by linarith [h.2])
        (by linarith [h.2])
    · exact hne t ⟨by linarith [h.1], by linarith [h.2]⟩ (by linarith [h.1]) (by linarith [h.1])
        (by linarith [h.2])
  obtain ⟨d, hd, hdle⟩ : ∃ d : ℝ, 0 < d ∧ ∀ t ∈ T, d ≤ dist (bt t) z := by
    by_cases hTn : T.Nonempty
    · obtain ⟨t₁, ht₁, hmin⟩ := hTc.exists_isMinOn hTn
        ((hbtc.dist continuous_const).continuousOn)
      exact ⟨dist (bt t₁) z, dist_pos.mpr (hTne t₁ ht₁), fun t ht => hmin ht⟩
    · exact ⟨1, one_pos, fun t ht => absurd ⟨t, ht⟩ hTn⟩
  have hinI : ∀ k ∈ range β, dist k z < d → k ≠ z → ∃ t ∈ I, bt t = k := by
    intro k hk hkd hkz
    obtain ⟨t, ht, rfl⟩ := hrange k hk
    refine ⟨t, ?_, rfl⟩
    have ht0 : t ≠ 0 := fun h => hkz (by rw [h]; exact hb0)
    have htθ : t ≠ θ₀ := fun h => hkz (by rw [h]; exact hbθ)
    have hnT : t ∉ T := fun hT => absurd (hdle t hT) (not_le.mpr hkd)
    simp only [hTdef, mem_union, mem_Icc, not_or, not_and_or, not_le] at hnT
    rcases lt_or_gt_of_ne ht0 with h | h
    · exact absurd ht.1 (not_le.mpr h)
    rcases lt_or_gt_of_ne htθ with h' | h'
    · rcases hnT.1 with h1 | h1
      · exact Or.inl (Or.inl (Or.inl ⟨h, h1⟩))
      · exact Or.inl (Or.inl (Or.inr ⟨h1, h'⟩))
    · rcases hnT.2 with h1 | h1
      · exact Or.inl (Or.inr ⟨h', h1⟩)
      · exact Or.inr ⟨h1, ht.2⟩
  -- conclusion
  refine ⟨d, hd, fun k₀ hk₀ k₁ hk₁ hd₀ hd₁ hz₀ hz₁ hσ₀ hσ₁ => ?_⟩
  obtain ⟨t₀, ht₀I, rfl⟩ := hinI k₀ hk₀ hd₀ hz₀
  obtain ⟨t₁, ht₁I, rfl⟩ := hinI k₁ hk₁ hd₁ hz₁
  have hgrp : ¬ (t₀ < θ₀ ↔ t₁ < θ₀) := fun h => hσ₀ ((hstatus t₀ ht₀I t₁ ht₁I h).mpr hσ₁)
  have hK₀ : bt t₀ ∈ K \ {z} := ⟨hbtK _, hz₀⟩
  have hK₁ : bt t₁ ∈ K \ {z} := ⟨hbtK _, hz₁⟩
  have hnotboth : ∀ k ∈ K \ {z}, k ∈ u → k ∈ v → False := fun k hk hku hkv => by
    have : k ∈ (K \ {z}) ∩ (u ∩ v) := ⟨hk, hku, hkv⟩
    rw [hdisj] at this; exact this
  by_cases h0 : t₀ < θ₀
  · have h1 : ¬ t₁ < θ₀ := fun h1 => hgrp ⟨fun _ => h1, fun _ => h0⟩
    have hk₀ := (hside t₀ ht₀I).1 h0
    have hk₁ := (hside t₁ ht₁I).2 h1
    rcases hparts with ⟨hu1, hv2⟩ | ⟨hv1, hu2⟩
    · exact ⟨fun _ => hv2 hk₁, fun _ => hu1 hk₀⟩
    · exact ⟨fun hu0 => absurd (hv1 hk₀) (fun hv0 => hnotboth _ hK₀ hu0 hv0),
        fun hv1' => absurd (hu2 hk₁) (fun hu1' => hnotboth _ hK₁ hu1' hv1')⟩
  · have h1 : t₁ < θ₀ := by
      by_contra h1; exact hgrp ⟨fun h => absurd h h0, fun h => absurd h h1⟩
    have hk₀ := (hside t₀ ht₀I).2 h0
    have hk₁ := (hside t₁ ht₁I).1 h1
    rcases hparts with ⟨hu1, hv2⟩ | ⟨hv1, hu2⟩
    · exact ⟨fun hu0 => absurd (hv2 hk₀) (fun hv0 => hnotboth _ hK₀ hu0 hv0),
        fun hv1' => absurd (hu1 hk₁) (fun hu1' => hnotboth _ hK₁ hu1' hv1')⟩
    · exact ⟨fun _ => hv1 hk₁, fun _ => hu2 hk₀⟩

end Submission.Obl.root_characteristic_loop_common_access
