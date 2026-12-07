import ChallengeDeps

open Real
open Filter

namespace Submission.Helpers

/-- Basic consequences of the constraint: strict increase from index `1` on, monotonicity,
and `n ≤ g n`. -/
lemma basic (r : ℝ) (_hr : 0 < r) (g : ℕ → ℕ)
    (hpos : ∀ n : ℕ, 0 < n → 0 < g n)
    (hcon : ∀ n : ℕ, 0 < n → ((g (g n) : ℝ) ^ r) ≤ (g (n + 1) : ℝ) - (g n : ℝ)) :
    (∀ n : ℕ, 0 < n → g n < g (n + 1)) ∧
      (∀ m n : ℕ, 1 ≤ m → m ≤ n → g m ≤ g n) ∧
      (∀ n : ℕ, 1 ≤ n → n ≤ g n) := by
  have hstep : ∀ n : ℕ, 0 < n → g n < g (n + 1) := by
    intro n hn
    have h1 : 0 < g n := hpos n hn
    have h2 : (0 : ℝ) < (g (g n) : ℝ) := by exact_mod_cast hpos (g n) h1
    have h3 : (0 : ℝ) < ((g (g n) : ℝ)) ^ r := Real.rpow_pos_of_pos h2 r
    have h4 : ((g (g n) : ℝ)) ^ r ≤ (g (n + 1) : ℝ) - (g n : ℝ) := hcon n hn
    have h5 : (g n : ℝ) < (g (n + 1) : ℝ) := by linarith
    exact_mod_cast h5
  have hmono : ∀ m n : ℕ, 1 ≤ m → m ≤ n → g m ≤ g n := by
    intro m n hm hmn
    induction n, hmn using Nat.le_induction with
    | base => exact le_rfl
    | succ k hk ih => exact le_of_lt (lt_of_le_of_lt ih (hstep k (by omega)))
  have hge : ∀ n : ℕ, 1 ≤ n → n ≤ g n := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => exact hpos 1 (by norm_num)
    | succ k hk ih =>
      have h := hstep k (by omega)
      omega
  exact ⟨hstep, hmono, hge⟩

/-- Bootstrap step: if `g m ≥ m^α` for all `m ≥ X`, then `g m ≥ m^β` for all large `m`,
for any `β < 1 + α²r`. -/
lemma bootstrap_step (r : ℝ) (hr : 0 < r) (g : ℕ → ℕ)
    (_hpos : ∀ n : ℕ, 0 < n → 0 < g n)
    (hcon : ∀ n : ℕ, 0 < n → ((g (g n) : ℝ) ^ r) ≤ (g (n + 1) : ℝ) - (g n : ℝ))
    (hmono : ∀ m n : ℕ, 1 ≤ m → m ≤ n → g m ≤ g n)
    (hge : ∀ n : ℕ, 1 ≤ n → n ≤ g n)
    {α : ℝ} (hα : 1 ≤ α) {X : ℕ} (hX : 1 ≤ X)
    (hgr : ∀ m : ℕ, X ≤ m → (m : ℝ) ^ α ≤ (g m : ℝ))
    {β : ℝ} (hβ : β < 1 + α ^ 2 * r) :
    ∃ X' : ℕ, ∀ m : ℕ, X' ≤ m → (m : ℝ) ^ β ≤ (g m : ℝ) := by
  have hXpos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast hX
  -- one-step lower bound on the increments, valid for all `n ≥ N ≥ X`
  have hincr : ∀ N n : ℕ, X ≤ N → N ≤ n →
      (N : ℝ) ^ (α ^ 2 * r) ≤ (g (n + 1) : ℝ) - (g n : ℝ) := by
    intro N n hN hNn
    have hXle : X ≤ n := le_trans hN hNn
    have hn1 : 1 ≤ n := le_trans hX hXle
    have hgnX : X ≤ g n := le_trans hXle (hge n hn1)
    have hNpos : (0 : ℝ) < (N : ℝ) := lt_of_lt_of_le hXpos (by exact_mod_cast hN)
    have h1 : (n : ℝ) ^ α ≤ (g n : ℝ) := hgr n hXle
    have h2 : (N : ℝ) ^ α ≤ (n : ℝ) ^ α :=
      Real.rpow_le_rpow (le_of_lt hNpos) (by exact_mod_cast hNn) (by linarith)
    have h3 : (N : ℝ) ^ α ≤ (g n : ℝ) := le_trans h2 h1
    have h4 : ((g n : ℝ)) ^ α ≤ (g (g n) : ℝ) := hgr (g n) hgnX
    have h5 : ((N : ℝ) ^ α) ^ α ≤ ((g n : ℝ)) ^ α :=
      Real.rpow_le_rpow (Real.rpow_nonneg (le_of_lt hNpos) α) h3 (by linarith)
    have h6 : ((N : ℝ) ^ α) ^ α = (N : ℝ) ^ (α * α) :=
      (Real.rpow_mul (le_of_lt hNpos) α α).symm
    have h7 : (N : ℝ) ^ (α * α) ≤ (g (g n) : ℝ) := by
      rw [h6] at h5
      exact le_trans h5 h4
    have h8 : ((N : ℝ) ^ (α * α)) ^ r ≤ ((g (g n) : ℝ)) ^ r :=
      Real.rpow_le_rpow (Real.rpow_nonneg (le_of_lt hNpos) _) h7 (le_of_lt hr)
    have h9 : ((N : ℝ) ^ (α * α)) ^ r = (N : ℝ) ^ ((α * α) * r) :=
      (Real.rpow_mul (le_of_lt hNpos) (α * α) r).symm
    have h10 : (α * α) * r = α ^ 2 * r := by ring
    rw [h9, h10] at h8
    exact le_trans h8 (hcon n hn1)
  -- accumulate the increments from `N` to `N + k`
  have hsum : ∀ N k : ℕ, X ≤ N →
      (k : ℝ) * (N : ℝ) ^ (α ^ 2 * r) ≤ (g (N + k) : ℝ) - (g N : ℝ) := by
    intro N k hN
    induction k with
    | zero => simp
    | succ k ih =>
      have h := hincr N (N + k) hN (by omega)
      have hidx : N + (k + 1) = N + k + 1 := by omega
      have hcast : ((k + 1 : ℕ) : ℝ) * (N : ℝ) ^ (α ^ 2 * r) =
          (k : ℝ) * (N : ℝ) ^ (α ^ 2 * r) + (N : ℝ) ^ (α ^ 2 * r) := by
        push_cast; ring
      rw [hcast, hidx]
      linarith
  -- the main output of one bootstrap step
  have hmain : ∀ N : ℕ, X ≤ N → (N : ℝ) ^ (1 + α ^ 2 * r) ≤ (g (2 * N) : ℝ) := by
    intro N hN
    have h := hsum N N hN
    have hNX : N + N = 2 * N := by omega
    rw [hNX] at h
    have hNpos : (0 : ℝ) < (N : ℝ) := lt_of_lt_of_le hXpos (by exact_mod_cast hN)
    have hrw : (N : ℝ) ^ (1 + α ^ 2 * r) = (N : ℝ) * (N : ℝ) ^ (α ^ 2 * r) := by
      rw [Real.rpow_add hNpos, Real.rpow_one]
    rw [← hrw] at h
    linarith
  -- convert to the `β` form
  have hexp : 0 < 1 + α ^ 2 * r - β := by linarith
  have hDpos : (0 : ℝ) < (4 : ℝ) ^ (1 + α ^ 2 * r) := Real.rpow_pos_of_pos (by norm_num) _
  refine ⟨max (max (2 * X + 1) 5)
      (Nat.ceil (((4 : ℝ) ^ (1 + α ^ 2 * r)) ^ (1 / (1 + α ^ 2 * r - β))) + 1), ?_⟩
  intro M hM
  have hM5 : 5 ≤ M := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hM
  have hM2X : 2 * X + 1 ≤ M := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hM
  have hMceil : Nat.ceil (((4 : ℝ) ^ (1 + α ^ 2 * r)) ^ (1 / (1 + α ^ 2 * r - β))) + 1 ≤ M :=
    le_trans (le_max_right _ _) hM
  have hMpos : (0 : ℝ) < (M : ℝ) := by
    have : (0 : ℕ) < M := by omega
    exact_mod_cast this
  have h2X : 2 * X ≤ M := by omega
  -- `N := M / 2` satisfies `X ≤ N` and `2 * N ≤ M`
  have hNX : X ≤ M / 2 := by
    rw [Nat.le_div_iff_mul_le (by norm_num : 0 < 2)]
    omega
  have h2N : 2 * (M / 2) ≤ M := by
    have := Nat.mul_div_le M 2
    omega
  have hstep1 : ((M / 2 : ℕ) : ℝ) ^ (1 + α ^ 2 * r) ≤ (g (2 * (M / 2)) : ℝ) := hmain (M / 2) hNX
  have hstep2 : (g (2 * (M / 2)) : ℝ) ≤ (g M : ℝ) := by
    have h1 : 1 ≤ 2 * (M / 2) := by omega
    exact_mod_cast hmono (2 * (M / 2)) M h1 h2N
  have hstep3 : ((M : ℝ) / 4) ≤ ((M / 2 : ℕ) : ℝ) := by
    have h1 : M = 2 * (M / 2) + M % 2 := (Nat.div_add_mod M 2).symm
    have h2 : M % 2 ≤ 1 := by omega
    have h3 : 4 * (M / 2) ≥ M := by omega
    have h4 : (4 : ℝ) * ((M / 2 : ℕ) : ℝ) ≥ (M : ℝ) := by exact_mod_cast h3
    linarith
  have hstep4 : ((M : ℝ) / 4) ^ (1 + α ^ 2 * r) ≤ ((M / 2 : ℕ) : ℝ) ^ (1 + α ^ 2 * r) :=
    Real.rpow_le_rpow (by positivity) hstep3 (by positivity)
  have hMs : (M : ℝ) ^ (1 + α ^ 2 * r) / (4 : ℝ) ^ (1 + α ^ 2 * r) ≤ (g M : ℝ) := by
    have h := le_trans hstep4 (le_trans hstep1 hstep2)
    rwa [Real.div_rpow (le_of_lt hMpos) (by norm_num : (0 : ℝ) ≤ 4)] at h
  -- compare exponents
  have hceil : ((4 : ℝ) ^ (1 + α ^ 2 * r)) ^ (1 / (1 + α ^ 2 * r - β)) ≤ (M : ℝ) := by
    have h1 : Nat.ceil (((4 : ℝ) ^ (1 + α ^ 2 * r)) ^ (1 / (1 + α ^ 2 * r - β))) ≤ M := by omega
    have h2 : (((4 : ℝ) ^ (1 + α ^ 2 * r)) ^ (1 / (1 + α ^ 2 * r - β))) ≤
        (Nat.ceil (((4 : ℝ) ^ (1 + α ^ 2 * r)) ^ (1 / (1 + α ^ 2 * r - β))) : ℝ) :=
      Nat.le_ceil _
    have h3 : (Nat.ceil (((4 : ℝ) ^ (1 + α ^ 2 * r)) ^ (1 / (1 + α ^ 2 * r - β))) : ℝ) ≤
        (M : ℝ) := by exact_mod_cast h1
    linarith
  have hpow : (4 : ℝ) ^ (1 + α ^ 2 * r) ≤ (M : ℝ) ^ (1 + α ^ 2 * r - β) := by
    have h1 : (((4 : ℝ) ^ (1 + α ^ 2 * r)) ^ (1 / (1 + α ^ 2 * r - β))) ^ (1 + α ^ 2 * r - β) ≤
        (M : ℝ) ^ (1 + α ^ 2 * r - β) :=
      Real.rpow_le_rpow (Real.rpow_nonneg (le_of_lt hDpos) _) hceil (le_of_lt hexp)
    have h2 : (((4 : ℝ) ^ (1 + α ^ 2 * r)) ^ (1 / (1 + α ^ 2 * r - β))) ^ (1 + α ^ 2 * r - β) =
        (4 : ℝ) ^ (1 + α ^ 2 * r) := by
      rw [← Real.rpow_mul (le_of_lt hDpos), one_div_mul_cancel (ne_of_gt hexp), Real.rpow_one]
    rwa [h2] at h1
  have hfinal : (M : ℝ) ^ β ≤ (M : ℝ) ^ (1 + α ^ 2 * r) / (4 : ℝ) ^ (1 + α ^ 2 * r) := by
    rw [le_div_iff₀ hDpos]
    have h1 : (M : ℝ) ^ β * (4 : ℝ) ^ (1 + α ^ 2 * r) ≤
        (M : ℝ) ^ β * (M : ℝ) ^ (1 + α ^ 2 * r - β) :=
      mul_le_mul_of_nonneg_left hpow (Real.rpow_nonneg (le_of_lt hMpos) β)
    have h2 : (M : ℝ) ^ β * (M : ℝ) ^ (1 + α ^ 2 * r - β) = (M : ℝ) ^ (1 + α ^ 2 * r) := by
      rw [← Real.rpow_add hMpos]
      ring_nf
    linarith [h1, h2.le, h2.ge]
  linarith [hMs, hfinal]

/-- Upper bound: if `r > 1/4` then no admissible `g` exists. -/
theorem upper_bound (r : ℝ) (hr : 1 / 4 < r) (g : ℕ → ℕ)
    (hpos : ∀ n : ℕ, 0 < n → 0 < g n)
    (hcon : ∀ n : ℕ, 0 < n → ((g (g n) : ℝ) ^ r) ≤ (g (n + 1) : ℝ) - (g n : ℝ)) :
    False := by
  have hr0 : 0 < r := by linarith
  obtain ⟨hstep, hmono, hge⟩ := basic r hr0 g hpos hcon
  have hstrict : ∀ a b : ℕ, 1 ≤ a → a < b → g a < g b := by
    intro a b ha hab
    have h1 : a ≤ b - 1 := by omega
    have h2 : g a ≤ g (b - 1) := hmono a (b - 1) ha h1
    have h3 : g (b - 1) < g b := by
      have hb : b - 1 + 1 = b := by omega
      rw [← hb]
      exact hstep (b - 1) (by omega)
    exact lt_of_le_of_lt h2 h3
  have hinj : ∀ a b : ℕ, 1 ≤ a → 1 ≤ b → g a = g b → a = b := by
    intro a b ha hb hab
    rcases lt_trichotomy a b with h | h | h
    · exact absurd hab (ne_of_lt (hstrict a b ha h))
    · exact h
    · exact absurd hab.symm (ne_of_lt (hstrict b a hb h))
  by_cases hr1 : 1 < r
  · -- Case `r > 1`: then `g n = n + 1` for all `n ≥ 3`, which is impossible.
    have hge2 : ∀ n : ℕ, 3 ≤ n → n + 1 ≤ g n := by
      intro n hn
      by_contra hc
      push_neg at hc
      have h1 : g n ≤ n := by omega
      have h2 : n ≤ g n := hge n (by omega)
      have h3 : g n = n := le_antisymm h1 h2
      have h4 : g (n - 1) = n - 1 := by
        have hidxb : n - 1 + 1 = n := by omega
        have h5 : g (n - 1) < g n := by
          rw [← hidxb]
          exact hstep (n - 1) (by omega)
        rw [h3] at h5
        have h6 : n - 1 ≤ g (n - 1) := hge (n - 1) (by omega)
        omega
      have hidx : n - 1 + 1 = n := by omega
      have h7 := hcon (n - 1) (by omega)
      rw [hidx] at h7
      simp only [h4, h3] at h7
      have h8 : ((n : ℕ) : ℝ) - ((n - 1 : ℕ) : ℝ) = 1 := by
        have h9 : ((n - 1 : ℕ) : ℝ) + 1 = ((n : ℕ) : ℝ) := by
          rw [← hidx]; push_cast; ring
        linarith
      rw [h8] at h7
      have h10 : (1 : ℝ) < ((n - 1 : ℕ) : ℝ) := by
        have h11 : (2 : ℕ) ≤ n - 1 := by omega
        have h12 : (2 : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := by exact_mod_cast h11
        linarith
      have h13 : (1 : ℝ) < (((n - 1 : ℕ) : ℝ)) ^ r := Real.one_lt_rpow h10 hr0
      linarith
    have hgg : ∀ n : ℕ, 3 ≤ n → g (g n) = g (n + 1) := by
      intro n hn
      have hn1 : 1 ≤ n := by omega
      have hgn1 : (0 : ℝ) < (g (g n) : ℝ) := by
        exact_mod_cast hpos (g n) (hpos n hn1)
      have hgn2 : (0 : ℝ) < (g (n + 1) : ℝ) := by
        exact_mod_cast hpos (n + 1) (by omega)
      have h1 : ((g (g n) : ℝ)) ^ r ≤ (g (n + 1) : ℝ) := by
        have h2 := hcon n hn1
        have h3 : (0 : ℝ) ≤ (g n : ℝ) := by positivity
        linarith
      have h4 : (g (g n) : ℝ) ≤ (g (n + 1) : ℝ) := by
        by_contra hc
        push_neg at hc
        have h5 : ((g (n + 1) : ℝ)) ^ r < ((g (g n) : ℝ)) ^ r :=
          Real.rpow_lt_rpow hgn2.le hc hr0
        have h6 : (1 : ℝ) ≤ (g (n + 1) : ℝ) := by
          have h7 : (1 : ℕ) ≤ g (n + 1) := by
            have h8 : n + 1 ≤ g (n + 1) := hge (n + 1) (by omega)
            omega
          exact_mod_cast h7
        have h7 : (g (n + 1) : ℝ) ≤ ((g (n + 1) : ℝ)) ^ r := by
          have h8 : ((g (n + 1) : ℝ)) ^ (1 : ℝ) ≤ ((g (n + 1) : ℝ)) ^ r :=
            Real.rpow_le_rpow_of_exponent_le h6 (le_of_lt hr1)
          rwa [Real.rpow_one] at h8
        linarith
      have h5 : (g (n + 1) : ℝ) ≤ (g (g n) : ℝ) := by
        have h6 : g (n + 1) ≤ g (g n) := hmono (n + 1) (g n) (by omega) (hge2 n hn)
        exact_mod_cast h6
      have h7 : (g (g n) : ℝ) = (g (n + 1) : ℝ) := le_antisymm h4 h5
      exact_mod_cast h7
    have hgn : ∀ n : ℕ, 3 ≤ n → g n = n + 1 := by
      intro n hn
      exact hinj (g n) (n + 1) (hpos n (by omega)) (by omega) (hgg n hn)
    have h3' : g 3 = 4 := by have := hgn 3 (by norm_num); omega
    have h4' : g 4 = 5 := by have := hgn 4 (by norm_num); omega
    have hfin : ((g (g 3) : ℝ)) ^ r ≤ (g 4 : ℝ) - (g 3 : ℝ) := by
      have h := hcon 3 (by norm_num)
      norm_num at h
      exact h
    rw [h3', h4'] at hfin
    norm_num at hfin
    have h16 : (1 : ℝ) < ((5 : ℕ) : ℝ) ^ r := Real.one_lt_rpow (by norm_num) hr0
    norm_num at h16
    linarith
  · -- Case `r ≤ 1`: the main argument.
    push_neg at hr1
    have hεpos : 0 < (1 - 1 / (4 * r)) / 2 := by
      have h1 : 1 / (4 * r) < 1 := by
        rw [div_lt_one (by positivity)]
        linarith
      linarith
    set ε : ℝ := (1 - 1 / (4 * r)) / 2 with hεdef
    have hδpos : 0 < 1 - 1 / (4 * r) - ε := by
      rw [hεdef]; linarith
    set A : ℕ → ℝ := fun k => Nat.rec (1 : ℝ) (fun _ a => 1 + a ^ 2 * r - ε) k with hAdef
    have hA0 : A 0 = 1 := rfl
    have hAsucc : ∀ k : ℕ, A (k + 1) = 1 + (A k) ^ 2 * r - ε := fun k => rfl
    have hAgrow : ∀ k : ℕ, 1 + (k : ℝ) * (1 - 1 / (4 * r) - ε) ≤ A k := by
      intro k
      induction k with
      | zero => rw [hA0]; norm_num
      | succ k ih =>
        rw [hAsucc k]
        have hkey : 1 + (A k) ^ 2 * r - ε =
            A k + (r * (A k - 1 / (2 * r)) ^ 2 + (1 - 1 / (4 * r) - ε)) := by
          field_simp
          ring
        rw [hkey]
        have hsq : 0 ≤ r * (A k - 1 / (2 * r)) ^ 2 := by positivity
        push_cast
        linarith
    have hA1 : ∀ k : ℕ, 1 ≤ A k := by
      intro k
      have h := hAgrow k
      have h2 : 0 ≤ (k : ℝ) * (1 - 1 / (4 * r) - ε) := by positivity
      linarith
    have hAboot : ∀ k : ℕ, ∃ X : ℕ, ∀ m : ℕ, X ≤ m → (m : ℝ) ^ (A k) ≤ (g m : ℝ) := by
      intro k
      induction k with
      | zero =>
        refine ⟨1, ?_⟩
        intro m hm
        rw [hA0, Real.rpow_one]
        exact_mod_cast hge m hm
      | succ k ih =>
        obtain ⟨X, hX⟩ := ih
        have h1 : A (k + 1) < 1 + (A k) ^ 2 * r := by
          rw [hAsucc]; linarith
        obtain ⟨X', hX'⟩ := bootstrap_step r hr0 g hpos hcon hmono hge (hA1 k)
          (X := max X 1) (by omega) (fun m hm => hX m (le_trans (le_max_left _ _) hm)) h1
        exact ⟨X', hX'⟩
    obtain ⟨k, hk⟩ : ∃ k : ℕ, max 2 (1 / r) < A k := by
      obtain ⟨k, hk⟩ := exists_nat_gt ((max 2 (1 / r) - 1) / (1 - 1 / (4 * r) - ε))
      refine ⟨k, ?_⟩
      have h1 := hAgrow k
      have h2 : max 2 (1 / r) - 1 < (k : ℝ) * (1 - 1 / (4 * r) - ε) := by
        rw [div_lt_iff₀ hδpos] at hk
        linarith
      linarith
    obtain ⟨X₀, hX₀⟩ := hAboot k
    set α : ℝ := A k with hαdef
    have hα2 : 2 < α := lt_of_le_of_lt (le_max_left 2 (1 / r)) hk
    have hα1 : 1 < α := by linarith
    have hαpos : 0 < α := by linarith
    have hαr : 1 / r < α := lt_of_le_of_lt (le_max_right 2 (1 / r)) hk
    have hαr1 : 1 < α * r := by
      have h := mul_lt_mul_of_pos_right hαr hr0
      rwa [one_div_mul_cancel (ne_of_gt hr0)] at h
    set X : ℕ := max X₀ 5 with hXdef
    have hX5 : 5 ≤ X := le_max_right _ _
    have hX1 : 1 ≤ X := by omega
    set B : ℝ := (X : ℝ) ^ α with hBdef
    have hgr : ∀ m : ℕ, X ≤ m → (m : ℝ) ^ α ≤ (g m : ℝ) :=
      fun m hm => hX₀ m (le_trans (le_max_left _ _) hm)
    have hB16 : 16 < B := by
      rw [hBdef]
      have h1 : (5 : ℝ) ^ (2 : ℝ) ≤ (5 : ℝ) ^ α :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (le_of_lt hα2)
      have h2 : (5 : ℝ) ^ α ≤ (X : ℝ) ^ α :=
        Real.rpow_le_rpow (by norm_num) (by exact_mod_cast hX5) (le_of_lt hαpos)
      have h3 : (5 : ℝ) ^ (2 : ℝ) = 25 := by norm_num
      linarith
    -- logarithms
    set Lf : ℕ → ℝ := fun n => Real.log (g n) with hLfdef
    have hLfmono : ∀ m n : ℕ, 1 ≤ m → m ≤ n → Lf m ≤ Lf n := by
      intro m n hm hmn
      have h1 : (0 : ℝ) < (g m : ℝ) := by exact_mod_cast hpos m hm
      have h2 : (g m : ℝ) ≤ (g n : ℝ) := by exact_mod_cast hmono m n hm hmn
      exact Real.log_le_log h1 h2
    have hLfpos : ∀ n : ℕ, 2 ≤ n → 0 < Lf n := by
      intro n hn
      have h1 : (1 : ℝ) < (g n : ℝ) := by
        have h2 : 2 ≤ g n := by have := hge n (by omega); omega
        exact_mod_cast h2
      exact Real.log_pos h1
    have hkey : ∀ n : ℕ, 1 ≤ n → r * Lf (g n) ≤ Lf (n + 1) := by
      intro n hn
      have h1 : ((g (g n) : ℝ)) ^ r ≤ (g (n + 1) : ℝ) := by
        have h2 := hcon n hn
        have h3 : (0 : ℝ) ≤ (g n : ℝ) := by positivity
        linarith
      have h4 : (0 : ℝ) < (g (g n) : ℝ) := by exact_mod_cast hpos (g n) (hpos n hn)
      have h5 : Real.log (((g (g n) : ℝ)) ^ r) ≤ Real.log (g (n + 1) : ℝ) :=
        Real.log_le_log (Real.rpow_pos_of_pos h4 r) h1
      rwa [Real.log_rpow h4 r] at h5
    -- the inverse function `T`
    have hex : ∀ M : ℕ, ∃ k : ℕ, 1 ≤ k ∧ M ≤ g k := by
      intro M
      exact ⟨max M 1, le_max_right M 1, le_trans (le_max_left M 1) (hge (max M 1) (le_max_right M 1))⟩
    set T : ℕ → ℕ := fun M => Nat.find (hex M) with hTdef
    have hT1 : ∀ M : ℕ, 1 ≤ T M := fun M => (Nat.find_spec (hex M)).1
    have hTM : ∀ M : ℕ, M ≤ g (T M) := fun M => (Nat.find_spec (hex M)).2
    have hTmin : ∀ M k : ℕ, 1 ≤ k → M ≤ g k → T M ≤ k := by
      intro M k hk hMk
      by_contra h
      push_neg at h
      exact Nat.find_min (hex M) h ⟨hk, hMk⟩
    have hkey2 : ∀ M : ℕ, 1 ≤ M → r * Lf M ≤ Lf (T M + 1) := by
      intro M hM
      have h2 : M ≤ g (T M) := hTM M
      have h3 : Lf M ≤ Lf (g (T M)) := hLfmono M (g (T M)) hM h2
      have h4 : r * Lf (g (T M)) ≤ Lf (T M + 1) := hkey (T M) (hT1 M)
      have h5 : r * Lf M ≤ r * Lf (g (T M)) := mul_le_mul_of_nonneg_left h3 (le_of_lt hr0)
      linarith
    -- bound on `T` in terms of `M`
    have hTbound : ∀ M : ℕ, B ≤ (M : ℝ) → ((T M : ℕ) : ℝ) + 1 ≤ 4 * (M : ℝ) ^ (1 / α) := by
      intro M hM
      have hBpos : (0 : ℝ) < B := by linarith
      have hMpos : (0 : ℝ) < (M : ℝ) := lt_of_lt_of_le hBpos hM
      have hM1 : (1 : ℝ) ≤ (M : ℝ) := by linarith
      have h8 : (1 : ℝ) ≤ (M : ℝ) ^ (1 / α) := one_le_rpow hM1 (by positivity)
      have hXB : (X : ℝ) ≤ B := by
        rw [hBdef]
        have h1 : (X : ℝ) ^ (1 : ℝ) ≤ (X : ℝ) ^ α :=
          Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hX1) (le_of_lt hα1)
        rwa [Real.rpow_one] at h1
      have hnX : X ≤ Nat.ceil ((M : ℝ) ^ (1 / α)) := by
        rw [← Nat.cast_le (α := ℝ)]
        have h2 : (X : ℝ) ≤ (M : ℝ) ^ (1 / α) := by
          have h3 : ((X : ℝ) ^ α) ^ (1 / α) ≤ (M : ℝ) ^ (1 / α) :=
            Real.rpow_le_rpow (Real.rpow_nonneg (by positivity) α) hM (by positivity)
          have h4 : ((X : ℝ) ^ α) ^ (1 / α) = (X : ℝ) := by
            rw [← Real.rpow_mul (by positivity : (0 : ℝ) ≤ (X : ℝ)),
              mul_one_div_cancel (ne_of_gt hαpos), Real.rpow_one]
          linarith [h3, h4.symm.le, h4.le]
        exact le_trans h2 (Nat.le_ceil _)
      have hgn : (M : ℝ) ≤ (g (Nat.ceil ((M : ℝ) ^ (1 / α))) : ℝ) := by
        have h1 : ((Nat.ceil ((M : ℝ) ^ (1 / α)) : ℕ) : ℝ) ^ α ≤
            (g (Nat.ceil ((M : ℝ) ^ (1 / α))) : ℝ) := hgr _ hnX
        have h2 : (M : ℝ) ≤ ((Nat.ceil ((M : ℝ) ^ (1 / α)) : ℕ) : ℝ) ^ α := by
          have h3 : ((M : ℝ) ^ (1 / α)) ^ α ≤
              ((Nat.ceil ((M : ℝ) ^ (1 / α)) : ℕ) : ℝ) ^ α :=
            Real.rpow_le_rpow (Real.rpow_nonneg (le_of_lt hMpos) _) (Nat.le_ceil _) (le_of_lt hαpos)
          have h4 : ((M : ℝ) ^ (1 / α)) ^ α = (M : ℝ) := by
            rw [← Real.rpow_mul (le_of_lt hMpos), one_div_mul_cancel (ne_of_gt hαpos),
              Real.rpow_one]
          linarith [h3, h4.symm.le, h4.le]
        linarith
      have hTMle : T M ≤ Nat.ceil ((M : ℝ) ^ (1 / α)) :=
        hTmin M _ (by
          have h1 : (1 : ℝ) ≤ ((Nat.ceil ((M : ℝ) ^ (1 / α)) : ℕ) : ℝ) :=
            le_trans h8 (Nat.le_ceil _)
          exact_mod_cast h1) (by exact_mod_cast hgn)
      have h5 : ((Nat.ceil ((M : ℝ) ^ (1 / α)) : ℕ) : ℝ) ≤ (M : ℝ) ^ (1 / α) + 1 :=
        le_of_lt (Nat.ceil_lt_add_one (Real.rpow_nonneg (le_of_lt hMpos) _))
      have h6 : ((T M : ℕ) : ℝ) ≤ (M : ℝ) ^ (1 / α) + 1 := by
        have h7 : ((T M : ℕ) : ℝ) ≤ ((Nat.ceil ((M : ℝ) ^ (1 / α)) : ℕ) : ℝ) := by
          exact_mod_cast hTMle
        linarith
      linarith
    -- the main logarithmic estimate
    have hmain : ∀ M : ℕ, B ≤ (M : ℝ) →
        Lf M ≤ (Lf (Nat.ceil B) / r) *
          (Real.log (M : ℝ) / Real.log (B / 16)) ^ (Real.log (1 / r) / Real.log α) := by
      intro M hM
      have hBpos : (0 : ℝ) < B := by linarith
      have hMpos : (0 : ℝ) < (M : ℝ) := lt_of_lt_of_le hBpos hM
      have hM1 : (1 : ℝ) ≤ (M : ℝ) := by linarith
      set Lg : ℝ := Real.log (M : ℝ) / Real.log (B / 16) with hLgdef
      have hLgpos : 0 < Lg := by
        rw [hLgdef]
        exact div_pos (Real.log_pos (by linarith)) (Real.log_pos (by linarith))
      let Mk : ℕ → ℕ := fun k => (fun m : ℕ => T m + 1)^[k] M
      have hMk0 : Mk 0 = M := rfl
      have hMks : ∀ k : ℕ, Mk (k + 1) = T (Mk k) + 1 := by
        intro k
        show (fun m : ℕ => T m + 1)^[k + 1] M = T ((fun m : ℕ => T m + 1)^[k] M) + 1
        rw [Function.iterate_succ_apply']
      have hMk1 : ∀ k : ℕ, 1 ≤ Mk k := by
        intro k
        induction k with
        | zero => rw [hMk0]; exact_mod_cast hM1
        | succ k ih => rw [hMks]; have := hT1 (Mk k); omega
      have hMkstep : ∀ k : ℕ, r * Lf (Mk k) ≤ Lf (Mk (k + 1)) := by
        intro k
        rw [hMks]
        exact hkey2 (Mk k) (hMk1 k)
      have hMkpow : ∀ k : ℕ, r ^ k * Lf M ≤ Lf (Mk k) := by
        intro k
        induction k with
        | zero => rw [hMk0]; simp
        | succ k ih =>
          have h1 : r ^ (k + 1) * Lf M = r * (r ^ k * Lf M) := by ring
          rw [h1]
          exact le_trans (mul_le_mul_of_nonneg_left ih (le_of_lt hr0)) (hMkstep k)
      have hMkub : ∀ k : ℕ, (∀ j : ℕ, j < k → B < ((Mk j : ℕ) : ℝ)) →
          ((Mk k : ℕ) : ℝ) ≤ 16 * (M : ℝ) ^ ((1 / α) ^ k) := by
        intro k
        induction k with
        | zero =>
          intro _
          rw [hMk0]
          have hpow : (M : ℝ) ^ ((1 / α) ^ 0) = (M : ℝ) := by rw [pow_zero, Real.rpow_one]
          rw [hpow]
          linarith
        | succ k ih =>
          intro hprev
          have hk1 : B < ((Mk k : ℕ) : ℝ) := hprev k (Nat.lt_succ_self k)
          have hTb := hTbound (Mk k) (le_of_lt hk1)
          have hih := ih (fun j hj => hprev j (lt_trans hj (Nat.lt_succ_self k)))
          have hMkpos : (0 : ℝ) < (Mk k : ℝ) := by
            have := hMk1 k
            exact_mod_cast (by omega : 0 < Mk k)
          have h1 : ((Mk (k + 1) : ℕ) : ℝ) ≤ 4 * ((Mk k : ℕ) : ℝ) ^ (1 / α) := by
            rw [hMks]; push_cast; linarith
          have h2 : ((Mk k : ℕ) : ℝ) ^ (1 / α) ≤ (16 * (M : ℝ) ^ ((1 / α) ^ k)) ^ (1 / α) :=
            Real.rpow_le_rpow (le_of_lt hMkpos) hih (by positivity)
          have h3 : (16 * (M : ℝ) ^ ((1 / α) ^ k)) ^ (1 / α) =
              (16 : ℝ) ^ (1 / α) * ((M : ℝ) ^ ((1 / α) ^ k)) ^ (1 / α) :=
            Real.mul_rpow (by norm_num) (Real.rpow_nonneg (le_of_lt hMpos) _)
          have h4 : ((M : ℝ) ^ ((1 / α) ^ k)) ^ (1 / α) = (M : ℝ) ^ ((1 / α) ^ (k + 1)) := by
            rw [← Real.rpow_mul (le_of_lt hMpos), ← pow_succ]
          have h5 : (16 : ℝ) ^ (1 / α) ≤ 4 := by
            have h6 : (16 : ℝ) ^ (1 / α) ≤ (16 : ℝ) ^ (1 / 2 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num)
                (by rw [div_le_iff₀ hαpos]; linarith)
            have h7 : (16 : ℝ) ^ (1 / 2 : ℝ) = 4 := by
              have h8 : (16 : ℝ) = 4 ^ 2 := by norm_num
              rw [h8, ← Real.rpow_natCast 4 2, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 4)]
              norm_num
            linarith
          have h11 : ((Mk k : ℕ) : ℝ) ^ (1 / α) ≤
              (16 : ℝ) ^ (1 / α) * (M : ℝ) ^ ((1 / α) ^ (k + 1)) := by
            rw [h3, h4] at h2
            exact h2
          have h9 : 4 * ((16 : ℝ) ^ (1 / α) * (M : ℝ) ^ ((1 / α) ^ (k + 1))) ≤
              16 * (M : ℝ) ^ ((1 / α) ^ (k + 1)) := by
            have h10 : (0 : ℝ) ≤ (M : ℝ) ^ ((1 / α) ^ (k + 1)) :=
              Real.rpow_nonneg (le_of_lt hMpos) _
            nlinarith
          linarith
      set k₀ : ℕ := Nat.ceil (Real.log Lg / Real.log α) with hk₀def
      have hαk₀ : Lg ≤ α ^ (k₀ : ℝ) := by
        have h1 : Real.log Lg / Real.log α ≤ (k₀ : ℝ) := by
          rw [hk₀def]; exact Nat.le_ceil _
        have h2 : Real.log Lg ≤ (k₀ : ℝ) * Real.log α := by
          rw [div_le_iff₀ (Real.log_pos hα1)] at h1; linarith
        calc Lg = Real.exp (Real.log Lg) := (Real.exp_log hLgpos).symm
          _ ≤ Real.exp ((k₀ : ℝ) * Real.log α) := Real.exp_le_exp.2 h2
          _ = α ^ (k₀ : ℝ) := by rw [Real.rpow_def_of_pos hαpos]; ring_nf
      have hlogMpos : 0 < Real.log (M : ℝ) := Real.log_pos (by linarith)
      have hMpow : (M : ℝ) ^ (1 / Lg) = B / 16 := by
        have h1 : 1 / Lg = Real.log (B / 16) / Real.log (M : ℝ) := by
          rw [hLgdef, one_div_div]
        have h2 : Real.log (M : ℝ) * (Real.log (B / 16) / Real.log (M : ℝ)) =
            Real.log (B / 16) := by
          field_simp
        rw [h1, Real.rpow_def_of_pos hMpos, h2]
        exact Real.exp_log (by linarith)
      have hex : ∃ k : ℕ, ((Mk k : ℕ) : ℝ) ≤ B := by
        by_cases h : ∃ j : ℕ, j < k₀ ∧ ((Mk j : ℕ) : ℝ) ≤ B
        · obtain ⟨j, _, hj⟩ := h; exact ⟨j, hj⟩
        · push_neg at h
          refine ⟨k₀, ?_⟩
          have hub := hMkub k₀ h
          have h1 : (1 / α) ^ k₀ ≤ 1 / Lg := by
            have h2 : Lg ≤ α ^ k₀ := by
              rw [← Real.rpow_natCast α k₀]
              exact hαk₀
            have h3 : (α ^ k₀)⁻¹ ≤ Lg⁻¹ := inv_anti₀ hLgpos h2
            rw [one_div, one_div]
            rwa [← inv_pow] at h3
          have h2 : (M : ℝ) ^ ((1 / α) ^ k₀) ≤ (M : ℝ) ^ (1 / Lg) :=
            Real.rpow_le_rpow_of_exponent_le hM1 h1
          linarith [hub, h2, hMpow.le, hMpow.ge]
      obtain ⟨kstar, hkstar⟩ : ∃ k : ℕ, ((Mk k : ℕ) : ℝ) ≤ B ∧
          ∀ j : ℕ, j < k → B < ((Mk j : ℕ) : ℝ) := by
        refine ⟨Nat.find hex, Nat.find_spec hex, ?_⟩
        intro j hj
        by_contra hc
        push_neg at hc
        exact Nat.find_min hex hj hc
      have hkstar_le : (kstar : ℝ) ≤ Real.log Lg / Real.log α + 1 := by
        have h1 : kstar ≤ k₀ := by
          by_contra hc
          push_neg at hc
          have hub := hMkub k₀ (fun j hj => hkstar.2 j (lt_of_lt_of_le hj (le_of_lt hc)))
          have h2 : (1 / α) ^ k₀ ≤ 1 / Lg := by
            have h2' : Lg ≤ α ^ k₀ := by
              rw [← Real.rpow_natCast α k₀]
              exact hαk₀
            have h3' : (α ^ k₀)⁻¹ ≤ Lg⁻¹ := inv_anti₀ hLgpos h2'
            rw [one_div, one_div]
            rwa [← inv_pow] at h3'
          have h3 : (M : ℝ) ^ ((1 / α) ^ k₀) ≤ (M : ℝ) ^ (1 / Lg) :=
            Real.rpow_le_rpow_of_exponent_le hM1 h2
          have h5 : ((Mk k₀ : ℕ) : ℝ) ≤ B := by linarith [hub, h3, hMpow.le, hMpow.ge]
          exact absurd h5 (not_le.2 (hkstar.2 k₀ hc))
        have h6 : (k₀ : ℝ) ≤ Real.log Lg / Real.log α + 1 := by
          have h7 : (k₀ : ℝ) < Real.log Lg / Real.log α + 1 := by
            rw [hk₀def]
            exact Nat.ceil_lt_add_one (div_nonneg
              (le_of_lt (Real.log_pos (by
                rw [hLgdef, one_lt_div (Real.log_pos (by linarith))]
                exact (Real.log_lt_log_iff (by linarith) (by linarith)).2 (by linarith))))
              (le_of_lt (Real.log_pos hα1)))
          linarith
        have h8 : (kstar : ℝ) ≤ (k₀ : ℝ) := by exact_mod_cast h1
        linarith
      have hb1 : r ^ kstar * Lf M ≤ Lf (Mk kstar) := hMkpow kstar
      have hb2 : Lf (Mk kstar) ≤ Lf (Nat.ceil B) := by
        apply hLfmono
        · exact hMk1 kstar
        · rw [← Nat.cast_le (α := ℝ)]
          calc ((Mk kstar : ℕ) : ℝ) ≤ B := hkstar.1
            _ ≤ (Nat.ceil B : ℝ) := Nat.le_ceil _
      have hb3 : Lf M ≤ Lf (Nat.ceil B) * r⁻¹ ^ kstar := by
        have h1 : (0 : ℝ) < r ^ kstar := pow_pos hr0 kstar
        have h2 : Lf M ≤ Lf (Nat.ceil B) / r ^ kstar :=
          (le_div_iff₀ h1).2 (by rw [mul_comm]; exact le_trans hb1 hb2)
        rwa [div_eq_mul_inv, ← inv_pow] at h2
      have hb4 : r⁻¹ ^ kstar ≤ r⁻¹ * Lg ^ (Real.log (1 / r) / Real.log α) := by
        have h1r : (1 : ℝ) ≤ r⁻¹ := by
          rw [← one_div, le_div_iff₀ hr0]; linarith
        have h2 : r⁻¹ ^ (kstar : ℝ) ≤ r⁻¹ ^ (Real.log Lg / Real.log α + 1) :=
          Real.rpow_le_rpow_of_exponent_le h1r hkstar_le
        have h3 : r⁻¹ ^ (kstar : ℝ) = r⁻¹ ^ kstar := Real.rpow_natCast _ _
        have h4 : r⁻¹ ^ (Real.log Lg / Real.log α + 1) =
            r⁻¹ * r⁻¹ ^ (Real.log Lg / Real.log α) := by
          rw [Real.rpow_add (inv_pos.mpr hr0), Real.rpow_one, mul_comm]
        have h5 : r⁻¹ ^ (Real.log Lg / Real.log α) = Lg ^ (Real.log (1 / r) / Real.log α) := by
          rw [Real.rpow_def_of_pos (inv_pos.mpr hr0), Real.rpow_def_of_pos hLgpos]
          congr 1
          ring
        calc r⁻¹ ^ kstar = r⁻¹ ^ (kstar : ℝ) := h3.symm
          _ ≤ r⁻¹ ^ (Real.log Lg / Real.log α + 1) := h2
          _ = r⁻¹ * r⁻¹ ^ (Real.log Lg / Real.log α) := h4
          _ = r⁻¹ * Lg ^ (Real.log (1 / r) / Real.log α) := by rw [h5]
      have hb5 : Lf (Nat.ceil B) * r⁻¹ ^ kstar ≤
          Lf (Nat.ceil B) * (r⁻¹ * Lg ^ (Real.log (1 / r) / Real.log α)) :=
        mul_le_mul_of_nonneg_left hb4 (le_of_lt (hLfpos _ (by
          have h1 : (2 : ℝ) ≤ (Nat.ceil B : ℝ) := le_trans (by linarith : (2 : ℝ) ≤ B) (Nat.le_ceil _)
          exact_mod_cast h1)))
      calc Lf M ≤ Lf (Nat.ceil B) * r⁻¹ ^ kstar := hb3
        _ ≤ Lf (Nat.ceil B) * (r⁻¹ * Lg ^ (Real.log (1 / r) / Real.log α)) := hb5
        _ = (Lf (Nat.ceil B) / r) * Lg ^ (Real.log (1 / r) / Real.log α) := by ring
    -- final contradiction
    set Bexp : ℝ := Real.log (1 / r) / Real.log α with hBexpdef
    have hBexp_lt1 : Bexp < 1 := by
      rw [hBexpdef, div_lt_one (Real.log_pos hα1)]
      exact (Real.log_lt_log_iff (by positivity) hαpos).2 hαr
    have hc1B : 0 < 1 - Bexp := by linarith
    set Cc : ℝ := (Lf (Nat.ceil B) / r) * (Real.log (B / 16))⁻¹ ^ Bexp with hCcdef
    have hCcpos : 0 < Cc := by
      rw [hCcdef]
      have h1 : 0 < Lf (Nat.ceil B) := hLfpos _ (by
        have h2 : (2 : ℝ) ≤ (Nat.ceil B : ℝ) := le_trans (by linarith : (2 : ℝ) ≤ B) (Nat.le_ceil _)
        exact_mod_cast h2)
      have h2 : 0 < Real.log (B / 16) := Real.log_pos (by linarith)
      have h3 : 0 < (Real.log (B / 16))⁻¹ ^ Bexp :=
        Real.rpow_pos_of_pos (inv_pos.mpr h2) _
      positivity
    have htend : Tendsto (fun x : ℝ => x ^ (1 - Bexp)) atTop atTop := tendsto_rpow_atTop hc1B
    have hev : ∀ᶠ x in atTop, Cc / α < x ^ (1 - Bexp) :=
      htend.eventually (eventually_gt_atTop (Cc / α))
    obtain ⟨a, ha⟩ := eventually_atTop.1 hev
    set M : ℕ := max X (max (Nat.ceil B + 1) (Nat.ceil (Real.exp a) + 1)) with hMdef
    have hMX : X ≤ M := le_max_left _ _
    have hMceil : Nat.ceil B + 1 ≤ M := le_trans (le_max_left _ _) (le_max_right _ _)
    have hexpa : Nat.ceil (Real.exp a) + 1 ≤ M := le_trans (le_max_right _ _) (le_max_right _ _)
    have hMpos : (0 : ℝ) < (M : ℝ) := by
      have h1 : (1 : ℝ) ≤ (M : ℝ) := by
        have h2 : (1 : ℕ) ≤ M := by omega
        exact_mod_cast h2
      linarith
    have hMB : B < (M : ℝ) := by
      have h1 : (B : ℝ) ≤ (Nat.ceil B : ℝ) := Nat.le_ceil _
      have h2 : ((Nat.ceil B + 1 : ℕ) : ℝ) ≤ (M : ℝ) := by exact_mod_cast hMceil
      push_cast at h2
      linarith
    have hMlog : a ≤ Real.log (M : ℝ) := by
      have h1 : Real.exp a ≤ (M : ℝ) := by
        have h2 : Real.exp a ≤ (Nat.ceil (Real.exp a) : ℝ) := Nat.le_ceil _
        have h3 : ((Nat.ceil (Real.exp a) + 1 : ℕ) : ℝ) ≤ (M : ℝ) := by exact_mod_cast hexpa
        push_cast at h3
        linarith
      calc a = Real.log (Real.exp a) := (Real.log_exp a).symm
        _ ≤ Real.log (M : ℝ) := Real.log_le_log (Real.exp_pos a) h1
    have h1 : Cc / α < (Real.log (M : ℝ)) ^ (1 - Bexp) := ha _ hMlog
    have h2 : (M : ℝ) ^ α ≤ (g M : ℝ) := hgr M hMX
    have h3 : α * Real.log (M : ℝ) ≤ Lf M := by
      have h4 : Real.log ((M : ℝ) ^ α) ≤ Real.log (g M : ℝ) :=
        Real.log_le_log (Real.rpow_pos_of_pos hMpos α) h2
      rwa [Real.log_rpow hMpos α] at h4
    have h5 : Lf M ≤ Cc * (Real.log (M : ℝ)) ^ Bexp := by
      have h6 := hmain M (le_of_lt hMB)
      have hlogB : 0 < Real.log (B / 16) := Real.log_pos (by linarith)
      have h7 : (Real.log (M : ℝ) / Real.log (B / 16)) ^ Bexp =
          (Real.log (M : ℝ)) ^ Bexp * (Real.log (B / 16))⁻¹ ^ Bexp := by
        rw [div_eq_mul_inv, Real.mul_rpow (Real.log_nonneg (by linarith))
          (inv_nonneg.2 (le_of_lt hlogB))]
      rw [h7] at h6
      rw [hCcdef]
      calc Lf M ≤ (Lf (Nat.ceil B) / r) *
            ((Real.log (M : ℝ)) ^ Bexp * (Real.log (B / 16))⁻¹ ^ Bexp) := h6
        _ = (Lf (Nat.ceil B) / r) * (Real.log (B / 16))⁻¹ ^ Bexp *
            (Real.log (M : ℝ)) ^ Bexp := by ring
    have h8 : α * (Real.log (M : ℝ)) ^ (1 - Bexp) ≤ Cc := by
      have hlogpos : 0 < Real.log (M : ℝ) := Real.log_pos (by linarith)
      have h9 : (0 : ℝ) < (Real.log (M : ℝ)) ^ Bexp := Real.rpow_pos_of_pos hlogpos Bexp
      have h10 : α * Real.log (M : ℝ) ≤ Cc * (Real.log (M : ℝ)) ^ Bexp := le_trans h3 h5
      have h11 : α * Real.log (M : ℝ) / (Real.log (M : ℝ)) ^ Bexp ≤ Cc := (div_le_iff₀ h9).2 h10
      have h12 : Real.log (M : ℝ) / (Real.log (M : ℝ)) ^ Bexp = (Real.log (M : ℝ)) ^ (1 - Bexp) := by
        rw [div_eq_iff (ne_of_gt h9), ← Real.rpow_add hlogpos]
        rw [show (1 - Bexp) + Bexp = 1 by ring, Real.rpow_one]
      rwa [mul_div_assoc, h12] at h11
    have h1' : Cc < (Real.log (M : ℝ)) ^ (1 - Bexp) * α := (div_lt_iff₀ hαpos).1 h1
    linarith [h1', h8]

end Submission.Helpers
