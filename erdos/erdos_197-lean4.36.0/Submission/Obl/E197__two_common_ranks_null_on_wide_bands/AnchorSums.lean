import Mathlib

/-!
# Bounded sums of positive anchor shifts

Starting from a prefix with minimal excess over a linear lower bound gives
a translate of a two-fold sumset with positive Schnirelmann density.
Filling the gaps between consecutive elements of a sumset amplifies that
density until the two-set covering theorem applies.
-/

open Filter Finset
open scoped Pointwise Topology

namespace Submission.Obl.E197__two_common_ranks_null_on_wide_bands
noncomputable section

/-- Count elements of a set in the interval `(a,b]`. -/
def anchorCount (A : Set ℕ) (a b : ℕ) : ℕ := by
  classical exact ((Ioc a b).filter (· ∈ A)).card

private theorem anchorCount_add (A : Set ℕ) {a b c : ℕ} (hab : a ≤ b) (hbc : b ≤ c) :
    anchorCount A a b + anchorCount A b c = anchorCount A a c := by
  classical
  unfold anchorCount
  rw [← card_union_of_disjoint, ← filter_union, Ioc_union_Ioc_eq_Ioc hab hbc]
  apply Disjoint.mono (filter_subset _ _) (filter_subset _ _)
  exact disjoint_left.mpr fun _ ha hb ↦ (mem_Ioc.mp hb).1.not_ge (mem_Ioc.mp ha).2

private theorem anchorCount_succ (A : Set ℕ) (k : ℕ) [DecidablePred (· ∈ A)] :
    anchorCount A 0 (k+1) = anchorCount A 0 k + if k+1 ∈ A then 1 else 0 := by
  classical
  by_cases h : k+1 ∈ A <;>
    simp [anchorCount, ← insert_Ioc_right_eq_Ioc_add_one (Nat.zero_le k), filter_insert, h]

private theorem count_translate_le {A B : Set ℕ} {a b : ℕ}
    (h : ∀ x ∈ A, a+x ∈ B) :
    anchorCount A 0 b ≤ anchorCount B a (a+b) := by
  classical
  apply card_le_card_of_injOn (a+·)
  · intro x hx
    obtain ⟨hx,hx'⟩ := mem_filter.mp hx
    have hx := mem_Ioc.mp hx
    dsimp only
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨by omega,by omega⟩, h _ hx'⟩
  · exact (add_right_injective a).injOn

private theorem count_sum_lower {U V : Set ℕ} (hU : 0 ∈ U) (hV : 0 ∈ V)
    {d : ℝ} (hd : ∀ n, d*n ≤ anchorCount V 0 n) (n : ℕ) :
    (1-d)*anchorCount U 0 n + d*n ≤ anchorCount (U+V) 0 n := by
  classical
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _|n
    · simp [anchorCount]
    by_cases hn : n+1 ∈ U
    · have hsum : n+1 ∈ U+V := by simpa using Set.add_mem_add hn hV
      rw [anchorCount_succ U, anchorCount_succ (U+V), ite_eq_left hn, ite_eq_left hsum]
      push_cast
      linarith [ih n (by omega)]
    · let below := (Icc 0 (n+1)).filter (· ∈ U)
      have hne : below.Nonempty := ⟨0, by simp [below,hU]⟩
      let k := below.max' hne
      have hk := below.max'_mem hne
      change k ∈ below at hk
      obtain ⟨hk, hkU⟩ := mem_filter.mp hk
      have hk' : k < n+1 := lt_of_le_of_ne (mem_Icc.mp hk).2 (fun h ↦ hn (h ▸ hkU))
      have hgap : anchorCount U k (n+1) = 0 := by
        simp only [anchorCount, card_eq_zero, filter_eq_empty_iff, mem_Ioc]
        intro x hx hxin
        have hxb : x ∈ below := mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,hx.2⟩,hxin⟩
        exact hx.1.not_ge (below.le_max' x hxb)
      have hcnt := anchorCount_add U (Nat.zero_le k) hk'.le
      rw [hgap,add_zero] at hcnt
      have hcnt' := anchorCount_add (U+V) (Nat.zero_le k) hk'.le
      have htrans := count_translate_le (A := V) (B := U+V) (a := k) (b := n+1-k)
        (fun x hx ↦ Set.add_mem_add hkU hx)
      rw [Nat.add_sub_of_le hk'.le] at htrans
      have hto : (anchorCount V 0 (n+1-k) : ℝ) ≤ anchorCount (U+V) k (n+1) := by exact_mod_cast htrans
      rw [← hcnt', ← hcnt]
      push_cast
      have hd' := hd (n+1-k)
      rw [Nat.cast_sub hk'.le, Nat.cast_succ] at hd'
      linarith [ih k hk']

private theorem exists_dense_translate {B : Set ℕ} {d : ℝ} (hd : 0 < d)
    (hfreq : ∀ᶠ n in atTop, d*n ≤ anchorCount B 0 n)
    (hpair : ∃ a, a ∈ B ∧ a+1 ∈ B) :
    ∃ (V : Set ℕ) (z : ℕ), 0 ∈ V ∧ (∀ n, (d/4)*n ≤ anchorCount V 0 n) ∧
      ∀ x ∈ V, z+x ∈ B+B := by
  classical
  let excess (n : ℕ) : ℝ := anchorCount B 0 n - d/2*n
  obtain ⟨N,hN⟩ := eventually_atTop.mp hfreq
  obtain ⟨m,hm,hmin⟩ := (Icc 0 N).exists_min_image excess ⟨0, by simp⟩
  have hleast (n : ℕ) : excess m ≤ excess n := by
    by_cases hn : n ≤ N
    · exact hmin n (mem_Icc.mpr ⟨by omega,hn⟩)
    · have hm0 := hmin 0 (by simp)
      have hz : excess 0 = 0 := by simp [excess,anchorCount]
      rw [hz] at hm0
      dsimp only [excess] at hm0
      dsimp only [excess]
      linarith [hN n (by omega), mul_nonneg hd.le (n.cast_nonneg (α := ℝ))]
  let b := m+1
  have hb : b ∈ B := by
    by_contra hn
    have h := hleast b
    dsimp only [excess,b] at h hn
    rw [anchorCount_succ, ite_eq_right hn] at h
    push_cast at h
    linarith
  let V : Set ℕ := ({x | b+x ∈ B} : Set ℕ) + ({0,1} : Set ℕ)
  have h0 (x : ℕ) (hx : b+x ∈ B) : x ∈ V := by
    simpa using Set.add_mem_add (s := {y | b+y ∈ B}) (t := ({0,1} : Set ℕ)) hx
      (show 0 ∈ ({0,1} : Set ℕ) by simp)
  have hV₀ : 0 ∈ V := h0 _ (by simpa using hb)
  have hV₁ : 1 ∈ V := by
    simpa using Set.add_mem_add (s := {y | b+y ∈ B}) (t := ({0,1} : Set ℕ))
      (show 0 ∈ {y : ℕ | b+y ∈ B} by simpa using hb) (show 1 ∈ ({0,1} : Set ℕ) by simp)
  obtain ⟨a,ha,ha'⟩ := hpair
  refine ⟨V,a+b,hV₀,?_,?_⟩
  · intro n
    by_cases hn : n = 0
    · simp [hn,anchorCount]
    have hone : 1 ≤ anchorCount V 0 n :=
      card_pos.mpr ⟨1,mem_filter.mpr ⟨mem_Ioc.mpr ⟨by omega, by omega⟩,hV₁⟩⟩
    have hshift : anchorCount B b (b+n) ≤ anchorCount V 0 n := by
      apply card_le_card_of_injOn (· - b)
      · intro x hx
        obtain ⟨hx, hB⟩ := mem_filter.mp hx
        have hx := mem_Ioc.mp hx
        dsimp only
        refine mem_filter.mpr ⟨mem_Ioc.mpr ⟨by omega,by omega⟩,h0 _ ?_⟩
        simpa [Nat.add_sub_of_le hx.1.le] using hB
      · intro x hx y hy heq
        have hx := (mem_Ioc.mp (mem_filter.mp hx).1).1
        have hy := (mem_Ioc.mp (mem_filter.mp hy).1).1
        dsimp at heq
        omega
    have hsplit := anchorCount_add B (Nat.zero_le b) (Nat.le_add_right b n)
    have hb' : anchorCount B 0 b = anchorCount B 0 m + 1 := by
      change anchorCount B 0 (m+1) = _
      rw [anchorCount_succ, ite_eq_left hb]
    have hmin' := hleast (b+n)
    dsimp only [excess] at hmin'
    rw [←hsplit, hb'] at hmin'
    dsimp only [b] at hmin'
    push_cast at hmin'
    exact_mod_cast (show d/4*n ≤ (anchorCount V 0 n : ℝ) by
      have hs : (anchorCount B b (b+n) : ℝ) ≤ anchorCount V 0 n := by exact_mod_cast hshift
      have ho : (1 : ℝ) ≤ anchorCount V 0 n := by exact_mod_cast hone
      dsimp only [b] at hs
      linarith)
  · rintro x ⟨y,hy,t,ht,rfl⟩
    change b+y ∈ B at hy
    rcases (show t = 0 ∨ t = 1 from ht) with rfl | rfl
    · simpa [add_assoc] using Set.add_mem_add ha hy
    · change a+b+(y+1) ∈ B+B
      rw [show a+b+(y+1) = (a+1)+(b+y) by omega]
      exact Set.add_mem_add ha' hy

/-- Exactly `k` positive anchor shifts suffice for every sufficiently large
displacement. The length depends only on the lower density bound. -/
theorem exists_uniform_order_of_anchor_density {d : ℝ} (hd : 0 < d) :
    ∃ k : ℕ, 0 < k ∧ ∀ B : Set ℕ,
      (∀ᶠ n in atTop, d*n ≤ anchorCount B 0 n) → (∃ a, a ∈ B ∧ a+1 ∈ B) →
      ∀ᶠ n in atTop, n ∈ k • B := by
  classical
  let α := min d 1 / 4
  have ha : 0 < α := div_pos (lt_min hd one_pos) (by norm_num)
  have hle : α ≤ 1 := by
    dsimp only [α]
    linarith [min_le_right d 1]
  obtain ⟨h, hpow, hpos⟩ := ((tendsto_pow_atTop_nhds_zero_of_lt_one
    (sub_nonneg.mpr hle) (sub_lt_self 1 ha)).eventually_lt_const
      (show (0:ℝ) < 1/2 by norm_num) |>.and (eventually_gt_atTop 0)).exists
  refine ⟨(h+h)*2, by omega, ?_⟩
  intro B hfreq hpair
  have hfreq' : ∀ᶠ n : ℕ in atTop, min d 1*n ≤ anchorCount B 0 n :=
    hfreq.mono fun n hn ↦ (mul_le_mul_of_nonneg_right (min_le_left d _) (by positivity)).trans hn
  obtain ⟨V,z,hV,hcount,hsub⟩ := exists_dense_translate (lt_min hd one_pos) hfreq' hpair
  have hden (k n : ℕ) : (1-(1-α)^k)*n ≤ anchorCount (k • V) 0 n := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [succ_nsmul, pow_succ]
      have hsum := count_sum_lower (Set.zero_mem_nsmul (n := k) hV) hV hcount n
      have hmul := mul_le_mul_of_nonneg_left ih (sub_nonneg.mpr hle)
      change (1-α)*_ + α*_ ≤ _ at hsum
      linarith
  have hschn : 1/2 ≤ schnirelmannDensity (h • V) := by
    rw [le_schnirelmannDensity_iff]
    intro n hn
    apply (le_div_iff₀ (Nat.cast_pos.mpr hn)).mpr
    have hh := hden h n
    change (1/2:ℝ)*n ≤ anchorCount (h • V) 0 n
    exact (mul_le_mul_of_nonneg_right (show 1/2 ≤ 1-(1-α)^h by linarith) (by positivity)).trans hh
  have hcov : (h+h) • V = Set.univ := by
    rw [add_nsmul]
    exact add_eq_univ_of_one_le_schirelmannDensity_add_schnirelmannDensity
      (Set.zero_mem_nsmul hV) (Set.zero_mem_nsmul hV) (by linarith)
  have hincl (k : ℕ) (x : ℕ) (hx : x ∈ k • V) : k*z+x ∈ (k*2) • B := by
    induction k generalizing x with
    | zero =>
      simpa using hx
    | succ k ih =>
      rw [succ_nsmul] at hx
      obtain ⟨u, hu,v,hv, rfl⟩ := hx
      rw [Nat.succ_mul, add_nsmul, two_nsmul, Nat.succ_mul,
        show k*z+z+(u+v) = (k*z+u)+(z+v) by omega]
      exact Set.add_mem_add (ih u hu) (hsub v hv)
  filter_upwards [eventually_ge_atTop ((h+h)*z)] with n hn
  have hmem : n-(h+h)*z ∈ (h+h) • V := by simp [hcov]
  simpa [Nat.add_sub_of_le hn] using hincl _ _ hmem

end
end Submission.Obl.E197__two_common_ranks_null_on_wide_bands
