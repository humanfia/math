import ChallengeDeps
import Submission.Helpers
open TriangleGame
set_option backward.isDefEq.respectTransparency false

namespace Submission

/-! ### Elementary facts about multisets of three real numbers -/

private lemma eq_three_of_card {s : Multiset ℝ} (h : s.card = 3) : ∃ a b c : ℝ, s = {a, b, c} :=
  Multiset.card_eq_three.mp h

private lemma exists_pair_of_mem {s : Multiset ℝ} {t : ℝ} (hcard : s.card = 3) (ht : t ∈ s) :
    ∃ b c : ℝ, s = {t, b, c} := by
  obtain ⟨s', hs'⟩ := Multiset.exists_cons_of_mem ht
  have hcard' : s'.card = 2 := by
    rw [hs'] at hcard
    simp at hcard
    omega
  obtain ⟨b, c, hbc⟩ := Multiset.card_eq_two.mp hcard'
  exact ⟨b, c, by rw [hs', hbc]; simp [Multiset.insert_eq_cons]⟩

private lemma exists_sorted_three {s : Multiset ℝ} (h : s.card = 3) :
    ∃ a b c : ℝ, a ≤ b ∧ b ≤ c ∧ s = {a, b, c} := by
  obtain ⟨x, y, z, rfl⟩ := eq_three_of_card h
  rcases le_total x y with hxy | hyx
  · rcases le_total y z with hyz | hzy
    · exact ⟨x, y, z, hxy, hyz, rfl⟩
    · rcases le_total x z with hxz | hzx
      · exact ⟨x, z, y, hxz, hzy, by
          change ({x} : Multiset ℝ) + {y} + {z} = {x} + {z} + {y}
          ac_rfl⟩
      · exact ⟨z, x, y, hzx, hxy, by
          change ({x} : Multiset ℝ) + {y} + {z} = {z} + {x} + {y}
          ac_rfl⟩
  · rcases le_total y z with hyz | hzy
    · rcases le_total x z with hxz | hzx
      · exact ⟨y, x, z, hyx, hxz, by
          change ({x} : Multiset ℝ) + {y} + {z} = {y} + {x} + {z}
          ac_rfl⟩
      · exact ⟨y, z, x, hyz, hzx, by
          change ({x} : Multiset ℝ) + {y} + {z} = {y} + {z} + {x}
          ac_rfl⟩
    · exact ⟨z, y, x, hzy, hyx, by
          change ({x} : Multiset ℝ) + {y} + {z} = {z} + {y} + {x}
          ac_rfl⟩

/-- Any angle of a triangle is less than `180`. -/
private lemma lt_180_of_mem {s : Multiset ℝ} (h : IsTriangle s) {y : ℝ} (hy : y ∈ s) :
    y < 180 := by
  obtain ⟨b, c, hs⟩ := exists_pair_of_mem h.1 hy
  have hb : 0 < b := h.2.1 b (by rw [hs]; simp)
  have hc : 0 < c := h.2.1 c (by rw [hs]; simp)
  have hsum : y + b + c = 180 := by
    have h' := h.2.2
    rw [hs] at h'
    have h'' : ({y, b, c} : Multiset ℝ).sum = y + (b + c) := by simp
    rw [h''] at h'
    linarith
  linarith

/-! ### A cut of a triangle splits it into two triangles -/

private lemma isTriangle_left_of_cut {s L R : Multiset ℝ} (hs : IsTriangle s)
    (hc : IsCut s L R) : IsTriangle L := by
  obtain ⟨α, β, γ, x, hs', hγx, hxβ, hL, hR⟩ := hc
  have hβ : 0 < β := hs.2.1 β (by rw [hs']; simp)
  have hγ : 0 < γ := hs.2.1 γ (by rw [hs']; simp)
  subst L
  refine ⟨by simp, ?_, ?_⟩
  · intro y hy
    simp at hy
    rcases hy with h | h | h
    · rw [h]; exact hβ
    · rw [h]; linarith
    · rw [h]; linarith
  · have hsum : ({β, x, 180 - β - x} : Multiset ℝ).sum = β + (x + (180 - β - x)) := by simp
    rw [hsum]; ring

private lemma isTriangle_right_of_cut {s L R : Multiset ℝ} (hs : IsTriangle s)
    (hc : IsCut s L R) : IsTriangle R := by
  obtain ⟨α, β, γ, x, hs', hγx, hxβ, hL, hR⟩ := hc
  have hγ : 0 < γ := hs.2.1 γ (by rw [hs']; simp)
  have hβ : 0 < β := hs.2.1 β (by rw [hs']; simp)
  subst R
  refine ⟨by simp, ?_, ?_⟩
  · intro y hy
    simp at hy
    rcases hy with h | h | h
    · rw [h]; exact hγ
    · rw [h]; linarith
    · rw [h]; linarith
  · have hsum : ({γ, 180 - x, x - γ} : Multiset ℝ).sum = γ + (180 - x + (x - γ)) := by simp
    rw [hsum]; ring

/-! ### Integral multiples of the target angle -/

/-- `y` is an integral multiple of `θ`. -/
private def IsMul (θ y : ℝ) : Prop := ∃ k : ℤ, y = (k : ℝ) * θ

/-- No element of `s` is an integral multiple of `θ`. -/
private def NoMul (θ : ℝ) (s : Multiset ℝ) : Prop := ∀ y ∈ s, ¬ IsMul θ y

private lemma IsMul.add {θ u v : ℝ} (hu : IsMul θ u) (hv : IsMul θ v) :
    IsMul θ (u + v) := by
  obtain ⟨k, hk⟩ := hu
  obtain ⟨k', hk'⟩ := hv
  exact ⟨k + k', by rw [hk, hk']; push_cast; ring⟩

private lemma IsMul.sub {θ u v : ℝ} (hu : IsMul θ u) (hv : IsMul θ v) :
    IsMul θ (u - v) := by
  obtain ⟨k, hk⟩ := hu
  obtain ⟨k', hk'⟩ := hv
  exact ⟨k - k', by rw [hk, hk']; push_cast; ring⟩

/-! ### The converse direction: a trap for Shan-Yu -/

/-- If `θ` is not of the form `180 / n`, then a triangle none of whose angles is an
integral multiple of `θ` can never be split by a cut into two triangles both having an
angle that is an integral multiple of `θ`. -/
private lemma trap {θ : ℝ} (hθ0 : 0 < θ) (hθ180 : θ < 180)
    (hne : ∀ n : ℕ, 2 ≤ n → θ ≠ 180 / n)
    {s L R : Multiset ℝ} (htri : IsTriangle s) (hcut : IsCut s L R)
    (hnL : ¬ NoMul θ L) (hnR : ¬ NoMul θ R) : ¬ NoMul θ s := by
  intro hno
  obtain ⟨α, β, γ, x, hs, hγx, hxβ, hL, hR⟩ := hcut
  have hsum : α + β + γ = 180 := by
    have h := htri.2.2
    rw [hs] at h
    have h' : ({α, β, γ} : Multiset ℝ).sum = α + (β + γ) := by simp
    rw [h'] at h
    linarith
  have hβs : β ∈ s := by rw [hs]; simp
  have hγs : γ ∈ s := by rw [hs]; simp
  have hαs : α ∈ s := by rw [hs]; simp
  have hnL' : ∃ y, ∃ (_ : y ∈ L), IsMul θ y := by
    simpa only [NoMul, not_forall, not_imp, not_not] using hnL
  obtain ⟨y, hyL, k, hyk⟩ := hnL'
  have hyL' : y ∈ ({β, x, 180 - β - x} : Multiset ℝ) := by
    rw [hL] at hyL
    exact hyL
  have hy3 : y = β ∨ y = x ∨ y = 180 - β - x := by simpa using hyL'
  have hLmul : IsMul θ β ∨ IsMul θ x ∨ IsMul θ (180 - β - x) := by
    rcases hy3 with h | h | h
    · exact Or.inl ⟨k, by rw [← h]; exact hyk⟩
    · exact Or.inr (Or.inl ⟨k, by rw [← h]; exact hyk⟩)
    · exact Or.inr (Or.inr ⟨k, by rw [← h]; exact hyk⟩)
  have hnR' : ∃ z, ∃ (_ : z ∈ R), IsMul θ z := by
    simpa only [NoMul, not_forall, not_imp, not_not] using hnR
  obtain ⟨z, hzR, k', hzk⟩ := hnR'
  have hzR' : z ∈ ({γ, 180 - x, x - γ} : Multiset ℝ) := by
    rw [hR] at hzR
    exact hzR
  have hz3 : z = γ ∨ z = 180 - x ∨ z = x - γ := by simpa using hzR'
  have hRmul : IsMul θ γ ∨ IsMul θ (180 - x) ∨ IsMul θ (x - γ) := by
    rcases hz3 with h | h | h
    · exact Or.inl ⟨k', by rw [← h]; exact hzk⟩
    · exact Or.inr (Or.inl ⟨k', by rw [← h]; exact hzk⟩)
    · exact Or.inr (Or.inr ⟨k', by rw [← h]; exact hzk⟩)
  rcases hLmul with hβ | hx | hy
  · exact hno β hβs hβ
  · rcases hRmul with hγ | hx' | hy'
    · exact hno γ hγs hγ
    · -- both `x` and `180 - x` are multiples of `θ`, so `180` is
      have h180 : IsMul θ (180 : ℝ) := by
        have h := hx.add hx'
        have he : x + (180 - x) = (180 : ℝ) := by ring
        rwa [he] at h
      obtain ⟨kk, hkk⟩ := h180
      have hkk0 : 0 ≤ kk := by
        by_contra hlt
        push_neg at hlt
        have hlt' : (kk : ℝ) < 0 := by exact_mod_cast hlt
        have : (kk : ℝ) * θ < 0 := by nlinarith
        linarith [hkk]
      have hkk2 : (2 : ℤ) ≤ kk := by
        by_contra hlt
        push_neg at hlt
        have hle : (kk : ℝ) ≤ 1 := by
          have h2 : kk ≤ 1 := by omega
          exact_mod_cast h2
        have hmul : (kk : ℝ) * θ ≤ 1 * θ := by
          simpa using mul_le_mul_of_nonneg_right hle (le_of_lt hθ0)
        linarith [hkk, hθ180]
      have hcast : ((kk.toNat : ℕ) : ℝ) = (kk : ℝ) := by
        have h1 : ((kk.toNat : ℤ) : ℝ) = ((kk : ℤ) : ℝ) := by rw [Int.toNat_of_nonneg hkk0]
        push_cast at h1 ⊢
        linarith
      have hnat2 : 2 ≤ kk.toNat := by
        have h2 : (2 : ℤ) ≤ (kk.toNat : ℤ) := by rwa [Int.toNat_of_nonneg hkk0]
        exact_mod_cast h2
      refine hne kk.toNat hnat2 ?_
      rw [hcast]
      have hkne : (kk : ℝ) ≠ 0 := by
        have hpos : (0 : ℤ) < kk := by linarith
        have : (0 : ℝ) < (kk : ℝ) := by exact_mod_cast hpos
        linarith
      field_simp
      linarith [hkk]
    · -- `x` and `x - γ` multiples of `θ` give `γ`
      have hγm : IsMul θ γ := by
        have h := hx.sub hy'
        have he : x - (x - γ) = γ := by ring
        rwa [he] at h
      exact hno γ hγs hγm
  · rcases hRmul with hγ | hx' | hy'
    · exact hno γ hγs hγ
    · -- `180 - β - x` and `180 - x` multiples of `θ` give `β`
      have hβm : IsMul θ β := by
        have h := hx'.sub hy
        have he : (180 - x) - (180 - β - x) = β := by ring
        rwa [he] at h
      exact hno β hβs hβm
    · -- `180 - β - x` and `x - γ` multiples of `θ` give `α`
      have hαm : IsMul θ α := by
        have h := hy.add hy'
        have he : (180 - β - x) + (x - γ) = α := by linarith
        rwa [he] at h
      exact hno α hαs hαm

/-- A winning triangle always has an angle that is an integral multiple of `θ`, provided
`θ` is not of the form `180 / n`. -/
private lemma wins_imp_not_noMul {θ : ℝ} (hθ0 : 0 < θ) (hθ180 : θ < 180)
    (hne : ∀ n : ℕ, 2 ≤ n → θ ≠ 180 / n) :
    ∀ s : Multiset ℝ, MulanWins θ s → IsTriangle s → ¬ NoMul θ s := by
  intro s h
  induction h with
  | win hm =>
      intro htri hno
      exact hno θ hm ⟨1, by norm_num⟩
  | move hcut hL hR ihL ihR =>
      intro htri hno
      exact trap hθ0 hθ180 hne htri hcut (ihL (isTriangle_left_of_cut htri hcut))
        (ihR (isTriangle_right_of_cut htri hcut)) hno

/-! ### The forward direction: cutting a multiple of `θ` down to `θ` -/

/-- If a triangle has an angle `k θ` with `1 ≤ k` and `k θ < 180`, then Mulan wins. -/
private lemma wins_of_mul_mem (θ : ℝ) (hθ0 : 0 < θ) :
    ∀ (k : ℕ), 1 ≤ k → ∀ s : Multiset ℝ, IsTriangle s → θ * (k : ℝ) < 180 →
      θ * (k : ℝ) ∈ s → MulanWins θ s := by
  intro k
  induction k with
  | zero => intro hk; omega
  | succ j ih =>
    intro hk s htri hlt hmem
    cases j with
    | zero => exact MulanWins.win (show θ ∈ s by simpa using hmem)
    | succ j' =>
      obtain ⟨b, c, hs⟩ := exists_pair_of_mem htri.1 hmem
      have hb : 0 < b := htri.2.1 b (by rw [hs]; simp)
      have hc : 0 < c := htri.2.1 c (by rw [hs]; simp)
      have hbc : b + c = 180 - θ * ((Nat.succ (Nat.succ j') : ℕ) : ℝ) := by
        have h := htri.2.2
        rw [hs] at h
        have h' : ({θ * ((Nat.succ (Nat.succ j') : ℕ) : ℝ), b, c} : Multiset ℝ).sum
            = θ * ((Nat.succ (Nat.succ j') : ℕ) : ℝ) + (b + c) := by simp
        rw [h'] at h
        linarith
      set xx : ℝ := c + θ * ((Nat.succ j' : ℕ) : ℝ) with hxx
      have hxs : (0 : ℝ) < θ * ((Nat.succ j' : ℕ) : ℝ) := by
        have : (0 : ℝ) < ((Nat.succ j' : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos j'
        positivity
      have hγx : c < xx := by rw [hxx]; linarith
      have hxβ : xx < 180 - b := by
        have h2 : θ * ((Nat.succ (Nat.succ j') : ℕ) : ℝ)
            = θ * ((Nat.succ j' : ℕ) : ℝ) + θ := by push_cast; ring
        rw [hxx]
        linarith
      have hcut : IsCut s {b, xx, 180 - b - xx} {c, 180 - xx, xx - c} := by
        refine ⟨θ * ((Nat.succ (Nat.succ j') : ℕ) : ℝ), b, c, xx, ?_, hγx, hxβ, rfl, rfl⟩
        rw [hs]
      have hLwin : MulanWins θ {b, xx, 180 - b - xx} := by
        apply MulanWins.win
        show θ ∈ ({b, xx, 180 - b - xx} : Multiset ℝ)
        have he : 180 - b - xx = θ := by
          have h2 : θ * ((Nat.succ (Nat.succ j') : ℕ) : ℝ)
              = θ * ((Nat.succ j' : ℕ) : ℝ) + θ := by push_cast; ring
          rw [hxx]
          linarith
        rw [he]
        simp
      have hRwin : MulanWins θ {c, 180 - xx, xx - c} := by
        refine ih (by omega) {c, 180 - xx, xx - c} (isTriangle_right_of_cut htri hcut) ?_ ?_
        · have h2 : θ * ((Nat.succ (Nat.succ j') : ℕ) : ℝ)
              = θ * ((Nat.succ j' : ℕ) : ℝ) + θ := by push_cast; ring
          linarith
        · have he : xx - c = θ * ((Nat.succ j' : ℕ) : ℝ) := by
            rw [hxx]; ring
          rw [he]
          simp
      exact MulanWins.move hcut hLwin hRwin

/-- If `θ = 180 / n` with `n ≥ 2`, then every triangle is winning for Mulan. -/
private lemma wins_of_triangle (θ : ℝ) (hθ0 : 0 < θ) {n : ℕ} (hn : 2 ≤ n)
    (hθ : θ = 180 / n) : ∀ s : Multiset ℝ, IsTriangle s → MulanWins θ s := by
  intro s htri
  by_cases hcase : ∃ k : ℕ, 1 ≤ k ∧ θ * (k : ℝ) ∈ s
  · obtain ⟨k, hk, hmem⟩ := hcase
    refine wins_of_mul_mem θ hθ0 k hk s htri ?_ hmem
    exact lt_180_of_mem htri hmem
  · push_neg at hcase
    obtain ⟨a, b, c, hab, hbc, hs⟩ := exists_sorted_three htri.1
    have ha : 0 < a := htri.2.1 a (by rw [hs]; simp)
    have hb : 0 < b := htri.2.1 b (by rw [hs]; simp)
    have hc : 0 < c := htri.2.1 c (by rw [hs]; simp)
    have hsum : a + b + c = 180 := by
      have h := htri.2.2
      rw [hs] at h
      have h' : ({a, b, c} : Multiset ℝ).sum = a + (b + c) := by simp
      rw [h'] at h
      linarith
    have ha60 : a ≤ 60 := by nlinarith
    have hc60 : 60 ≤ c := by nlinarith
    have hbs : b ∈ s := by rw [hs]; simp
    have hcs : c ∈ s := by rw [hs]; simp
    -- the least integer `m` with `m θ > a`
    have hex : ∃ mm : ℕ, a < θ * (mm : ℝ) := by
      obtain ⟨mm, hmm⟩ := exists_nat_gt (a / θ)
      refine ⟨mm, ?_⟩
      rw [div_lt_iff₀ hθ0] at hmm
      linarith
    set m : ℕ := Nat.find hex with hmdef
    have hm_spec : a < θ * (m : ℝ) := by
      rw [hmdef]; exact Nat.find_spec hex
    have hm_min : ∀ j : ℕ, j < m → θ * (j : ℝ) ≤ a := by
      intro j hj
      rw [hmdef] at hj
      have h := Nat.find_min hex hj
      push_neg at h
      linarith
    have hm1 : 1 ≤ m := by
      rcases Nat.eq_zero_or_pos m with h | h
      · exfalso
        rw [h] at hm_spec
        simp at hm_spec
        linarith
      · exact h
    have hmn : m ≤ n - 1 := by
      rw [hmdef]
      apply Nat.find_min' hex
      have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ n)]
        norm_num
      rw [hcast, hθ]
      have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      have hnpos : (0 : ℝ) < (n : ℝ) := by linarith
      have heq : (180 : ℝ) / n * ((n : ℝ) - 1) = 180 - 180 / n := by
        field_simp
      rw [heq]
      have hle : (180 : ℝ) / n ≤ 90 := by
        rw [div_le_iff₀ hnpos]
        nlinarith
      linarith
    -- the key inequality
    have hkey : θ * (m : ℝ) < a + c := by
      by_contra hle
      push_neg at hle
      have hδ : θ * (m : ℝ) - a ≤ θ := by
        have h1 : θ * ((m - 1 : ℕ) : ℝ) ≤ a := hm_min (m - 1) (by omega)
        have hcast : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
          rw [Nat.cast_sub hm1]
          norm_num
        rw [hcast] at h1
        nlinarith
      have hcθ : c ≤ θ := by linarith
      have hn3 : n ≤ 3 := by
        have h1 : (60 : ℝ) ≤ 180 / n := by rw [← hθ]; linarith
        rw [le_div_iff₀ (by positivity : (0 : ℝ) < (n : ℝ))] at h1
        have h2 : (n : ℝ) ≤ 3 := by nlinarith
        exact_mod_cast h2
      interval_cases n
      · -- n = 2
        have hθ2 : θ = 90 := by rw [hθ]; norm_num
        have hm1' : m = 1 := by
          have hltm : a < θ * ((1 : ℕ) : ℝ) := by rw [hθ2]; push_cast; linarith
          have hle1 : m ≤ 1 := by
            rw [hmdef]
            exact Nat.find_min' hex hltm
          omega
        have hb90 : 90 ≤ b := by
          rw [hm1'] at hle
          rw [hθ2] at hle
          push_cast at hle
          linarith
        have hbeq : b = 90 := by linarith
        have hmem90 : θ * ((1 : ℕ) : ℝ) ∈ s := by
          have he : θ * ((1 : ℕ) : ℝ) = b := by rw [hθ2, hbeq]; norm_num
          rwa [he]
        exact hcase 1 (by norm_num) hmem90
      · -- n = 3
        have hθ3 : θ = 60 := by rw [hθ]; norm_num
        have hceq : c = 60 := by rw [hθ3] at hcθ; linarith
        have hmem60 : θ * ((1 : ℕ) : ℝ) ∈ s := by
          have he : θ * ((1 : ℕ) : ℝ) = c := by rw [hθ3, hceq]; norm_num
          rwa [he]
        exact hcase 1 (by norm_num) hmem60
    -- build the cut
    have hxβ : θ * (m : ℝ) > a := hm_spec
    have hγx : b < 180 - θ * (m : ℝ) := by linarith
    have hcut : IsCut s {a, 180 - θ * (m : ℝ), θ * (m : ℝ) - a}
        {b, θ * (m : ℝ), 180 - θ * (m : ℝ) - b} := by
      refine ⟨c, a, b, 180 - θ * (m : ℝ), ?_, hγx, ?_, ?_, ?_⟩
      · rw [hs]
        change ({a} : Multiset ℝ) + {b} + {c} = {c} + {a} + {b}
        ac_rfl
      · linarith
      · rw [show 180 - a - (180 - θ * (m : ℝ)) = θ * (m : ℝ) - a from by ring]
      · rw [show 180 - (180 - θ * (m : ℝ)) = θ * (m : ℝ) from by ring]
    have hcastnm : ((n - m : ℕ) : ℝ) = (n : ℝ) - (m : ℝ) := by
      rw [Nat.cast_sub (by omega : m ≤ n)]
    have hLwin : MulanWins θ {a, 180 - θ * (m : ℝ), θ * (m : ℝ) - a} := by
      refine wins_of_mul_mem θ hθ0 (n - m) (by omega) _ (isTriangle_left_of_cut htri hcut) ?_ ?_
      · have he : θ * ((n - m : ℕ) : ℝ) = 180 - θ * (m : ℝ) := by
          rw [hcastnm, hθ]
          field_simp
        rw [he]
        have hpos : 0 < θ * (m : ℝ) := by
          have hmpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm1
          positivity
        linarith
      · have he : θ * ((n - m : ℕ) : ℝ) = 180 - θ * (m : ℝ) := by
          rw [hcastnm, hθ]
          field_simp
        rw [he]
        simp
    have hRwin : MulanWins θ {b, θ * (m : ℝ), 180 - θ * (m : ℝ) - b} := by
      refine wins_of_mul_mem θ hθ0 m hm1 _ (isTriangle_right_of_cut htri hcut) ?_ ?_
      · linarith
      · simp
    exact MulanWins.move hcut hLwin hRwin

/-! ### The main theorem -/

/-- **Main theorem.** For `0 < θ < 180`, Mulan can guarantee her victory in finitely
many steps, no matter how Shan-Yu plays, if and only if `θ = 180 / n` for some
integer `n ≥ 2`. -/
theorem main_theorem (θ : ℝ) (hθ0 : 0 < θ) (hθ180 : θ < 180) :
    MulanCanGuarantee θ ↔ ∃ n : ℕ, 2 ≤ n ∧ θ = 180 / n := by
  constructor
  · intro hcan
    by_contra hcon
    push_neg at hcon
    have htri : IsTriangle ({60, 60, 60} : Multiset ℝ) := by
      refine ⟨by simp, ?_, ?_⟩
      · intro y hy
        simp at hy
        linarith
      · have hsum : ({60, 60, 60} : Multiset ℝ).sum = 60 + (60 + 60) := by simp
        rw [hsum]
        norm_num
    have hno : NoMul θ {60, 60, 60} := by
      intro y hy hyi
      simp at hy
      subst hy
      obtain ⟨k, hk⟩ := hyi
      -- `60 = k θ`
      have hk0 : 0 < k := by
        rcases lt_trichotomy k 0 with h | h | h
        · have h' : (k : ℝ) < 0 := by exact_mod_cast h
          have : (k : ℝ) * θ < 0 := by nlinarith
          linarith [hk]
        · subst h
          simp at hk
        · exact h
      have hk2 : (2 : ℤ) ≤ 3 * k := by linarith
      have hcast : (((3 * k).toNat : ℕ) : ℝ) = (3 : ℝ) * (k : ℝ) := by
        have h1 : (((3 * k).toNat : ℤ) : ℝ) = (((3 * k : ℤ)) : ℝ) := by
          rw [Int.toNat_of_nonneg (by linarith : (0 : ℤ) ≤ 3 * k)]
        push_cast at h1 ⊢
        linarith
      refine hcon (3 * k).toNat ?_ ?_
      · have h2 : (2 : ℤ) ≤ ((3 * k).toNat : ℤ) := by
          rwa [Int.toNat_of_nonneg (by linarith : (0 : ℤ) ≤ 3 * k)]
        exact_mod_cast h2
      · rw [hcast]
        have hkne : (3 : ℝ) * (k : ℝ) ≠ 0 := by
          have : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk0
          positivity
        field_simp
        linarith [hk]
    exact wins_imp_not_noMul hθ0 hθ180 hcon _ (hcan _ htri) htri hno
  · rintro ⟨n, hn, hθ⟩
    exact wins_of_triangle θ hθ0 hn hθ

end Submission
