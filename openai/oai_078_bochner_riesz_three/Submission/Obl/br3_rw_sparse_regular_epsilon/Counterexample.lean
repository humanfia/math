/-
Adapted from this LOT tree, obligation o029, session x0108, commit
f241420603c90e70305b6166bd9d96f520afb59b (short id f241420), file
Submission/Obl/br3_abc_heavy_fibers_of_inverse_projection/Counterexample.lean.
The construction was posted by x0108 on o019 at 2026-10-20T12:33Z.
Only the namespace is changed; no external source is used.
-/
import Mathlib
import ChallengeDeps
set_option linter.unusedVariables false

/-!
The negation of o019 (the parent). The same file, with namespace `LotRefute` and the theorem
named `LotRefute.refutation`, is the Lean file of `lot refute o019`.

Counterexample to `Submission.br3_abc_graph_expansion` (o019).

Parameters `(a, b, g, k) = (3/4, 1/2, 1/3, 1/3)`. For `M = 2^m` and `δ = M⁻⁴`:
* `A = {(i M² + j) δ : i < M², j < M}`, so `#A = M³ = δ^(-a)`;
* `B = C = {(i M³ + j) δ : i < M, j < M}`, so `#B = M² = δ^(-b)`, and
  `#(B ∩ [x-r, x+r]) ≤ 4 r^(1/3) #B` for `δ ≤ r ≤ 1`.
For every `c ∈ C` and `(x, y) ∈ A × B`,
`(x + c y)/δ = (i₁ + i i₂) M² + R` with `0 ≤ R < 3M`, so `⌊(x + c y)/δ⌋` takes at most
`2M² · 3M = 6 #A` values, while the statement asks for `δ^(-e) #A` of them.
-/

namespace Submission.Obl.br3_rw_sparse_regular_epsilon.Counterexample

open Finset

/-- An `L`-separated finite set inside an interval of length `ℓ` has at most `ℓ/L + 1`
points. -/
lemma card_le_of_sep (S : Finset ℝ) (lo ℓ L : ℝ) (hL : 0 < L) (hℓ : 0 ≤ ℓ)
    (hS : ∀ p ∈ S, lo ≤ p ∧ p ≤ lo + ℓ)
    (hsep : ∀ p ∈ S, ∀ q ∈ S, p ≠ q → L ≤ |p - q|) :
    (S.card : ℝ) ≤ ℓ / L + 1 := by
  have h1 : S.card ≤ (range (⌊ℓ / L⌋₊ + 1)).card := by
    apply Finset.card_le_card_of_injOn (fun p => ⌊(p - lo) / L⌋₊)
    · intro p hp
      have hp' := hS p hp
      have hle : ⌊(p - lo) / L⌋₊ ≤ ⌊ℓ / L⌋₊ :=
        Nat.floor_mono (div_le_div_of_nonneg_right (by linarith) hL.le)
      simp only [coe_range, Set.mem_Iio]
      omega
    · intro p hp q hq hpq
      by_contra hne
      have h := hsep p hp q hq hne
      have hp' := hS (p) hp
      have hq' := hS q hq
      simp only at hpq
      have a1 := Nat.floor_le (show 0 ≤ (p - lo) / L from div_nonneg (by linarith) hL.le)
      have a2 := Nat.lt_floor_add_one ((p - lo) / L)
      have b1 := Nat.floor_le (show 0 ≤ (q - lo) / L from div_nonneg (by linarith) hL.le)
      have b2 := Nat.lt_floor_add_one ((q - lo) / L)
      rw [hpq] at a1 a2
      have e1 : (p - lo) / L - (q - lo) / L = (p - q) / L := by ring
      have c1 : (p - q) / L < 1 := by linarith
      have c2 : -1 < (p - q) / L := by linarith
      rw [div_lt_one hL] at c1
      rw [lt_div_iff₀ hL] at c2
      have : |p - q| < L := by rw [abs_lt]; constructor <;> linarith
      linarith
  have h2 : ((⌊ℓ / L⌋₊ + 1 : ℕ) : ℝ) ≤ ℓ / L + 1 := by
    push_cast
    have := Nat.floor_le (show 0 ≤ ℓ / L from div_nonneg hℓ hL.le)
    linarith
  calc (S.card : ℝ) ≤ ((range (⌊ℓ / L⌋₊ + 1)).card : ℝ) := by exact_mod_cast h1
    _ = ((⌊ℓ / L⌋₊ + 1 : ℕ) : ℝ) := by rw [card_range]
    _ ≤ ℓ / L + 1 := h2

/-- The integer coordinates of `A` (in units of `δ = M⁻⁴`). -/
def Anat (M : ℕ) : Finset ℕ := ((range (M ^ 2)) ×ˢ (range M)).image (fun p => p.1 * M ^ 2 + p.2)

/-- The integer coordinates of `B = C` (in units of `δ = M⁻⁴`). -/
def Bnat (M : ℕ) : Finset ℕ := ((range M) ×ˢ (range M)).image (fun p => p.1 * M ^ 3 + p.2)

/-- Scaling by `δ = M⁻⁴`. -/
noncomputable def toR (M : ℕ) (S : Finset ℕ) : Finset ℝ :=
  S.image (fun n : ℕ => (n : ℝ) / (M : ℝ) ^ 4)

lemma mem_toR {M : ℕ} {S : Finset ℕ} {x : ℝ} :
    x ∈ toR M S ↔ ∃ n ∈ S, (n : ℝ) / (M : ℝ) ^ 4 = x := by
  simp [toR]

lemma mem_Anat {M n : ℕ} : n ∈ Anat M ↔ ∃ i < M ^ 2, ∃ j < M, i * M ^ 2 + j = n := by
  simp [Anat, and_assoc]

lemma mem_Bnat {M n : ℕ} : n ∈ Bnat M ↔ ∃ i < M, ∃ j < M, i * M ^ 3 + j = n := by
  simp [Bnat, and_assoc]

lemma pair_inj {K L : ℕ} (hLK : L ≤ K) {i i' j j' : ℕ} (hj : j < L) (hj' : j' < L)
    (h : i * K + j = i' * K + j') : i = i' ∧ j = j' := by
  have hK : 0 < K := by omega
  have h1 : (K * i + j) / K = (K * i' + j') / K := by rw [mul_comm K i, mul_comm K i', h]
  rw [Nat.mul_add_div hK, Nat.mul_add_div hK, Nat.div_eq_of_lt (by omega),
    Nat.div_eq_of_lt (by omega)] at h1
  simp only [add_zero] at h1
  subst h1
  constructor
  · rfl
  · omega

lemma card_Anat {M : ℕ} (hM : 1 ≤ M) : (Anat M).card = M ^ 3 := by
  unfold Anat
  rw [card_image_of_injOn, card_product, card_range, card_range]
  · ring
  · rintro ⟨i, j⟩ hij ⟨i', j'⟩ hij' h
    simp only [coe_product, coe_range, Set.mem_prod, Set.mem_Iio] at hij hij'
    simp only at h
    have hle : M ≤ M ^ 2 := by nlinarith
    obtain ⟨h1, h2⟩ := pair_inj hle hij.2 hij'.2 h
    rw [h1, h2]

lemma card_Bnat {M : ℕ} (hM : 1 ≤ M) : (Bnat M).card = M ^ 2 := by
  unfold Bnat
  rw [card_image_of_injOn, card_product, card_range]
  · ring
  · rintro ⟨i, j⟩ hij ⟨i', j'⟩ hij' h
    simp only [coe_product, coe_range, Set.mem_prod, Set.mem_Iio] at hij hij'
    simp only at h
    have hle : M ≤ M ^ 3 := by
      calc M = M * 1 * 1 := by ring
        _ ≤ M * M * M := by gcongr
        _ = M ^ 3 := by ring
    obtain ⟨h1, h2⟩ := pair_inj hle hij.2 hij'.2 h
    rw [h1, h2]

lemma card_toR {M : ℕ} (hM : 1 ≤ M) (S : Finset ℕ) : (toR M S).card = S.card := by
  unfold toR
  apply card_image_of_injOn
  intro n _ n' _ h
  have hM' : (0 : ℝ) < (M : ℝ) ^ 4 := by positivity
  simp only at h
  rw [div_left_inj' hM'.ne'] at h
  exact_mod_cast h

lemma Anat_lt {M n : ℕ} (hM : 1 ≤ M) (hn : n ∈ Anat M) : n < M ^ 4 := by
  obtain ⟨i, hi, j, hj, rfl⟩ := mem_Anat.mp hn
  have : i + 1 ≤ M ^ 2 := hi
  calc i * M ^ 2 + j < i * M ^ 2 + M ^ 2 := by
        have : M ≤ M ^ 2 := by nlinarith
        omega
    _ = (i + 1) * M ^ 2 := by ring
    _ ≤ M ^ 2 * M ^ 2 := by gcongr
    _ = M ^ 4 := by ring

lemma Bnat_lt {M n : ℕ} (hM : 1 ≤ M) (hn : n ∈ Bnat M) : n < M ^ 4 := by
  obtain ⟨i, hi, j, hj, rfl⟩ := mem_Bnat.mp hn
  have : i + 1 ≤ M := hi
  have h3 : M ≤ M ^ 3 := by
    calc M = M * 1 * 1 := by ring
      _ ≤ M * M * M := by gcongr
      _ = M ^ 3 := by ring
  calc i * M ^ 3 + j < i * M ^ 3 + M ^ 3 := by omega
    _ = (i + 1) * M ^ 3 := by ring
    _ ≤ M * M ^ 3 := by gcongr
    _ = M ^ 4 := by ring

lemma toR_Icc {M : ℕ} (hM : 1 ≤ M) {S : Finset ℕ} (hS : ∀ n ∈ S, n < M ^ 4) :
    ∀ x ∈ toR M S, x ∈ Set.Icc (0 : ℝ) 1 := by
  intro x hx
  obtain ⟨n, hn, rfl⟩ := mem_toR.mp hx
  have hM' : (0 : ℝ) < (M : ℝ) ^ 4 := by positivity
  have hlt : (n : ℝ) < (M : ℝ) ^ 4 := by exact_mod_cast hS n hn
  constructor
  · positivity
  · rw [div_le_one hM']; exact hlt.le

lemma toR_sep {M : ℕ} (hM : 1 ≤ M) (S : Finset ℕ) :
    ∀ x ∈ toR M S, ∀ y ∈ toR M S, x ≠ y → ((M : ℝ) ^ 4)⁻¹ ≤ |x - y| := by
  intro x hx y hy hxy
  obtain ⟨n, hn, rfl⟩ := mem_toR.mp hx
  obtain ⟨n', hn', rfl⟩ := mem_toR.mp hy
  have hM' : (0 : ℝ) < (M : ℝ) ^ 4 := by positivity
  have hne : n ≠ n' := by rintro rfl; exact hxy rfl
  have h1 : (1 : ℝ) ≤ |(n : ℝ) - n'| := by
    rcases lt_or_gt_of_ne hne with h | h
    · have : (n : ℝ) + 1 ≤ n' := by exact_mod_cast h
      rw [abs_sub_comm, abs_of_nonneg (by linarith)]; linarith
    · have : (n' : ℝ) + 1 ≤ n := by exact_mod_cast h
      rw [abs_of_nonneg (by linarith)]; linarith
  rw [← sub_div, abs_div, abs_of_pos hM', inv_eq_one_div]
  exact div_le_div_of_nonneg_right h1 hM'.le


/-- `B = C` obeys the `1/3`-ball bound with constant `4`. -/
lemma frostman_B {M : ℕ} (hM : 2 ≤ M) (x r : ℝ) (hr1 : ((M : ℝ) ^ 4)⁻¹ ≤ r) (hr2 : r ≤ 1) :
    (((toR M (Bnat M)).filter (fun y => |y - x| ≤ r)).card : ℝ) ≤
      4 * r ^ (1 / 3 : ℝ) * (M : ℝ) ^ 2 := by
  set S := (toR M (Bnat M)).filter (fun y => |y - x| ≤ r) with hSdef
  have hM1 : 1 ≤ M := by omega
  have hMpos : (0 : ℝ) < M := by positivity
  have hMR : (2 : ℝ) ≤ M := by exact_mod_cast hM
  have hM4 : (0 : ℝ) < (M : ℝ) ^ 4 := by positivity
  have hδpos : (0 : ℝ) < ((M : ℝ) ^ 4)⁻¹ := by positivity
  have hr0 : 0 < r := lt_of_lt_of_le hδpos hr1
  -- bound 1: a `δ`-separated set in an interval of length `2r`
  have b1 : (S.card : ℝ) ≤ 2 * r / ((M : ℝ) ^ 4)⁻¹ + 1 := by
    apply card_le_of_sep S (x - r) (2 * r) _ hδpos (by linarith)
    · intro p hp
      rw [hSdef, mem_filter] at hp
      have := abs_le.mp hp.2
      constructor <;> linarith
    · intro p hp q hq hpq
      rw [hSdef, mem_filter] at hp hq
      exact toR_sep hM1 _ p hp.1 q hq.1 hpq
  -- bound 2: the blocks meeting the interval
  set I := (range M).filter
    (fun i : ℕ => x - r - 1 / (M : ℝ) ^ 3 ≤ (i : ℝ) / M ∧ (i : ℝ) / M ≤ x + r) with hIdef
  have hval : ∀ i j : ℕ, ((i * M ^ 3 + j : ℕ) : ℝ) / (M : ℝ) ^ 4
      = (i : ℝ) / M + (j : ℝ) / (M : ℝ) ^ 4 := by
    intro i j
    push_cast
    field_simp
  have hsub : S ⊆ toR M ((I ×ˢ range M).image (fun p => p.1 * M ^ 3 + p.2)) := by
    intro y hy
    rw [hSdef, mem_filter] at hy
    obtain ⟨hyB, hyx⟩ := hy
    obtain ⟨n, hn, rfl⟩ := mem_toR.mp hyB
    obtain ⟨i, hi, j, hj, rfl⟩ := mem_Bnat.mp hn
    rw [mem_toR]
    refine ⟨i * M ^ 3 + j, ?_, rfl⟩
    rw [mem_image]
    refine ⟨(i, j), ?_, rfl⟩
    rw [hval] at hyx
    have hj0 : 0 ≤ (j : ℝ) / (M : ℝ) ^ 4 := by positivity
    have hjM : (j : ℝ) / (M : ℝ) ^ 4 ≤ 1 / (M : ℝ) ^ 3 := by
      rw [div_le_div_iff₀ hM4 (by positivity)]
      have : (j : ℝ) ≤ M := by exact_mod_cast hj.le
      have h3 : (0 : ℝ) < (M : ℝ) ^ 3 := by positivity
      calc (j : ℝ) * (M : ℝ) ^ 3 ≤ (M : ℝ) * (M : ℝ) ^ 3 := by gcongr
        _ = 1 * (M : ℝ) ^ 4 := by ring
    have hab := abs_le.mp hyx
    rw [mem_product, hIdef, mem_filter, mem_range, mem_range]
    refine ⟨⟨hi, ?_, ?_⟩, hj⟩
    · linarith [hab.1]
    · linarith [hab.2]
  have b2 : (S.card : ℝ) ≤ (I.card : ℝ) * M := by
    have h1 := card_le_card hsub
    rw [card_toR hM1] at h1
    have h2 := (card_image_le (s := I ×ˢ range M) (f := fun p => p.1 * M ^ 3 + p.2))
    rw [card_product, card_range] at h2
    exact_mod_cast h1.trans h2
  have b3 : (I.card : ℝ) ≤ (2 * r + 1 / (M : ℝ) ^ 3) / (1 / (M : ℝ)) + 1 := by
    have hinj : (I.image (fun i : ℕ => (i : ℝ) / M)).card = I.card := by
      apply card_image_of_injOn
      intro i _ i' _ h
      simp only at h
      rw [div_left_inj' hMpos.ne'] at h
      exact_mod_cast h
    rw [← hinj]
    apply card_le_of_sep _ (x - r - 1 / (M : ℝ) ^ 3) (2 * r + 1 / (M : ℝ) ^ 3) _
      (by positivity) (by positivity)
    · intro p hp
      rw [mem_image] at hp
      obtain ⟨i, hi, rfl⟩ := hp
      rw [hIdef, mem_filter] at hi
      constructor <;> linarith [hi.2.1, hi.2.2]
    · intro p hp q hq hpq
      rw [mem_image] at hp hq
      obtain ⟨i, _, rfl⟩ := hp
      obtain ⟨i', _, rfl⟩ := hq
      have hne : i ≠ i' := by rintro rfl; exact hpq rfl
      have h1 : (1 : ℝ) ≤ |(i : ℝ) - i'| := by
        rcases lt_or_gt_of_ne hne with h | h
        · have : (i : ℝ) + 1 ≤ i' := by exact_mod_cast h
          rw [abs_sub_comm, abs_of_nonneg (by linarith)]; linarith
        · have : (i' : ℝ) + 1 ≤ i := by exact_mod_cast h
          rw [abs_of_nonneg (by linarith)]; linarith
      rw [← sub_div, abs_div, abs_of_pos hMpos]
      exact div_le_div_of_nonneg_right h1 hMpos.le
  -- arithmetic, with `s = r^(1/3)`
  set s := r ^ (1 / 3 : ℝ) with hs
  have hs0 : 0 < s := Real.rpow_pos_of_pos hr0 _
  have hrs : r = s ^ 3 := by
    rw [hs, ← Real.rpow_natCast, ← Real.rpow_mul hr0.le]; norm_num
  have hs1 : s ≤ 1 := Real.rpow_le_one hr0.le hr2 (by norm_num)
  have hrM : 1 ≤ r * (M : ℝ) ^ 4 := by
    have := mul_le_mul_of_nonneg_right hr1 hM4.le
    rwa [inv_mul_cancel₀ hM4.ne'] at this
  rcases le_or_gt (s * M) 1 with hsM | hsM
  · have hsq : (s * M) ^ 2 ≤ 1 := by
      have : 0 ≤ s * M := by positivity
      nlinarith
    have k1 : r * (M : ℝ) ^ 4 = (s * (M : ℝ) ^ 2) * (s * M) ^ 2 := by rw [hrs]; ring
    have k2 : (s * (M : ℝ) ^ 2) * (s * M) ^ 2 ≤ s * (M : ℝ) ^ 2 := by
      have hp : 0 ≤ s * (M : ℝ) ^ 2 := by positivity
      nlinarith
    have : 2 * r / ((M : ℝ) ^ 4)⁻¹ + 1 = 2 * (r * (M : ℝ) ^ 4) + 1 := by
      rw [div_inv_eq_mul]; ring
    have hp : 0 ≤ s * (M : ℝ) ^ 2 := by positivity
    linarith
  · have hb : (S.card : ℝ) ≤ ((2 * r + 1 / (M : ℝ) ^ 3) / (1 / (M : ℝ)) + 1) * M :=
      b2.trans (mul_le_mul_of_nonneg_right b3 hMpos.le)
    have e1 : ((2 * r + 1 / (M : ℝ) ^ 3) / (1 / (M : ℝ)) + 1) * M
        = 2 * r * (M : ℝ) ^ 2 + 1 / M + M := by
      field_simp
    have hs2 : s ^ 2 ≤ 1 := by nlinarith
    have hr_s : r ≤ s := by
      rw [hrs]
      have : s ^ 3 = s * s ^ 2 := by ring
      rw [this]
      nlinarith
    have h1 : 1 / (M : ℝ) ≤ s * (M : ℝ) ^ 2 := by
      rw [div_le_iff₀ hMpos]
      have : (1 : ℝ) ≤ s * M := hsM.le
      have : (1 : ℝ) ≤ M := by linarith
      nlinarith
    have h2 : (M : ℝ) ≤ s * (M : ℝ) ^ 2 := by
      have : (M : ℝ) * 1 ≤ M * (s * M) := mul_le_mul_of_nonneg_left hsM.le hMpos.le
      nlinarith
    have h3 : 2 * r * (M : ℝ) ^ 2 ≤ 2 * s * (M : ℝ) ^ 2 := by
      have : (0 : ℝ) ≤ (M : ℝ) ^ 2 := by positivity
      nlinarith
    linarith

/-- For every `c ∈ C = B`, the map `p ↦ ⌊(p.1 + c p.2)/δ⌋` takes at most `6 M³ = 6 #A` values
on `A × B`. -/
lemma bins_le {M : ℕ} (hM : 2 ≤ M) {c : ℝ} (hc : c ∈ toR M (Bnat M)) :
    ((((toR M (Anat M)) ×ˢ (toR M (Bnat M))).image
      (fun p : ℝ × ℝ => ⌊(p.1 + c * p.2) / ((M : ℝ) ^ 4)⁻¹⌋)).card : ℝ) ≤ 6 * (M : ℝ) ^ 3 := by
  have hM1 : 1 ≤ M := by omega
  have hMpos : (0 : ℝ) < M := by positivity
  have hMR : (2 : ℝ) ≤ M := by exact_mod_cast hM
  set T : Finset ℤ := ((range (2 * M ^ 2)) ×ˢ (range (3 * M))).image
    (fun q => ((q.1 * M ^ 2 + q.2 : ℕ) : ℤ)) with hT
  have hsub : (((toR M (Anat M)) ×ˢ (toR M (Bnat M))).image
      (fun p : ℝ × ℝ => ⌊(p.1 + c * p.2) / ((M : ℝ) ^ 4)⁻¹⌋)) ⊆ T := by
    intro z hz
    rw [mem_image] at hz
    obtain ⟨⟨x, y⟩, hxy, rfl⟩ := hz
    rw [mem_product] at hxy
    obtain ⟨hx, hy⟩ := hxy
    obtain ⟨n₁, hn₁, rfl⟩ := mem_toR.mp hx
    obtain ⟨i₁, hi₁, j₁, hj₁, rfl⟩ := mem_Anat.mp hn₁
    obtain ⟨n₂, hn₂, rfl⟩ := mem_toR.mp hy
    obtain ⟨i₂, hi₂, j₂, hj₂, rfl⟩ := mem_Bnat.mp hn₂
    obtain ⟨n, hn, rfl⟩ := mem_toR.mp hc
    obtain ⟨i, hi, j, hj, rfl⟩ := mem_Bnat.mp hn
    set R : ℝ := (j₁ : ℝ) + ((i : ℝ) * j₂ + (j : ℝ) * i₂) / M + (j : ℝ) * j₂ / (M : ℝ) ^ 4
      with hR
    have key : (((i₁ * M ^ 2 + j₁ : ℕ) : ℝ) / (M : ℝ) ^ 4
        + ((i * M ^ 3 + j : ℕ) : ℝ) / (M : ℝ) ^ 4 * (((i₂ * M ^ 3 + j₂ : ℕ) : ℝ) / (M : ℝ) ^ 4))
        / ((M : ℝ) ^ 4)⁻¹ = ((i₁ + i * i₂ : ℕ) : ℝ) * (M : ℝ) ^ 2 + R := by
      rw [hR]
      push_cast
      field_simp
      ring
    have hR0 : 0 ≤ R := by positivity
    have hle : ∀ t : ℕ, t < M → (t : ℝ) ≤ M - 1 := by
      intro t ht
      have : t + 1 ≤ M := ht
      have : ((t + 1 : ℕ) : ℝ) ≤ M := by exact_mod_cast this
      push_cast at this
      linarith
    have a1 := hle j₁ hj₁
    have a2 := hle i hi
    have a3 := hle j hj
    have a4 := hle i₂ hi₂
    have a5 := hle j₂ hj₂
    have z1 : (0 : ℝ) ≤ i := by positivity
    have z2 : (0 : ℝ) ≤ j := by positivity
    have z3 : (0 : ℝ) ≤ i₂ := by positivity
    have z4 : (0 : ℝ) ≤ j₂ := by positivity
    have hR3 : R < 3 * M := by
      have t1 : ((i : ℝ) * j₂ + (j : ℝ) * i₂) / M ≤ 2 * (M - 1) := by
        rw [div_le_iff₀ hMpos]
        have p1 : (i : ℝ) * j₂ ≤ (M - 1) * (M - 1) := by
          apply mul_le_mul a2 a5 z4 (by linarith)
        have p2 : (j : ℝ) * i₂ ≤ (M - 1) * (M - 1) := by
          apply mul_le_mul a3 a4 z3 (by linarith)
        nlinarith
      have t2 : (j : ℝ) * j₂ / (M : ℝ) ^ 4 ≤ 1 := by
        rw [div_le_one (by positivity)]
        have p3 : (j : ℝ) * j₂ ≤ (M - 1) * (M - 1) := by
          apply mul_le_mul a3 a5 z4 (by linarith)
        nlinarith
      rw [hR]
      linarith
    rw [mem_image]
    refine ⟨(i₁ + i * i₂, ⌊R⌋₊), ?_, ?_⟩
    · rw [mem_product, mem_range, mem_range]
      constructor
      · have h1 : i * i₂ < M ^ 2 := by
          calc i * i₂ < M * M := Nat.mul_lt_mul'' hi hi₂
            _ = M ^ 2 := by ring
        omega
      · rw [Nat.floor_lt hR0]
        push_cast
        exact hR3
    · simp only
      rw [key]
      symm
      rw [Int.floor_eq_iff]
      push_cast
      constructor
      · have := Nat.floor_le hR0
        linarith
      · have := Nat.lt_floor_add_one R
        linarith
  have hcard : (T.card : ℝ) ≤ 6 * (M : ℝ) ^ 3 := by
    have h1 := (card_image_le (s := (range (2 * M ^ 2)) ×ˢ (range (3 * M)))
      (f := fun q => ((q.1 * M ^ 2 + q.2 : ℕ) : ℤ)))
    rw [card_product, card_range, card_range] at h1
    have : ((2 * M ^ 2 * (3 * M) : ℕ) : ℝ) = 6 * (M : ℝ) ^ 3 := by push_cast; ring
    rw [← this]
    exact_mod_cast h1
  have := card_le_card hsub
  calc _ ≤ (T.card : ℝ) := by exact_mod_cast this
    _ ≤ _ := hcard

/-- `δ^(-t) = M^(4t)` for `δ = M⁻⁴`. -/
lemma delta_rpow_neg {M : ℕ} (hM : 1 ≤ M) (t : ℝ) :
    (((M : ℝ) ^ 4)⁻¹) ^ (-t) = (M : ℝ) ^ (4 * t) := by
  have hMpos : (0 : ℝ) < M := by exact_mod_cast hM
  rw [Real.inv_rpow (by positivity), Real.rpow_neg (by positivity), inv_inv,
    ← Real.rpow_natCast, ← Real.rpow_mul hMpos.le]
  norm_num

end Submission.Obl.br3_rw_sparse_regular_epsilon.Counterexample

theorem Submission.Obl.br3_rw_sparse_regular_epsilon.Counterexample.not_abc_graph_expansion : ¬ (∀ a b g k : ℝ, 0 < b → b ≤ a → a < 1 → a - b < g → g ≤ 1 → 0 < k → ∃ e h D : ℝ, 0 < e ∧ 0 < h ∧ 0 < D ∧ ∀ δ : ℝ, 0 < δ → δ < D → ∀ A B C : Finset ℝ, A.Nonempty → C.Nonempty → (∀ S ∈ ({A, B, C} : Finset (Finset ℝ)), (∀ x ∈ S, x ∈ Set.Icc (0 : ℝ) 1) ∧ ∀ x ∈ S, ∀ y ∈ S, x ≠ y → δ ≤ |x - y|) → (A.card : ℝ) ≤ δ ^ (-a) → δ ^ (-b) ≤ (B.card : ℝ) → (∀ (S : Finset ℝ) (u : ℝ), (S = B ∧ u = k ∨ S = C ∧ u = g) → ∀ x r : ℝ, δ ≤ r → r ≤ 1 → ((S.filter (fun y => |y - x| ≤ r)).card : ℝ) ≤ δ ^ (-h) * r ^ u * S.card) → ∃ c ∈ C, ∀ G : Finset (ℝ × ℝ), G ⊆ A.product B → δ ^ e * A.card * B.card ≤ (G.card : ℝ) → δ ^ (-e) * A.card ≤ ((G.image (fun p => ⌊(p.1 + c * p.2) / δ⌋)).card : ℝ)) := by
  intro H
  obtain ⟨e, h, D, he, hh, hD, H'⟩ := H (3 / 4) (1 / 2) (1 / 3) (1 / 3) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  set m : ℕ := ⌈1 / e⌉₊ + ⌈1 / h⌉₊ + ⌈1 / D⌉₊ + 1 with hm
  set M : ℕ := 2 ^ m with hMdef
  have hm1 : 1 ≤ m := by omega
  have hM2 : 2 ≤ M := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) hm1
  have hM1 : 1 ≤ M := by omega
  have hMpos : (0 : ℝ) < M := by positivity
  have hM1R : (1 : ℝ) ≤ M := by exact_mod_cast hM1
  have hMcast : (M : ℝ) = (2 : ℝ) ^ (m : ℝ) := by
    rw [hMdef, Real.rpow_natCast]; push_cast; ring
  have hmM : (m : ℝ) + 1 ≤ M := by
    have : m + 1 ≤ M := Nat.lt_two_pow_self
    exact_mod_cast this
  -- `M^(4t) ≥ 16` once `m t ≥ 1`
  have hbig : ∀ t : ℝ, 0 < t → 1 ≤ (m : ℝ) * t → (16 : ℝ) ≤ (M : ℝ) ^ (4 * t) := by
    intro t ht hmt
    rw [hMcast, ← Real.rpow_mul (by norm_num)]
    calc (16 : ℝ) = (2 : ℝ) ^ (4 : ℝ) := by norm_num
      _ ≤ (2 : ℝ) ^ ((m : ℝ) * (4 * t)) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by nlinarith)
  have hme : 1 ≤ (m : ℝ) * e := by
    have h1 : 1 / e ≤ (⌈1 / e⌉₊ : ℝ) := Nat.le_ceil _
    have h2 : (⌈1 / e⌉₊ : ℝ) ≤ m := by rw [hm]; push_cast; linarith [(Nat.cast_nonneg ⌈1 / h⌉₊ : (0 : ℝ) ≤ _), (Nat.cast_nonneg ⌈1 / D⌉₊ : (0 : ℝ) ≤ _)]
    have h3 : 1 / e ≤ m := h1.trans h2
    rw [div_le_iff₀ he] at h3
    linarith
  have hmh : 1 ≤ (m : ℝ) * h := by
    have h1 : 1 / h ≤ (⌈1 / h⌉₊ : ℝ) := Nat.le_ceil _
    have h2 : (⌈1 / h⌉₊ : ℝ) ≤ m := by rw [hm]; push_cast; linarith [(Nat.cast_nonneg ⌈1 / e⌉₊ : (0 : ℝ) ≤ _), (Nat.cast_nonneg ⌈1 / D⌉₊ : (0 : ℝ) ≤ _)]
    have h3 : 1 / h ≤ m := h1.trans h2
    rw [div_le_iff₀ hh] at h3
    linarith
  have hmD : 1 / D < m := by
    have h1 : 1 / D ≤ (⌈1 / D⌉₊ : ℝ) := Nat.le_ceil _
    have h2 : (⌈1 / D⌉₊ : ℝ) < m := by rw [hm]; push_cast; linarith [(Nat.cast_nonneg ⌈1 / e⌉₊ : (0 : ℝ) ≤ _), (Nat.cast_nonneg ⌈1 / h⌉₊ : (0 : ℝ) ≤ _)]
    linarith
  set δ : ℝ := ((M : ℝ) ^ 4)⁻¹ with hδ
  have hM4 : (0 : ℝ) < (M : ℝ) ^ 4 := by positivity
  have hδpos : 0 < δ := by positivity
  have hδ1 : δ ≤ 1 := by
    rw [hδ]
    apply inv_le_one_of_one_le₀
    exact one_le_pow₀ hM1R
  have hδD : δ < D := by
    have h1 : δ ≤ 1 / (M : ℝ) := by
      rw [hδ, one_div]
      apply inv_anti₀ hMpos
      calc (M : ℝ) = (M : ℝ) ^ 1 := by ring
        _ ≤ (M : ℝ) ^ 4 := pow_le_pow_right₀ hM1R (by norm_num)
    have h2 : 1 / (M : ℝ) < D := by
      rw [div_lt_iff₀ hMpos]
      have : 1 / D < M := by linarith
      rw [div_lt_iff₀ hD] at this
      linarith
    linarith
  set A : Finset ℝ := toR M (Anat M) with hA
  set B : Finset ℝ := toR M (Bnat M) with hB
  have hAcard : (A.card : ℝ) = (M : ℝ) ^ 3 := by
    rw [hA, card_toR hM1, card_Anat hM1]; push_cast; ring
  have hBcard : (B.card : ℝ) = (M : ℝ) ^ 2 := by
    rw [hB, card_toR hM1, card_Bnat hM1]; push_cast; ring
  have hAne : A.Nonempty := by
    rw [← Finset.card_pos]
    have : (0 : ℝ) < A.card := by rw [hAcard]; positivity
    exact_mod_cast this
  have hBne : B.Nonempty := by
    rw [← Finset.card_pos]
    have : (0 : ℝ) < B.card := by rw [hBcard]; positivity
    exact_mod_cast this
  have hsets : ∀ S ∈ ({A, B, B} : Finset (Finset ℝ)),
      (∀ x ∈ S, x ∈ Set.Icc (0 : ℝ) 1) ∧ ∀ x ∈ S, ∀ y ∈ S, x ≠ y → δ ≤ |x - y| := by
    intro S hS
    simp only [Finset.mem_insert, Finset.mem_singleton] at hS
    rcases hS with rfl | rfl | rfl
    · exact ⟨toR_Icc hM1 (fun n hn => Anat_lt hM1 hn), toR_sep hM1 _⟩
    · exact ⟨toR_Icc hM1 (fun n hn => Bnat_lt hM1 hn), toR_sep hM1 _⟩
    · exact ⟨toR_Icc hM1 (fun n hn => Bnat_lt hM1 hn), toR_sep hM1 _⟩
  have hAup : (A.card : ℝ) ≤ δ ^ (-(3 / 4 : ℝ)) := by
    rw [hδ, delta_rpow_neg hM1, hAcard,
      show (4 : ℝ) * (3 / 4) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have hBlow : δ ^ (-(1 / 2 : ℝ)) ≤ (B.card : ℝ) := by
    rw [hδ, delta_rpow_neg hM1, hBcard,
      show (4 : ℝ) * (1 / 2) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have hh4 : (4 : ℝ) ≤ δ ^ (-h) := by
    rw [hδ, delta_rpow_neg hM1]
    linarith [hbig h hh hmh]
  have he16 : (16 : ℝ) ≤ δ ^ (-e) := by
    rw [hδ, delta_rpow_neg hM1]
    exact hbig e he hme
  have hfrost : ∀ (S : Finset ℝ) (u : ℝ), (S = B ∧ u = 1 / 3 ∨ S = B ∧ u = 1 / 3) →
      ∀ x r : ℝ, δ ≤ r → r ≤ 1 →
        ((S.filter (fun y => |y - x| ≤ r)).card : ℝ) ≤ δ ^ (-h) * r ^ u * S.card := by
    intro S u hSu x r hr1 hr2
    obtain ⟨rfl, rfl⟩ : S = B ∧ u = 1 / 3 := by rcases hSu with h' | h' <;> exact h'
    have hF := frostman_B hM2 x r hr1 hr2
    rw [hBcard]
    have hr0 : 0 ≤ r ^ (1 / 3 : ℝ) := Real.rpow_nonneg (le_trans hδpos.le hr1) _
    have : 4 * r ^ (1 / 3 : ℝ) * (M : ℝ) ^ 2 ≤ δ ^ (-h) * r ^ (1 / 3 : ℝ) * (M : ℝ) ^ 2 := by
      have : (0 : ℝ) ≤ r ^ (1 / 3 : ℝ) * (M : ℝ) ^ 2 := by positivity
      nlinarith
    linarith
  obtain ⟨c, hc, hG⟩ := H' δ hδpos hδD A B B hAne hBne hsets hAup hBlow hfrost
  have hdense : δ ^ e * A.card * B.card ≤ ((A.product B).card : ℝ) := by
    have hcard : ((A.product B).card : ℝ) = A.card * B.card := by
      rw [show A.product B = A ×ˢ B from rfl, Finset.card_product]; push_cast; ring
    rw [hcard]
    have hde : δ ^ e ≤ 1 := Real.rpow_le_one hδpos.le hδ1 he.le
    have : (0 : ℝ) ≤ A.card * B.card := by positivity
    nlinarith
  have hlow := hG (A.product B) (subset_refl _) hdense
  have hup := bins_le hM2 hc
  have hup' : (((A.product B).image (fun p => ⌊(p.1 + c * p.2) / δ⌋)).card : ℝ)
      ≤ 6 * (M : ℝ) ^ 3 := hup
  rw [hAcard] at hlow
  have hM3 : (0 : ℝ) < (M : ℝ) ^ 3 := by positivity
  nlinarith
