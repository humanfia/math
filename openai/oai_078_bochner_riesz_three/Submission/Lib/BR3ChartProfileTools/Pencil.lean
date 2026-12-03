/-
Adapted from: here:o141
Own x0512 proof, commit39ddbe61,
Submission/Obl/br3_rw_ahlfors_two_scale_gain/PencilTailShift.lean.
Only the namespace is changed; accepted prerequisites remain imports.
-/
import Mathlib

/-!
# Moving an original pencil cut to a good conditional tail

Own code by o141/x0512. The minimum is taken among ORIGINAL integer
levels on the SAME final horizon. Its displacement is charged by the
actual pencil excess at the prescribed starting cut. No concavity,
positive conditional slope, or changed horizon is assumed implicitly.
-/
set_option autoImplicit false
namespace Submission.Lib.BR3ChartProfileTools.Pencil

open Finset

/-- A small forward displacement finds a tail of slope s-epsilon.
The exact original pencil excess pays the entire displacement. -/
theorem exists_tail_shift (f : ℕ → ℝ) {c n : ℕ} {s ε E : ℝ}
    (hcn : c ≤ n) (_hε : 0 < ε)
    (hbase : ∀ j ≤ n, s * j - E ≤ f j - f 0) :
    ∃ k : ℕ, c ≤ k ∧ k ≤ n ∧
      ε * ((k : ℝ) - c) ≤ f c - f 0 - s * c + E ∧
      ∀ j : ℕ, k ≤ j → j ≤ n → (s - ε) * ((j : ℝ) - k) ≤ f j - f k := by
  let S := Icc c n
  have hS : S.Nonempty := ⟨c, mem_Icc.mpr ⟨le_rfl, hcn⟩⟩
  let φ := fun j : ℕ => f j - (s - ε) * j
  obtain ⟨k, hk, hval⟩ := exists_mem_eq_inf' hS φ
  have hk' := mem_Icc.mp hk
  have hmin (j : ℕ) (hj : j ∈ S) : φ k ≤ φ j := by
    rw [← hval]
    exact inf'_le φ hj
  have hc : c ∈ S := mem_Icc.mpr ⟨le_rfl, hcn⟩
  refine ⟨k, hk'.1, hk'.2, ?_, ?_⟩
  · have hh := hmin c hc
    have hlow := hbase k hk'.2
    dsimp only [φ] at hh
    nlinarith only [hh, hlow]
  · intro j hkj hjn
    have hh := hmin j (mem_Icc.mpr ⟨hk'.1.trans hkj, hjn⟩)
    dsimp only [φ] at hh
    nlinarith only [hh]

/-- Moving the pencil cut loses only the displayed Lipschitz charge in
an independent point-excess profile. -/
theorem exists_tail_shift_with_excess (f g : ℕ → ℝ) {c n : ℕ} {s ε E K θ : ℝ}
    (hcn : c ≤ n) (hε : 0 < ε) (hK : 0 ≤ K)
    (hbase : ∀ j ≤ n, s * j - E ≤ f j - f 0)
    (hexcess : θ ≤ g c)
    (hlip : ∀ k : ℕ, c ≤ k → k ≤ n → |g k - g c| ≤ K * ((k : ℝ) - c)) :
    ∃ k : ℕ, c ≤ k ∧ k ≤ n ∧
      ε * ((k : ℝ) - c) ≤ f c - f 0 - s * c + E ∧
      ε * θ - K * (f c - f 0 - s * c + E) ≤ ε * g k ∧
      ∀ j : ℕ, k ≤ j → j ≤ n → (s - ε) * ((j : ℝ) - k) ≤ f j - f k := by
  obtain ⟨k, hck, hkn, hshift, htail⟩ := exists_tail_shift f hcn hε hbase
  refine ⟨k, hck, hkn, hshift, ?_, htail⟩
  have hg : g c - g k ≤ K * ((k : ℝ) - c) := by
    have hh := (abs_le.mp (hlip k hck hkn)).1
    linarith only [hh]
  have h1 := mul_le_mul_of_nonneg_left hg hε.le
  have h2 := mul_le_mul_of_nonneg_left hshift hK
  have h3 := mul_le_mul_of_nonneg_left hexcess hε.le
  nlinarith only [h1, h2, h3]

/-- If the pencil charge is small compared with a known point excess,
a genuine interior original cut keeps half that excess and has a good
conditional pencil on its entire remaining horizon. -/
theorem exists_interior_good_tail (f g : ℕ → ℝ) {c n : ℕ} {s ε E K θ : ℝ}
    (hc : 0 < c) (hcn : c ≤ n) (hε : 0 < ε) (hεs : ε < s) (hK : 0 ≤ K) (hθ : 0 < θ)
    (hbase : ∀ j ≤ n, s * j - E ≤ f j - f 0)
    (hexcess : θ ≤ g c) (hend : g n ≤ θ / 4)
    (hlip : ∀ k : ℕ, c ≤ k → k ≤ n → |g k - g c| ≤ K * ((k : ℝ) - c))
    (hcharge : K * (f c - f 0 - s * c + E) ≤ ε * θ / 2) :
    ∃ k : ℕ, 0 < k ∧ c ≤ k ∧ k < n ∧ θ / 2 ≤ g k ∧
      ε * ((k : ℝ) - c) ≤ f c - f 0 - s * c + E ∧ 0 < s - ε ∧
      ∀ j : ℕ, k ≤ j → j ≤ n → (s - ε) * ((j : ℝ) - k) ≤ f j - f k := by
  obtain ⟨k, hck, hkn, hshift, hg, htail⟩ :=
    exists_tail_shift_with_excess f g hcn hε hK hbase hexcess hlip
  have hg' : θ / 2 ≤ g k := by nlinarith only [hg, hcharge, hε]
  have hlt : k < n := by
    by_contra hh
    have hkeq : k = n := le_antisymm hkn (le_of_not_gt hh)
    rw [hkeq] at hg'
    linarith only [hg', hend, hθ]
  exact ⟨k, hc.trans_le hck, hck, hlt, hg', hshift, sub_pos.mpr hεs, htail⟩

end Submission.Lib.BR3ChartProfileTools.Pencil
