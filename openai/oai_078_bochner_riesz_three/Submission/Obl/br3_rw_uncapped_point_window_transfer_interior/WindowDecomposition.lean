/-
Adapted from this LOT tree, o164, integrated origin/x0774 commit 6b0cf09c5e847b2040d26728e5280abfa0753319.
Source: Submission/Obl/br3_rw_uncapped_point_window_transfer/WindowDecomposition.lean.
This includes x0608's strict-interior proof and the peer helpers it imports.
Existing attribution comments are retained; only the local module and namespace
prefixes are changed for o207.
-/
import Submission.Obl.br3_rw_uncapped_point_window_transfer_interior.LinearWindows
import Submission.Obl.br3_rw_uncapped_point_window_transfer_interior.SuperlinearPartition

set_option autoImplicit false

namespace Submission.Obl.br3_rw_uncapped_point_window_transfer_interior.ProfileSelection

theorem chordSlope_shift (f : ℕ → ℝ) (o a b : ℕ) :
    chordSlope (fun j => f (o + j)) a b = chordSlope f (o + a) (o + b) := by
  dsimp [chordSlope]
  push_cast
  congr 1
  ring

theorem ChordControlled.shift {f : ℕ → ℝ} {ε : ℝ} {o a b : ℕ}
    (h : ChordControlled (fun j => f (o + j)) ε a b) :
    ChordControlled f ε (o + a) (o + b) := by
  intro j haj hjb
  have hoj : o ≤ j := by omega
  have hh := h (j - o) (by omega) (by omega)
  dsimp only at hh
  rw [Nat.add_sub_of_le hoj, chordSlope_shift, Nat.cast_sub hoj] at hh
  simpa only [Nat.cast_add, sub_add_eq_sub_sub, add_sub_cancel_left] using hh

/-- A finite decomposition into a short discarded prefix, one long controlled
window, and two bounded superlinear complements. Every constant precedes the
profile and its depth. This is a profile statement, with no incidence estimate. -/
theorem exists_window_decomposition_fixed_length {M c d εB : ℝ}
    (hM : 0 < M) (hcd : c < d) (hdM : d ≤ M)
    (hεB : 0 < εB) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ ∃ n₀ : ℕ,
      ∀ εR ω : ℝ, 0 < εR → 0 < ω → ω ≤ 1 / 2 →
      ∃ η : ℝ, 0 < η ∧ ∃ K : ℕ, 0 < K ∧
      ∀ n : ℕ, n₀ ≤ n → 0 < n → ∀ (f : ℕ → ℝ) (E : ℝ),
        (∀ i j : ℕ, i ≤ j → j ≤ n → |f j - f i| ≤ M * ((j : ℝ) - i)) →
        (∀ j : ℕ, j ≤ n → d * j - E ≤ f j - f 0) → E ≤ η * n →
        ∃ o a b : ℕ, o ≤ a ∧ a < b ∧ b ≤ n ∧ (o : ℝ) ≤ ω * n ∧
          δ * n ≤ (b : ℝ) - a ∧ c ≤ chordSlope f a b ∧ chordSlope f a b ≤ M ∧
          ChordControlled f εB a b ∧
          Nonempty (SuperlinearPartition f o a K c εR) ∧
          Nonempty (SuperlinearPartition f b n K c εR) := by
  classical
  let Δ : ℝ := (d - c) / 2
  have hgap : 0 < d - c := sub_pos.mpr hcd
  have hΔ : 0 < Δ := by dsimp [Δ]; positivity
  obtain ⟨δ₀, hδ₀, hδ₀1, nSel, hselect⟩ :=
    exists_forward_minimum_linear_window (c := c) hM (hcd.trans_le hdM) hΔ hεB
  refine ⟨δ₀ / 2, by positivity, by linarith, 2 * nSel, ?_⟩
  intro εR ω hεR hω hωhalf
  let η : ℝ := min ((d - c) / 2) ((d - c) * ω)
  have hη : 0 < η := lt_min (by positivity) (mul_pos hgap hω)
  have hηhalf : η ≤ (d - c) / 2 := min_le_left _ _
  have hηω : η ≤ (d - c) * ω := min_le_right _ _
  obtain ⟨K, hK, hpart⟩ := exists_superlinear_partition c M εR hεR
  refine ⟨η, hη, K, hK, ?_⟩
  intro n hnn hn f E hf hprefix hE
  let o := tiltedMinimizer f 0 n (Nat.zero_le n) c
  have hon : o ≤ n := (tiltedMinimizer_bounds f 0 n (Nat.zero_le n) c).2
  have homin (j : ℕ) (hjn : j ≤ n) : f o - c * o ≤ f j - c * j :=
    tiltedMinimizer_min f 0 n (Nat.zero_le n) c (Nat.zero_le j) hjn
  have hof0 : f o - f 0 ≤ c * o := by
    have hh := homin 0 (Nat.zero_le n)
    simp only [Nat.cast_zero, mul_zero, sub_zero] at hh
    linarith only [hh]
  have hocost : (d - c) * o ≤ E := by linarith only [hof0, hprefix o hon]
  have how : (o : ℝ) ≤ ω * n := by
    apply (mul_le_mul_iff_right₀ hgap).mp
    have hh := mul_le_mul_of_nonneg_right hηω (Nat.cast_nonneg (α := ℝ) n)
    nlinarith only [hocost, hE, hh]
  have hohalf : (o : ℝ) ≤ (n : ℝ) / 2 := by
    have hh := mul_le_mul_of_nonneg_right hωhalf (Nat.cast_nonneg (α := ℝ) n)
    linarith only [how, hh]
  have hL : 0 < n - o := by
    have hnr : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have : (o : ℝ) < n := by linarith only [hohalf, hnr]
    have : o < n := Nat.cast_lt.mp this
    omega
  have hLsel : nSel ≤ n - o := by
    have hn' : (2 : ℝ) * nSel ≤ n := by exact_mod_cast hnn
    have hsub : ((n - o : ℕ) : ℝ) = n - o := Nat.cast_sub hon
    have : (nSel : ℝ) ≤ (n - o : ℕ) := by linarith only [hn', hohalf, hsub]
    exact_mod_cast this
  let F : ℕ → ℝ := fun j => f (o + j)
  have hFLip : ∀ i j : ℕ, i ≤ j → j ≤ n - o →
      |F j - F i| ≤ M * ((j : ℝ) - i) := by
    intro i j hij hjL
    have hh := hf (o + i) (o + j) (by omega) (by omega)
    simpa only [Nat.cast_add, add_sub_add_left_eq_sub] using hh
  have hFtotal : (c + Δ) * (n - o : ℕ) - 0 ≤ F (n - o) - F 0 := by
    have hh := mul_le_mul_of_nonneg_right hηhalf (Nat.cast_nonneg (α := ℝ) n)
    dsimp [F]
    rw [Nat.add_sub_of_le hon, Nat.cast_sub hon]
    dsimp [Δ]
    nlinarith only [hprefix n le_rfl, hof0, hE, hh, mul_nonneg hgap.le (Nat.cast_nonneg (α := ℝ) o)]
  obtain ⟨a₀, b₀, hab₀, hbL, hlength, hslope, hupper, hlinear, hafuture, hbfuture⟩ :=
    hselect (n - o) hLsel hL F 0 hFLip hFtotal (by positivity)
  let a := o + a₀
  let b := o + b₀
  have hoa : o ≤ a := Nat.le_add_right _ _
  have hab : a < b := by dsimp [a, b]; omega
  have hbn : b ≤ n := by dsimp [b]; omega
  have hlength' : δ₀ / 2 * n ≤ (b : ℝ) - a := by
    have hh := mul_le_mul_of_nonneg_left hohalf hδ₀.le
    rw [Nat.cast_sub hon] at hlength
    dsimp [a, b]
    push_cast
    nlinarith only [hlength, hh]
  have hslope' : chordSlope F a₀ b₀ = chordSlope f a b := chordSlope_shift f o a₀ b₀
  have hfuture (j : ℕ) (hbj : b ≤ j) (hjn : j ≤ n) :
      c * ((j : ℝ) - b) ≤ f j - f b := by
    have hoj : o ≤ j := hoa.trans (hab.le.trans hbj)
    have hh := hbfuture (j - o) (by dsimp [b] at hbj; omega) (by omega)
    dsimp [F] at hh
    rw [Nat.add_sub_of_le hoj, Nat.cast_sub hoj] at hh
    dsimp [b]
    push_cast
    simpa only [sub_add_eq_sub_sub] using hh
  have hstart (j : ℕ) (_hoj : o ≤ j) (hjn : j ≤ n) :
      c * ((j : ℝ) - o) ≤ f j - f o := by linarith only [homin j hjn]
  refine ⟨o, a, b, hoa, hab, hbn, how, hlength', ?_, ?_, ?_, ?_, ?_⟩
  · rwa [← hslope']
  · rwa [← hslope']
  · exact hlinear.shift
  · apply hpart f o a hoa
    · exact fun j hoj hja => hstart j hoj (hja.trans (hab.le.trans hbn))
    · exact fun i j _ hij hja => (le_abs_self _).trans (hf i j hij (hja.trans (hab.le.trans hbn)))
  · apply hpart f b n hbn
    · exact hfuture
    · exact fun i j _ hij hjn => (le_abs_self _).trans (hf i j hij hjn)

/-- Specialization when all loss parameters have already been chosen. -/
theorem exists_window_decomposition {M c d εB εR ω : ℝ}
    (hM : 0 < M) (hcd : c < d) (hdM : d ≤ M)
    (hεB : 0 < εB) (hεR : 0 < εR) (hω : 0 < ω) (hωhalf : ω ≤ 1 / 2) :
    ∃ η δ : ℝ, 0 < η ∧ 0 < δ ∧ δ ≤ 1 ∧ ∃ K n₀ : ℕ, 0 < K ∧
      ∀ n : ℕ, n₀ ≤ n → 0 < n → ∀ (f : ℕ → ℝ) (E : ℝ),
        (∀ i j : ℕ, i ≤ j → j ≤ n → |f j - f i| ≤ M * ((j : ℝ) - i)) →
        (∀ j : ℕ, j ≤ n → d * j - E ≤ f j - f 0) → E ≤ η * n →
        ∃ o a b : ℕ, o ≤ a ∧ a < b ∧ b ≤ n ∧ (o : ℝ) ≤ ω * n ∧
          δ * n ≤ (b : ℝ) - a ∧ c ≤ chordSlope f a b ∧ chordSlope f a b ≤ M ∧
          ChordControlled f εB a b ∧
          Nonempty (SuperlinearPartition f o a K c εR) ∧
          Nonempty (SuperlinearPartition f b n K c εR) := by
  obtain ⟨δ, hδ, hδ1, n₀, hfixed⟩ := exists_window_decomposition_fixed_length hM hcd hdM hεB
  obtain ⟨η, hη, K, hK, hdecomp⟩ := hfixed εR ω hεR hω hωhalf
  exact ⟨η, δ, hη, hδ, hδ1, K, n₀, hK, hdecomp⟩

end Submission.Obl.br3_rw_uncapped_point_window_transfer_interior.ProfileSelection
