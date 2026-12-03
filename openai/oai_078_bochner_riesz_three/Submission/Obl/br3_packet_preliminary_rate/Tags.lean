import Submission.Obl.br3_packet_preliminary_rate.Interface

/-!
# Covering an enlarged oriented rectangle by rectangles of the original widths

An oriented rectangle of half-widths `c w₀, c w₁` (axes given by a linear isometry `U`)
is covered by the rectangles of half-widths `w₀, w₁` whose centers are shifted by
`U⁻¹ (2 w₀ k₀, 2 w₁ k₁)` with integers `|kᵢ| ≤ M`, `M = ⌈c⌉₊`.  The shift of a point is
found by rounding its frame coordinates.  Indices are encoded in `Fin (2 M + 1)`.
-/

namespace Submission.Obl.br3_packet_preliminary_rate.Tags

/-- The rounded index of a coordinate `x` on the grid of spacing `2 w`. -/
noncomputable def roundIdx (w x : ℝ) : ℤ := round (x / (2 * w))

theorem abs_sub_roundIdx_le {w : ℝ} (hw : 0 < w) (x : ℝ) :
    |x - 2 * w * roundIdx w x| ≤ w := by
  have h := abs_sub_round (x / (2 * w))
  have heq : x - 2 * w * roundIdx w x = 2 * w * (x / (2 * w) - round (x / (2 * w))) := by
    unfold roundIdx
    field_simp
  rw [heq, abs_mul, abs_of_pos (by positivity)]
  nlinarith

theorem abs_roundIdx_le {w x c : ℝ} (hw : 0 < w) (hx : |x| ≤ c * w) :
    |(roundIdx w x : ℝ)| ≤ c := by
  have h1 := abs_sub_roundIdx_le hw x
  have h2 : |2 * w * (roundIdx w x : ℝ)| ≤ |x| + w := by
    calc |2 * w * (roundIdx w x : ℝ)| = |x - (x - 2 * w * roundIdx w x)| := by ring_nf
      _ ≤ |x| + |x - 2 * w * roundIdx w x| := abs_sub _ _
      _ ≤ |x| + w := by linarith
  rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * w)] at h2
  have hc0 : 0 ≤ c := by
    by_contra hneg
    push Not at hneg
    nlinarith [abs_nonneg x]
  have h4 : 2 * |(roundIdx w x : ℝ)| ≤ c + 1 := by
    have : w * (2 * |(roundIdx w x : ℝ)|) ≤ w * (c + 1) := by nlinarith
    exact le_of_mul_le_mul_left this hw
  rcases (abs_nonneg (roundIdx w x : ℝ)).eq_or_lt with h0 | hpos
  · rw [← h0]; exact hc0
  · have hk1 : (1 : ℝ) ≤ |(roundIdx w x : ℝ)| := by
      have hne : (roundIdx w x) ≠ 0 := by
        intro h; rw [h] at hpos; simp at hpos
      have : (1 : ℤ) ≤ |roundIdx w x| := Int.one_le_abs hne
      exact_mod_cast this
    linarith

/-- Encoding of an integer in `[-M, M]` in `Fin (2 M + 1)`. -/
def encIdx (M : ℕ) (k : ℤ) : Fin (2 * M + 1) :=
  ⟨min (k + M).toNat (2 * M), by omega⟩

/-- Decoding of `encIdx`. -/
def decIdx (M : ℕ) (i : Fin (2 * M + 1)) : ℤ := (i : ℤ) - M

theorem decIdx_encIdx {M : ℕ} {k : ℤ} (hk : |k| ≤ M) : decIdx M (encIdx M k) = k := by
  have h := abs_le.mp hk
  unfold decIdx encIdx
  simp only
  have h1 : (k + M).toNat ≤ 2 * M := by omega
  rw [min_eq_left h1]
  omega

/-- The center `z` shifted by `U⁻¹ (a, b)`. -/
noncomputable def shiftCenter (U : E2 →ₗᵢ[ℝ] E2) (z : E2) (a b : ℝ) : E2 :=
  z + (U.toLinearIsometryEquiv rfl).symm !₂[a, b]

theorem frame_sub_shiftCenter (U : E2 →ₗᵢ[ℝ] E2) (v z : E2) (a b : ℝ) :
    U (v - shiftCenter U z a b) = U (v - z) - !₂[a, b] := by
  have h := (U.toLinearIsometryEquiv rfl).apply_symm_apply !₂[a, b]
  rw [LinearIsometry.coe_toLinearIsometryEquiv] at h
  unfold shiftCenter
  rw [show v - (z + (U.toLinearIsometryEquiv rfl).symm !₂[a, b]) =
    (v - z) - (U.toLinearIsometryEquiv rfl).symm !₂[a, b] by abel, map_sub, h]

/-- **Covering by shifted rectangles.** A point of the rectangle enlarged by `c` lies in the
rectangle of the original half-widths whose center is shifted by the rounded frame
coordinates; the rounded indices have absolute value at most `c`. -/
theorem mem_shifted_rect (U : E2 →ₗᵢ[ℝ] E2) (z v : E2) {w₀ w₁ c : ℝ}
    (hw₀ : 0 < w₀) (hw₁ : 0 < w₁)
    (h₀ : |(U (v - z)) 0| ≤ c * w₀) (h₁ : |(U (v - z)) 1| ≤ c * w₁) :
    (|(U (v - shiftCenter U z (2 * w₀ * roundIdx w₀ ((U (v - z)) 0))
        (2 * w₁ * roundIdx w₁ ((U (v - z)) 1)))) 0| ≤ w₀ ∧
      |(U (v - shiftCenter U z (2 * w₀ * roundIdx w₀ ((U (v - z)) 0))
        (2 * w₁ * roundIdx w₁ ((U (v - z)) 1)))) 1| ≤ w₁) ∧
    |(roundIdx w₀ ((U (v - z)) 0) : ℝ)| ≤ c ∧ |(roundIdx w₁ ((U (v - z)) 1) : ℝ)| ≤ c := by
  refine ⟨⟨?_, ?_⟩, abs_roundIdx_le hw₀ h₀, abs_roundIdx_le hw₁ h₁⟩
  · rw [frame_sub_shiftCenter]
    simpa using abs_sub_roundIdx_le hw₀ ((U (v - z)) 0)
  · rw [frame_sub_shiftCenter]
    simpa using abs_sub_roundIdx_le hw₁ ((U (v - z)) 1)

end Submission.Obl.br3_packet_preliminary_rate.Tags
