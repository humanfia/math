/-
Adapted from this LOT tree, obligation o134, branch x0483, commit 816af6ce246dc5efa8c94c79dbfa5a54fcc08539.
Source: Submission/Obl/br3_selected_critical_information_profile/MatchedFrames.lean.
Relocated to o210 by x0837; all earlier attributions are retained below.
-/

/-
Adapted from this LOT tree, obligation o080, branch x0559, current commit b8e8179.
Source: Submission/Obl/br3_positive_least_critical_aspect_exclusion/MatchedFrames.lean. Written in this workspace by x0559 and the authors attributed below.
Original attributions retained below; relocated to o134 by x0483.
-/

/-
Adapted from this LOT tree, obligation o040, branch x0145, commit cad7e04d0ac834b513c8aa681591e54946b0a571.
Source: Submission/Obl/br3_transport_of_cap_bounds/MatchedFrames.lean.
Relocated into o080; all previous provenance comments retained.
-/

import Submission.Obl.br3_selected_profile_affine_block_laws.ShearGrid

namespace Submission.Obl.br3_selected_profile_affine_block_laws.PhysicalProfile

/-- The exact slope-chart coordinates of Section 6. -/
def particleFrame (c R : ℝ) (V A : ℂ) : Fin 4 → ℝ :=
  ![V.re, A.re + c * V.re, V.im - R * V.re,
    A.im + c * V.im - R * (A.re + c * V.re)]

lemma particleFrame_eq_blockShear (c R : ℝ) (V A : ℂ) :
    particleFrame c R V A = blockShear c (-R) ![V.re, A.re, V.im, A.im] := by
  ext k
  fin_cases k <;> simp [particleFrame, blockShear] <;> ring

/-- Frame differences use the difference of the two time/normal labels. -/
lemma particleFrame_change (c₀ R₀ c₁ R₁ : ℝ) (V A : ℂ) :
    particleFrame c₁ R₁ V A =
      blockShear (c₁ - c₀) (R₀ - R₁) (particleFrame c₀ R₀ V A) := by
  rw [particleFrame_eq_blockShear, particleFrame_eq_blockShear]
  rw [blockShear_comp]
  congr 1 <;> ring

/-- Matched boxes have side lengths `(s, s*t, s*r, s*t*r)`. -/
def matchedDilation (s t r : ℝ) (p : Fin 4 → ℝ) : Fin 4 → ℝ :=
  ![s * p 0, (s * t) * p 1, (s * r) * p 2, (s * t * r) * p 3]

noncomputable def matchedNormalization (s t r : ℝ) (p : Fin 4 → ℝ) : Fin 4 → ℝ :=
  ![p 0 / s, p 1 / (s * t), p 2 / (s * r), p 3 / (s * t * r)]

lemma matchedNormalization_dilation {s t r : ℝ} (hs : s ≠ 0) (ht : t ≠ 0)
    (hr : r ≠ 0) (p : Fin 4 → ℝ) :
    matchedNormalization s t r (matchedDilation s t r p) = p := by
  ext k
  fin_cases k <;> simp [matchedNormalization, matchedDilation, hs, ht, hr]

lemma matchedDilation_normalization {s t r : ℝ} (hs : s ≠ 0) (ht : t ≠ 0)
    (hr : r ≠ 0) (p : Fin 4 → ℝ) :
    matchedDilation s t r (matchedNormalization s t r p) = p := by
  ext k
  fin_cases k <;> simp [matchedNormalization, matchedDilation, mul_div_cancel₀, hs, ht, hr]

/-- Matching the four side lengths conjugates the physical shear to the
normalized shear exactly. -/
lemma matchedDilation_shear (s t r c n : ℝ) (p : Fin 4 → ℝ) :
    matchedDilation s t r (blockShear c n p) =
      blockShear (t * c) (r * n) (matchedDilation s t r p) := by
  ext k
  fin_cases k <;> simp [matchedDilation, blockShear] <;> ring

lemma matchedNormalization_shear {s t r : ℝ} (hs : s ≠ 0) (ht : t ≠ 0)
    (hr : r ≠ 0) (c n : ℝ) (p : Fin 4 → ℝ) :
    matchedNormalization s t r (blockShear c n p) =
      blockShear (c / t) (n / r) (matchedNormalization s t r p) := by
  have hh := matchedDilation_shear s t r (c / t) (n / r)
    (matchedNormalization s t r p)
  rw [matchedDilation_normalization hs ht hr] at hh
  simp only [mul_div_cancel₀ _ ht, mul_div_cancel₀ _ hr] at hh
  rw [← hh, matchedNormalization_dilation hs ht hr]

/-- A common pre-label center must itself be transformed at the advanced
label. With that center convention the normalized map is an exact shear. -/
lemma matched_frame_normalization {s t r : ℝ} (hs : s ≠ 0) (ht : t ≠ 0)
    (hr : r ≠ 0) (c₀ R₀ c₁ R₁ : ℝ) (V A : ℂ) (center : Fin 4 → ℝ) :
    matchedNormalization s t r
      (particleFrame c₁ R₁ V A - blockShear (c₁ - c₀) (R₀ - R₁) center) =
      blockShear ((c₁ - c₀) / t) ((R₀ - R₁) / r)
        (matchedNormalization s t r (particleFrame c₀ R₀ V A - center)) := by
  rw [particleFrame_change c₀ R₀ c₁ R₁, ← blockShear_sub,
    matchedNormalization_shear hs ht hr]

lemma matchedDilation_rpow {ε : ℝ} (hε : 0 < ε) (i u m : ℝ) (p : Fin 4 → ℝ) :
    matchedDilation (ε ^ i) (ε ^ u) (ε ^ (m * u)) p =
      ![ε ^ i * p 0, ε ^ (i + u) * p 1, ε ^ (i + m * u) * p 2,
        ε ^ (i + (1 + m) * u) * p 3] := by
  rw [show i + (1 + m) * u = (i + u) + m * u by ring]
  ext k
  fin_cases k <;> simp [matchedDilation, Real.rpow_add hε, mul_assoc]

/-- The matched-clock side lengths are positive at every real depth, so the
normalization identities apply without extra depth restrictions. -/
lemma matched_frame_normalization_rpow {ε : ℝ} (hε : 0 < ε)
    (i u m c₀ R₀ c₁ R₁ : ℝ) (V A : ℂ) (center : Fin 4 → ℝ) :
    matchedNormalization (ε ^ i) (ε ^ u) (ε ^ (m * u))
      (particleFrame c₁ R₁ V A - blockShear (c₁ - c₀) (R₀ - R₁) center) =
      blockShear ((c₁ - c₀) / ε ^ u) ((R₀ - R₁) / ε ^ (m * u))
        (matchedNormalization (ε ^ i) (ε ^ u) (ε ^ (m * u))
          (particleFrame c₀ R₀ V A - center)) := by
  exact matched_frame_normalization (Real.rpow_pos_of_pos hε _).ne'
    (Real.rpow_pos_of_pos hε _).ne' (Real.rpow_pos_of_pos hε _).ne' _ _ _ _ _ _ _

end Submission.Obl.br3_selected_profile_affine_block_laws.PhysicalProfile
