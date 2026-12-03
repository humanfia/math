/-
Adapted from this LOT tree, obligation o134, branch x0483, commit 816af6ce246dc5efa8c94c79dbfa5a54fcc08539.
Source: Submission/Obl/br3_selected_critical_information_profile/ScalarRepresentatives.lean.
Relocated to o210 by x0837; all earlier attributions are retained below.
-/

/-
Adapted from this LOT tree, obligation o080, branch x0559, current commit b8e8179.
Source: Submission/Obl/br3_positive_least_critical_aspect_exclusion/ScalarRepresentatives.lean. Written in this workspace by x0559 and the authors attributed below.
Original attributions retained below; relocated to o134 by x0483.
-/

/-
Adapted from this LOT tree, obligation o040, branch x0145, commit cad7e04d0ac834b513c8aa681591e54946b0a571.
Source: Submission/Obl/br3_transport_of_cap_bounds/ScalarRepresentatives.lean.
Relocated into o080; all previous provenance comments retained.
-/

import Submission.Obl.br3_selected_profile_affine_block_laws.ScalarPrefixes

namespace Submission.Obl.br3_selected_profile_affine_block_laws.PhysicalProfile

/-- Left endpoints in the exact common scalar prefix tree. -/
noncomputable def scalarDepthRepresentative (ρ d x : ℝ) : ℝ :=
  (scalarDepthBin ρ d x : ℝ) / (2 : ℝ) ^ parameterDepthLevel ρ d

lemma scalarDepthRepresentative_error (ρ d x : ℝ) :
    0 ≤ x - scalarDepthRepresentative ρ d x ∧
      x - scalarDepthRepresentative ρ d x < 1 / (2 : ℝ) ^ parameterDepthLevel ρ d := by
  let q : ℝ := (2 : ℝ) ^ parameterDepthLevel ρ d
  have hq : 0 < q := by dsimp [q]; positivity
  have hlo := Int.floor_le (q * x)
  have hhi := Int.lt_floor_add_one (q * x)
  change 0 ≤ x - (⌊q * x⌋ : ℝ) / q ∧ x - (⌊q * x⌋ : ℝ) / q < 1 / q
  constructor
  · exact sub_nonneg.mpr ((div_le_iff₀ hq).mpr (by simpa only [mul_comm] using hlo))
  · have heq : x - (⌊q * x⌋ : ℝ) / q = (q * x - (⌊q * x⌋ : ℝ)) / q := by
      field_simp <;> ring
    rw [heq]
    exact (div_lt_div_iff_of_pos_right hq).mpr (by linarith)

lemma scalarDepthBin_representative (ρ d x : ℝ) :
    scalarDepthBin ρ d (scalarDepthRepresentative ρ d x) = scalarDepthBin ρ d x := by
  unfold scalarDepthRepresentative scalarDepthBin
  rw [mul_div_cancel₀ _ (by positivity : (2 : ℝ) ^ parameterDepthLevel ρ d ≠ 0)]
  exact Int.floor_intCast _

lemma scalarDepthRepresentative_nested {ρ a b : ℝ}
    (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (hab : a ≤ b) (x : ℝ) :
    scalarDepthRepresentative ρ a (scalarDepthRepresentative ρ b x) =
      scalarDepthRepresentative ρ a x := by
  unfold scalarDepthRepresentative
  congr 1
  exact congrArg (fun z : ℤ => (z : ℝ))
    (scalarDepthBin_nesting hρ hρ1 hab (scalarDepthBin_representative ρ b x))

/-- Both time and orientation representative changes stay inside their
common coarse prefix, with a constant independent of the level jump. -/
lemma scalarDepthRepresentative_change {ρ a b : ℝ}
    (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (hab : a ≤ b) (x : ℝ) :
    0 ≤ scalarDepthRepresentative ρ b x - scalarDepthRepresentative ρ a x ∧
      scalarDepthRepresentative ρ b x - scalarDepthRepresentative ρ a x <
        1 / (2 : ℝ) ^ parameterDepthLevel ρ a := by
  have hh := scalarDepthRepresentative_error ρ a (scalarDepthRepresentative ρ b x)
  rwa [scalarDepthRepresentative_nested hρ hρ1 hab] at hh

lemma parameterDepthLevel_mesh_le {ρ d : ℝ}
    (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (hd : 0 ≤ d) :
    1 / (2 : ℝ) ^ parameterDepthLevel ρ d ≤ ρ ^ d := by
  have hh := one_div_le_one_div_of_le (Real.rpow_pos_of_pos hρ (-d))
    (parameterDepthLevel_precision_comparison hρ hρ1 hd).1
  simpa only [Real.rpow_neg hρ.le, one_div, inv_inv] using hh

lemma scalarDepthRepresentative_change_le {ρ a b : ℝ}
    (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (ha : 0 ≤ a) (hab : a ≤ b) (x : ℝ) :
    |scalarDepthRepresentative ρ b x - scalarDepthRepresentative ρ a x| ≤ ρ ^ a := by
  have hh := scalarDepthRepresentative_change hρ hρ1 hab x
  rw [abs_of_nonneg hh.1]
  exact hh.2.le.trans (parameterDepthLevel_mesh_le hρ hρ1 ha)

lemma scalarDepthRepresentative_mono (ρ d : ℝ) :
    Monotone (scalarDepthRepresentative ρ d) := by
  intro x y hxy
  have hq : 0 ≤ (2 : ℝ) ^ parameterDepthLevel ρ d := by positivity
  have hh := Int.floor_mono (mul_le_mul_of_nonneg_left hxy hq)
  change scalarDepthBin ρ d x ≤ scalarDepthBin ρ d y at hh
  exact div_le_div_of_nonneg_right (Int.cast_le.mpr hh) hq

lemma scalarDepthRepresentative_intCast (ρ d : ℝ) (z : ℤ) :
    scalarDepthRepresentative ρ d (z : ℝ) = z := by
  let n := parameterDepthLevel ρ d
  have hp : (2 : ℝ) ^ n ≠ 0 := by positivity
  change (⌊(2 : ℝ) ^ n * (z : ℝ)⌋ : ℝ) / (2 : ℝ) ^ n = z
  have heq : (2 : ℝ) ^ n * (z : ℝ) = (((2 : ℤ) ^ n * z : ℤ) : ℝ) := by
    simp only [Int.cast_mul, Int.cast_pow, Int.cast_ofNat]
  rw [heq, Int.floor_intCast, Int.cast_mul, Int.cast_pow, Int.cast_ofNat]
  exact mul_div_cancel_left₀ _ hp

/-- Bounded integer-coordinate charts stay in the same bounded chart at
every common prefix, including the initial clock. -/
lemma scalarDepthRepresentative_abs_le_nat (ρ d x : ℝ) (N : ℕ) (hx : |x| ≤ (N : ℝ)) :
    |scalarDepthRepresentative ρ d x| ≤ (N : ℝ) := by
  have hl := scalarDepthRepresentative_mono ρ d (abs_le.mp hx).1
  have hh := scalarDepthRepresentative_mono ρ d (abs_le.mp hx).2
  have hminus : scalarDepthRepresentative ρ d (-(N : ℝ)) = -(N : ℝ) := by
    simpa only [Int.cast_neg, Int.cast_natCast] using
      scalarDepthRepresentative_intCast ρ d (-(N : ℤ))
  have hplus : scalarDepthRepresentative ρ d (N : ℝ) = (N : ℝ) := by
    simpa only [Int.cast_natCast] using scalarDepthRepresentative_intCast ρ d (N : ℤ)
  rw [hminus] at hl
  rw [hplus] at hh
  exact abs_le.mpr ⟨by exact_mod_cast hl, by exact_mod_cast hh⟩

end Submission.Obl.br3_selected_profile_affine_block_laws.PhysicalProfile
