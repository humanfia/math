/-
Adapted from this LOT tree, obligation o134, branch x0483, commit 816af6ce246dc5efa8c94c79dbfa5a54fcc08539.
Source: Submission/Obl/br3_selected_critical_information_profile/PhysicalXIncrement.lean.
Relocated to o210 by x0837; all earlier attributions are retained below.
-/

/-
Adapted from this LOT tree, obligation o080, branch x0559, commit d0db9c033091c297f2c2d84711a88e0052aebd62.
Source: Submission/Obl/br3_positive_least_critical_aspect_exclusion/PhysicalXIncrement.lean. Written in this workspace; all nested original attributions retained below.
Relocated to o134 by x0483.
-/

import Submission.Obl.br3_selected_profile_affine_block_laws.MatchedProfileLimits
import Submission.Obl.br3_selected_profile_affine_block_laws.MatchedGridObservation

namespace Submission.Obl.br3_selected_profile_affine_block_laws.PhysicalProfile

def physicalPoint (x y w z v : ℝ) : Fin 5 → ℝ := ![x, y, w, z, v]

theorem physicalPoint_mem_domain {m x y w z v : ℝ} :
    physicalPoint x y w z v ∈ matchedProfileDomain m ↔
      0 ≤ v ∧ y - x ≤ v ∧ w - x ≤ m * v ∧ z - w ≤ v ∧ z - y ≤ m * v := by rfl

theorem matchedAperturePoint_eq_physicalPoint (m x v : ℝ) :
    matchedAperturePoint m x v = physicalPoint x (x + v) (x + m * v) (x + (1 + m) * v) v := by
  ext j
  fin_cases j <;> rfl

noncomputable def incrementX (g : (Fin 5 → ℝ) → ℝ) (z : Fin 5 → ℝ) (t : ℝ) : ℝ :=
  g (z + t • Pi.single (0 : Fin 5) 1) - g z

theorem matchedProfileDomain_add_X {m : ℝ} {z : Fin 5 → ℝ} {t : ℝ}
    (hz : z ∈ matchedProfileDomain m) (ht : 0 ≤ t) :
    z + t • Pi.single (0 : Fin 5) 1 ∈ matchedProfileDomain m := by
  change 0 ≤ z 4 ∧ z 1 - z 0 ≤ z 4 ∧ z 2 - z 0 ≤ m * z 4 ∧
    z 3 - z 2 ≤ z 4 ∧ z 3 - z 1 ≤ m * z 4 at hz
  norm_num [matchedProfileDomain, matchedDepthAdmissible, depthTimeSplit,
    Pi.add_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul]
  exact ⟨hz.1, by linarith only [hz.2.1, ht], by linarith only [hz.2.2.1, ht],
    by linarith only [hz.2.2.2.1], by linarith only [hz.2.2.2.2]⟩

/-- A separate coordinate increase decreases every X increment. The
two endpoint states determine all four admissible rectangle corners. -/
theorem incrementX_antitone_step {m : ℝ} {g : (Fin 5 → ℝ) → ℝ}
    (hg : MatchedProfileBounds m g) {z : Fin 5 → ℝ} {j : Fin 5} {t s : ℝ}
    (hj : j ≠ 0) (ht : 0 ≤ t) (hs : 0 ≤ s) (hz : z ∈ matchedProfileDomain m)
    (hnext : z + s • Pi.single j 1 ∈ matchedProfileDomain m) :
    incrementX g (z + s • Pi.single j 1) t ≤ incrementX g z t := by
  have hcomm : z + t • Pi.single (0 : Fin 5) 1 + s • Pi.single j 1 =
      z + s • Pi.single j 1 + t • Pi.single (0 : Fin 5) 1 := by abel
  have hfull : z + t • Pi.single (0 : Fin 5) 1 + s • Pi.single j 1 ∈ matchedProfileDomain m := by
    rw [hcomm]
    exact matchedProfileDomain_add_X hnext ht
  have hh := hg.mixed z 0 j t s hj.symm ht hs hz (matchedProfileDomain_add_X hz ht) hnext hfull
  rw [hcomm] at hh
  dsimp only [incrementX]
  linarith only [hh]

/-- Below a contact point, the plane's X increment dominates the X
increment with all other coordinates fixed at the contact depths.
The admissible transport order is time, Y, W, then Z. -/
theorem incrementX_earlier_plane_ge {m l u h b x t : ℝ} {g : (Fin 5 → ℝ) → ℝ}
    (hg : MatchedProfileBounds m g) (hm : 0 ≤ m) (hh : 0 ≤ h) (hhu : h ≤ u)
    (hl1 : l ≤ 1) (hlm : l ≤ m) (hbx : b ≤ x) (hxl : x ≤ b + l * h) (ht : 0 ≤ t) :
    incrementX g (physicalPoint x (b + u) (b + m * u) (b + (1 + m) * u) u) t ≤
      incrementX g (matchedAperturePoint m x (u - h)) t := by
  let v := u - h
  let p0 := physicalPoint x (x + v) (x + m * v) (x + (1 + m) * v) v
  let p1 := physicalPoint x (x + v) (x + m * v) (x + (1 + m) * v) u
  let p2 := physicalPoint x (b + u) (x + m * v) (x + (1 + m) * v) u
  let p3 := physicalPoint x (b + u) (b + m * u) (x + (1 + m) * v) u
  let p4 := physicalPoint x (b + u) (b + m * u) (b + (1 + m) * u) u
  let sY := b + u - (x + v)
  let sW := b + m * u - (x + m * v)
  let sZ := b + (1 + m) * u - (x + (1 + m) * v)
  have hmh := mul_nonneg hm hh
  have hlh1 : l * h ≤ h := by simpa only [one_mul] using mul_le_mul_of_nonneg_right hl1 hh
  have hlhm : l * h ≤ m * h := mul_le_mul_of_nonneg_right hlm hh
  have hY : 0 ≤ sY := by dsimp only [sY, v]; linarith only [hxl, hlh1]
  have hW : 0 ≤ sW := by dsimp only [sW, v]; nlinarith only [hxl, hlhm]
  have hZ : 0 ≤ sZ := by dsimp only [sZ, v]; nlinarith only [hxl, hlh1, hmh]
  have hp0 : p0 ∈ matchedProfileDomain m := by
    rw [physicalPoint_mem_domain]
    dsimp only [v]
    refine ⟨sub_nonneg.mpr hhu, ?_, ?_, ?_, ?_⟩ <;> ring_nf <;> linarith
  have hp1 : p1 ∈ matchedProfileDomain m := by
    rw [physicalPoint_mem_domain]
    dsimp only [v]
    refine ⟨by linarith only [hh, hhu], ?_, ?_, ?_, ?_⟩ <;> nlinarith only [hh, hmh]
  have hp2 : p2 ∈ matchedProfileDomain m := by
    rw [physicalPoint_mem_domain]
    dsimp only [v] at hY ⊢
    dsimp only [sY] at hY
    refine ⟨by linarith only [hh, hhu], ?_, ?_, ?_, ?_⟩ <;>
      nlinarith only [hh, hmh, hbx, hY]
  have hp3 : p3 ∈ matchedProfileDomain m := by
    rw [physicalPoint_mem_domain]
    dsimp only [v] at hW ⊢
    dsimp only [sW] at hW
    refine ⟨by linarith only [hh, hhu], ?_, ?_, ?_, ?_⟩ <;>
      nlinarith only [hh, hmh, hbx, hW, hY]
  have hp4 : p4 ∈ matchedProfileDomain m := by
    rw [physicalPoint_mem_domain]
    refine ⟨by linarith only [hh, hhu], ?_, ?_, ?_, ?_⟩ <;> nlinarith only [hbx]
  have e01 : p0 + h • Pi.single (4 : Fin 5) 1 = p1 := by
    ext j
    fin_cases j <;> norm_num [p0, p1, v, physicalPoint, Matrix.vecHead, Matrix.vecTail,
      Pi.smul_apply, Pi.single_apply, smul_eq_mul] <;> ring
  have e12 : p1 + sY • Pi.single (1 : Fin 5) 1 = p2 := by
    ext j
    fin_cases j <;> norm_num [p1, p2, sY, physicalPoint, Matrix.vecHead, Matrix.vecTail,
      Pi.smul_apply, Pi.single_apply, smul_eq_mul] <;> ring
  have e23 : p2 + sW • Pi.single (2 : Fin 5) 1 = p3 := by
    ext j
    fin_cases j <;> norm_num [p2, p3, sW, physicalPoint, Matrix.vecHead, Matrix.vecTail,
      Pi.smul_apply, Pi.single_apply, smul_eq_mul] <;> ring
  have e34 : p3 + sZ • Pi.single (3 : Fin 5) 1 = p4 := by
    ext j
    fin_cases j <;> norm_num [p3, p4, sZ, physicalPoint, Matrix.vecHead, Matrix.vecTail,
      Pi.smul_apply, Pi.single_apply, smul_eq_mul] <;> ring
  have h01 := incrementX_antitone_step hg (j := 4) (by decide) ht hh hp0 (by rw [e01]; exact hp1)
  have h12 := incrementX_antitone_step hg (j := 1) (by decide) ht hY hp1 (by rw [e12]; exact hp2)
  have h23 := incrementX_antitone_step hg (j := 2) (by decide) ht hW hp2 (by rw [e23]; exact hp3)
  have h34 := incrementX_antitone_step hg (j := 3) (by decide) ht hZ hp3 (by rw [e34]; exact hp4)
  rw [e01] at h01
  rw [e12] at h12
  rw [e23] at h23
  rw [e34] at h34
  rw [matchedAperturePoint_eq_physicalPoint]
  exact h34.trans (h23.trans (h12.trans h01))

end Submission.Obl.br3_selected_profile_affine_block_laws.PhysicalProfile
