import Mathlib
import ChallengeDeps
set_option linter.unusedVariables false

/-!
# `Submission.lensN_angle_AYL`

Four points on a circle, and `KY` crossing the line `AL`: the inscribed angles at `K` and `Y`
subtending the chord `AL` are supplementary.
-/

open EuclideanGeometry
open scoped EuclideanGeometry Affine Real Module.Oriented.Arbitrary

theorem Submission.lensN_angle_AYL : ∀ (A K L O Y D : Plane), dist O A = dist O K → dist O A = dist O L → dist O Y = dist O A → ¬ Collinear ℝ ({A, K, L} : Set Plane) → Sbtw ℝ K D Y → Collinear ℝ ({A, L, D} : Set Plane) → EuclideanGeometry.angle A Y L = Real.pi - EuclideanGeometry.angle A K L := by
  intro A K L O Y D hOK hOL hOY hcol hKDY hALD
  haveI hfin : Fact (Module.finrank ℝ Plane = 2) := ⟨by simp⟩
  -- distinctness of the three non-collinear points
  have hAK : A ≠ K := ne₁₂_of_not_collinear hcol
  have hAL : A ≠ L := ne₁₃_of_not_collinear hcol
  have hKL : K ≠ L := ne₂₃_of_not_collinear hcol
  -- `K` is not on the line `AL`
  have hKnot : K ∉ line[ℝ, A, L] := by
    intro hK
    apply hcol
    have h : Collinear ℝ (insert K ({A, L} : Set Plane)) :=
      (collinear_insert_iff_of_mem_affineSpan hK).2 (collinear_pair ℝ A L)
    have hset : ({A, K, L} : Set Plane) = insert K ({A, L} : Set Plane) := by
      ext x
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
      tauto
    rwa [hset]
  -- `D` is on the line `AL`
  have hDmem : D ∈ line[ℝ, A, L] :=
    hALD.mem_affineSpan_of_mem_of_ne (by simp) (by simp) (by simp) hAL
  -- hence `K` and `Y` are on opposite sides of the line `AL`
  have hOpp : line[ℝ, A, L].SOppSide K Y :=
    hKDY.sOppSide_of_notMem_of_mem hKnot hDmem
  have hYnot : Y ∉ line[ℝ, A, L] := hOpp.right_notMem
  have hYA : Y ≠ A := fun h => hYnot (h ▸ left_mem_affineSpan_pair ℝ A L)
  have hYL : Y ≠ L := fun h => hYnot (h ▸ right_mem_affineSpan_pair ℝ A L)
  -- the four points lie on one circle
  let s : Sphere Plane := ⟨O, dist O A⟩
  have hAs : A ∈ s := by
    simp only [mem_sphere, s]
    exact dist_comm A O
  have hKs : K ∈ s := by
    simp only [mem_sphere, s]
    rw [dist_comm, ← hOK]
  have hLs : L ∈ s := by
    simp only [mem_sphere, s]
    rw [dist_comm, ← hOL]
  have hYs : Y ∈ s := by
    simp only [mem_sphere, s]
    rw [dist_comm, hOY]
  -- twice the oriented angles subtending the chord `AL` agree
  have h2 : (2 : ℤ) • (∡ A K L) = (2 : ℤ) • (∡ A Y L) :=
    Sphere.two_zsmul_oangle_eq hAs hKs hYs hLs hAK.symm hKL hYA hYL
  -- the signs are opposite, since `K` and `Y` are on opposite sides of `AL`
  have hsign : (∡ A Y L).sign = -(∡ A K L).sign :=
    hOpp.oangle_sign_eq_neg (left_mem_affineSpan_pair ℝ A L) (right_mem_affineSpan_pair ℝ A L)
  have h0 : (∡ A K L).sign ≠ 0 := fun h => hcol (oangle_sign_eq_zero_iff_collinear.mp h)
  have hs : (∡ A K L).sign = (-(∡ A Y L)).sign := by
    rw [Real.Angle.sign_neg, hsign, neg_neg]
  have hzero : (2 : ℤ) • ((∡ A K L) + (-(∡ A Y L))) = 0 := by
    rw [smul_add, smul_neg, h2, add_neg_cancel]
  -- hence the absolute values of the two oriented angles add up to `π`
  have hpile := Real.Angle.abs_toReal_add_abs_toReal_eq_pi_of_two_zsmul_add_eq_zero_of_sign_eq
    hzero hs h0
  simp only [Real.Angle.abs_toReal_neg] at hpile
  rw [angle_eq_abs_oangle_toReal hYA.symm hYL.symm,
    angle_eq_abs_oangle_toReal hAK hKL.symm]
  linarith
