import ChallengeDeps
import Submission.Helpers
import Submission.Obl.IMO2026P2__angles_to_antiparallel
import Submission.Obl.IMO2026P2__akl_nondegenerate
import Submission.Obl.IMO2026P2__antiparallel_to_det
open EuclideanGeometry

/-!
Glue for the split of `root` (IMO 2026 Problem 2).

`angles_to_antiparallel` gives the three antiparallel (isogonal) relations;
`akl_nondegenerate` gives that `A, K, L` are not collinear; `antiparallel_to_det`
gives that the determinant `D` vanishes; and the private lemma `det_to_equidistant`
below (proved in the glue; see PROOF.md) turns `D = 0` and the non-degeneracy
into `dist O M = dist O N`.
-/

namespace Submission.Obl.Root

open _root_.IMO2026P2

/-- The 2-dimensional cross product (determinant) of two plane vectors. -/
private abbrev cr (u v : Plane) : ℝ := (u 0) * (v 1) - (u 1) * (v 0)

/-- `‖x‖^2` in coordinates. -/
private lemma norm_sq_coords (x : Plane) : ‖x‖^2 = (x 0)^2 + (x 1)^2 := by
  simp only [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]

/-- `inner` in coordinates. -/
private lemma inner_coords (x y : Plane) : inner ℝ x y = (x 0) * (y 0) + (x 1) * (y 1) := by
  dsimp only [inner]
  simp [Fin.sum_univ_two]
  ring

/-- The 2-dimensional identity: for all `u, v, w, O`,
`cr u v · ⟨w, O⟩ + cr v w · ⟨u, O⟩ + cr w u · ⟨v, O⟩ = 0`. -/
private lemma four_vec_id (u v w O : Plane) :
    cr u v * inner ℝ w O + cr v w * inner ℝ u O + cr w u * inner ℝ v O = 0 := by
  dsimp only [cr]
  simp only [inner_coords]
  ring

/-- Polarization: `‖Y‖^2 − ‖X‖^2 − 2·⟨Y − X, O⟩ = ‖O − Y‖^2 − ‖O − X‖^2`. -/
private lemma det_id (X Y O : Plane) :
    ‖Y‖^2 - ‖X‖^2 - 2 * inner ℝ (Y - X) O = ‖O - Y‖^2 - ‖O - X‖^2 := by
  simp [norm_sq_coords, inner_coords]
  ring

/-- Polarization: `‖N‖^2 − ‖M‖^2 − 2·⟨N − M, O⟩ = ‖N − O‖^2 − ‖M − O‖^2`. -/
private lemma det_id_MN (M N O : Plane) :
    ‖N‖^2 - ‖M‖^2 - 2 * inner ℝ (N - M) O = ‖N - O‖^2 - ‖M - O‖^2 := by
  simp [norm_sq_coords, inner_coords]
  ring

/-- If `cr u v = 0` and `v ≠ 0`, then `u = s • v` for some `s : ℝ`. -/
private lemma cr_zero_dep (u v : Plane) (hv : v ≠ 0) (hc : cr u v = 0) : ∃ s : ℝ, u = s • v := by
  dsimp only [cr] at hc
  have hc' : (u 1) * (v 0) = (u 0) * (v 1) := by
    linarith
  by_cases h1 : (v 1) = 0
  · have hv0 : (v 0) ≠ 0 := by
      intro h0
      apply hv
      ext i
      fin_cases i <;> simp [h0, h1]
    rw [h1, mul_zero] at hc'
    rcases mul_eq_zero.mp hc' with (hu1 | hv0c)
    · use (u 0) / (v 0)
      ext i
      fin_cases i
      · simp
        field_simp [hv0]
      · simp [h1, hu1]
    · exfalso
      exact hv0 hv0c
  · use (u 1) / (v 1)
    ext i
    fin_cases i
    · simp
      field_simp [h1, hc']
      exact hc'.symm
    · simp
      field_simp [h1]

/-- Under the circumcentre hypothesis, the determinant factors as
`D = cr (K - A) (L - A) · (‖N - O‖^2 − ‖M - O‖^2)`. -/
private lemma det_identity (A K L O M N : Plane) (hO : IsCircumcentre A K L O) :
    cr (L - A) (N - M) * (‖K‖^2 - ‖A‖^2) +
      cr (N - M) (K - A) * (‖L‖^2 - ‖A‖^2) +
      cr (K - A) (L - A) * (‖N‖^2 - ‖M‖^2) =
    cr (K - A) (L - A) * (‖N - O‖^2 - ‖M - O‖^2) := by
  have hK' : ‖O - K‖^2 - ‖O - A‖^2 = 0 := by
    have := congr_arg (fun z : ℝ => z^2) hO.1
    rw [sub_eq_zero]
    exact this.symm
  have hL' : ‖O - L‖^2 - ‖O - A‖^2 = 0 := by
    have := congr_arg (fun z : ℝ => z^2) hO.2
    rw [sub_eq_zero]
    exact this.symm
  have hk : ‖K‖^2 - ‖A‖^2 = (‖O - K‖^2 - ‖O - A‖^2) + 2 * inner ℝ (K - A) O := by
    linarith [(det_id A K O).symm]
  have hl : ‖L‖^2 - ‖A‖^2 = (‖O - L‖^2 - ‖O - A‖^2) + 2 * inner ℝ (L - A) O := by
    linarith [(det_id A L O).symm]
  have hm : ‖N‖^2 - ‖M‖^2 = (‖N - O‖^2 - ‖M - O‖^2) + 2 * inner ℝ (N - M) O := by
    linarith [(det_id_MN M N O).symm]
  rw [hk, hl, hm]
  have hf : cr (K - A) (L - A) * inner ℝ (N - M) O +
            cr (L - A) (N - M) * inner ℝ (K - A) O +
            cr (N - M) (K - A) * inner ℝ (L - A) O = 0 :=
    four_vec_id (K - A) (L - A) (N - M) O
  calc
    cr (L - A) (N - M) * ((‖O - K‖^2 - ‖O - A‖^2) + 2 * inner ℝ (K - A) O) +
      cr (N - M) (K - A) * ((‖O - L‖^2 - ‖O - A‖^2) + 2 * inner ℝ (L - A) O) +
      cr (K - A) (L - A) * ((‖N - O‖^2 - ‖M - O‖^2) + 2 * inner ℝ (N - M) O) =
    (cr (L - A) (N - M) * (‖O - K‖^2 - ‖O - A‖^2) +
       cr (N - M) (K - A) * (‖O - L‖^2 - ‖O - A‖^2)) +
      (cr (K - A) (L - A) * (‖N - O‖^2 - ‖M - O‖^2) +
       2 * (cr (K - A) (L - A) * inner ℝ (N - M) O +
            cr (L - A) (N - M) * inner ℝ (K - A) O +
            cr (N - M) (K - A) * inner ℝ (L - A) O)) := by
      ring
    _ = (cr (L - A) (N - M) * 0 + cr (N - M) (K - A) * 0) +
        (cr (K - A) (L - A) * (‖N - O‖^2 - ‖M - O‖^2) +
         2 * (cr (K - A) (L - A) * inner ℝ (N - M) O +
              cr (L - A) (N - M) * inner ℝ (K - A) O +
              cr (N - M) (K - A) * inner ℝ (L - A) O)) := by
      simp [hK', hL']
    _ = cr (K - A) (L - A) * (‖N - O‖^2 - ‖M - O‖^2) := by
      simp [hf]

/-- `D = 0` + `A, K, L` not collinear + `O` the circumcentre of `A K L`
implies `O` is equidistant from `M` and `N`. -/
private theorem det_to_equidistant
    (A K L O M N : Plane)
    (hD : cr (L - A) (N - M) * (‖K‖^2 - ‖A‖^2) +
          cr (N - M) (K - A) * (‖L‖^2 - ‖A‖^2) +
          cr (K - A) (L - A) * (‖N‖^2 - ‖M‖^2) = 0)
    (hnc : ¬ Collinear ℝ ({A, K, L} : Set Plane))
    (hO : IsCircumcentre A K L O) :
    dist O M = dist O N := by
  -- 1. Under `hO`, the determinant `D` equals `cr (K - A) (L - A) · (‖N - O‖² − ‖M - O‖²)`.
  rw [det_identity A K L O M N hO] at hD
  -- 2. The factor is nonzero: `A, K, L` not collinear.
  have hcr : cr (K - A) (L - A) ≠ 0 := by
    by_contra! hc
    have hcol : Collinear ℝ ({A, K, L} : Set Plane) := by
      by_cases hL : L = A
      · -- the line through `A` in direction `K - A` contains `A, K, L`
        rw [collinear_iff_exists_forall_eq_smul_vadd]
        use A, K - A
        intro p hp
        rcases hp with (rfl | rfl | rfl)
        · use 0
          simp
        · use 1
          simp
        · subst hL
          use 0
          simp
      · -- `L ≠ A`: from `cr (K - A) (L - A) = 0` get `K - A = s • (L - A)`
        have hdep : ∃ s : ℝ, K - A = s • (L - A) := by
          have hv : L - A ≠ 0 := by
            intro h
            apply hL
            simpa [sub_eq_zero] using h
          exact cr_zero_dep (K - A) (L - A) hv hc
        obtain ⟨s, hs⟩ := hdep
        -- the line through `A` in direction `L - A` contains `A, K, L`
        rw [collinear_iff_exists_forall_eq_smul_vadd]
        use A, L - A
        intro p hp
        rcases hp with (rfl | rfl | rfl)
        · use 0
          simp
        · use s
          rw [← hs]
          simp
        · use 1
          simp
    exact hnc hcol
  -- 3. Hence `‖N - O‖² − ‖M - O‖² = 0`, i.e. `‖N - O‖ = ‖M - O‖`.
  have hsq : ‖N - O‖^2 - ‖M - O‖^2 = 0 := by
    have hX : cr (K - A) (L - A) * (‖N - O‖^2 - ‖M - O‖^2) = cr (K - A) (L - A) * 0 := by
      rw [hD, mul_zero]
    exact mul_left_cancel₀ hcr hX
  have hnorm : ‖N - O‖ = ‖M - O‖ := by
    have h : ‖N - O‖^2 = ‖M - O‖^2 := by
      linarith
    have hdiff : (‖N - O‖ - ‖M - O‖) * (‖N - O‖ + ‖M - O‖) = 0 := by
      have h2 : (‖N - O‖ - ‖M - O‖) * (‖N - O‖ + ‖M - O‖) = ‖N - O‖^2 - ‖M - O‖^2 := by
        ring
      rw [h2, h, sub_self]
    rcases mul_eq_zero.mp hdiff with (hd | hd)
    · linarith
    · linarith [norm_nonneg (N - O), norm_nonneg (M - O)]
  -- 4. Therefore `dist O M = dist O N`.
  calc dist O M = ‖O - M‖ := rfl
    _ = ‖M - O‖ := by
      rw [← neg_sub, norm_neg]
    _ = ‖N - O‖ := hnorm.symm
    _ = ‖O - N‖ := by
      rw [← neg_sub, norm_neg]
    _ = dist O N := rfl

end Submission.Obl.Root

namespace Submission.IMO2026P2

open _root_.IMO2026P2

theorem result
    (A B C K L O : Plane)
    (hABC : ¬ Collinear ℝ ({A, B, C} : Set Plane))
    (M N : Plane) (hM : M = midpoint ℝ A B) (hN : N = midpoint ℝ A C)
    (hK : InsideTriangle B M C K)
    (hL : InsideTriangle B N C L)
    (hKangle : InsideAngle L B A K)
    (hLangle : InsideAngle A C K L)
    (h1 : ∠ K B A = ∠ A C L)
    (h2 : ∠ L B K = ∠ L N C)
    (h3 : ∠ L C K = ∠ B M K)
    (hO : IsCircumcentre A K L O) :
    dist O M = dist O N := by
  have hR := Submission.IMO2026P2.angles_to_antiparallel A B C K L M N
    hABC hM hN hK hL hKangle hLangle h1 h2 h3
  have hnc := Submission.IMO2026P2.akl_nondegenerate A B C K L O M N
    hABC hM hN hK hL hKangle hLangle hO
  have hD := Submission.IMO2026P2.antiparallel_to_det A B C K L M N
    hABC hM hN hK hL hKangle hLangle hR.1 hR.2.1 hR.2.2
  exact Submission.Obl.Root.det_to_equidistant A K L O M N hD hnc hO

end Submission.IMO2026P2
