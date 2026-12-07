import Mathlib

open Affine EuclideanGeometry

set_option maxHeartbeats 800000

noncomputable section

private abbrev Plane := EuclideanSpace ℝ (Fin 2)

private def perp (u : Plane) : Plane := WithLp.toLp 2 ![-u 1, u 0]

private def vpt (u : Plane) (x y : ℝ) : Plane := x • u + y • perp u

private def pt (R u : Plane) (x y : ℝ) : Plane := vpt u x y +ᵥ R

private noncomputable def rt : ℝ := Real.sqrt 3 / 2

private lemma rt_sq : rt ^ 2 = (3 : ℝ) / 4 := by
  rw [rt, div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
  norm_num

private lemma bool_eq_of_ne_of_ne {a b c : Bool} (hab : a ≠ b) (hca : c ≠ a) : c = b := by
  cases a <;> cases b <;> cases c <;> simp at *

private lemma inner_perp_self (u : Plane) : inner ℝ u (perp u) = 0 := by
  rw [PiLp.inner_apply]
  simp [perp, Fin.sum_univ_two]
  ring

private lemma norm_perp (u : Plane) : ‖perp u‖ = ‖u‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  congr 1
  simp [perp, Fin.sum_univ_two]
  ring

private lemma norm_sq_combo (u : Plane) (a b : ℝ) :
    ‖a • u + b • perp u‖ ^ 2 = (a ^ 2 + b ^ 2) * ‖u‖ ^ 2 := by
  have horth : inner ℝ (a • u) (b • perp u) = 0 := by
    rw [real_inner_smul_left, real_inner_smul_right, inner_perp_self, mul_zero, mul_zero]
  calc
    ‖a • u + b • perp u‖ ^ 2 = ‖a • u‖ ^ 2 + ‖b • perp u‖ ^ 2 := by
      simpa [pow_two] using (norm_add_sq_eq_norm_sq_add_norm_sq_real horth)
    _ = (a ^ 2 + b ^ 2) * ‖u‖ ^ 2 := by
      rw [norm_smul, norm_smul, norm_perp]
      rw [Real.norm_eq_abs, Real.norm_eq_abs, mul_pow, mul_pow, sq_abs, sq_abs]
      ring

private lemma pt_vsub_pt (R u : Plane) (x₁ y₁ x₀ y₀ : ℝ) :
    (pt R u x₁ y₁) -ᵥ (pt R u x₀ y₀) = (x₁ - x₀) • u + (y₁ - y₀) • perp u := by
  simp [pt, vpt, sub_smul]
  abel

private lemma dist_pt_sq (R u : Plane) (x₁ y₁ x₀ y₀ : ℝ) :
    dist (pt R u x₁ y₁) (pt R u x₀ y₀) ^ 2 =
      (((x₁ - x₀) ^ 2 + (y₁ - y₀) ^ 2) * ‖u‖ ^ 2) := by
  rw [dist_eq_norm_vsub, pt_vsub_pt, norm_sq_combo]

private lemma dist_pt_eq_of_coeff (R u : Plane) (x₁ y₁ x₂ y₂ x₀ y₀ : ℝ)
    (hcoeff : (x₁ - x₀) ^ 2 + (y₁ - y₀) ^ 2 =
      (x₂ - x₀) ^ 2 + (y₂ - y₀) ^ 2) :
    dist (pt R u x₁ y₁) (pt R u x₀ y₀) =
      dist (pt R u x₂ y₂) (pt R u x₀ y₀) := by
  apply (sq_eq_sq₀ dist_nonneg dist_nonneg).1
  rw [dist_pt_sq, dist_pt_sq, hcoeff]

private lemma pt_ne_of_coeff_pos (R u : Plane) (hu : u ≠ 0) (x₁ y₁ x₀ y₀ : ℝ)
    (hpos : 0 < (x₁ - x₀) ^ 2 + (y₁ - y₀) ^ 2) :
    pt R u x₁ y₁ ≠ pt R u x₀ y₀ := by
  intro heq
  have hd : dist (pt R u x₁ y₁) (pt R u x₀ y₀) ^ 2 = 0 := by simp [heq]
  rw [dist_pt_sq] at hd
  have hnorm : 0 < ‖u‖ ^ 2 := sq_pos_of_ne_zero (by simpa using hu)
  nlinarith

private lemma color_of_center
    (color : Plane → Bool)
    (h : ∀ (s : Simplex ℝ Plane 2),
      (∀ i j : Fin 3, color (s.points i) = color (s.points j)) →
      color s.circumcenter = color (s.points 0))
    {o a b c : Plane} {r : ℝ}
    (ha : dist a o = r) (hb : dist b o = r) (hc : dist c o = r)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hba : color b = color a) (hca : color c = color a) :
    color o = color a := by
  have hcos : Cospherical ({a, b, c} : Set Plane) := by
    refine ⟨o, r, ?_⟩
    intro p hp
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
    rcases hp with rfl | rfl | rfl
    · exact ha
    · exact hb
    · exact hc
  have hind : AffineIndependent ℝ ![a, b, c] := hcos.affineIndependent_of_ne hab hac hbc
  let s : Simplex ℝ Plane 2 := ⟨![a, b, c], hind⟩
  have hspan : affineSpan ℝ (Set.range s.points) = ⊤ := by
    exact s.span_eq_top (by simp)
  have ho : o ∈ affineSpan ℝ (Set.range s.points) := by
    rw [hspan]
    exact trivial
  have hoc : o = s.circumcenter := by
    refine s.eq_circumcenter_of_dist_eq ho (r := r) ?_
    intro i
    fin_cases i <;> simp [s, ha, hb, hc]
  rw [hoc]
  exact h s (by
    intro i j
    fin_cases i <;> fin_cases j <;> simp [s, hba, hca])

/--
Suppose that each point in the plane is colored either red or green, subject to the following
condition: For every three noncollinear points $A$, $B$, $C$ of the same color, the center of the
circle passing through $A$, $B$, $C$ is also this color. Prove that all points of the plane are the
same color.
-/
theorem putnam_2025_b1
    (color : EuclideanSpace ℝ (Fin 2) → Bool)
    (h : ∀ (s : Simplex ℝ (EuclideanSpace ℝ (Fin 2)) 2),
      (∀ i j : Fin 3, color (s.points i) = color (s.points j)) →
      color s.circumcenter = color (s.points 0)) :
    ∃ c : Bool, ∀ P : EuclideanSpace ℝ (Fin 2), color P = c := by
  classical
  let R : Plane := 0
  by_cases hconst : ∀ P : Plane, color P = color R
  · exact ⟨color R, hconst⟩
  · push_neg at hconst
    obtain ⟨G, hG⟩ := hconst
    let u : Plane := G -ᵥ R
    have hRG : color R ≠ color G := hG.symm
    have hu : u ≠ 0 := by
      intro hu0
      have hGR : G = R := by simpa [u] using (vsub_eq_zero_iff_eq.mp hu0)
      exact hG (by rw [hGR])
    let P1 : Plane := pt R u 0 0
    let P2 : Plane := pt R u 1 0
    let P3 : Plane := pt R u (1 / 2) rt
    let P4 : Plane := pt R u (1 / 2) (-rt)
    have hP1 : P1 = R := by simp [P1, pt, vpt]
    have hP2 : P2 = G := by simp [P2, pt, vpt, u]
    have hP1P2 : color P1 ≠ color P2 := by
      rw [hP1, hP2]
      exact hRG
    have hnotRed : ¬ (color P3 = color P1 ∧ color P4 = color P1) := by
      rintro ⟨hP3red, hP4red⟩
      have dP3 : dist P3 P2 = dist P1 P2 := by
        simpa [P1, P2, P3] using
          dist_pt_eq_of_coeff R u (1 / 2) rt 0 0 1 0 (by nlinarith [rt_sq])
      have dP4 : dist P4 P2 = dist P1 P2 := by
        simpa [P1, P2, P4] using
          dist_pt_eq_of_coeff R u (1 / 2) (-rt) 0 0 1 0 (by nlinarith [rt_sq])
      have ne13 : P1 ≠ P3 := by
        simpa [P1, P3] using
          pt_ne_of_coeff_pos R u hu 0 0 (1 / 2) rt (by nlinarith [rt_sq])
      have ne14 : P1 ≠ P4 := by
        simpa [P1, P4] using
          pt_ne_of_coeff_pos R u hu 0 0 (1 / 2) (-rt) (by nlinarith [rt_sq])
      have ne34 : P3 ≠ P4 := by
        simpa [P3, P4] using
          pt_ne_of_coeff_pos R u hu (1 / 2) rt (1 / 2) (-rt) (by nlinarith [rt_sq])
      have hc := color_of_center color h (o := P2) (a := P1) (b := P3) (c := P4)
        (r := dist P1 P2) rfl dP3 dP4 ne13 ne14 ne34 hP3red hP4red
      exact hP1P2 hc.symm
    have hnotGreen : ¬ (color P3 = color P2 ∧ color P4 = color P2) := by
      rintro ⟨hP3green, hP4green⟩
      have dP3 : dist P3 P1 = dist P2 P1 := by
        simpa [P1, P2, P3] using
          dist_pt_eq_of_coeff R u (1 / 2) rt 1 0 0 0 (by nlinarith [rt_sq])
      have dP4 : dist P4 P1 = dist P2 P1 := by
        simpa [P1, P2, P4] using
          dist_pt_eq_of_coeff R u (1 / 2) (-rt) 1 0 0 0 (by nlinarith [rt_sq])
      have ne23 : P2 ≠ P3 := by
        simpa [P2, P3] using
          pt_ne_of_coeff_pos R u hu 1 0 (1 / 2) rt (by nlinarith [rt_sq])
      have ne24 : P2 ≠ P4 := by
        simpa [P2, P4] using
          pt_ne_of_coeff_pos R u hu 1 0 (1 / 2) (-rt) (by nlinarith [rt_sq])
      have ne34 : P3 ≠ P4 := by
        simpa [P3, P4] using
          pt_ne_of_coeff_pos R u hu (1 / 2) rt (1 / 2) (-rt) (by nlinarith [rt_sq])
      have hc := color_of_center color h (o := P1) (a := P2) (b := P3) (c := P4)
        (r := dist P2 P1) rfl dP3 dP4 ne23 ne24 ne34 hP3green hP4green
      exact hP1P2 hc
    have hconfig : ∀ s : ℝ, s ^ 2 = (3 : ℝ) / 4 →
        color (pt R u (1 / 2) (-s)) = color P1 →
        color (pt R u (1 / 2) s) = color P2 → False := by
      intro s hs hAred hBgreen
      let A : Plane := pt R u (1 / 2) (-s)
      let B : Plane := pt R u (1 / 2) s
      let P5 : Plane := pt R u (-1 / 2) s
      let P6 : Plane := pt R u 0 (2 * s)
      let P7 : Plane := pt R u (3 / 2) s
      let P8 : Plane := pt R u (3 / 2) (-s)
      have hBgreen' : color B = color P2 := by simpa [B] using hBgreen
      have hAred' : color A = color P1 := by simpa [A] using hAred
      have hP5red : color P5 = color P1 := by
        by_contra hP5notRed
        have hP5green : color P5 = color P2 := bool_eq_of_ne_of_ne hP1P2 hP5notRed
        have dB : dist B P1 = dist P2 P1 := by
          simpa [B, P1, P2] using
            dist_pt_eq_of_coeff R u (1 / 2) s 1 0 0 0 (by nlinarith [hs])
        have dP5 : dist P5 P1 = dist P2 P1 := by
          simpa [P5, P1, P2] using
            dist_pt_eq_of_coeff R u (-1 / 2) s 1 0 0 0 (by nlinarith [hs])
        have ne2B : P2 ≠ B := by
          simpa [P2, B] using
            pt_ne_of_coeff_pos R u hu 1 0 (1 / 2) s (by nlinarith [hs])
        have ne25 : P2 ≠ P5 := by
          simpa [P2, P5] using
            pt_ne_of_coeff_pos R u hu 1 0 (-1 / 2) s (by nlinarith [hs])
        have neB5 : B ≠ P5 := by
          simpa [B, P5] using
            pt_ne_of_coeff_pos R u hu (1 / 2) s (-1 / 2) s (by norm_num)
        have hc := color_of_center color h (o := P1) (a := P2) (b := B) (c := P5)
          (r := dist P2 P1) rfl dB dP5 ne2B ne25 neB5 hBgreen' hP5green
        exact hP1P2 hc
      have hP6green : color P6 = color P2 := by
        have hP6notRed : color P6 ≠ color P1 := by
          intro hP6red
          have dP5 : dist P5 B = dist P1 B := by
            simpa [P5, P1, B] using
              dist_pt_eq_of_coeff R u (-1 / 2) s 0 0 (1 / 2) s (by nlinarith [hs])
          have dP6 : dist P6 B = dist P1 B := by
            simpa [P6, P1, B] using
              dist_pt_eq_of_coeff R u 0 (2 * s) 0 0 (1 / 2) s (by nlinarith [hs])
          have ne15 : P1 ≠ P5 := by
            simpa [P1, P5] using
              pt_ne_of_coeff_pos R u hu 0 0 (-1 / 2) s (by nlinarith [hs])
          have ne16 : P1 ≠ P6 := by
            simpa [P1, P6] using
              pt_ne_of_coeff_pos R u hu 0 0 0 (2 * s) (by nlinarith [hs])
          have ne56 : P5 ≠ P6 := by
            simpa [P5, P6] using
              pt_ne_of_coeff_pos R u hu (-1 / 2) s 0 (2 * s) (by nlinarith [hs])
          have hc := color_of_center color h (o := B) (a := P1) (b := P5) (c := P6)
            (r := dist P1 B) rfl dP5 dP6 ne15 ne16 ne56 hP5red hP6red
          exact hP1P2 (hc.symm.trans hBgreen')
        exact bool_eq_of_ne_of_ne hP1P2 hP6notRed
      have hP7green : color P7 = color P2 := by
        have hP7notRed : color P7 ≠ color P1 := by
          intro hP7red
          have dP5 : dist P5 B = dist P1 B := by
            simpa [P5, P1, B] using
              dist_pt_eq_of_coeff R u (-1 / 2) s 0 0 (1 / 2) s (by nlinarith [hs])
          have dP7 : dist P7 B = dist P1 B := by
            simpa [P7, P1, B] using
              dist_pt_eq_of_coeff R u (3 / 2) s 0 0 (1 / 2) s (by nlinarith [hs])
          have ne15 : P1 ≠ P5 := by
            simpa [P1, P5] using
              pt_ne_of_coeff_pos R u hu 0 0 (-1 / 2) s (by nlinarith [hs])
          have ne17 : P1 ≠ P7 := by
            simpa [P1, P7] using
              pt_ne_of_coeff_pos R u hu 0 0 (3 / 2) s (by nlinarith [hs])
          have ne57 : P5 ≠ P7 := by
            simpa [P5, P7] using
              pt_ne_of_coeff_pos R u hu (-1 / 2) s (3 / 2) s (by norm_num)
          have hc := color_of_center color h (o := B) (a := P1) (b := P5) (c := P7)
            (r := dist P1 B) rfl dP5 dP7 ne15 ne17 ne57 hP5red hP7red
          exact hP1P2 (hc.symm.trans hBgreen')
        exact bool_eq_of_ne_of_ne hP1P2 hP7notRed
      have hP8green : color P8 = color P2 := by
        have hP8notRed : color P8 ≠ color P1 := by
          intro hP8red
          have dA : dist A P2 = dist P1 P2 := by
            simpa [A, P1, P2] using
              dist_pt_eq_of_coeff R u (1 / 2) (-s) 0 0 1 0 (by nlinarith [hs])
          have dP8 : dist P8 P2 = dist P1 P2 := by
            simpa [P8, P1, P2] using
              dist_pt_eq_of_coeff R u (3 / 2) (-s) 0 0 1 0 (by nlinarith [hs])
          have ne1A : P1 ≠ A := by
            simpa [P1, A] using
              pt_ne_of_coeff_pos R u hu 0 0 (1 / 2) (-s) (by nlinarith [hs])
          have ne18 : P1 ≠ P8 := by
            simpa [P1, P8] using
              pt_ne_of_coeff_pos R u hu 0 0 (3 / 2) (-s) (by nlinarith [hs])
          have neA8 : A ≠ P8 := by
            simpa [A, P8] using
              pt_ne_of_coeff_pos R u hu (1 / 2) (-s) (3 / 2) (-s) (by norm_num)
          have hc := color_of_center color h (o := P2) (a := P1) (b := A) (c := P8)
            (r := dist P1 P2) rfl dA dP8 ne1A ne18 neA8 hAred' hP8red
          exact hP1P2 hc.symm
        exact bool_eq_of_ne_of_ne hP1P2 hP8notRed
      have dP7 : dist P7 P1 = dist P6 P1 := by
        simpa [P7, P6, P1] using
          dist_pt_eq_of_coeff R u (3 / 2) s 0 (2 * s) 0 0 (by nlinarith [hs])
      have dP8 : dist P8 P1 = dist P6 P1 := by
        simpa [P8, P6, P1] using
          dist_pt_eq_of_coeff R u (3 / 2) (-s) 0 (2 * s) 0 0 (by nlinarith [hs])
      have ne67 : P6 ≠ P7 := by
        simpa [P6, P7] using
          pt_ne_of_coeff_pos R u hu 0 (2 * s) (3 / 2) s (by nlinarith [hs])
      have ne68 : P6 ≠ P8 := by
        simpa [P6, P8] using
          pt_ne_of_coeff_pos R u hu 0 (2 * s) (3 / 2) (-s) (by nlinarith [hs])
      have ne78 : P7 ≠ P8 := by
        simpa [P7, P8] using
          pt_ne_of_coeff_pos R u hu (3 / 2) s (3 / 2) (-s) (by nlinarith [hs])
      have hc := color_of_center color h (o := P1) (a := P6) (b := P7) (c := P8)
        (r := dist P6 P1) rfl dP7 dP8 ne67 ne68 ne78
        (hP7green.trans hP6green.symm) (hP8green.trans hP6green.symm)
      exact hP1P2 (hc.trans hP6green)
    by_cases hP3red : color P3 = color P1
    · have hP4notRed : color P4 ≠ color P1 := by
        intro hP4red
        exact hnotRed ⟨hP3red, hP4red⟩
      have hP4green : color P4 = color P2 := bool_eq_of_ne_of_ne hP1P2 hP4notRed
      exact False.elim (hconfig (-rt) (by nlinarith [rt_sq])
        (by simpa [P3, one_div] using hP3red) (by simpa [P4, one_div] using hP4green))
    · have hP3green : color P3 = color P2 := bool_eq_of_ne_of_ne hP1P2 hP3red
      have hP4red : color P4 = color P1 := by
        by_contra hP4notRed
        have hP4green : color P4 = color P2 := bool_eq_of_ne_of_ne hP1P2 hP4notRed
        exact hnotGreen ⟨hP3green, hP4green⟩
      exact False.elim (hconfig rt rt_sq
        (by simpa [P4, one_div] using hP4red) (by simpa [P3, one_div] using hP3green))

end
