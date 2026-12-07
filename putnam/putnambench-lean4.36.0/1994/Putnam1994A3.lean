import Mathlib

open Filter Topology

noncomputable section

private abbrev putnam_1994_a3_delta : ℝ := 2 - Real.sqrt 2
private abbrev putnam_1994_a3_r : ℝ := Real.sqrt 2 - 1
private abbrev putnam_1994_a3_plane := EuclideanSpace ℝ (Fin 2)

private abbrev putnam_1994_a3_A : putnam_1994_a3_plane := !₂[1, 0]
private abbrev putnam_1994_a3_B : putnam_1994_a3_plane := !₂[0, 0]
private abbrev putnam_1994_a3_C : putnam_1994_a3_plane := !₂[0, 1]
private abbrev putnam_1994_a3_D : putnam_1994_a3_plane := !₂[putnam_1994_a3_r, 0]
private abbrev putnam_1994_a3_E : putnam_1994_a3_plane :=
  !₂[putnam_1994_a3_delta, putnam_1994_a3_r]
private abbrev putnam_1994_a3_F : putnam_1994_a3_plane :=
  !₂[putnam_1994_a3_r, putnam_1994_a3_delta]
private abbrev putnam_1994_a3_G : putnam_1994_a3_plane := !₂[0, putnam_1994_a3_r]

private abbrev putnam_1994_a3_triangle_vertices : Set putnam_1994_a3_plane :=
  ({!₂[0, 0], !₂[1, 0], !₂[0, 1]} : Set putnam_1994_a3_plane)

private lemma putnam_1994_a3_delta_nonneg : 0 ≤ putnam_1994_a3_delta := by
  dsimp [putnam_1994_a3_delta]
  nlinarith [Real.sqrt_two_lt_three_halves]

private lemma putnam_1994_a3_delta_le_one : putnam_1994_a3_delta ≤ 1 := by
  dsimp [putnam_1994_a3_delta]
  nlinarith [Real.one_lt_sqrt_two]

private lemma putnam_1994_a3_r_nonneg : 0 ≤ putnam_1994_a3_r := by
  dsimp [putnam_1994_a3_r]
  nlinarith [Real.one_lt_sqrt_two]

private lemma putnam_1994_a3_r_le_one : putnam_1994_a3_r ≤ 1 := by
  dsimp [putnam_1994_a3_r]
  nlinarith [Real.sqrt_two_lt_three_halves]

private lemma putnam_1994_a3_sqrt_two_sq : (Real.sqrt 2) ^ 2 = (2 : ℝ) :=
  Real.sq_sqrt (by norm_num)

private lemma putnam_1994_a3_delta_le_dist_of_sq_le {x₁ y₁ x₂ y₂ : ℝ}
    (h : putnam_1994_a3_delta ^ 2 ≤ (x₁ - x₂) ^ 2 + (y₁ - y₂) ^ 2) :
    putnam_1994_a3_delta ≤ dist (!₂[x₁, y₁] : putnam_1994_a3_plane) !₂[x₂, y₂] := by
  have hdist : dist (!₂[x₁, y₁] : putnam_1994_a3_plane) !₂[x₂, y₂] =
      √((x₁ - x₂) ^ 2 + (y₁ - y₂) ^ 2) := by
    rw [dist_eq_norm]
    simp [PiLp.norm_eq_of_L2, Real.norm_eq_abs]
  rw [hdist]
  exact (Real.le_sqrt putnam_1994_a3_delta_nonneg (by positivity)).2 h

private lemma putnam_1994_a3_dist_A_B :
    putnam_1994_a3_delta ≤ dist putnam_1994_a3_A putnam_1994_a3_B := by
  apply putnam_1994_a3_delta_le_dist_of_sq_le
  dsimp [putnam_1994_a3_A, putnam_1994_a3_B, putnam_1994_a3_delta]
  ring_nf
  nlinarith [putnam_1994_a3_sqrt_two_sq, Real.sqrt_nonneg (2 : ℝ)]

private lemma putnam_1994_a3_dist_A_C :
    putnam_1994_a3_delta ≤ dist putnam_1994_a3_A putnam_1994_a3_C := by
  apply putnam_1994_a3_delta_le_dist_of_sq_le
  dsimp [putnam_1994_a3_A, putnam_1994_a3_C, putnam_1994_a3_delta]
  ring_nf
  nlinarith [putnam_1994_a3_sqrt_two_sq, Real.sqrt_nonneg (2 : ℝ)]

private lemma putnam_1994_a3_dist_B_C :
    putnam_1994_a3_delta ≤ dist putnam_1994_a3_B putnam_1994_a3_C := by
  apply putnam_1994_a3_delta_le_dist_of_sq_le
  dsimp [putnam_1994_a3_B, putnam_1994_a3_C, putnam_1994_a3_delta]
  ring_nf
  nlinarith [putnam_1994_a3_sqrt_two_sq, Real.sqrt_nonneg (2 : ℝ)]

private lemma putnam_1994_a3_dist_E_A :
    putnam_1994_a3_delta ≤ dist putnam_1994_a3_E putnam_1994_a3_A := by
  apply putnam_1994_a3_delta_le_dist_of_sq_le
  dsimp [putnam_1994_a3_E, putnam_1994_a3_A, putnam_1994_a3_r, putnam_1994_a3_delta]
  ring_nf
  nlinarith [putnam_1994_a3_sqrt_two_sq, Real.sqrt_nonneg (2 : ℝ)]

private lemma putnam_1994_a3_dist_E_B :
    putnam_1994_a3_delta ≤ dist putnam_1994_a3_E putnam_1994_a3_B := by
  apply putnam_1994_a3_delta_le_dist_of_sq_le
  dsimp [putnam_1994_a3_E, putnam_1994_a3_B, putnam_1994_a3_r, putnam_1994_a3_delta]
  ring_nf
  nlinarith [putnam_1994_a3_sqrt_two_sq, Real.sqrt_nonneg (2 : ℝ)]

private lemma putnam_1994_a3_dist_E_C :
    putnam_1994_a3_delta ≤ dist putnam_1994_a3_E putnam_1994_a3_C := by
  apply putnam_1994_a3_delta_le_dist_of_sq_le
  dsimp [putnam_1994_a3_E, putnam_1994_a3_C, putnam_1994_a3_r, putnam_1994_a3_delta]
  ring_nf
  nlinarith [putnam_1994_a3_sqrt_two_sq, Real.sqrt_nonneg (2 : ℝ)]

private lemma putnam_1994_a3_dist_F_A :
    putnam_1994_a3_delta ≤ dist putnam_1994_a3_F putnam_1994_a3_A := by
  apply putnam_1994_a3_delta_le_dist_of_sq_le
  dsimp [putnam_1994_a3_F, putnam_1994_a3_A, putnam_1994_a3_r, putnam_1994_a3_delta]
  ring_nf
  nlinarith [putnam_1994_a3_sqrt_two_sq, Real.sqrt_nonneg (2 : ℝ)]

private lemma putnam_1994_a3_dist_F_B :
    putnam_1994_a3_delta ≤ dist putnam_1994_a3_F putnam_1994_a3_B := by
  apply putnam_1994_a3_delta_le_dist_of_sq_le
  dsimp [putnam_1994_a3_F, putnam_1994_a3_B, putnam_1994_a3_r, putnam_1994_a3_delta]
  ring_nf
  nlinarith [putnam_1994_a3_sqrt_two_sq, Real.sqrt_nonneg (2 : ℝ)]

private lemma putnam_1994_a3_dist_F_C :
    putnam_1994_a3_delta ≤ dist putnam_1994_a3_F putnam_1994_a3_C := by
  apply putnam_1994_a3_delta_le_dist_of_sq_le
  dsimp [putnam_1994_a3_F, putnam_1994_a3_C, putnam_1994_a3_r, putnam_1994_a3_delta]
  ring_nf
  nlinarith [putnam_1994_a3_sqrt_two_sq, Real.sqrt_nonneg (2 : ℝ)]

private lemma putnam_1994_a3_dist_D_A :
    putnam_1994_a3_delta ≤ dist putnam_1994_a3_D putnam_1994_a3_A := by
  apply putnam_1994_a3_delta_le_dist_of_sq_le
  dsimp [putnam_1994_a3_D, putnam_1994_a3_A, putnam_1994_a3_r, putnam_1994_a3_delta]
  ring_nf
  nlinarith [putnam_1994_a3_sqrt_two_sq, Real.sqrt_nonneg (2 : ℝ)]

private lemma putnam_1994_a3_dist_D_C :
    putnam_1994_a3_delta ≤ dist putnam_1994_a3_D putnam_1994_a3_C := by
  apply putnam_1994_a3_delta_le_dist_of_sq_le
  dsimp [putnam_1994_a3_D, putnam_1994_a3_C, putnam_1994_a3_r, putnam_1994_a3_delta]
  ring_nf
  nlinarith [putnam_1994_a3_sqrt_two_sq, Real.sqrt_nonneg (2 : ℝ)]

private lemma putnam_1994_a3_dist_D_F :
    putnam_1994_a3_delta ≤ dist putnam_1994_a3_D putnam_1994_a3_F := by
  apply putnam_1994_a3_delta_le_dist_of_sq_le
  dsimp [putnam_1994_a3_D, putnam_1994_a3_F, putnam_1994_a3_r, putnam_1994_a3_delta]
  ring_nf
  nlinarith [putnam_1994_a3_sqrt_two_sq, Real.sqrt_nonneg (2 : ℝ)]

private lemma putnam_1994_a3_dist_G_A :
    putnam_1994_a3_delta ≤ dist putnam_1994_a3_G putnam_1994_a3_A := by
  apply putnam_1994_a3_delta_le_dist_of_sq_le
  dsimp [putnam_1994_a3_G, putnam_1994_a3_A, putnam_1994_a3_r, putnam_1994_a3_delta]
  ring_nf
  nlinarith [putnam_1994_a3_sqrt_two_sq, Real.sqrt_nonneg (2 : ℝ)]

private lemma putnam_1994_a3_dist_G_C :
    putnam_1994_a3_delta ≤ dist putnam_1994_a3_G putnam_1994_a3_C := by
  apply putnam_1994_a3_delta_le_dist_of_sq_le
  dsimp [putnam_1994_a3_G, putnam_1994_a3_C, putnam_1994_a3_r, putnam_1994_a3_delta]
  ring_nf
  nlinarith [putnam_1994_a3_sqrt_two_sq, Real.sqrt_nonneg (2 : ℝ)]

private lemma putnam_1994_a3_dist_G_E :
    putnam_1994_a3_delta ≤ dist putnam_1994_a3_G putnam_1994_a3_E := by
  apply putnam_1994_a3_delta_le_dist_of_sq_le
  dsimp [putnam_1994_a3_G, putnam_1994_a3_E, putnam_1994_a3_r, putnam_1994_a3_delta]
  ring_nf
  nlinarith [putnam_1994_a3_sqrt_two_sq, Real.sqrt_nonneg (2 : ℝ)]

private lemma putnam_1994_a3_dist_D_G :
    putnam_1994_a3_delta ≤ dist putnam_1994_a3_D putnam_1994_a3_G := by
  apply putnam_1994_a3_delta_le_dist_of_sq_le
  dsimp [putnam_1994_a3_D, putnam_1994_a3_G, putnam_1994_a3_r, putnam_1994_a3_delta]
  ring_nf
  nlinarith [putnam_1994_a3_sqrt_two_sq, Real.sqrt_nonneg (2 : ℝ)]

private lemma putnam_1994_a3_A_mem_hull :
    putnam_1994_a3_A ∈ convexHull ℝ putnam_1994_a3_triangle_vertices := by
  exact (subset_convexHull ℝ putnam_1994_a3_triangle_vertices) (by
    simp [putnam_1994_a3_triangle_vertices, putnam_1994_a3_A])

private lemma putnam_1994_a3_B_mem_hull :
    putnam_1994_a3_B ∈ convexHull ℝ putnam_1994_a3_triangle_vertices := by
  exact (subset_convexHull ℝ putnam_1994_a3_triangle_vertices) (by
    simp [putnam_1994_a3_triangle_vertices, putnam_1994_a3_B])

private lemma putnam_1994_a3_C_mem_hull :
    putnam_1994_a3_C ∈ convexHull ℝ putnam_1994_a3_triangle_vertices := by
  exact (subset_convexHull ℝ putnam_1994_a3_triangle_vertices) (by
    simp [putnam_1994_a3_triangle_vertices, putnam_1994_a3_C])

private lemma putnam_1994_a3_D_mem_hull :
    putnam_1994_a3_D ∈ convexHull ℝ putnam_1994_a3_triangle_vertices := by
  apply segment_subset_convexHull (s := putnam_1994_a3_triangle_vertices)
    (x := putnam_1994_a3_A) (y := putnam_1994_a3_B)
  · simp [putnam_1994_a3_triangle_vertices, putnam_1994_a3_A]
  · simp [putnam_1994_a3_triangle_vertices, putnam_1994_a3_B]
  · rw [segment_eq_image_lineMap]
    refine ⟨putnam_1994_a3_delta,
      ⟨putnam_1994_a3_delta_nonneg, putnam_1994_a3_delta_le_one⟩, ?_⟩
    ext i
    fin_cases i
    · simp [putnam_1994_a3_r, putnam_1994_a3_delta, AffineMap.lineMap_apply_module]
      ring
    · simp [putnam_1994_a3_r, putnam_1994_a3_delta, AffineMap.lineMap_apply_module]

private lemma putnam_1994_a3_E_mem_hull :
    putnam_1994_a3_E ∈ convexHull ℝ putnam_1994_a3_triangle_vertices := by
  apply segment_subset_convexHull (s := putnam_1994_a3_triangle_vertices)
    (x := putnam_1994_a3_A) (y := putnam_1994_a3_C)
  · simp [putnam_1994_a3_triangle_vertices, putnam_1994_a3_A]
  · simp [putnam_1994_a3_triangle_vertices, putnam_1994_a3_C]
  · rw [segment_eq_image_lineMap]
    refine ⟨putnam_1994_a3_r,
      ⟨putnam_1994_a3_r_nonneg, putnam_1994_a3_r_le_one⟩, ?_⟩
    ext i
    fin_cases i
    · simp [putnam_1994_a3_r, putnam_1994_a3_delta, AffineMap.lineMap_apply_module]
      ring
    · simp [putnam_1994_a3_r, putnam_1994_a3_delta, AffineMap.lineMap_apply_module]

private lemma putnam_1994_a3_F_mem_hull :
    putnam_1994_a3_F ∈ convexHull ℝ putnam_1994_a3_triangle_vertices := by
  apply segment_subset_convexHull (s := putnam_1994_a3_triangle_vertices)
    (x := putnam_1994_a3_A) (y := putnam_1994_a3_C)
  · simp [putnam_1994_a3_triangle_vertices, putnam_1994_a3_A]
  · simp [putnam_1994_a3_triangle_vertices, putnam_1994_a3_C]
  · rw [segment_eq_image_lineMap]
    refine ⟨putnam_1994_a3_delta,
      ⟨putnam_1994_a3_delta_nonneg, putnam_1994_a3_delta_le_one⟩, ?_⟩
    ext i
    fin_cases i
    · simp [putnam_1994_a3_r, putnam_1994_a3_delta, AffineMap.lineMap_apply_module]
      ring
    · simp [putnam_1994_a3_r, putnam_1994_a3_delta, AffineMap.lineMap_apply_module]

private lemma putnam_1994_a3_G_mem_hull :
    putnam_1994_a3_G ∈ convexHull ℝ putnam_1994_a3_triangle_vertices := by
  apply segment_subset_convexHull (s := putnam_1994_a3_triangle_vertices)
    (x := putnam_1994_a3_C) (y := putnam_1994_a3_B)
  · simp [putnam_1994_a3_triangle_vertices, putnam_1994_a3_C]
  · simp [putnam_1994_a3_triangle_vertices, putnam_1994_a3_B]
  · rw [segment_eq_image_lineMap]
    refine ⟨putnam_1994_a3_delta,
      ⟨putnam_1994_a3_delta_nonneg, putnam_1994_a3_delta_le_one⟩, ?_⟩
    ext i
    fin_cases i
    · simp [putnam_1994_a3_r, putnam_1994_a3_delta, AffineMap.lineMap_apply_module]
    · simp [putnam_1994_a3_r, putnam_1994_a3_delta, AffineMap.lineMap_apply_module]
      ring

private lemma putnam_1994_a3_fin4_eq_of_ne_three {a b c x y : Fin 4}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hxa : x ≠ a) (hxb : x ≠ b) (hxc : x ≠ c)
    (hya : y ≠ a) (hyb : y ≠ b) (hyc : y ≠ c) : x = y := by
  apply Fin.ext
  have habv : a.val ≠ b.val := by intro h; exact hab (Fin.ext h)
  have hacv : a.val ≠ c.val := by intro h; exact hac (Fin.ext h)
  have hbcv : b.val ≠ c.val := by intro h; exact hbc (Fin.ext h)
  have hxav : x.val ≠ a.val := by intro h; exact hxa (Fin.ext h)
  have hxbv : x.val ≠ b.val := by intro h; exact hxb (Fin.ext h)
  have hxcv : x.val ≠ c.val := by intro h; exact hxc (Fin.ext h)
  have hyav : y.val ≠ a.val := by intro h; exact hya (Fin.ext h)
  have hybv : y.val ≠ b.val := by intro h; exact hyb (Fin.ext h)
  have hycv : y.val ≠ c.val := by intro h; exact hyc (Fin.ext h)
  omega

-- Note: The formalization here differs slightly from the original problem statement, in that T is the entire triangle, not just the sides. We adopt the former interpretation because it is simpler to state and maintains the difficulty of the problem.
/--
Show that if the points of an isosceles right triangle of side length $1$ are each colored with one of four colors, then there must be two points of the same color which are at least a distance $2-\sqrt{2}$ apart.
-/
theorem putnam_1994_a3
(T : Set (EuclideanSpace ℝ (Fin 2)))
(hT : T = convexHull ℝ {!₂[0,0], !₂[1,0], !₂[0,1]})
(Tcolors : T → Fin 4)
: ∃ p q : T, Tcolors p = Tcolors q ∧ dist p.1 q.1 ≥ 2 - Real.sqrt 2 :=
by
  classical
  by_contra hnone
  let inT {P : putnam_1994_a3_plane}
      (hP : P ∈ convexHull ℝ putnam_1994_a3_triangle_vertices) : P ∈ T := by
    rw [hT]
    exact hP
  let A : T := ⟨putnam_1994_a3_A, inT putnam_1994_a3_A_mem_hull⟩
  let B : T := ⟨putnam_1994_a3_B, inT putnam_1994_a3_B_mem_hull⟩
  let C : T := ⟨putnam_1994_a3_C, inT putnam_1994_a3_C_mem_hull⟩
  let D : T := ⟨putnam_1994_a3_D, inT putnam_1994_a3_D_mem_hull⟩
  let E : T := ⟨putnam_1994_a3_E, inT putnam_1994_a3_E_mem_hull⟩
  let F : T := ⟨putnam_1994_a3_F, inT putnam_1994_a3_F_mem_hull⟩
  let G : T := ⟨putnam_1994_a3_G, inT putnam_1994_a3_G_mem_hull⟩
  have hneq_of_dist_ge {p q : T}
      (hd : putnam_1994_a3_delta ≤ dist p.1 q.1) : Tcolors p ≠ Tcolors q := by
    intro hcolor
    exact hnone ⟨p, q, hcolor, by simpa [putnam_1994_a3_delta] using hd⟩
  have hAB : Tcolors A ≠ Tcolors B :=
    hneq_of_dist_ge (by simpa [A, B] using putnam_1994_a3_dist_A_B)
  have hAC : Tcolors A ≠ Tcolors C :=
    hneq_of_dist_ge (by simpa [A, C] using putnam_1994_a3_dist_A_C)
  have hBC : Tcolors B ≠ Tcolors C :=
    hneq_of_dist_ge (by simpa [B, C] using putnam_1994_a3_dist_B_C)
  have hEA : Tcolors E ≠ Tcolors A :=
    hneq_of_dist_ge (by simpa [E, A] using putnam_1994_a3_dist_E_A)
  have hEB : Tcolors E ≠ Tcolors B :=
    hneq_of_dist_ge (by simpa [E, B] using putnam_1994_a3_dist_E_B)
  have hEC : Tcolors E ≠ Tcolors C :=
    hneq_of_dist_ge (by simpa [E, C] using putnam_1994_a3_dist_E_C)
  have hFA : Tcolors F ≠ Tcolors A :=
    hneq_of_dist_ge (by simpa [F, A] using putnam_1994_a3_dist_F_A)
  have hFB : Tcolors F ≠ Tcolors B :=
    hneq_of_dist_ge (by simpa [F, B] using putnam_1994_a3_dist_F_B)
  have hFC : Tcolors F ≠ Tcolors C :=
    hneq_of_dist_ge (by simpa [F, C] using putnam_1994_a3_dist_F_C)
  have hEF : Tcolors E = Tcolors F :=
    putnam_1994_a3_fin4_eq_of_ne_three hAB hAC hBC hEA hEB hEC hFA hFB hFC
  have hDA : Tcolors D ≠ Tcolors A :=
    hneq_of_dist_ge (by simpa [D, A] using putnam_1994_a3_dist_D_A)
  have hDC : Tcolors D ≠ Tcolors C :=
    hneq_of_dist_ge (by simpa [D, C] using putnam_1994_a3_dist_D_C)
  have hDF : Tcolors D ≠ Tcolors F :=
    hneq_of_dist_ge (by simpa [D, F] using putnam_1994_a3_dist_D_F)
  have hDB : Tcolors D = Tcolors B :=
    putnam_1994_a3_fin4_eq_of_ne_three
      (a := Tcolors A) (b := Tcolors C) (c := Tcolors F)
      (x := Tcolors D) (y := Tcolors B)
      hAC (Ne.symm hFA) (Ne.symm hFC) hDA hDC hDF (Ne.symm hAB) hBC (Ne.symm hFB)
  have hGA : Tcolors G ≠ Tcolors A :=
    hneq_of_dist_ge (by simpa [G, A] using putnam_1994_a3_dist_G_A)
  have hGC : Tcolors G ≠ Tcolors C :=
    hneq_of_dist_ge (by simpa [G, C] using putnam_1994_a3_dist_G_C)
  have hGE : Tcolors G ≠ Tcolors E :=
    hneq_of_dist_ge (by simpa [G, E] using putnam_1994_a3_dist_G_E)
  have hGB : Tcolors G = Tcolors B :=
    putnam_1994_a3_fin4_eq_of_ne_three
      (a := Tcolors A) (b := Tcolors C) (c := Tcolors E)
      (x := Tcolors G) (y := Tcolors B)
      hAC (Ne.symm hEA) (Ne.symm hEC) hGA hGC hGE (Ne.symm hAB) hBC (Ne.symm hEB)
  have hDG : Tcolors D ≠ Tcolors G :=
    hneq_of_dist_ge (by simpa [D, G] using putnam_1994_a3_dist_D_G)
  exact hDG (hDB.trans hGB.symm)
