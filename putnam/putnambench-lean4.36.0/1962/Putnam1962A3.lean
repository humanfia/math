import Mathlib

open MeasureTheory

set_option maxHeartbeats 1000000

private lemma lineMap_eq_of_mem_segment_dist_ratio
    {x y z : EuclideanSpace ℝ (Fin 2)} {k : ℝ}
    (hxz : x ≠ z) (hk : 0 < k)
    (hyseg : y ∈ segment ℝ x z)
    (hratio : dist z y / dist y x = k) :
    y = AffineMap.lineMap x z (1 / (k + 1)) := by
  rw [segment_eq_image_lineMap] at hyseg
  rcases hyseg with ⟨t, ht, hty⟩
  have ht0 : 0 ≤ t := ht.1
  have ht1 : t ≤ 1 := ht.2
  have hd : dist x z ≠ 0 := by
    simpa [dist_eq_zero] using hxz
  have hratio_dist : ‖1 - t‖ * dist x z / (‖t‖ * dist x z) = k := by
    rw [← hty] at hratio
    rwa [dist_right_lineMap, dist_lineMap_left] at hratio
  have ht_ne : t ≠ 0 := by
    intro ht_eq
    rw [ht_eq] at hratio_dist
    simp at hratio_dist
    linarith
  have hratio' : (1 - t) / t = k := by
    rw [Real.norm_of_nonneg (sub_nonneg.mpr ht1), Real.norm_of_nonneg ht0] at hratio_dist
    field_simp [hd, ht_ne] at hratio_dist ⊢
    linarith
  have hk1 : k + 1 ≠ 0 := by linarith
  have ht_eq : t = 1 / (k + 1) := by
    have hlin : 1 - t = k * t := by
      field_simp [ht_ne] at hratio'
      linarith
    rw [eq_div_iff hk1]
    linarith
  rw [← hty, ht_eq]

private lemma coord_eq_smul_coord_of_mem_segment
    {b : AffineBasis (Fin 3) ℝ (EuclideanSpace ℝ (Fin 2))}
    {x y p : EuclideanSpace ℝ (Fin 2)} {i j : Fin 3} {c : ℝ}
    (hp : p ∈ segment ℝ x y)
    (hx : b.coord i x = c * b.coord j x)
    (hy : b.coord i y = c * b.coord j y) :
    b.coord i p = c * b.coord j p := by
  rw [segment_eq_image_lineMap] at hp
  rcases hp with ⟨t, -, htp⟩
  rw [← htp]
  rw [(b.coord i).apply_lineMap x y t, (b.coord j).apply_lineMap x y t]
  rw [hx, hy]
  rw [AffineMap.lineMap_apply_ring, AffineMap.lineMap_apply_ring]
  ring

private lemma bary_coords_of_relations {a b c k : ℝ}
    (hk : 0 < k) (hsum : a + b + c = 1)
    (ha : a = k * b) (hc : c = k * a) :
    b = 1 / (k ^ 2 + k + 1) ∧
      a = k / (k ^ 2 + k + 1) ∧
      c = k ^ 2 / (k ^ 2 + k + 1) := by
  let D := k ^ 2 + k + 1
  have hDpos : 0 < D := by
    nlinarith [sq_nonneg k]
  have hDne : D ≠ 0 := hDpos.ne'
  have hbD : D * b = 1 := by
    dsimp [D]
    nlinarith
  have hb : b = 1 / D := by
    rw [eq_div_iff hDne]
    simpa [mul_comm] using hbD
  have ha' : a = k / D := by
    rw [ha, hb]
    field_simp [hDne]
  have hc' : c = k ^ 2 / D := by
    rw [hc, ha']
    field_simp [hDne]
  exact ⟨by simpa [D] using hb, by simpa [D] using ha', by simpa [D] using hc'⟩

private lemma affineMap_image_eq_translate_linear_image
    (f : EuclideanSpace ℝ (Fin 2) →ᵃ[ℝ] EuclideanSpace ℝ (Fin 2))
    (s : Set (EuclideanSpace ℝ (Fin 2))) :
    f '' s = (fun y => f 0 + y) '' (f.linear '' s) := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    refine ⟨f.linear x, ⟨x, hx, rfl⟩, ?_⟩
    simpa [add_comm] using (f.map_vadd (0 : EuclideanSpace ℝ (Fin 2)) x).symm
  · rintro ⟨_, ⟨x, hx, rfl⟩, hy⟩
    refine ⟨x, hx, ?_⟩
    rw [← hy]
    simpa [add_comm] using (f.map_vadd (0 : EuclideanSpace ℝ (Fin 2)) x)

private def fin2EquivFin3NeZero : Fin 2 ≃ {j : Fin 3 // j ≠ 0} where
  toFun
    | 0 => ⟨1, by decide⟩
    | 1 => ⟨2, by decide⟩
  invFun j := if (j : Fin 3) = 1 then 0 else 1
  left_inv i := by
    fin_cases i <;> simp
  right_inv j := by
    rcases j with ⟨j, hj⟩
    fin_cases j <;> simp at hj ⊢

/--
Let $\triangle ABC$ be a triangle in the Euclidean plane, with points $P$, $Q$, and $R$ lying on segments $\overline{BC}$, $\overline{CA}$, $\overline{AB}$ respectively such that $$\frac{AQ}{QC} = \frac{BR}{RA} = \frac{CP}{PB} = k$$ for some positive constant $k$. If $\triangle UVW$ is the triangle formed by parts of segments $\overline{AP}$, $\overline{BQ}$, and $\overline{CR}$, prove that $$\frac{[\triangle UVW]}{[\triangle ABC]} = \frac{(k - 1)^2}{k^2 + k + 1},$$ where $[\triangle]$ denotes the area of the triangle $\triangle$.
-/
theorem putnam_1962_a3
(A B C A' B' C' P Q R : EuclideanSpace ℝ (Fin 2))
(k : ℝ)
(hk : k > 0)
(hABC : ¬Collinear ℝ {A, B, C})
(hA' : A' ∈ segment ℝ B C ∧ dist C A' / dist A' B = k)
(hB' : B' ∈ segment ℝ C A ∧ dist A B' / dist B' C = k)
(hC' : C' ∈ segment ℝ A B ∧ dist B C' / dist C' A = k)
(hP : P ∈ segment ℝ B B' ∧ P ∈ segment ℝ C C')
(hQ : Q ∈ segment ℝ C C' ∧ Q ∈ segment ℝ A A')
(hR : R ∈ segment ℝ A A' ∧ R ∈ segment ℝ B B')
: (volume (convexHull ℝ {P, Q, R})).toReal / (volume (convexHull ℝ {A, B, C})).toReal = (k - 1)^2 / (k^2 + k + 1) :=
by
  classical
  let X : Fin 3 → EuclideanSpace ℝ (Fin 2) := ![A, B, C]
  have hAI : AffineIndependent ℝ X := by
    simpa [X] using (affineIndependent_iff_not_collinear_set (k := ℝ)).2 hABC
  have hcard : Fintype.card (Fin 3) = Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) + 1 := by
    norm_num
  have htop : affineSpan ℝ (Set.range X) = (⊤ : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2))) := by
    exact (hAI.affineSpan_eq_top_iff_card_eq_finrank_add_one).2 hcard
  let b : AffineBasis (Fin 3) ℝ (EuclideanSpace ℝ (Fin 2)) :=
    { toFun := X, ind' := hAI, tot' := htop }
  have hb0 : b 0 = A := rfl
  have hb1 : b 1 = B := rfl
  have hb2 : b 2 = C := rfl
  have hcoordA (i : Fin 3) : b.coord i A = if i = 0 then 1 else 0 := by
    have h := b.coord_apply i 0
    rwa [hb0] at h
  have hcoordB (i : Fin 3) : b.coord i B = if i = 1 then 1 else 0 := by
    have h := b.coord_apply i 1
    rwa [hb1] at h
  have hcoordC (i : Fin 3) : b.coord i C = if i = 2 then 1 else 0 := by
    have h := b.coord_apply i 2
    rwa [hb2] at h
  have hAB : A ≠ B := ne₁₂_of_not_collinear hABC
  have hAC : A ≠ C := ne₁₃_of_not_collinear hABC
  have hBC : B ≠ C := ne₂₃_of_not_collinear hABC
  have hk1 : k + 1 ≠ 0 := by linarith
  have hAline : A' = AffineMap.lineMap B C (1 / (k + 1)) :=
    lineMap_eq_of_mem_segment_dist_ratio hBC hk hA'.1 hA'.2
  have hBline : B' = AffineMap.lineMap C A (1 / (k + 1)) :=
    lineMap_eq_of_mem_segment_dist_ratio hAC.symm hk hB'.1 hB'.2
  have hCline : C' = AffineMap.lineMap A B (1 / (k + 1)) :=
    lineMap_eq_of_mem_segment_dist_ratio hAB hk hC'.1 hC'.2
  have hArel : b.coord 1 A' = k * b.coord 2 A' := by
    rw [hAline]
    rw [(b.coord 1).apply_lineMap B C (1 / (k + 1)),
      (b.coord 2).apply_lineMap B C (1 / (k + 1))]
    simp [hcoordB, hcoordC, AffineMap.lineMap_apply_ring]
    field_simp [hk1]
    ring
  have hBrel : b.coord 2 B' = k * b.coord 0 B' := by
    rw [hBline]
    rw [(b.coord 2).apply_lineMap C A (1 / (k + 1)),
      (b.coord 0).apply_lineMap C A (1 / (k + 1))]
    simp [hcoordC, hcoordA, AffineMap.lineMap_apply_ring]
    field_simp [hk1]
    ring
  have hCrel : b.coord 0 C' = k * b.coord 1 C' := by
    rw [hCline]
    rw [(b.coord 0).apply_lineMap A B (1 / (k + 1)),
      (b.coord 1).apply_lineMap A B (1 / (k + 1))]
    simp [hcoordA, hcoordB, AffineMap.lineMap_apply_ring]
    field_simp [hk1]
    ring
  have hP20 : b.coord 2 P = k * b.coord 0 P :=
    coord_eq_smul_coord_of_mem_segment (b := b) hP.1 (by simp [hcoordB]) hBrel
  have hP01 : b.coord 0 P = k * b.coord 1 P :=
    coord_eq_smul_coord_of_mem_segment (b := b) hP.2 (by simp [hcoordC]) hCrel
  have hQ01 : b.coord 0 Q = k * b.coord 1 Q :=
    coord_eq_smul_coord_of_mem_segment (b := b) hQ.1 (by simp [hcoordC]) hCrel
  have hQ12 : b.coord 1 Q = k * b.coord 2 Q :=
    coord_eq_smul_coord_of_mem_segment (b := b) hQ.2 (by simp [hcoordA]) hArel
  have hR12 : b.coord 1 R = k * b.coord 2 R :=
    coord_eq_smul_coord_of_mem_segment (b := b) hR.1 (by simp [hcoordA]) hArel
  have hR20 : b.coord 2 R = k * b.coord 0 R :=
    coord_eq_smul_coord_of_mem_segment (b := b) hR.2 (by simp [hcoordB]) hBrel
  have hcoord_sum (x : EuclideanSpace ℝ (Fin 2)) :
      b.coord 0 x + b.coord 1 x + b.coord 2 x = 1 := by
    have hsum := b.sum_coord_apply_eq_one x
    rw [Fin.sum_univ_three] at hsum
    exact hsum
  have hPcoords := bary_coords_of_relations hk (hcoord_sum P) hP01 hP20
  have hQcoords := bary_coords_of_relations hk
    (a := b.coord 1 Q) (b := b.coord 2 Q) (c := b.coord 0 Q)
    (by linarith [hcoord_sum Q])
    hQ12 hQ01
  have hRcoords := bary_coords_of_relations hk
    (a := b.coord 2 R) (b := b.coord 0 R) (c := b.coord 1 R)
    (by linarith [hcoord_sum R])
    hR20 hR12
  let Y : Fin 3 → EuclideanSpace ℝ (Fin 2) := ![P, Q, R]
  let F : EuclideanSpace ℝ (Fin 2) →ᵃ[ℝ] EuclideanSpace ℝ (Fin 2) :=
    (Finset.univ.affineCombination ℝ Y).comp b.coords
  have hFA : F A = P := by
    simp [F, Y, hcoordA]
  have hFB : F B = Q := by
    simp [F, Y, hcoordB]
  have hFC : F C = R := by
    simp [F, Y, hcoordC]
  have hFverts :
      F '' ({A, B, C} : Set (EuclideanSpace ℝ (Fin 2))) =
        ({P, Q, R} : Set (EuclideanSpace ℝ (Fin 2))) := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hy ⊢
      rcases hy with rfl | rfl | rfl <;> simp [hFA, hFB, hFC]
    · intro hx
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl | rfl
      · exact ⟨A, by simp, hFA⟩
      · exact ⟨B, by simp, hFB⟩
      · exact ⟨C, by simp, hFC⟩
  have hHullImage :
      (convexHull ℝ ({P, Q, R} : Set (EuclideanSpace ℝ (Fin 2)))) =
        F '' (convexHull ℝ ({A, B, C} : Set (EuclideanSpace ℝ (Fin 2)))) := by
    rw [← hFverts, ← F.image_convexHull]
  have hmeasure_image (s : Set (EuclideanSpace ℝ (Fin 2))) :
      volume (F '' s) = ENNReal.ofReal |LinearMap.det F.linear| * volume s := by
    rw [affineMap_image_eq_translate_linear_image F s]
    rw [Set.image_add_left]
    rw [MeasureTheory.measure_preimage_add]
    exact MeasureTheory.Measure.addHaar_image_linearMap volume F.linear s
  have hvol :
      volume (convexHull ℝ ({P, Q, R} : Set (EuclideanSpace ℝ (Fin 2)))) =
        ENNReal.ofReal |LinearMap.det F.linear| *
          volume (convexHull ℝ ({A, B, C} : Set (EuclideanSpace ℝ (Fin 2)))) := by
    rw [hHullImage]
    exact hmeasure_image _
  have hDpos : 0 < k ^ 2 + k + 1 := by
    nlinarith [sq_nonneg k]
  have hDne : k ^ 2 + k + 1 ≠ 0 := hDpos.ne'
  let e : Module.Basis (Fin 2) ℝ (EuclideanSpace ℝ (Fin 2)) :=
    (b.basisOf 0).reindex fin2EquivFin3NeZero.symm
  have he0 : e 0 = B -ᵥ A := by
    rw [Module.Basis.reindex_apply, AffineBasis.basisOf_apply]
    change X 1 -ᵥ X 0 = B -ᵥ A
    simp [X]
  have he1 : e 1 = C -ᵥ A := by
    rw [Module.Basis.reindex_apply, AffineBasis.basisOf_apply]
    change X 2 -ᵥ X 0 = C -ᵥ A
    simp [X]
  have hvector_from_A (x : EuclideanSpace ℝ (Fin 2)) :
      x -ᵥ A = b.coord 1 x • (B -ᵥ A) + b.coord 2 x • (C -ᵥ A) := by
    have hx : b.coord 0 x • A + b.coord 1 x • B + b.coord 2 x • C = x := by
      have h := b.linear_combination_coord_eq_self x
      rw [Fin.sum_univ_three, hb0, hb1, hb2] at h
      exact h
    have hsum : b.coord 0 x + b.coord 1 x + b.coord 2 x = 1 := hcoord_sum x
    calc
      x -ᵥ A =
          (b.coord 0 x • A + b.coord 1 x • B + b.coord 2 x • C) -ᵥ A := by
        exact (congrArg (fun y => y -ᵥ A) hx).symm
      _ = b.coord 1 x • (B -ᵥ A) + b.coord 2 x • (C -ᵥ A) := by
        have h0 : b.coord 0 x = 1 - b.coord 1 x - b.coord 2 x := by
          linarith
        rw [vsub_eq_sub, vsub_eq_sub, vsub_eq_sub, h0]
        module
  have hQPvec :
      Q -ᵥ P =
        (b.coord 1 Q - b.coord 1 P) • e 0 + (b.coord 2 Q - b.coord 2 P) • e 1 := by
    calc
      Q -ᵥ P = (Q -ᵥ A) - (P -ᵥ A) := by
        rw [vsub_eq_sub, vsub_eq_sub, vsub_eq_sub]
        abel
      _ = (b.coord 1 Q - b.coord 1 P) • e 0 +
          (b.coord 2 Q - b.coord 2 P) • e 1 := by
        rw [hvector_from_A Q, hvector_from_A P, ← he0, ← he1]
        module
  have hRPvec :
      R -ᵥ P =
        (b.coord 1 R - b.coord 1 P) • e 0 + (b.coord 2 R - b.coord 2 P) • e 1 := by
    calc
      R -ᵥ P = (R -ᵥ A) - (P -ᵥ A) := by
        rw [vsub_eq_sub, vsub_eq_sub, vsub_eq_sub]
        abel
      _ = (b.coord 1 R - b.coord 1 P) • e 0 +
          (b.coord 2 R - b.coord 2 P) • e 1 := by
        rw [hvector_from_A R, hvector_from_A P, ← he0, ← he1]
        module
  have hFe0 : F.linear (e 0) = Q -ᵥ P := by
    rw [he0, F.linearMap_vsub, hFB, hFA]
  have hFe1 : F.linear (e 1) = R -ᵥ P := by
    rw [he1, F.linearMap_vsub, hFC, hFA]
  have hm00 : LinearMap.toMatrix e e F.linear 0 0 = (k - 1) / (k ^ 2 + k + 1) := by
    rw [LinearMap.toMatrix_apply, hFe0, hQPvec]
    rw [map_add, map_smul, map_smul]
    change (b.coord 1 Q - b.coord 1 P) * e.repr (e 0) 0 +
      (b.coord 2 Q - b.coord 2 P) * e.repr (e 1) 0 = (k - 1) / (k ^ 2 + k + 1)
    norm_num [e.repr_self_apply]
    ring_nf
    rw [hQcoords.2.1, hPcoords.1]
    field_simp [hDne]
    ring
  have hm10 : LinearMap.toMatrix e e F.linear 1 0 = (1 - k ^ 2) / (k ^ 2 + k + 1) := by
    rw [LinearMap.toMatrix_apply, hFe0, hQPvec]
    rw [map_add, map_smul, map_smul]
    change (b.coord 1 Q - b.coord 1 P) * e.repr (e 0) 1 +
      (b.coord 2 Q - b.coord 2 P) * e.repr (e 1) 1 = (1 - k ^ 2) / (k ^ 2 + k + 1)
    norm_num [e.repr_self_apply]
    ring_nf
    rw [hQcoords.1, hPcoords.2.2]
    field_simp [hDne]
    ring
  have hm01 : LinearMap.toMatrix e e F.linear 0 1 = (k ^ 2 - 1) / (k ^ 2 + k + 1) := by
    rw [LinearMap.toMatrix_apply, hFe1, hRPvec]
    rw [map_add, map_smul, map_smul]
    change (b.coord 1 R - b.coord 1 P) * e.repr (e 0) 0 +
      (b.coord 2 R - b.coord 2 P) * e.repr (e 1) 0 = (k ^ 2 - 1) / (k ^ 2 + k + 1)
    norm_num [e.repr_self_apply]
    ring_nf
    rw [hRcoords.2.2, hPcoords.1]
    field_simp [hDne]
    ring
  have hm11 : LinearMap.toMatrix e e F.linear 1 1 = (k - k ^ 2) / (k ^ 2 + k + 1) := by
    rw [LinearMap.toMatrix_apply, hFe1, hRPvec]
    rw [map_add, map_smul, map_smul]
    change (b.coord 1 R - b.coord 1 P) * e.repr (e 0) 1 +
      (b.coord 2 R - b.coord 2 P) * e.repr (e 1) 1 = (k - k ^ 2) / (k ^ 2 + k + 1)
    norm_num [e.repr_self_apply]
    ring_nf
    rw [hRcoords.2.1, hPcoords.2.2]
    field_simp [hDne]
    ring
  have hdet : LinearMap.det F.linear = (k - 1) ^ 2 / (k ^ 2 + k + 1) := by
    rw [← LinearMap.det_toMatrix e F.linear, Matrix.det_fin_two]
    rw [hm00, hm01, hm10, hm11]
    field_simp [hDne]
    ring
  have hdet_abs : |LinearMap.det F.linear| = (k - 1) ^ 2 / (k ^ 2 + k + 1) := by
    rw [hdet]
    exact abs_of_nonneg (div_nonneg (sq_nonneg _) hDpos.le)
  have hXverts :
      Set.range X = ({A, B, C} : Set (EuclideanSpace ℝ (Fin 2))) := by
    ext x
    constructor
    · rintro ⟨i, rfl⟩
      fin_cases i <;> simp [X]
    · intro hx
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl | rfl
      · exact ⟨0, by simp [X]⟩
      · exact ⟨1, by simp [X]⟩
      · exact ⟨2, by simp [X]⟩
  have hspanABC :
      affineSpan ℝ ({A, B, C} : Set (EuclideanSpace ℝ (Fin 2))) = ⊤ := by
    rw [← hXverts]
    exact htop
  have hbase_interior :
      (interior (convexHull ℝ ({A, B, C} : Set (EuclideanSpace ℝ (Fin 2))))).Nonempty := by
    exact interior_convexHull_nonempty_iff_affineSpan_eq_top.mpr hspanABC
  have hbase_pos :
      0 < volume (convexHull ℝ ({A, B, C} : Set (EuclideanSpace ℝ (Fin 2)))) := by
    exact Measure.measure_pos_of_nonempty_interior (μ := volume) hbase_interior
  have hbase_ne_zero :
      volume (convexHull ℝ ({A, B, C} : Set (EuclideanSpace ℝ (Fin 2)))) ≠ 0 :=
    hbase_pos.ne'
  have hbase_ne_top :
      volume (convexHull ℝ ({A, B, C} : Set (EuclideanSpace ℝ (Fin 2)))) ≠ ⊤ := by
    exact (by simp : ({A, B, C} : Set (EuclideanSpace ℝ (Fin 2))).Finite).isCompact_convexHull ℝ |>.measure_ne_top
  have hbase_toReal_pos :
      0 < (volume (convexHull ℝ ({A, B, C} : Set (EuclideanSpace ℝ (Fin 2))))).toReal :=
    ENNReal.toReal_pos hbase_ne_zero hbase_ne_top
  have hvol_toReal :
      (volume (convexHull ℝ ({P, Q, R} : Set (EuclideanSpace ℝ (Fin 2))))).toReal =
        ((k - 1) ^ 2 / (k ^ 2 + k + 1)) *
          (volume (convexHull ℝ ({A, B, C} : Set (EuclideanSpace ℝ (Fin 2))))).toReal := by
    calc
      (volume (convexHull ℝ ({P, Q, R} : Set (EuclideanSpace ℝ (Fin 2))))).toReal =
          (ENNReal.ofReal |LinearMap.det F.linear| *
            volume (convexHull ℝ ({A, B, C} : Set (EuclideanSpace ℝ (Fin 2))))).toReal := by
        rw [hvol]
      _ = |LinearMap.det F.linear| *
          (volume (convexHull ℝ ({A, B, C} : Set (EuclideanSpace ℝ (Fin 2))))).toReal := by
        rw [ENNReal.toReal_ofReal_mul (h := abs_nonneg (LinearMap.det F.linear))]
      _ = ((k - 1) ^ 2 / (k ^ 2 + k + 1)) *
          (volume (convexHull ℝ ({A, B, C} : Set (EuclideanSpace ℝ (Fin 2))))).toReal := by
        rw [hdet_abs]
  rw [hvol_toReal]
  field_simp [hbase_toReal_pos.ne']
