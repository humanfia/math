import Mathlib

open Filter Topology Real Set

noncomputable section

set_option maxHeartbeats 1000000

private abbrev Point := Fin 2 → ℝ

private lemma affineMap_image_eq_translate_linear_image
    (f : Point →ᵃ[ℝ] Point) (s : Set Point) :
    f '' s = (fun y => f 0 + y) '' (f.linear '' s) := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    refine ⟨f.linear x, ⟨x, hx, rfl⟩, ?_⟩
    simpa [add_comm] using (f.map_vadd (0 : Point) x).symm
  · rintro ⟨_, ⟨x, hx, rfl⟩, hy⟩
    refine ⟨x, hx, ?_⟩
    rw [← hy]
    simpa [add_comm] using (f.map_vadd (0 : Point) x)

private lemma affine_image_volume (f : Point →ᵃ[ℝ] Point) (s : Set Point) :
    MeasureTheory.volume (f '' s) =
      ENNReal.ofReal |LinearMap.det f.linear| * MeasureTheory.volume s := by
  rw [affineMap_image_eq_translate_linear_image f s]
  rw [Set.image_add_left]
  rw [MeasureTheory.measure_preimage_add]
  exact MeasureTheory.Measure.addHaar_image_linearMap MeasureTheory.volume f.linear s

private def fin2EquivFin3NeZero : Fin 2 ≃ {j : Fin 3 // j ≠ 0} where
  toFun
    | 0 => ⟨1, by decide⟩
    | 1 => ⟨2, by decide⟩
  invFun j := if (j : Fin 3) = 1 then 0 else 1
  left_inv i := by fin_cases i <;> simp
  right_inv j := by
    rcases j with ⟨j, hj⟩
    fin_cases j <;> simp at hj ⊢

private def fin3Swap01 : Equiv.Perm (Fin 3) where
  toFun
    | 0 => 1
    | 1 => 0
    | 2 => 2
  invFun
    | 0 => 1
    | 1 => 0
    | 2 => 2
  left_inv i := by fin_cases i <;> rfl
  right_inv i := by fin_cases i <;> rfl

private def fin3Swap02 : Equiv.Perm (Fin 3) where
  toFun
    | 0 => 2
    | 1 => 1
    | 2 => 0
  invFun
    | 0 => 2
    | 1 => 1
    | 2 => 0
  left_inv i := by fin_cases i <;> rfl
  right_inv i := by fin_cases i <;> rfl

private lemma triangle_volume_replace0 (b : AffineBasis (Fin 3) ℝ Point) (P : Point) :
    MeasureTheory.volume (convexHull ℝ ({P, b 1, b 2} : Set Point)) =
      ENNReal.ofReal |b.coord 0 P| *
        MeasureTheory.volume (convexHull ℝ ({b 0, b 1, b 2} : Set Point)) := by
  have hcoord0 (i : Fin 3) : b.coord i (b 0) = if i = 0 then 1 else 0 := by
    simpa using b.coord_apply i 0
  have hcoord1 (i : Fin 3) : b.coord i (b 1) = if i = 1 then 1 else 0 := by
    simpa using b.coord_apply i 1
  have hcoord2 (i : Fin 3) : b.coord i (b 2) = if i = 2 then 1 else 0 := by
    simpa using b.coord_apply i 2
  let Y : Fin 3 → Point := ![P, b 1, b 2]
  let F : Point →ᵃ[ℝ] Point := (Finset.univ.affineCombination ℝ Y).comp b.coords
  have hF0 : F (b 0) = P := by simp [F, Y, hcoord0]
  have hF1 : F (b 1) = b 1 := by simp [F, Y, hcoord1]
  have hF2 : F (b 2) = b 2 := by simp [F, Y, hcoord2]
  have hFverts :
      F '' ({b 0, b 1, b 2} : Set Point) = ({P, b 1, b 2} : Set Point) := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hy ⊢
      rcases hy with rfl | rfl | rfl <;> simp [hF0, hF1, hF2]
    · intro hx
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl | rfl
      · exact ⟨b 0, by simp, hF0⟩
      · exact ⟨b 1, by simp, hF1⟩
      · exact ⟨b 2, by simp, hF2⟩
  have hHullImage :
      convexHull ℝ ({P, b 1, b 2} : Set Point) =
        F '' convexHull ℝ ({b 0, b 1, b 2} : Set Point) := by
    rw [← hFverts, ← F.image_convexHull]
  have hvol :
      MeasureTheory.volume (convexHull ℝ ({P, b 1, b 2} : Set Point)) =
        ENNReal.ofReal |LinearMap.det F.linear| *
          MeasureTheory.volume (convexHull ℝ ({b 0, b 1, b 2} : Set Point)) := by
    rw [hHullImage]
    exact affine_image_volume F _
  let e : Module.Basis (Fin 2) ℝ Point :=
    (b.basisOf 0).reindex fin2EquivFin3NeZero.symm
  have he0 : e 0 = b 1 -ᵥ b 0 := by
    rw [Module.Basis.reindex_apply, AffineBasis.basisOf_apply]
    rfl
  have he1 : e 1 = b 2 -ᵥ b 0 := by
    rw [Module.Basis.reindex_apply, AffineBasis.basisOf_apply]
    rfl
  have hcoord_sum (x : Point) : b.coord 0 x + b.coord 1 x + b.coord 2 x = 1 := by
    have h := b.sum_coord_apply_eq_one x
    rw [Fin.sum_univ_three] at h
    exact h
  have hvector_from_0 (x : Point) :
      x -ᵥ b 0 =
        b.coord 1 x • (b 1 -ᵥ b 0) + b.coord 2 x • (b 2 -ᵥ b 0) := by
    have hx : b.coord 0 x • b 0 + b.coord 1 x • b 1 + b.coord 2 x • b 2 = x := by
      have h := b.linear_combination_coord_eq_self x
      rw [Fin.sum_univ_three] at h
      simpa using h
    have hsum : b.coord 0 x + b.coord 1 x + b.coord 2 x = 1 := hcoord_sum x
    calc
      x -ᵥ b 0 =
          (b.coord 0 x • b 0 + b.coord 1 x • b 1 + b.coord 2 x • b 2) -ᵥ b 0 := by
        exact (congrArg (fun y => y -ᵥ b 0) hx).symm
      _ = b.coord 1 x • (b 1 -ᵥ b 0) + b.coord 2 x • (b 2 -ᵥ b 0) := by
        have h0 : b.coord 0 x = 1 - b.coord 1 x - b.coord 2 x := by linarith
        rw [vsub_eq_sub, vsub_eq_sub, vsub_eq_sub, h0]
        module
  have hBvec :
      b 1 -ᵥ P = (1 - b.coord 1 P) • e 0 + (- b.coord 2 P) • e 1 := by
    calc
      b 1 -ᵥ P = (b 1 -ᵥ b 0) - (P -ᵥ b 0) := by
        rw [vsub_eq_sub, vsub_eq_sub, vsub_eq_sub]
        abel
      _ = (1 - b.coord 1 P) • e 0 + (- b.coord 2 P) • e 1 := by
        rw [hvector_from_0 P, ← he0, ← he1]
        module
  have hCvec :
      b 2 -ᵥ P = (- b.coord 1 P) • e 0 + (1 - b.coord 2 P) • e 1 := by
    calc
      b 2 -ᵥ P = (b 2 -ᵥ b 0) - (P -ᵥ b 0) := by
        rw [vsub_eq_sub, vsub_eq_sub, vsub_eq_sub]
        abel
      _ = (- b.coord 1 P) • e 0 + (1 - b.coord 2 P) • e 1 := by
        rw [hvector_from_0 P, ← he0, ← he1]
        module
  have hFe0 : F.linear (e 0) = b 1 -ᵥ P := by
    rw [he0, F.linearMap_vsub, hF1, hF0]
  have hFe1 : F.linear (e 1) = b 2 -ᵥ P := by
    rw [he1, F.linearMap_vsub, hF2, hF0]
  have hm00 : LinearMap.toMatrix e e F.linear 0 0 = 1 - b.coord 1 P := by
    rw [LinearMap.toMatrix_apply, hFe0, hBvec]
    rw [map_add, map_smul, map_smul]
    change (1 - b.coord 1 P) * e.repr (e 0) 0 +
      (- b.coord 2 P) * e.repr (e 1) 0 = _
    norm_num [e.repr_self_apply]
  have hm10 : LinearMap.toMatrix e e F.linear 1 0 = - b.coord 2 P := by
    rw [LinearMap.toMatrix_apply, hFe0, hBvec]
    rw [map_add, map_smul, map_smul]
    change (1 - b.coord 1 P) * e.repr (e 0) 1 +
      (- b.coord 2 P) * e.repr (e 1) 1 = _
    norm_num [e.repr_self_apply]
  have hm01 : LinearMap.toMatrix e e F.linear 0 1 = - b.coord 1 P := by
    rw [LinearMap.toMatrix_apply, hFe1, hCvec]
    rw [map_add, map_smul, map_smul]
    change (- b.coord 1 P) * e.repr (e 0) 0 +
      (1 - b.coord 2 P) * e.repr (e 1) 0 = _
    norm_num [e.repr_self_apply]
  have hm11 : LinearMap.toMatrix e e F.linear 1 1 = 1 - b.coord 2 P := by
    rw [LinearMap.toMatrix_apply, hFe1, hCvec]
    rw [map_add, map_smul, map_smul]
    change (- b.coord 1 P) * e.repr (e 0) 1 +
      (1 - b.coord 2 P) * e.repr (e 1) 1 = _
    norm_num [e.repr_self_apply]
  have hdet : LinearMap.det F.linear = b.coord 0 P := by
    rw [← LinearMap.det_toMatrix e F.linear, Matrix.det_fin_two]
    rw [hm00, hm01, hm10, hm11]
    have hsum := hcoord_sum P
    ring_nf
    linarith
  rwa [hdet] at hvol

private lemma triangle_volume_replace1 (b : AffineBasis (Fin 3) ℝ Point) (P : Point) :
    MeasureTheory.volume (convexHull ℝ ({P, b 0, b 2} : Set Point)) =
      ENNReal.ofReal |b.coord 1 P| *
        MeasureTheory.volume (convexHull ℝ ({b 0, b 1, b 2} : Set Point)) := by
  have h := triangle_volume_replace0 (b.reindex fin3Swap01) P
  rw [AffineBasis.coord_reindex] at h
  have hbase : ({b 1, b 0, b 2} : Set Point) = ({b 0, b 1, b 2} : Set Point) := by
    ext x
    simp
    tauto
  simpa [fin3Swap01, hbase] using h

private lemma triangle_volume_replace2 (b : AffineBasis (Fin 3) ℝ Point) (P : Point) :
    MeasureTheory.volume (convexHull ℝ ({P, b 1, b 0} : Set Point)) =
      ENNReal.ofReal |b.coord 2 P| *
        MeasureTheory.volume (convexHull ℝ ({b 0, b 1, b 2} : Set Point)) := by
  have h := triangle_volume_replace0 (b.reindex fin3Swap02) P
  rw [AffineBasis.coord_reindex] at h
  have hbase : ({b 2, b 1, b 0} : Set Point) = ({b 0, b 1, b 2} : Set Point) := by
    ext x
    simp
    tauto
  simpa [fin3Swap02, hbase] using h

private def antiWeights (i : Fin 3) : Fin 3 → ℝ :=
  fun j => if j = i then (-1 : ℝ) else 1

private def antiPts (b : AffineBasis (Fin 3) ℝ Point) : Fin 3 → Point :=
  fun i => Finset.univ.affineCombination ℝ b (antiWeights i)

private def centroid3 (b : AffineBasis (Fin 3) ℝ Point) : Point :=
  Finset.univ.affineCombination ℝ b (fun _ : Fin 3 => (1 / 3 : ℝ))

private lemma centroid3_coord (b : AffineBasis (Fin 3) ℝ Point) (j : Fin 3) :
    b.coord j (centroid3 b) = 1 / 3 := by
  classical
  have hsum : (∑ _ : Fin 3, (1 / 3 : ℝ)) = 1 := by norm_num [Fin.sum_univ_three]
  rw [centroid3]
  rw [Finset.map_affineCombination Finset.univ b (fun _ : Fin 3 => (1 / 3 : ℝ))
    hsum (b.coord j)]
  have hlin := Finset.affineCombination_eq_linear_combination (k := ℝ)
    (s := (Finset.univ : Finset (Fin 3))) (p := (⇑(b.coord j) ∘ b))
    (w := fun _ : Fin 3 => (1 / 3 : ℝ)) (by simp)
  rw [hlin]
  fin_cases j <;> rw [Fin.sum_univ_three] <;> simp

private lemma anti_coord (b : AffineBasis (Fin 3) ℝ Point) (i j : Fin 3) :
    b.coord j (antiPts b i) = if j = i then (-1 : ℝ) else 1 := by
  classical
  have hsum : (∑ k : Fin 3, antiWeights i k) = 1 := by
    rw [Fin.sum_univ_three]
    fin_cases i <;> norm_num [antiWeights, Fin.ext_iff]
  rw [antiPts]
  rw [Finset.map_affineCombination Finset.univ b (antiWeights i) hsum (b.coord j)]
  have hlin := Finset.affineCombination_eq_linear_combination (k := ℝ)
    (s := (Finset.univ : Finset (Fin 3))) (p := (⇑(b.coord j) ∘ b))
    (w := antiWeights i) (by simp [hsum])
  rw [hlin]
  fin_cases i <;> fin_cases j <;> rw [Fin.sum_univ_three] <;>
    simp [antiWeights, Fin.ext_iff]

private lemma range_antiPts (b : AffineBasis (Fin 3) ℝ Point) :
    Set.range (antiPts b) = ({antiPts b 0, antiPts b 1, antiPts b 2} : Set Point) := by
  ext x
  constructor
  · rintro ⟨i, rfl⟩
    fin_cases i <;> simp
  · intro hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
    · exact ⟨2, rfl⟩

private lemma mem_anti_of_coord_le_one (b : AffineBasis (Fin 3) ℝ Point) (P : Point)
    (hle : ∀ i : Fin 3, b.coord i P ≤ 1) :
    P ∈ convexHull ℝ ({antiPts b 0, antiPts b 1, antiPts b 2} : Set Point) := by
  classical
  let w : Fin 3 → ℝ := fun i => (1 - b.coord i P) / 2
  have hw_nonneg : ∀ i ∈ (Finset.univ : Finset (Fin 3)), 0 ≤ w i := by
    intro i _hi
    dsimp [w]
    nlinarith [hle i]
  have hcoord_sum : b.coord 0 P + b.coord 1 P + b.coord 2 P = 1 := by
    have h := b.sum_coord_apply_eq_one P
    rw [Fin.sum_univ_three] at h
    exact h
  have hw_sum : ∑ i : Fin 3, w i = 1 := by
    rw [Fin.sum_univ_three]
    dsimp [w]
    linarith
  have hcomb_coord (j : Fin 3) :
      b.coord j ((Finset.univ.affineCombination ℝ (antiPts b)) w) = b.coord j P := by
    rw [Finset.map_affineCombination Finset.univ (antiPts b) w hw_sum (b.coord j)]
    have hlin := Finset.affineCombination_eq_linear_combination (k := ℝ)
      (s := (Finset.univ : Finset (Fin 3))) (p := (⇑(b.coord j) ∘ antiPts b))
      (w := w) (by simpa using hw_sum)
    rw [hlin]
    fin_cases j <;> rw [Fin.sum_univ_three] <;> simp [w, anti_coord] <;>
      linarith [hcoord_sum]
  have hcomb : (Finset.univ.affineCombination ℝ (antiPts b)) w = P := by
    apply b.ext_elem
    intro j
    exact hcomb_coord j
  rw [← range_antiPts b]
  rw [← hcomb]
  exact affineCombination_mem_convexHull (R := ℝ) (s := Finset.univ) (v := antiPts b)
    hw_nonneg hw_sum

private lemma homothety_centroid3_apply (b : AffineBasis (Fin 3) ℝ Point) (i : Fin 3) :
    AffineMap.homothety (centroid3 b) (-2 : ℝ) (b i) = antiPts b i := by
  apply b.ext_elem
  intro j
  rw [AffineMap.homothety_eq_lineMap]
  rw [(b.coord j).apply_lineMap (centroid3 b) (b i) (-2 : ℝ)]
  rw [centroid3_coord, anti_coord]
  fin_cases i <;> fin_cases j <;> norm_num [AffineMap.lineMap_apply_ring, Fin.ext_iff]

private lemma anti_volume (b : AffineBasis (Fin 3) ℝ Point) :
    MeasureTheory.volume (convexHull ℝ ({antiPts b 0, antiPts b 1, antiPts b 2} : Set Point)) =
      4 * MeasureTheory.volume (convexHull ℝ ({b 0, b 1, b 2} : Set Point)) := by
  let H : Point →ᵃ[ℝ] Point := AffineMap.homothety (centroid3 b) (-2 : ℝ)
  have hverts :
      H '' ({b 0, b 1, b 2} : Set Point) =
        ({antiPts b 0, antiPts b 1, antiPts b 2} : Set Point) := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hy ⊢
      rcases hy with rfl | rfl | rfl <;> simp [H, homothety_centroid3_apply]
    · intro hx
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl | rfl
      · exact ⟨b 0, by simp, by simp [H, homothety_centroid3_apply]⟩
      · exact ⟨b 1, by simp, by simp [H, homothety_centroid3_apply]⟩
      · exact ⟨b 2, by simp, by simp [H, homothety_centroid3_apply]⟩
  have hHull :
      convexHull ℝ ({antiPts b 0, antiPts b 1, antiPts b 2} : Set Point) =
        H '' convexHull ℝ ({b 0, b 1, b 2} : Set Point) := by
    rw [← hverts, ← H.image_convexHull]
  rw [hHull]
  have hscale := MeasureTheory.Measure.addHaar_image_homothety
    (MeasureTheory.volume : MeasureTheory.Measure Point) (centroid3 b) (-2 : ℝ)
    (convexHull ℝ ({b 0, b 1, b 2} : Set Point))
  rw [hscale]
  have hfin : Module.finrank ℝ Point = 2 := by
    rw [Module.finrank_pi]
    norm_num
  rw [hfin]
  norm_num

private lemma triangle_volume_zero_of_collinear (A B C : Point)
    (hcol : Collinear ℝ ({A, B, C} : Set Point)) :
    MeasureTheory.volume (convexHull ℝ ({A, B, C} : Set Point)) = 0 := by
  have hsub :
      convexHull ℝ ({A, B, C} : Set Point) ⊆ affineSpan ℝ ({A, B, C} : Set Point) :=
    convexHull_min (subset_affineSpan ℝ _) (AffineSubspace.convex _)
  refine MeasureTheory.measure_mono_null hsub ?_
  apply MeasureTheory.Measure.addHaar_affineSubspace
  intro htop
  have hfin : Module.finrank ℝ (vectorSpan ℝ ({A, B, C} : Set Point)) ≤ 1 :=
    hcol.finrank_le_one
  have hvec : vectorSpan ℝ ({A, B, C} : Set Point) = ⊤ :=
    AffineSubspace.vectorSpan_eq_top_of_affineSpan_eq_top ℝ Point Point htop
  have hfinTop :
      Module.finrank ℝ (vectorSpan ℝ ({A, B, C} : Set Point)) = Module.finrank ℝ Point := by
    rw [hvec]
    exact LinearEquiv.finrank_eq (Submodule.topEquiv : (⊤ : Submodule ℝ Point) ≃ₗ[ℝ] Point)
  rw [Module.finrank_pi] at hfinTop
  norm_num at hfinTop
  omega

private lemma triangle_volume_pos_of_not_collinear (A B C : Point)
    (hABC : ¬ Collinear ℝ ({A, B, C} : Set Point)) :
    0 < MeasureTheory.volume (convexHull ℝ ({A, B, C} : Set Point)) := by
  let X : Fin 3 → Point := ![A, B, C]
  have hAI : AffineIndependent ℝ X := by
    change AffineIndependent ℝ ![A, B, C]
    exact (affineIndependent_iff_not_collinear_set (k := ℝ)).2 hABC
  have hcard : Fintype.card (Fin 3) = Module.finrank ℝ Point + 1 := by
    rw [Module.finrank_pi]
    norm_num
  have htop : affineSpan ℝ (Set.range X) = (⊤ : AffineSubspace ℝ Point) :=
    (hAI.affineSpan_eq_top_iff_card_eq_finrank_add_one).2 hcard
  have hXverts : Set.range X = ({A, B, C} : Set Point) := by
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
  have hspan : affineSpan ℝ ({A, B, C} : Set Point) = (⊤ : AffineSubspace ℝ Point) := by
    rw [← hXverts]
    exact htop
  have hint : (interior (convexHull ℝ ({A, B, C} : Set Point))).Nonempty :=
    interior_convexHull_nonempty_iff_affineSpan_eq_top.mpr hspan
  exact MeasureTheory.Measure.measure_pos_of_nonempty_interior (μ := MeasureTheory.volume) hint

private lemma exists_not_collinear_with_pair (A B : Point) (hAB : A ≠ B) :
    ∃ C : Point, ¬ Collinear ℝ ({A, B, C} : Set Point) := by
  have hline_ne_top : affineSpan ℝ ({A, B} : Set Point) ≠ (⊤ : AffineSubspace ℝ Point) := by
    intro htop
    have hcol : Collinear ℝ ({A, B} : Set Point) := collinear_pair ℝ A B
    have hfin : Module.finrank ℝ (vectorSpan ℝ ({A, B} : Set Point)) ≤ 1 :=
      hcol.finrank_le_one
    have hvec : vectorSpan ℝ ({A, B} : Set Point) = ⊤ :=
      AffineSubspace.vectorSpan_eq_top_of_affineSpan_eq_top ℝ Point Point htop
    have hfinTop :
        Module.finrank ℝ (vectorSpan ℝ ({A, B} : Set Point)) = Module.finrank ℝ Point := by
      rw [hvec]
      exact LinearEquiv.finrank_eq (Submodule.topEquiv : (⊤ : Submodule ℝ Point) ≃ₗ[ℝ] Point)
    rw [Module.finrank_pi] at hfinTop
    norm_num at hfinTop
    omega
  by_contra hno
  push_neg at hno
  apply hline_ne_top
  ext x
  constructor
  · intro _hx
    trivial
  · intro _hx
    have hcolABC : Collinear ℝ ({A, B, x} : Set Point) := hno x
    exact hcolABC.mem_affineSpan_of_mem_of_ne (by simp) (by simp) (by simp) hAB

private lemma coord_lineMap01 (b : AffineBasis (Fin 3) ℝ Point) (t : ℝ) :
    b.coord 0 (AffineMap.lineMap (b 0) (b 1) t) = 1 - t ∧
    b.coord 1 (AffineMap.lineMap (b 0) (b 1) t) = t ∧
    b.coord 2 (AffineMap.lineMap (b 0) (b 1) t) = 0 := by
  constructor
  · rw [(b.coord 0).apply_lineMap]
    simp [AffineMap.lineMap_apply_ring]
  constructor
  · rw [(b.coord 1).apply_lineMap]
    simp [AffineMap.lineMap_apply_ring]
  · rw [(b.coord 2).apply_lineMap]
    simp

private lemma eq_lineMap01_of_coord2_zero (b : AffineBasis (Fin 3) ℝ Point) (P : Point)
    (h2 : b.coord 2 P = 0) :
    P = AffineMap.lineMap (b 0) (b 1) (b.coord 1 P) := by
  apply b.ext_elem
  intro i
  have hsum : b.coord 0 P + b.coord 1 P + b.coord 2 P = 1 := by
    have h := b.sum_coord_apply_eq_one P
    rw [Fin.sum_univ_three] at h
    exact h
  fin_cases i
  · change b.coord 0 P = b.coord 0 (AffineMap.lineMap (b 0) (b 1) (b.coord 1 P))
    rw [(coord_lineMap01 b (b.coord 1 P)).1]
    linarith
  · change b.coord 1 P = b.coord 1 (AffineMap.lineMap (b 0) (b 1) (b.coord 1 P))
    rw [(coord_lineMap01 b (b.coord 1 P)).2.1]
  · change b.coord 2 P = b.coord 2 (AffineMap.lineMap (b 0) (b 1) (b.coord 1 P))
    rw [(coord_lineMap01 b (b.coord 1 P)).2.2]
    exact h2

private lemma linePoint_mem_segment (b : AffineBasis (Fin 3) ℝ Point)
    {m M t : ℝ} (hmM : m < M) (hmt : m ≤ t) (htM : t ≤ M) :
    AffineMap.lineMap (b 0) (b 1) t ∈
      segment ℝ (AffineMap.lineMap (b 0) (b 1) m) (AffineMap.lineMap (b 0) (b 1) M) := by
  rw [segment_eq_image_lineMap]
  refine ⟨(t - m) / (M - m), ⟨?_, ?_⟩, ?_⟩
  · exact div_nonneg (sub_nonneg.mpr hmt) (sub_nonneg.mpr hmM.le)
  · rw [div_le_one (sub_pos.mpr hmM)]
    linarith
  · apply b.ext_elem
    intro i
    fin_cases i
    · change b.coord 0
          ((AffineMap.lineMap (AffineMap.lineMap (b 0) (b 1) m)
            (AffineMap.lineMap (b 0) (b 1) M)) ((t - m) / (M - m))) =
        b.coord 0 (AffineMap.lineMap (b 0) (b 1) t)
      rw [(b.coord 0).apply_lineMap]
      rw [(coord_lineMap01 b m).1, (coord_lineMap01 b M).1, (coord_lineMap01 b t).1]
      rw [AffineMap.lineMap_apply_ring]
      field_simp [sub_ne_zero.mpr hmM.ne']
      ring
    · change b.coord 1
          ((AffineMap.lineMap (AffineMap.lineMap (b 0) (b 1) m)
            (AffineMap.lineMap (b 0) (b 1) M)) ((t - m) / (M - m))) =
        b.coord 1 (AffineMap.lineMap (b 0) (b 1) t)
      rw [(b.coord 1).apply_lineMap]
      rw [(coord_lineMap01 b m).2.1, (coord_lineMap01 b M).2.1, (coord_lineMap01 b t).2.1]
      rw [AffineMap.lineMap_apply_ring]
      field_simp [sub_ne_zero.mpr hmM.ne']
      ring
    · change b.coord 2
          ((AffineMap.lineMap (AffineMap.lineMap (b 0) (b 1) m)
            (AffineMap.lineMap (b 0) (b 1) M)) ((t - m) / (M - m))) =
        b.coord 2 (AffineMap.lineMap (b 0) (b 1) t)
      rw [(b.coord 2).apply_lineMap]
      rw [(coord_lineMap01 b m).2.2, (coord_lineMap01 b M).2.2, (coord_lineMap01 b t).2.2]
      rw [AffineMap.lineMap_apply_ring]
      ring

private lemma vertex_mem_scaled_segment (A B : Point) {r : ℝ} (hr0 : 0 < r) (hr1 : 1 ≤ r) :
    B ∈ segment ℝ A (AffineMap.homothety A r B) := by
  rw [segment_eq_image_lineMap]
  refine ⟨1 / r, ⟨?_, ?_⟩, ?_⟩
  · positivity
  · rw [div_le_one hr0]
    exact hr1
  · rw [AffineMap.homothety_eq_lineMap]
    rw [AffineMap.lineMap_apply_module, AffineMap.lineMap_apply_module]
    ext i
    simp
    field_simp [hr0.ne']
    ring

private lemma scaled_triangle_contains_original (A B C : Point) {r : ℝ}
    (hr0 : 0 < r) (hr1 : 1 ≤ r) :
    convexHull ℝ ({A, B, C} : Set Point) ⊆
      convexHull ℝ ({AffineMap.homothety A r A, AffineMap.homothety A r B,
        AffineMap.homothety A r C} : Set Point) := by
  let T' : Set Point := {AffineMap.homothety A r A, AffineMap.homothety A r B,
        AffineMap.homothety A r C}
  have hAset : A ∈ T' := by simp [T']
  have hBset : AffineMap.homothety A r B ∈ T' := by simp [T']
  have hCset : AffineMap.homothety A r C ∈ T' := by simp [T']
  have hA : A ∈ convexHull ℝ T' := subset_convexHull ℝ T' hAset
  have hB : B ∈ convexHull ℝ T' := by
    have hseg : B ∈ segment ℝ A (AffineMap.homothety A r B) :=
      vertex_mem_scaled_segment A B hr0 hr1
    exact segment_subset_convexHull hAset hBset hseg
  have hC : C ∈ convexHull ℝ T' := by
    have hseg : C ∈ segment ℝ A (AffineMap.homothety A r C) :=
      vertex_mem_scaled_segment A C hr0 hr1
    exact segment_subset_convexHull hAset hCset hseg
  refine convexHull_min ?_ (convex_convexHull ℝ T')
  intro x hx
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
  rcases hx with rfl | rfl | rfl
  · exact hA
  · exact hB
  · exact hC

private lemma scale_triangle_to_area_four (A B C : Point)
    (hpos : 0 < MeasureTheory.volume (convexHull ℝ ({A, B, C} : Set Point)))
    (hle : MeasureTheory.volume (convexHull ℝ ({A, B, C} : Set Point)) ≤ 4) :
    ∃ A' B' C' : Point,
      MeasureTheory.volume (convexHull ℝ ({A', B', C'} : Set Point)) = 4 ∧
      convexHull ℝ ({A, B, C} : Set Point) ⊆ convexHull ℝ ({A', B', C'} : Set Point) := by
  let T : Set Point := convexHull ℝ ({A, B, C} : Set Point)
  let V : ENNReal := MeasureTheory.volume T
  have hV_ne_zero : V ≠ 0 := hpos.ne'
  have hV_ne_top : V ≠ ⊤ := by
    have hfin : ({A, B, C} : Set Point).Finite := by simp
    exact (hfin.isCompact_convexHull (𝕜 := ℝ)).measure_ne_top
  have hV_toReal_pos : 0 < V.toReal := ENNReal.toReal_pos hV_ne_zero hV_ne_top
  have hV_toReal_le4 : V.toReal ≤ 4 := by
    have h4top : (4 : ENNReal) ≠ ⊤ := by simp
    exact_mod_cast ENNReal.toReal_mono h4top (by simpa [T, V] using hle)
  let r : ℝ := Real.sqrt (4 / V.toReal)
  have hr_arg_nonneg : 0 ≤ 4 / V.toReal := by positivity
  have hr0 : 0 < r := by
    dsimp [r]
    exact Real.sqrt_pos.2 (div_pos (by norm_num) hV_toReal_pos)
  have hr1 : 1 ≤ r := by
    dsimp [r]
    rw [Real.one_le_sqrt]
    rw [one_le_div₀ hV_toReal_pos]
    exact hV_toReal_le4
  refine ⟨AffineMap.homothety A r A, AffineMap.homothety A r B, AffineMap.homothety A r C, ?_, ?_⟩
  · let H : Point →ᵃ[ℝ] Point := AffineMap.homothety A r
    have hverts :
        H '' ({A, B, C} : Set Point) =
          ({AffineMap.homothety A r A, AffineMap.homothety A r B,
            AffineMap.homothety A r C} : Set Point) := by
      ext x
      constructor
      · rintro ⟨y, hy, rfl⟩
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hy ⊢
        rcases hy with rfl | rfl | rfl <;> simp [H]
      · intro hx
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
        rcases hx with rfl | rfl | rfl
        · exact ⟨A, by simp, by simp [H]⟩
        · exact ⟨B, by simp, by simp [H]⟩
        · exact ⟨C, by simp, by simp [H]⟩
    have hHull :
        convexHull ℝ ({AffineMap.homothety A r A, AffineMap.homothety A r B,
          AffineMap.homothety A r C} : Set Point) = H '' T := by
      dsimp [T]
      rw [← hverts, ← H.image_convexHull]
    rw [hHull]
    have hscale := MeasureTheory.Measure.addHaar_image_homothety
      (MeasureTheory.volume : MeasureTheory.Measure Point) A r T
    rw [hscale]
    have hfinrank : Module.finrank ℝ Point = 2 := by
      rw [Module.finrank_pi]
      norm_num
    rw [hfinrank]
    have hr_sq : r ^ 2 = 4 / V.toReal := by
      dsimp [r]
      exact Real.sq_sqrt hr_arg_nonneg
    have habs : |r ^ 2| = 4 / V.toReal := by
      rw [hr_sq]
      exact abs_of_nonneg hr_arg_nonneg
    rw [habs]
    change ENNReal.ofReal (4 / V.toReal) * V = 4
    have hVreal : ENNReal.ofReal V.toReal = V := ENNReal.ofReal_toReal hV_ne_top
    calc
      ENNReal.ofReal (4 / V.toReal) * V =
          ENNReal.ofReal (4 / V.toReal) * ENNReal.ofReal V.toReal := by rw [hVreal]
      _ = ENNReal.ofReal ((4 / V.toReal) * V.toReal) := by
        rw [ENNReal.ofReal_mul (div_nonneg (by norm_num) hV_toReal_pos.le)]
      _ = 4 := by
        have hcalc : (4 / V.toReal) * V.toReal = 4 := by
          field_simp [hV_toReal_pos.ne']
        rw [hcalc]
        norm_num
  · exact scaled_triangle_contains_original A B C hr0 hr1

private lemma cover_subset_segment (S : Finset Point) (U V C : Point)
    (hUVC : ¬ Collinear ℝ ({U, V, C} : Set Point))
    (hSseg : (S : Set Point) ⊆ segment ℝ U V) :
    ∃ A' B' C' : Point,
      MeasureTheory.volume (convexHull ℝ ({A', B', C'} : Set Point)) = 4 ∧
      convexHull ℝ ({A', B', C'} : Set Point) ⊇ S := by
  let X : Fin 3 → Point := ![U, V, C]
  have hAI : AffineIndependent ℝ X := by
    change AffineIndependent ℝ ![U, V, C]
    exact (affineIndependent_iff_not_collinear_set (k := ℝ)).2 hUVC
  have hcard : Fintype.card (Fin 3) = Module.finrank ℝ Point + 1 := by
    rw [Module.finrank_pi]
    norm_num
  have htop : affineSpan ℝ (Set.range X) = (⊤ : AffineSubspace ℝ Point) :=
    (hAI.affineSpan_eq_top_iff_card_eq_finrank_add_one).2 hcard
  let b : AffineBasis (Fin 3) ℝ Point := { toFun := X, ind' := hAI, tot' := htop }
  have hb0 : b 0 = U := rfl
  have hb1 : b 1 = V := rfl
  have hb2 : b 2 = C := rfl
  let base := MeasureTheory.volume (convexHull ℝ ({b 0, b 1, b 2} : Set Point))
  have hbase_pos : 0 < base := by
    dsimp [base]
    simpa [b, X] using! triangle_volume_pos_of_not_collinear U V C hUVC
  have hbase_ne_zero : base ≠ 0 := hbase_pos.ne'
  have hbase_ne_top : base ≠ ⊤ := by
    have hfin : ({b 0, b 1, b 2} : Set Point).Finite := by simp
    exact (hfin.isCompact_convexHull (𝕜 := ℝ)).measure_ne_top
  have hbase_toReal_pos : 0 < base.toReal :=
    ENNReal.toReal_pos hbase_ne_zero hbase_ne_top
  let h : ℝ := min 1 (4 / base.toReal)
  have hh_pos : 0 < h := by
    dsimp [h]
    exact lt_min zero_lt_one (div_pos (by norm_num) hbase_toReal_pos)
  have hh_nonneg : 0 ≤ h := hh_pos.le
  have hh_le : h ≤ 4 / base.toReal := by
    dsimp [h]
    exact min_le_right _ _
  let W : Point := AffineMap.lineMap (b 0) (b 2) h
  have hWcoord2 : b.coord 2 W = h := by
    dsimp [W]
    rw [(b.coord 2).apply_lineMap]
    simp [AffineMap.lineMap_apply_ring]
  have hthin_eq :
      MeasureTheory.volume (convexHull ℝ ({W, b 1, b 0} : Set Point)) =
        ENNReal.ofReal h * base := by
    have hrep := triangle_volume_replace2 b W
    change MeasureTheory.volume (convexHull ℝ ({W, b 1, b 0} : Set Point)) =
      ENNReal.ofReal |b.coord 2 W| * base at hrep
    rw [hWcoord2] at hrep
    rwa [abs_of_nonneg hh_nonneg] at hrep
  have hthin_pos :
      0 < MeasureTheory.volume (convexHull ℝ ({W, b 1, b 0} : Set Point)) := by
    rw [hthin_eq]
    exact ENNReal.mul_pos (by exact (ENNReal.ofReal_pos.2 hh_pos).ne') hbase_ne_zero
  have hthin_le_four :
      MeasureTheory.volume (convexHull ℝ ({W, b 1, b 0} : Set Point)) ≤ 4 := by
    rw [hthin_eq]
    have hbase_real : ENNReal.ofReal base.toReal = base := ENNReal.ofReal_toReal hbase_ne_top
    calc
      ENNReal.ofReal h * base =
          ENNReal.ofReal h * ENNReal.ofReal base.toReal := by rw [hbase_real]
      _ = ENNReal.ofReal (h * base.toReal) := by
        rw [ENNReal.ofReal_mul hh_nonneg]
      _ ≤ ENNReal.ofReal 4 := by
        apply ENNReal.ofReal_le_ofReal
        have hmul_le :
            h * base.toReal ≤ (4 / base.toReal) * base.toReal :=
          mul_le_mul_of_nonneg_right hh_le hbase_toReal_pos.le
        have hcalc : (4 / base.toReal) * base.toReal = 4 := by
          field_simp [hbase_toReal_pos.ne']
        linarith
      _ = 4 := by norm_num
  rcases scale_triangle_to_area_four W (b 1) (b 0) hthin_pos hthin_le_four with
    ⟨A', B', C', hvol, hscaled⟩
  refine ⟨A', B', C', hvol, ?_⟩
  intro P hP
  apply hscaled
  have hseg : P ∈ segment ℝ U V := hSseg hP
  have hseg' : P ∈ segment ℝ (b 0) (b 1) := by simpa [hb0, hb1] using hseg
  exact segment_subset_convexHull (by simp) (by simp : b 1 ∈ ({W, b 1, b 0} : Set Point)) hseg'

/--
Suppose that $S$ is a finite set of points in the plane such that the area of triangle $\triangle ABC$ is at most $1$ whenever $A$, $B$, and $C$ are in $S$. Show that there exists a triangle of area $4$ that (together with its interior) covers the set $S$.
-/
theorem putnam_2016_b3
(S : Finset (Fin 2 → ℝ))
(hS : ∀ A ∈ S, ∀ B ∈ S, ∀ C ∈ S, MeasureTheory.volume (convexHull ℝ {A, B, C}) ≤ 1)
: ∃ A' B' C' : Fin 2 → ℝ, MeasureTheory.volume (convexHull ℝ {A', B', C'}) = 4 ∧ convexHull ℝ {A', B', C'} ⊇ S :=
by
  classical
  let triVol : ((Point × Point) × Point) → ENNReal :=
    fun t => MeasureTheory.volume (convexHull ℝ ({t.1.1, t.1.2, t.2} : Set Point))
  by_cases hpos :
      ∃ A ∈ S, ∃ B ∈ S, ∃ C ∈ S,
        0 < MeasureTheory.volume (convexHull ℝ ({A, B, C} : Set Point))
  · rcases hpos with ⟨A₀, hA₀, B₀, hB₀, C₀, hC₀, hpos₀⟩
    let T : Finset ((Point × Point) × Point) := (S.product S).product S
    have hTne : T.Nonempty := ⟨((A₀, B₀), C₀), by simp [T, hA₀, hB₀, hC₀]⟩
    rcases Finset.exists_max_image T triVol hTne with ⟨t, htT, hmax⟩
    let A : Point := t.1.1
    let B : Point := t.1.2
    let C : Point := t.2
    have htmem : t.1 ∈ S.product S ∧ t.2 ∈ S := by
      simpa [T] using Finset.mem_product.mp htT
    have hAmem : A ∈ S := by
      simpa [A] using (Finset.mem_product.mp htmem.1).1
    have hBmem : B ∈ S := by
      simpa [B] using (Finset.mem_product.mp htmem.1).2
    have hCmem : C ∈ S := by simpa [C] using htmem.2
    have hbase_pos :
        0 < MeasureTheory.volume (convexHull ℝ ({A, B, C} : Set Point)) := by
      have hwit : ((A₀, B₀), C₀) ∈ T := by simp [T, hA₀, hB₀, hC₀]
      have hle := hmax ((A₀, B₀), C₀) hwit
      exact lt_of_lt_of_le hpos₀ (by simpa [triVol, A, B, C] using hle)
    have hbase_le_one :
        MeasureTheory.volume (convexHull ℝ ({A, B, C} : Set Point)) ≤ 1 :=
      hS A hAmem B hBmem C hCmem
    have hABCnot : ¬ Collinear ℝ ({A, B, C} : Set Point) := by
      intro hcol
      have hz := triangle_volume_zero_of_collinear A B C hcol
      rw [hz] at hbase_pos
      exact (lt_irrefl (0 : ENNReal)) hbase_pos
    let X : Fin 3 → Point := ![A, B, C]
    have hAI : AffineIndependent ℝ X := by
      change AffineIndependent ℝ ![A, B, C]
      exact (affineIndependent_iff_not_collinear_set (k := ℝ)).2 hABCnot
    have hcard : Fintype.card (Fin 3) = Module.finrank ℝ Point + 1 := by
      rw [Module.finrank_pi]
      norm_num
    have htop : affineSpan ℝ (Set.range X) = (⊤ : AffineSubspace ℝ Point) :=
      (hAI.affineSpan_eq_top_iff_card_eq_finrank_add_one).2 hcard
    let b : AffineBasis (Fin 3) ℝ Point := { toFun := X, ind' := hAI, tot' := htop }
    have hb0 : b 0 = A := rfl
    have hb1 : b 1 = B := rfl
    have hb2 : b 2 = C := rfl
    let base := MeasureTheory.volume (convexHull ℝ ({b 0, b 1, b 2} : Set Point))
    have hbase_pos_b : 0 < base := by simpa [base, hb0, hb1, hb2] using hbase_pos
    have hbase_ne_zero : base ≠ 0 := hbase_pos_b.ne'
    have hbase_ne_top : base ≠ ⊤ := by
      have hfin : ({b 0, b 1, b 2} : Set Point).Finite := by simp
      exact (hfin.isCompact_convexHull (𝕜 := ℝ)).measure_ne_top
    have coord_le_one_of_vol
        {P : Point}
        (hvol :
          MeasureTheory.volume (convexHull ℝ ({P, b 1, b 2} : Set Point)) ≤ base)
        : b.coord 0 P ≤ 1 := by
      have hratio := triangle_volume_replace0 b P
      have hprod : ENNReal.ofReal |b.coord 0 P| * base ≤ base := by
        simpa [base] using hratio ▸ hvol
      have hcoef : ENNReal.ofReal |b.coord 0 P| ≤ (1 : ENNReal) := by
        exact (ENNReal.mul_le_mul_iff_left hbase_ne_zero hbase_ne_top).mp (by simpa using hprod)
      have habs : |b.coord 0 P| ≤ 1 := by
        exact (ENNReal.ofReal_le_ofReal_iff (by norm_num : (0 : ℝ) ≤ 1)).mp (by simpa using hcoef)
      exact (le_abs_self _).trans habs
    have hcoord_le (P : Point) (hP : P ∈ S) : ∀ i : Fin 3, b.coord i P ≤ 1 := by
      intro i
      fin_cases i
      · apply coord_le_one_of_vol
        have hpT : ((P, B), C) ∈ T := by simp [T, hP, hBmem, hCmem]
        have hle := hmax ((P, B), C) hpT
        simpa [triVol, base, hb1, hb2, B, C, A] using! hle
      · have hratio := triangle_volume_replace1 b P
        have hvol : MeasureTheory.volume (convexHull ℝ ({P, b 0, b 2} : Set Point)) ≤ base := by
          have hpT : ((P, A), C) ∈ T := by simp [T, hP, hAmem, hCmem]
          have hle := hmax ((P, A), C) hpT
          simpa [triVol, base, hb0, hb2, A, C] using! hle
        have hprod : ENNReal.ofReal |b.coord 1 P| * base ≤ base := by
          simpa [base] using hratio ▸ hvol
        have hcoef : ENNReal.ofReal |b.coord 1 P| ≤ (1 : ENNReal) :=
          (ENNReal.mul_le_mul_iff_left hbase_ne_zero hbase_ne_top).mp (by simpa using hprod)
        have habs : |b.coord 1 P| ≤ 1 :=
          (ENNReal.ofReal_le_ofReal_iff (by norm_num : (0 : ℝ) ≤ 1)).mp (by simpa using hcoef)
        exact (le_abs_self _).trans habs
      · have hratio := triangle_volume_replace2 b P
        have hvol : MeasureTheory.volume (convexHull ℝ ({P, b 1, b 0} : Set Point)) ≤ base := by
          have hpT : ((P, B), A) ∈ T := by simp [T, hP, hBmem, hAmem]
          have hle := hmax ((P, B), A) hpT
          simpa [triVol, base, hb0, hb1, A, B] using! hle
        have hprod : ENNReal.ofReal |b.coord 2 P| * base ≤ base := by
          simpa [base] using hratio ▸ hvol
        have hcoef : ENNReal.ofReal |b.coord 2 P| ≤ (1 : ENNReal) :=
          (ENNReal.mul_le_mul_iff_left hbase_ne_zero hbase_ne_top).mp (by simpa using hprod)
        have habs : |b.coord 2 P| ≤ 1 :=
          (ENNReal.ofReal_le_ofReal_iff (by norm_num : (0 : ℝ) ≤ 1)).mp (by simpa using hcoef)
        exact (le_abs_self _).trans habs
    have hSanti :
        (S : Set Point) ⊆ convexHull ℝ ({antiPts b 0, antiPts b 1, antiPts b 2} : Set Point) := by
      intro P hP
      exact mem_anti_of_coord_le_one b P (hcoord_le P hP)
    have hanti_pos :
        0 < MeasureTheory.volume (convexHull ℝ ({antiPts b 0, antiPts b 1, antiPts b 2} : Set Point)) := by
      rw [anti_volume b]
      exact ENNReal.mul_pos (by norm_num) hbase_ne_zero
    have hanti_le_four :
        MeasureTheory.volume (convexHull ℝ ({antiPts b 0, antiPts b 1, antiPts b 2} : Set Point)) ≤ 4 := by
      rw [anti_volume b]
      have hbase_le : base ≤ 1 := by simpa [base, hb0, hb1, hb2] using hbase_le_one
      calc
        4 * base ≤ 4 * (1 : ENNReal) := by gcongr
        _ = 4 := by norm_num
    rcases scale_triangle_to_area_four (antiPts b 0) (antiPts b 1) (antiPts b 2)
        hanti_pos hanti_le_four with ⟨A', B', C', hvol, hsub⟩
    exact ⟨A', B', C', hvol, fun P hP => hsub (hSanti hP)⟩
  · push_neg at hpos
    by_cases htwo : ∃ A ∈ S, ∃ B ∈ S, A ≠ B
    · rcases htwo with ⟨A, hA, B, hB, hAB⟩
      rcases exists_not_collinear_with_pair A B hAB with ⟨C, hABCnot⟩
      let X : Fin 3 → Point := ![A, B, C]
      have hAI : AffineIndependent ℝ X := by
        change AffineIndependent ℝ ![A, B, C]
        exact (affineIndependent_iff_not_collinear_set (k := ℝ)).2 hABCnot
      have hcard : Fintype.card (Fin 3) = Module.finrank ℝ Point + 1 := by
        rw [Module.finrank_pi]
        norm_num
      have htop : affineSpan ℝ (Set.range X) = (⊤ : AffineSubspace ℝ Point) :=
        (hAI.affineSpan_eq_top_iff_card_eq_finrank_add_one).2 hcard
      let b : AffineBasis (Fin 3) ℝ Point := { toFun := X, ind' := hAI, tot' := htop }
      have hb0 : b 0 = A := rfl
      have hb1 : b 1 = B := rfl
      have hSnonempty : S.Nonempty := ⟨A, hA⟩
      rcases Finset.exists_min_image S (fun P : Point => b.coord 1 P) hSnonempty with
        ⟨Pmin, hPmin, hmin⟩
      rcases Finset.exists_max_image S (fun P : Point => b.coord 1 P) hSnonempty with
        ⟨Pmax, hPmax, hmaxc⟩
      let m : ℝ := b.coord 1 Pmin
      let M : ℝ := b.coord 1 Pmax
      have hm_le_A : m ≤ b.coord 1 A := by simpa [m] using hmin A hA
      have hB_le_M : b.coord 1 B ≤ M := by simpa [M] using hmaxc B hB
      have hAcoord : b.coord 1 A = 0 := by
        rw [← hb0]
        simp
      have hBcoord : b.coord 1 B = 1 := by
        rw [← hb1]
        simp
      have hmM : m < M := by linarith
      let U : Point := AffineMap.lineMap (b 0) (b 1) m
      let V : Point := AffineMap.lineMap (b 0) (b 1) M
      have hUline : U ∈ affineSpan ℝ ({A, B} : Set Point) := by
        simpa [U, hb0, hb1] using AffineMap.lineMap_mem_affineSpan_pair (k := ℝ) m A B
      have hVline : V ∈ affineSpan ℝ ({A, B} : Set Point) := by
        simpa [V, hb0, hb1] using AffineMap.lineMap_mem_affineSpan_pair (k := ℝ) M A B
      have hUV : U ≠ V := by
        intro h
        have hc := congrArg (fun P => b.coord 1 P) h
        dsimp [U, V] at hc
        rw [(coord_lineMap01 b m).2.1, (coord_lineMap01 b M).2.1] at hc
        exact hmM.ne hc
      have hCnotLine : C ∉ affineSpan ℝ ({A, B} : Set Point) := by
        intro hCline
        exact hABCnot (collinear_triple_of_mem_affineSpan_pair
          (left_mem_affineSpan_pair ℝ A B) (right_mem_affineSpan_pair ℝ A B) hCline)
      have hUVC : ¬ Collinear ℝ ({U, V, C} : Set Point) := by
        intro hcol
        have hClineUV : C ∈ affineSpan ℝ ({U, V} : Set Point) :=
          hcol.mem_affineSpan_of_mem_of_ne (by simp) (by simp) (by simp) hUV
        have hspan : affineSpan ℝ ({U, V} : Set Point) = affineSpan ℝ ({A, B} : Set Point) :=
          affineSpan_pair_eq_of_mem_of_mem_of_ne hUline hVline hUV
        exact hCnotLine (by simpa [hspan] using hClineUV)
      have hSseg : (S : Set Point) ⊆ segment ℝ U V := by
        intro P hP
        have hnotpos :
            ¬ 0 < MeasureTheory.volume (convexHull ℝ ({A, B, P} : Set Point)) :=
          not_lt.mpr (hpos A hA B hB P hP)
        have hcolABP : Collinear ℝ ({A, B, P} : Set Point) := by
          by_contra hncol
          exact hnotpos (triangle_volume_pos_of_not_collinear A B P hncol)
        have hPline : P ∈ affineSpan ℝ ({A, B} : Set Point) :=
          hcolABP.mem_affineSpan_of_mem_of_ne (by simp) (by simp) (by simp) hAB
        have hPcoord2 : b.coord 2 P = 0 := by
          rw [mem_affineSpan_pair_iff_exists_lineMap_eq] at hPline
          rcases hPline with ⟨t, ht⟩
          rw [← ht]
          simpa [hb0, hb1] using (coord_lineMap01 b t).2.2
        have hPeq : P = AffineMap.lineMap (b 0) (b 1) (b.coord 1 P) :=
          eq_lineMap01_of_coord2_zero b P hPcoord2
        have hmt : m ≤ b.coord 1 P := by simpa [m] using hmin P hP
        have htM : b.coord 1 P ≤ M := by simpa [M] using hmaxc P hP
        have hseg := linePoint_mem_segment b hmM hmt htM
        rw [hPeq]
        exact hseg
      rcases cover_subset_segment S U V C hUVC hSseg with ⟨A', B', C', hvol, hcov⟩
      exact ⟨A', B', C', hvol, hcov⟩
    · push_neg at htwo
      let U : Point := if hne : S.Nonempty then hne.choose else 0
      let V : Point := U + Pi.single (0 : Fin 2) (1 : ℝ)
      let C : Point := U + Pi.single (1 : Fin 2) (1 : ℝ)
      have hUV : U ≠ V := by
        intro h
        have hc := congrFun h (0 : Fin 2)
        simp [V] at hc
      have hUVC : ¬ Collinear ℝ ({U, V, C} : Set Point) := by
        intro hcol
        have hCline : C ∈ affineSpan ℝ ({U, V} : Set Point) :=
          hcol.mem_affineSpan_of_mem_of_ne (by simp) (by simp) (by simp) hUV
        rw [mem_affineSpan_pair_iff_exists_lineMap_eq] at hCline
        rcases hCline with ⟨t, ht⟩
        have ht0 : t = 0 := by
          have hc := congrFun ht (0 : Fin 2)
          dsimp [V, C] at hc
          simp [AffineMap.lineMap_apply_module] at hc
          linarith
        have hc1 := congrFun ht (1 : Fin 2)
        dsimp [V, C] at hc1
        simp [AffineMap.lineMap_apply_module, ht0] at hc1
      have hSseg : (S : Set Point) ⊆ segment ℝ U V := by
        intro P hP
        have hPU : P = U := by
          by_cases hne : S.Nonempty
          · have hUmem : U ∈ S := by
              simpa [U, hne] using hne.choose_spec
            by_contra hneq
            exact hneq (htwo P hP U hUmem)
          · exact False.elim (hne ⟨P, hP⟩)
        rw [hPU]
        exact left_mem_segment ℝ U V
      rcases cover_subset_segment S U V C hUVC hSseg with ⟨A', B', C', hvol, hcov⟩
      exact ⟨A', B', C', hvol, hcov⟩
