import Mathlib

open Topology
open MeasureTheory
open scoped ENNReal

noncomputable section
open Classical

private lemma putnam_1966_b1_triangle_pos_mem_interior
    (a u v : EuclideanSpace ℝ (Fin 2))
    (hnc : ¬ Collinear ℝ ({a, u, v} : Set (EuclideanSpace ℝ (Fin 2))))
    (wa wu wv : ℝ) (hwa : 0 < wa) (hwu : 0 < wu) (hwv : 0 < wv)
    (hsum : wa + wu + wv = 1) :
    wa • a + wu • u + wv • v ∈
      interior (convexHull ℝ ({a, u, v} : Set (EuclideanSpace ℝ (Fin 2)))) := by
  let p : Fin 3 → EuclideanSpace ℝ (Fin 2) := ![a, u, v]
  let w : Fin 3 → ℝ := ![wa, wu, wv]
  have hp0 : p 0 = a := by simp [p]
  have hp1 : p 1 = u := by simp [p]
  have hp2 : p 2 = v := by simp [p]
  have hind : AffineIndependent ℝ p := by
    exact affineIndependent_iff_not_collinear_set.2 (by simpa [p] using hnc)
  have htot : affineSpan ℝ (Set.range p) = ⊤ := by
    rw [hind.affineSpan_eq_top_iff_card_eq_finrank_add_one]
    simp
  let b : AffineBasis (Fin 3) ℝ (EuclideanSpace ℝ (Fin 2)) := ⟨p, hind, htot⟩
  have hb0 : b 0 = a := by change p 0 = a; exact hp0
  have hb1 : b 1 = u := by change p 1 = u; exact hp1
  have hb2 : b 2 = v := by change p 2 = v; exact hp2
  have hb_range : Set.range b = ({a, u, v} : Set (EuclideanSpace ℝ (Fin 2))) := by
    ext x
    constructor
    · rintro ⟨i, rfl⟩
      fin_cases i
      · simp [hb0]
      · simp [hb1]
      · simp [hb2]
    · intro hx
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with hx | hx | hx
      · subst hx
        exact ⟨0, hb0⟩
      · subst hx
        exact ⟨1, hb1⟩
      · subst hx
        exact ⟨2, hb2⟩
  have hw_sum : ∑ i, w i = 1 := by
    rw [Fin.sum_univ_three]
    simpa [w] using hsum
  have hcomb :
      Finset.univ.affineCombination ℝ b w = wa • a + wu • u + wv • v := by
    rw [Finset.univ.affineCombination_eq_linear_combination _ _ hw_sum]
    rw [Fin.sum_univ_three]
    change w 0 • b 0 + w 1 • b 1 + w 2 • b 2 =
      wa • a + wu • u + wv • v
    simp [w, hb0, hb1, hb2]
  rw [← hb_range, b.interior_convexHull]
  rw [← hcomb]
  intro i
  have hi : i ∈ (Finset.univ : Finset (Fin 3)) := Finset.mem_univ i
  rw [b.coord_apply_combination_of_mem hi hw_sum]
  fin_cases i <;> simp [w, hwa, hwu, hwv]

private lemma putnam_1966_b1_not_collinear_of_coord_ne
    (a u v : EuclideanSpace ℝ (Fin 2)) (c : Fin 2) (x : ℝ)
    (ha : a c ≠ x) (hu : u c = x) (hv : v c = x) (huv : u ≠ v) :
    ¬ Collinear ℝ ({a, u, v} : Set (EuclideanSpace ℝ (Fin 2))) := by
  intro hcol
  have hau : a ∈ ({a, u, v} : Set (EuclideanSpace ℝ (Fin 2))) := by simp
  have huu : u ∈ ({a, u, v} : Set (EuclideanSpace ℝ (Fin 2))) := by simp
  have hvv : v ∈ ({a, u, v} : Set (EuclideanSpace ℝ (Fin 2))) := by simp
  have ha_line : a ∈ line[ℝ, u, v] :=
    hcol.mem_affineSpan_of_mem_of_ne huu hvv hau huv
  rcases (mem_affineSpan_pair_iff_exists_lineMap_eq (k := ℝ)).1 ha_line with ⟨r, hr⟩
  apply ha
  calc
    a c = (AffineMap.lineMap u v r) c := by rw [hr]
    _ = x := by
      simp [AffineMap.lineMap_apply_module, hu, hv]
      ring_nf

private lemma putnam_1966_b1_midpoint_offslice_mem_interior
    (K : Set (EuclideanSpace ℝ (Fin 2))) (hK : Convex ℝ K)
    (a u v p : EuclideanSpace ℝ (Fin 2)) (c : Fin 2) (x μ ν : ℝ)
    (haK : a ∈ K) (huK : u ∈ K) (hvK : v ∈ K)
    (ha : a c ≠ x) (hu : u c = x) (hv : v c = x) (huv : u ≠ v)
    (hμ : 0 < μ) (hν : 0 < ν) (hμν : μ + ν = 1)
    (hp : p = μ • u + ν • v) :
    (1 / 2 : ℝ) • a + (1 / 2 : ℝ) • p ∈ interior K := by
  have hnc := putnam_1966_b1_not_collinear_of_coord_ne a u v c x ha hu hv huv
  have htri :
      (1 / 2 : ℝ) • a + ((1 / 2 : ℝ) * μ) • u + ((1 / 2 : ℝ) * ν) • v ∈
        interior (convexHull ℝ ({a, u, v} : Set (EuclideanSpace ℝ (Fin 2)))) := by
    apply putnam_1966_b1_triangle_pos_mem_interior a u v hnc
    · norm_num
    · nlinarith
    · nlinarith
    · nlinarith
  have hsub : convexHull ℝ ({a, u, v} : Set (EuclideanSpace ℝ (Fin 2))) ⊆ K := by
    refine convexHull_min ?_ hK
    intro z hz
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
    rcases hz with hz | hz | hz
    · simpa [hz] using haK
    · simpa [hz] using huK
    · simpa [hz] using hvK
  have hqin :
      (1 / 2 : ℝ) • a + ((1 / 2 : ℝ) * μ) • u + ((1 / 2 : ℝ) * ν) • v ∈
        interior K :=
    interior_mono hsub htri
  convert hqin using 1
  rw [hp]
  ext i
  simp
  ring_nf

private lemma putnam_1966_b1_midpoint_chord_mem_interior
    (K : Set (EuclideanSpace ℝ (Fin 2))) (hK : Convex ℝ K)
    (a u v p : EuclideanSpace ℝ (Fin 2)) (s : ℝ)
    (haK : a ∈ K) (huK : u ∈ K) (hvK : v ∈ K)
    (hnc : ¬ Collinear ℝ ({a, u, v} : Set (EuclideanSpace ℝ (Fin 2))))
    (hs0 : 0 < s) (hs1 : s < 1)
    (hp : p = AffineMap.lineMap u v s) :
    (1 / 2 : ℝ) • a + (1 / 2 : ℝ) • p ∈ interior K := by
  have htri :
      (1 / 2 : ℝ) • a + ((1 / 2 : ℝ) * (1 - s)) • u +
          ((1 / 2 : ℝ) * s) • v ∈
        interior (convexHull ℝ ({a, u, v} : Set (EuclideanSpace ℝ (Fin 2)))) := by
    apply putnam_1966_b1_triangle_pos_mem_interior a u v hnc
    · norm_num
    · nlinarith
    · nlinarith
    · nlinarith
  have hsub : convexHull ℝ ({a, u, v} : Set (EuclideanSpace ℝ (Fin 2))) ⊆ K := by
    refine convexHull_min ?_ hK
    intro z hz
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
    rcases hz with hz | hz | hz
    · simpa [hz] using haK
    · simpa [hz] using huK
    · simpa [hz] using hvK
  have hqin :
      (1 / 2 : ℝ) • a + ((1 / 2 : ℝ) * (1 - s)) • u +
          ((1 / 2 : ℝ) * s) • v ∈ interior K :=
    interior_mono hsub htri
  convert hqin using 1
  rw [hp]
  ext i
  simp [AffineMap.lineMap_apply_module]
  ring_nf

private lemma putnam_1966_b1_two_open_segments_contra
    (K : Set (EuclideanSpace ℝ (Fin 2))) (hK : Convex ℝ K)
    (a b u v p : EuclideanSpace ℝ (Fin 2)) (t s : ℝ)
    (haK : a ∈ K) (hbK : b ∈ K) (huK : u ∈ K) (hvK : v ∈ K)
    (hno : segment ℝ a b ∩ interior K = ∅)
    (hnc_a : ¬ Collinear ℝ ({a, u, v} : Set (EuclideanSpace ℝ (Fin 2))))
    (hnc_b : ¬ Collinear ℝ ({b, u, v} : Set (EuclideanSpace ℝ (Fin 2))))
    (ht0 : 0 < t) (ht1 : t < 1) (hs0 : 0 < s) (hs1 : s < 1)
    (hp_ab : p = AffineMap.lineMap a b t)
    (hp_uv : p = AffineMap.lineMap u v s) :
    False := by
  have hqA : (1 / 2 : ℝ) • a + (1 / 2 : ℝ) • p ∈ interior K :=
    putnam_1966_b1_midpoint_chord_mem_interior K hK a u v p s
      haK huK hvK hnc_a hs0 hs1 hp_uv
  have hqB : (1 / 2 : ℝ) • b + (1 / 2 : ℝ) • p ∈ interior K :=
    putnam_1966_b1_midpoint_chord_mem_interior K hK b u v p s
      hbK huK hvK hnc_b hs0 hs1 hp_uv
  let qA : EuclideanSpace ℝ (Fin 2) := (1 / 2 : ℝ) • a + (1 / 2 : ℝ) • p
  let qB : EuclideanSpace ℝ (Fin 2) := (1 / 2 : ℝ) • b + (1 / 2 : ℝ) • p
  have hpopen : p ∈ openSegment ℝ qA qB := by
    rw [openSegment_eq_image_lineMap]
    refine ⟨t, ⟨ht0, ht1⟩, ?_⟩
    ext i
    simp [qA, qB, hp_ab, AffineMap.lineMap_apply_module]
    ring_nf
  have hpint : p ∈ interior K := (hK.interior.openSegment_subset hqA hqB) hpopen
  have hpseg : p ∈ segment ℝ a b := by
    apply openSegment_subset_segment
    rw [openSegment_eq_image_lineMap]
    exact ⟨t, ⟨ht0, ht1⟩, hp_ab.symm⟩
  have hpbad : p ∈ segment ℝ a b ∩ interior K := ⟨hpseg, hpint⟩
  rw [hno] at hpbad
  exact hpbad

private lemma putnam_1966_b1_crossing_mem_interior_of_slice_combo
    (K : Set (EuclideanSpace ℝ (Fin 2))) (hK : Convex ℝ K)
    (a b u v p : EuclideanSpace ℝ (Fin 2)) (c : Fin 2) (x t μ ν : ℝ)
    (haK : a ∈ K) (hbK : b ∈ K) (huK : u ∈ K) (hvK : v ∈ K)
    (ha_ne : a c ≠ x) (hb_ne : b c ≠ x)
    (hu : u c = x) (hv : v c = x) (huv : u ≠ v)
    (hμ : 0 < μ) (hν : 0 < ν) (hμν : μ + ν = 1)
    (hp_uv : p = μ • u + ν • v)
    (ht0 : 0 < t) (ht1 : t < 1)
    (hp_ab : p = AffineMap.lineMap a b t) :
    p ∈ interior K := by
  have hqA : (1 / 2 : ℝ) • a + (1 / 2 : ℝ) • p ∈ interior K :=
    putnam_1966_b1_midpoint_offslice_mem_interior K hK a u v p c x μ ν
      haK huK hvK ha_ne hu hv huv hμ hν hμν hp_uv
  have hqB : (1 / 2 : ℝ) • b + (1 / 2 : ℝ) • p ∈ interior K :=
    putnam_1966_b1_midpoint_offslice_mem_interior K hK b u v p c x μ ν
      hbK huK hvK hb_ne hu hv huv hμ hν hμν hp_uv
  let qA : EuclideanSpace ℝ (Fin 2) := (1 / 2 : ℝ) • a + (1 / 2 : ℝ) • p
  let qB : EuclideanSpace ℝ (Fin 2) := (1 / 2 : ℝ) • b + (1 / 2 : ℝ) • p
  have hpopen : p ∈ openSegment ℝ qA qB := by
    rw [openSegment_eq_image_lineMap]
    refine ⟨t, ⟨ht0, ht1⟩, ?_⟩
    ext i
    simp [qA, qB, hp_ab, AffineMap.lineMap_apply_module]
    ring_nf
  exact (hK.interior.openSegment_subset hqA hqB) hpopen

private lemma putnam_1966_b1_vertical_slice_combo
    (u v p : EuclideanSpace ℝ (Fin 2)) (x : ℝ)
    (hu0 : u 0 = x) (hv0 : v 0 = x) (hp0 : p 0 = x)
    (hup : u 1 < p 1) (hpv : p 1 < v 1) :
    ∃ μ ν : ℝ, 0 < μ ∧ 0 < ν ∧ μ + ν = 1 ∧ p = μ • u + ν • v := by
  let μ : ℝ := (v 1 - p 1) / (v 1 - u 1)
  let ν : ℝ := (p 1 - u 1) / (v 1 - u 1)
  have hden_pos : 0 < v 1 - u 1 := by linarith
  have hden_ne : v 1 - u 1 ≠ 0 := ne_of_gt hden_pos
  have hμ : 0 < μ := by
    dsimp [μ]
    exact div_pos (sub_pos.mpr hpv) hden_pos
  have hν : 0 < ν := by
    dsimp [ν]
    exact div_pos (sub_pos.mpr hup) hden_pos
  have hsum : μ + ν = 1 := by
    dsimp [μ, ν]
    field_simp [hden_ne]
    ring
  refine ⟨μ, ν, hμ, hν, hsum, ?_⟩
  ext i
  fin_cases i
  · simp [hu0, hv0, hp0]
    have : (μ + ν) * x = x := by rw [hsum]; ring
    nlinarith
  · dsimp [μ, ν]
    field_simp [hden_ne]
    ring

private lemma putnam_1966_b1_horizontal_slice_combo
    (u v p : EuclideanSpace ℝ (Fin 2)) (y : ℝ)
    (hu1 : u 1 = y) (hv1 : v 1 = y) (hp1 : p 1 = y)
    (hup : u 0 < p 0) (hpv : p 0 < v 0) :
    ∃ μ ν : ℝ, 0 < μ ∧ 0 < ν ∧ μ + ν = 1 ∧ p = μ • u + ν • v := by
  let μ : ℝ := (v 0 - p 0) / (v 0 - u 0)
  let ν : ℝ := (p 0 - u 0) / (v 0 - u 0)
  have hden_pos : 0 < v 0 - u 0 := by linarith
  have hden_ne : v 0 - u 0 ≠ 0 := ne_of_gt hden_pos
  have hμ : 0 < μ := by
    dsimp [μ]
    exact div_pos (sub_pos.mpr hpv) hden_pos
  have hν : 0 < ν := by
    dsimp [ν]
    exact div_pos (sub_pos.mpr hup) hden_pos
  have hsum : μ + ν = 1 := by
    dsimp [μ, ν]
    field_simp [hden_ne]
    ring
  refine ⟨μ, ν, hμ, hν, hsum, ?_⟩
  ext i
  fin_cases i
  · dsimp [μ, ν]
    field_simp [hden_ne]
    ring
  · simp [hu1, hv1, hp1]
    have : (μ + ν) * y = y := by rw [hsum]; ring
    nlinarith

private lemma putnam_1966_b1_vertical_crossing_contra
    (K : Set (EuclideanSpace ℝ (Fin 2))) (hK : Convex ℝ K)
    (a b u v p : EuclideanSpace ℝ (Fin 2)) (x t : ℝ)
    (haK : a ∈ K) (hbK : b ∈ K) (huK : u ∈ K) (hvK : v ∈ K)
    (hno : segment ℝ a b ∩ interior K = ∅)
    (ha_ne : a 0 ≠ x) (hb_ne : b 0 ≠ x)
    (hu0 : u 0 = x) (hv0 : v 0 = x) (hp0 : p 0 = x)
    (hup : u 1 < p 1) (hpv : p 1 < v 1)
    (ht0 : 0 < t) (ht1 : t < 1)
    (hp_ab : p = AffineMap.lineMap a b t) :
    False := by
  rcases putnam_1966_b1_vertical_slice_combo u v p x hu0 hv0 hp0 hup hpv with
    ⟨μ, ν, hμ, hν, hμν, hp_uv⟩
  have huv : u ≠ v := by
    intro huv_eq
    have : u 1 = v 1 := by rw [huv_eq]
    linarith
  have hpint : p ∈ interior K :=
    putnam_1966_b1_crossing_mem_interior_of_slice_combo K hK a b u v p 0 x t μ ν
      haK hbK huK hvK ha_ne hb_ne hu0 hv0 huv hμ hν hμν hp_uv ht0 ht1 hp_ab
  have hpseg : p ∈ segment ℝ a b := by
    apply openSegment_subset_segment
    rw [openSegment_eq_image_lineMap]
    exact ⟨t, ⟨ht0, ht1⟩, hp_ab.symm⟩
  have hpbad : p ∈ segment ℝ a b ∩ interior K := ⟨hpseg, hpint⟩
  rw [hno] at hpbad
  exact hpbad

private lemma putnam_1966_b1_horizontal_crossing_contra
    (K : Set (EuclideanSpace ℝ (Fin 2))) (hK : Convex ℝ K)
    (a b u v p : EuclideanSpace ℝ (Fin 2)) (y t : ℝ)
    (haK : a ∈ K) (hbK : b ∈ K) (huK : u ∈ K) (hvK : v ∈ K)
    (hno : segment ℝ a b ∩ interior K = ∅)
    (ha_ne : a 1 ≠ y) (hb_ne : b 1 ≠ y)
    (hu1 : u 1 = y) (hv1 : v 1 = y) (hp1 : p 1 = y)
    (hup : u 0 < p 0) (hpv : p 0 < v 0)
    (ht0 : 0 < t) (ht1 : t < 1)
    (hp_ab : p = AffineMap.lineMap a b t) :
    False := by
  rcases putnam_1966_b1_horizontal_slice_combo u v p y hu1 hv1 hp1 hup hpv with
    ⟨μ, ν, hμ, hν, hμν, hp_uv⟩
  have huv : u ≠ v := by
    intro huv_eq
    have : u 0 = v 0 := by rw [huv_eq]
    linarith
  have hpint : p ∈ interior K :=
    putnam_1966_b1_crossing_mem_interior_of_slice_combo K hK a b u v p 1 y t μ ν
      haK hbK huK hvK ha_ne hb_ne hu1 hv1 huv hμ hν hμν hp_uv ht0 ht1 hp_ab
  have hpseg : p ∈ segment ℝ a b := by
    apply openSegment_subset_segment
    rw [openSegment_eq_image_lineMap]
    exact ⟨t, ⟨ht0, ht1⟩, hp_ab.symm⟩
  have hpbad : p ∈ segment ℝ a b ∩ interior K := ⟨hpseg, hpint⟩
  rw [hno] at hpbad
  exact hpbad

private lemma putnam_1966_b1_line_crossing_of_mem_uIoo
    (a b : EuclideanSpace ℝ (Fin 2)) (c : Fin 2) (x : ℝ)
    (hx : x ∈ Set.uIoo (a c) (b c)) :
    ∃ t : ℝ, 0 < t ∧ t < 1 ∧
      (AffineMap.lineMap a b t) c = x ∧ a c ≠ x ∧ b c ≠ x := by
  by_cases hab : a c ≤ b c
  · have hx' : x ∈ Set.Ioo (a c) (b c) := by
      simpa [Set.uIoo_of_le hab] using hx
    let t : ℝ := (x - a c) / (b c - a c)
    have hden_pos : 0 < b c - a c := by linarith [hx'.1, hx'.2]
    have hden_ne : b c - a c ≠ 0 := ne_of_gt hden_pos
    have ht0 : 0 < t := by
      dsimp [t]
      exact div_pos (sub_pos.mpr hx'.1) hden_pos
    have ht1 : t < 1 := by
      dsimp [t]
      rw [div_lt_one hden_pos]
      linarith [hx'.2]
    refine ⟨t, ht0, ht1, ?_, ?_, ?_⟩
    · simp [AffineMap.lineMap_apply_module, t]
      field_simp [hden_ne]
      ring
    · exact ne_of_lt hx'.1
    · exact ne_of_gt hx'.2
  · have hba : b c ≤ a c := le_of_lt (lt_of_not_ge hab)
    have hx' : x ∈ Set.Ioo (b c) (a c) := by
      simpa [Set.uIoo_of_ge hba] using hx
    let t : ℝ := (x - a c) / (b c - a c)
    have hden_neg : b c - a c < 0 := by linarith [hx'.1, hx'.2]
    have hden_ne : b c - a c ≠ 0 := ne_of_lt hden_neg
    have ht0 : 0 < t := by
      dsimp [t]
      exact div_pos_of_neg_of_neg (sub_neg.mpr hx'.2) hden_neg
    have ht1 : t < 1 := by
      dsimp [t]
      rw [div_lt_one_of_neg hden_neg]
      linarith [hx'.1]
    refine ⟨t, ht0, ht1, ?_, ?_, ?_⟩
    · simp [AffineMap.lineMap_apply_module, t]
      field_simp [hden_ne]
      ring
    · exact ne_of_gt hx'.2
    · exact ne_of_lt hx'.1

private lemma putnam_1966_b1_fin_cast_ne_zmod
    {n : ℕ} [NeZero n] {i j : Fin n} (hij : i ≠ j) :
    (i : ZMod n) ≠ (j : ZMod n) := by
  classical
  intro h
  apply hij
  apply Fin.ext
  have hv := congrArg ZMod.val h
  simpa [ZMod.val_natCast_of_lt i.isLt, ZMod.val_natCast_of_lt j.isLt] using hv

private lemma putnam_1966_b1_three_real_middle_or_eq (a b c : ℝ) :
    (b < a ∧ a < c) ∨ (c < a ∧ a < b) ∨
    (a < b ∧ b < c) ∨ (c < b ∧ b < a) ∨
    (a < c ∧ c < b) ∨ (b < c ∧ c < a) ∨
    a = b ∨ a = c ∨ b = c := by
  by_cases hab : a = b
  · right; right; right; right; right; right; left
    exact hab
  by_cases hac : a = c
  · right; right; right; right; right; right; right; left
    exact hac
  by_cases hbc : b = c
  · right; right; right; right; right; right; right; right
    exact hbc
  rcases lt_or_gt_of_ne hab with hab_lt | hba_lt
  · rcases lt_or_gt_of_ne hbc with hbc_lt | hcb_lt
    · right; right; left
      exact ⟨hab_lt, hbc_lt⟩
    · rcases lt_or_gt_of_ne hac with hac_lt | hca_lt
      · right; right; right; right; left
        exact ⟨hac_lt, hcb_lt⟩
      · right; left
        exact ⟨hca_lt, hab_lt⟩
  · rcases lt_or_gt_of_ne hbc with hbc_lt | hcb_lt
    · rcases lt_or_gt_of_ne hac with hac_lt | hca_lt
      · left
        exact ⟨hba_lt, hac_lt⟩
      · right; right; right; right; right; left
        exact ⟨hbc_lt, hca_lt⟩
    · right; right; right; left
      exact ⟨hcb_lt, hba_lt⟩

private lemma putnam_1966_b1_zmod_add_one_ne_self
    {n : ℕ} (hn : 3 ≤ n) (i : ZMod n) : i + 1 ≠ i := by
  classical
  haveI : NeZero n := ⟨by omega⟩
  haveI : Fact (1 < n) := ⟨by omega⟩
  intro h
  have h10 : (1 : ZMod n) = 0 := by
    calc
      (1 : ZMod n) = (i + 1) - i := by abel
      _ = 0 := by rw [h]; abel
  have hv := congrArg ZMod.val h10
  simp [ZMod.val_one n] at hv

private lemma putnam_1966_b1_zmod_add_two_ne_self
    {n : ℕ} (hn : 3 ≤ n) (i : ZMod n) : i + 2 ≠ i := by
  classical
  haveI : NeZero n := ⟨by omega⟩
  intro h
  have h20 : (2 : ZMod n) = 0 := by
    calc
      (2 : ZMod n) = (i + 2) - i := by abel
      _ = 0 := by rw [h]; abel
  have hv := congrArg ZMod.val h20
  have hval2 : (2 : ZMod n).val = 2 :=
    ZMod.val_natCast_of_lt (n := n) (a := 2) (by omega)
  simp [hval2] at hv

private lemma putnam_1966_b1_adjacent_open_segments_contra
    (a b c p : EuclideanSpace ℝ (Fin 2)) (t s : ℝ)
    (hnc : ¬ Collinear ℝ ({a, b, c} : Set (EuclideanSpace ℝ (Fin 2))))
    (_ht0 : 0 < t) (ht1 : t < 1) (_hs0 : 0 < s) (_hs1 : s < 1)
    (hp_ab : p = AffineMap.lineMap a b t)
    (hp_bc : p = AffineMap.lineMap b c s) :
    False := by
  have hab : a ≠ b := ne₁₂_of_not_collinear hnc
  have hp_ne_b : p ≠ b := by
    intro hpb
    have hline : AffineMap.lineMap a b t = b := by
      rw [← hp_ab, hpb]
    have ht_eq : t = 1 := (AffineMap.lineMap_eq_right_iff.mp hline).resolve_left hab
    linarith
  have hp_mem_ab : p ∈ line[ℝ, a, b] := by
    rw [hp_ab]
    exact AffineMap.lineMap_mem_affineSpan_pair t a b
  have hp_mem_bc : p ∈ line[ℝ, b, c] := by
    rw [hp_bc]
    exact AffineMap.lineMap_mem_affineSpan_pair s b c
  have hbp_eq_bc : line[ℝ, b, p] = line[ℝ, b, c] :=
    affineSpan_pair_eq_of_right_mem_of_ne hp_mem_bc hp_ne_b
  have hbp_le_ab : line[ℝ, b, p] ≤ line[ℝ, a, b] :=
    affineSpan_pair_le_of_mem_of_mem (right_mem_affineSpan_pair ℝ a b) hp_mem_ab
  have hc_mem_bp : c ∈ line[ℝ, b, p] := by
    rw [hbp_eq_bc]
    exact right_mem_affineSpan_pair ℝ b c
  have hc_mem_ab : c ∈ line[ℝ, a, b] := hbp_le_ab hc_mem_bp
  have hcol : Collinear ℝ ({c, a, b} : Set (EuclideanSpace ℝ (Fin 2))) :=
    collinear_insert_of_mem_affineSpan_pair hc_mem_ab
  have hset :
      ({c, a, b} : Set (EuclideanSpace ℝ (Fin 2))) =
        ({a, b, c} : Set (EuclideanSpace ℝ (Fin 2))) := by
    ext x
    simp [or_left_comm, or_comm]
  apply hnc
  simpa [hset] using hcol

private lemma putnam_1966_b1_distinct_open_edges_contra
    {n : ℕ} (hn : 3 ≤ n)
    (L : ZMod n → EuclideanSpace ℝ (Fin 2))
    (hnoncol : ∀ i j k : ZMod n,
      i ≠ j ∧ j ≠ k ∧ k ≠ i → ¬ Collinear ℝ {L i, L j, L k})
    (hconvex : ∀ i : ZMod n,
      segment ℝ (L i) (L (i + 1)) ∩
        interior (convexHull ℝ {L j | j : ZMod n}) = ∅)
    {i j : Fin n} (hij : i ≠ j) {t s : ℝ}
    (ht0 : 0 < t) (ht1 : t < 1) (hs0 : 0 < s) (hs1 : s < 1)
    (hp : AffineMap.lineMap (L i) (L (i + 1)) t =
      AffineMap.lineMap (L j) (L (j + 1)) s) :
    False := by
  classical
  haveI : NeZero n := ⟨by omega⟩
  let A : ZMod n := i
  let U : ZMod n := j
  have hAU : A ≠ U := by
    dsimp [A, U]
    exact putnam_1966_b1_fin_cast_ne_zmod hij
  by_cases hBU : A + 1 = U
  · have hnc :
        ¬ Collinear ℝ
          ({L A, L (A + 1), L ((A + 1) + 1)} :
            Set (EuclideanSpace ℝ (Fin 2))) := by
      apply hnoncol A (A + 1) ((A + 1) + 1)
      refine ⟨?_, ?_, ?_⟩
      · exact (putnam_1966_b1_zmod_add_one_ne_self hn A).symm
      · exact (putnam_1966_b1_zmod_add_one_ne_self hn (A + 1)).symm
      · simpa [add_assoc, one_add_one_eq_two] using
          putnam_1966_b1_zmod_add_two_ne_self hn A
    have hp' :
        AffineMap.lineMap (L A) (L (A + 1)) t =
          AffineMap.lineMap (L (A + 1)) (L ((A + 1) + 1)) s := by
      simpa [A, U, hBU] using hp
    exact putnam_1966_b1_adjacent_open_segments_contra
      (L A) (L (A + 1)) (L ((A + 1) + 1))
      (AffineMap.lineMap (L A) (L (A + 1)) t) t s hnc ht0 ht1 hs0 hs1 rfl hp'
  by_cases hAV : A = U + 1
  · have hnc :
        ¬ Collinear ℝ
          ({L U, L (U + 1), L ((U + 1) + 1)} :
            Set (EuclideanSpace ℝ (Fin 2))) := by
      apply hnoncol U (U + 1) ((U + 1) + 1)
      refine ⟨?_, ?_, ?_⟩
      · exact (putnam_1966_b1_zmod_add_one_ne_self hn U).symm
      · exact (putnam_1966_b1_zmod_add_one_ne_self hn (U + 1)).symm
      · simpa [add_assoc, one_add_one_eq_two] using
          putnam_1966_b1_zmod_add_two_ne_self hn U
    have hp' :
        AffineMap.lineMap (L U) (L (U + 1)) s =
          AffineMap.lineMap (L (U + 1)) (L ((U + 1) + 1)) t := by
      simpa [A, U, hAV, eq_comm] using hp.symm
    exact putnam_1966_b1_adjacent_open_segments_contra
      (L U) (L (U + 1)) (L ((U + 1) + 1))
      (AffineMap.lineMap (L U) (L (U + 1)) s) s t hnc hs0 hs1 ht0 ht1 rfl hp'
  let K : Set (EuclideanSpace ℝ (Fin 2)) := convexHull ℝ {L q | q : ZMod n}
  have hK : Convex ℝ K := convex_convexHull ℝ _
  have hmem (q : ZMod n) : L q ∈ K := by
    exact subset_convexHull ℝ _ ⟨q, rfl⟩
  have hUV : U ≠ U + 1 := (putnam_1966_b1_zmod_add_one_ne_self hn U).symm
  have hVA : U + 1 ≠ A := by
    intro h
    exact hAV h.symm
  have hBU_ne : A + 1 ≠ U := hBU
  have hVB : U + 1 ≠ A + 1 := by
    intro h
    have hUA : U = A := by
      calc
        U = (U + 1) - 1 := by abel
        _ = (A + 1) - 1 := by rw [h]
        _ = A := by abel
    exact hAU hUA.symm
  have hnc_a :
      ¬ Collinear ℝ ({L A, L U, L (U + 1)} :
        Set (EuclideanSpace ℝ (Fin 2))) :=
    hnoncol A U (U + 1) ⟨hAU, hUV, hVA⟩
  have hnc_b :
      ¬ Collinear ℝ ({L (A + 1), L U, L (U + 1)} :
        Set (EuclideanSpace ℝ (Fin 2))) :=
    hnoncol (A + 1) U (U + 1) ⟨hBU_ne, hUV, hVB⟩
  have hp' :
      AffineMap.lineMap (L A) (L (A + 1)) t =
        AffineMap.lineMap (L U) (L (U + 1)) s := by
    simpa [A, U] using hp
  exact putnam_1966_b1_two_open_segments_contra K hK
    (L A) (L (A + 1)) (L U) (L (U + 1))
    (AffineMap.lineMap (L A) (L (A + 1)) t) t s
    (hmem A) (hmem (A + 1)) (hmem U) (hmem (U + 1))
    (by simpa [K] using hconvex A)
    hnc_a hnc_b ht0 ht1 hs0 hs1 rfl hp'

private lemma putnam_1966_b1_vertical_open_interval_multiplicity
    {n : ℕ} (hn : 3 ≤ n)
    (L : ZMod n → EuclideanSpace ℝ (Fin 2))
    (hnoncol : ∀ i j k : ZMod n,
      i ≠ j ∧ j ≠ k ∧ k ≠ i → ¬ Collinear ℝ {L i, L j, L k})
    (hconvex : ∀ i : ZMod n,
      segment ℝ (L i) (L (i + 1)) ∩
        interior (convexHull ℝ {L j | j : ZMod n}) = ∅)
    (x : ℝ) :
    (Finset.univ.filter fun i : Fin n =>
      x ∈ Set.uIoo (L i 0) (L (i + 1) 0)).card ≤ 2 := by
  classical
  haveI : NeZero n := ⟨by omega⟩
  by_contra hle
  have hgt :
      2 < (Finset.univ.filter fun i : Fin n =>
        x ∈ Set.uIoo (L i 0) (L (i + 1) 0)).card :=
    Nat.lt_of_not_ge hle
  rcases Finset.two_lt_card.1 hgt with
    ⟨i, hi, j, hj, k, hk, hij, hik, hjk⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi hj hk
  rcases putnam_1966_b1_line_crossing_of_mem_uIoo (L i) (L (i + 1)) 0 x hi with
    ⟨ti, hti0, hti1, hpi0, hai_ne, hbi_ne⟩
  rcases putnam_1966_b1_line_crossing_of_mem_uIoo (L j) (L (j + 1)) 0 x hj with
    ⟨tj, htj0, htj1, hpj0, haj_ne, hbj_ne⟩
  rcases putnam_1966_b1_line_crossing_of_mem_uIoo (L k) (L (k + 1)) 0 x hk with
    ⟨tk, htk0, htk1, hpk0, hak_ne, hbk_ne⟩
  let pi : EuclideanSpace ℝ (Fin 2) := AffineMap.lineMap (L i) (L (i + 1)) ti
  let pj : EuclideanSpace ℝ (Fin 2) := AffineMap.lineMap (L j) (L (j + 1)) tj
  let pk : EuclideanSpace ℝ (Fin 2) := AffineMap.lineMap (L k) (L (k + 1)) tk
  have hpi0' : pi 0 = x := by simpa [pi] using hpi0
  have hpj0' : pj 0 = x := by simpa [pj] using hpj0
  have hpk0' : pk 0 = x := by simpa [pk] using hpk0
  let K : Set (EuclideanSpace ℝ (Fin 2)) := convexHull ℝ {L q | q : ZMod n}
  have hK : Convex ℝ K := convex_convexHull ℝ _
  have hmem (q : ZMod n) : L q ∈ K := by
    exact subset_convexHull ℝ _ ⟨q, rfl⟩
  have hpjK : pj ∈ K := by
    exact hK.lineMap_mem (hmem j) (hmem (j + 1)) ⟨htj0.le, htj1.le⟩
  have hpkK : pk ∈ K := by
    exact hK.lineMap_mem (hmem k) (hmem (k + 1)) ⟨htk0.le, htk1.le⟩
  have hpiK : pi ∈ K := by
    exact hK.lineMap_mem (hmem i) (hmem (i + 1)) ⟨hti0.le, hti1.le⟩
  have hdup_ij (hy : pi 1 = pj 1) : False := by
    have hpij : AffineMap.lineMap (L i) (L (i + 1)) ti =
        AffineMap.lineMap (L j) (L (j + 1)) tj := by
      ext c
      fin_cases c
      · simpa [pi, pj] using hpi0'.trans hpj0'.symm
      · simpa [pi, pj] using hy
    exact putnam_1966_b1_distinct_open_edges_contra hn L hnoncol hconvex hij
      hti0 hti1 htj0 htj1 hpij
  have hdup_ik (hy : pi 1 = pk 1) : False := by
    have hpik : AffineMap.lineMap (L i) (L (i + 1)) ti =
        AffineMap.lineMap (L k) (L (k + 1)) tk := by
      ext c
      fin_cases c
      · simpa [pi, pk] using hpi0'.trans hpk0'.symm
      · simpa [pi, pk] using hy
    exact putnam_1966_b1_distinct_open_edges_contra hn L hnoncol hconvex hik
      hti0 hti1 htk0 htk1 hpik
  have hdup_jk (hy : pj 1 = pk 1) : False := by
    have hpjk : AffineMap.lineMap (L j) (L (j + 1)) tj =
        AffineMap.lineMap (L k) (L (k + 1)) tk := by
      ext c
      fin_cases c
      · simpa [pj, pk] using hpj0'.trans hpk0'.symm
      · simpa [pj, pk] using hy
    exact putnam_1966_b1_distinct_open_edges_contra hn L hnoncol hconvex hjk
      htj0 htj1 htk0 htk1 hpjk
  rcases putnam_1966_b1_three_real_middle_or_eq (pi 1) (pj 1) (pk 1) with
    hmid_i | hmid_i | hmid_j | hmid_j | hmid_k | hmid_k | heq
  · exact putnam_1966_b1_vertical_crossing_contra K hK
      (L i) (L (i + 1)) pj pk pi x ti
      (hmem i) (hmem (i + 1)) hpjK hpkK
      (by simpa [K] using hconvex i) hai_ne hbi_ne
      hpj0' hpk0' hpi0' hmid_i.1 hmid_i.2 hti0 hti1 rfl
  · exact putnam_1966_b1_vertical_crossing_contra K hK
      (L i) (L (i + 1)) pk pj pi x ti
      (hmem i) (hmem (i + 1)) hpkK hpjK
      (by simpa [K] using hconvex i) hai_ne hbi_ne
      hpk0' hpj0' hpi0' hmid_i.1 hmid_i.2 hti0 hti1 rfl
  · exact putnam_1966_b1_vertical_crossing_contra K hK
      (L j) (L (j + 1)) pi pk pj x tj
      (hmem j) (hmem (j + 1)) hpiK hpkK
      (by simpa [K] using hconvex j) haj_ne hbj_ne
      hpi0' hpk0' hpj0' hmid_j.1 hmid_j.2 htj0 htj1 rfl
  · exact putnam_1966_b1_vertical_crossing_contra K hK
      (L j) (L (j + 1)) pk pi pj x tj
      (hmem j) (hmem (j + 1)) hpkK hpiK
      (by simpa [K] using hconvex j) haj_ne hbj_ne
      hpk0' hpi0' hpj0' hmid_j.1 hmid_j.2 htj0 htj1 rfl
  · exact putnam_1966_b1_vertical_crossing_contra K hK
      (L k) (L (k + 1)) pi pj pk x tk
      (hmem k) (hmem (k + 1)) hpiK hpjK
      (by simpa [K] using hconvex k) hak_ne hbk_ne
      hpi0' hpj0' hpk0' hmid_k.1 hmid_k.2 htk0 htk1 rfl
  · exact putnam_1966_b1_vertical_crossing_contra K hK
      (L k) (L (k + 1)) pj pi pk x tk
      (hmem k) (hmem (k + 1)) hpjK hpiK
      (by simpa [K] using hconvex k) hak_ne hbk_ne
      hpj0' hpi0' hpk0' hmid_k.1 hmid_k.2 htk0 htk1 rfl
  · rcases heq with heq | heq | heq
    · exact hdup_ij heq
    · exact hdup_ik heq
    · exact hdup_jk heq

private lemma putnam_1966_b1_horizontal_open_interval_multiplicity
    {n : ℕ} (hn : 3 ≤ n)
    (L : ZMod n → EuclideanSpace ℝ (Fin 2))
    (hnoncol : ∀ i j k : ZMod n,
      i ≠ j ∧ j ≠ k ∧ k ≠ i → ¬ Collinear ℝ {L i, L j, L k})
    (hconvex : ∀ i : ZMod n,
      segment ℝ (L i) (L (i + 1)) ∩
        interior (convexHull ℝ {L j | j : ZMod n}) = ∅)
    (y : ℝ) :
    (Finset.univ.filter fun i : Fin n =>
      y ∈ Set.uIoo (L i 1) (L (i + 1) 1)).card ≤ 2 := by
  classical
  haveI : NeZero n := ⟨by omega⟩
  by_contra hle
  have hgt :
      2 < (Finset.univ.filter fun i : Fin n =>
        y ∈ Set.uIoo (L i 1) (L (i + 1) 1)).card :=
    Nat.lt_of_not_ge hle
  rcases Finset.two_lt_card.1 hgt with
    ⟨i, hi, j, hj, k, hk, hij, hik, hjk⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi hj hk
  rcases putnam_1966_b1_line_crossing_of_mem_uIoo (L i) (L (i + 1)) 1 y hi with
    ⟨ti, hti0, hti1, hpi1, hai_ne, hbi_ne⟩
  rcases putnam_1966_b1_line_crossing_of_mem_uIoo (L j) (L (j + 1)) 1 y hj with
    ⟨tj, htj0, htj1, hpj1, haj_ne, hbj_ne⟩
  rcases putnam_1966_b1_line_crossing_of_mem_uIoo (L k) (L (k + 1)) 1 y hk with
    ⟨tk, htk0, htk1, hpk1, hak_ne, hbk_ne⟩
  let pi : EuclideanSpace ℝ (Fin 2) := AffineMap.lineMap (L i) (L (i + 1)) ti
  let pj : EuclideanSpace ℝ (Fin 2) := AffineMap.lineMap (L j) (L (j + 1)) tj
  let pk : EuclideanSpace ℝ (Fin 2) := AffineMap.lineMap (L k) (L (k + 1)) tk
  have hpi1' : pi 1 = y := by simpa [pi] using hpi1
  have hpj1' : pj 1 = y := by simpa [pj] using hpj1
  have hpk1' : pk 1 = y := by simpa [pk] using hpk1
  let K : Set (EuclideanSpace ℝ (Fin 2)) := convexHull ℝ {L q | q : ZMod n}
  have hK : Convex ℝ K := convex_convexHull ℝ _
  have hmem (q : ZMod n) : L q ∈ K := by
    exact subset_convexHull ℝ _ ⟨q, rfl⟩
  have hpjK : pj ∈ K := by
    exact hK.lineMap_mem (hmem j) (hmem (j + 1)) ⟨htj0.le, htj1.le⟩
  have hpkK : pk ∈ K := by
    exact hK.lineMap_mem (hmem k) (hmem (k + 1)) ⟨htk0.le, htk1.le⟩
  have hpiK : pi ∈ K := by
    exact hK.lineMap_mem (hmem i) (hmem (i + 1)) ⟨hti0.le, hti1.le⟩
  have hdup_ij (hx : pi 0 = pj 0) : False := by
    have hpij : AffineMap.lineMap (L i) (L (i + 1)) ti =
        AffineMap.lineMap (L j) (L (j + 1)) tj := by
      ext c
      fin_cases c
      · simpa [pi, pj] using hx
      · simpa [pi, pj] using hpi1'.trans hpj1'.symm
    exact putnam_1966_b1_distinct_open_edges_contra hn L hnoncol hconvex hij
      hti0 hti1 htj0 htj1 hpij
  have hdup_ik (hx : pi 0 = pk 0) : False := by
    have hpik : AffineMap.lineMap (L i) (L (i + 1)) ti =
        AffineMap.lineMap (L k) (L (k + 1)) tk := by
      ext c
      fin_cases c
      · simpa [pi, pk] using hx
      · simpa [pi, pk] using hpi1'.trans hpk1'.symm
    exact putnam_1966_b1_distinct_open_edges_contra hn L hnoncol hconvex hik
      hti0 hti1 htk0 htk1 hpik
  have hdup_jk (hx : pj 0 = pk 0) : False := by
    have hpjk : AffineMap.lineMap (L j) (L (j + 1)) tj =
        AffineMap.lineMap (L k) (L (k + 1)) tk := by
      ext c
      fin_cases c
      · simpa [pj, pk] using hx
      · simpa [pj, pk] using hpj1'.trans hpk1'.symm
    exact putnam_1966_b1_distinct_open_edges_contra hn L hnoncol hconvex hjk
      htj0 htj1 htk0 htk1 hpjk
  rcases putnam_1966_b1_three_real_middle_or_eq (pi 0) (pj 0) (pk 0) with
    hmid_i | hmid_i | hmid_j | hmid_j | hmid_k | hmid_k | heq
  · exact putnam_1966_b1_horizontal_crossing_contra K hK
      (L i) (L (i + 1)) pj pk pi y ti
      (hmem i) (hmem (i + 1)) hpjK hpkK
      (by simpa [K] using hconvex i) hai_ne hbi_ne
      hpj1' hpk1' hpi1' hmid_i.1 hmid_i.2 hti0 hti1 rfl
  · exact putnam_1966_b1_horizontal_crossing_contra K hK
      (L i) (L (i + 1)) pk pj pi y ti
      (hmem i) (hmem (i + 1)) hpkK hpjK
      (by simpa [K] using hconvex i) hai_ne hbi_ne
      hpk1' hpj1' hpi1' hmid_i.1 hmid_i.2 hti0 hti1 rfl
  · exact putnam_1966_b1_horizontal_crossing_contra K hK
      (L j) (L (j + 1)) pi pk pj y tj
      (hmem j) (hmem (j + 1)) hpiK hpkK
      (by simpa [K] using hconvex j) haj_ne hbj_ne
      hpi1' hpk1' hpj1' hmid_j.1 hmid_j.2 htj0 htj1 rfl
  · exact putnam_1966_b1_horizontal_crossing_contra K hK
      (L j) (L (j + 1)) pk pi pj y tj
      (hmem j) (hmem (j + 1)) hpkK hpiK
      (by simpa [K] using hconvex j) haj_ne hbj_ne
      hpk1' hpi1' hpj1' hmid_j.1 hmid_j.2 htj0 htj1 rfl
  · exact putnam_1966_b1_horizontal_crossing_contra K hK
      (L k) (L (k + 1)) pi pj pk y tk
      (hmem k) (hmem (k + 1)) hpiK hpjK
      (by simpa [K] using hconvex k) hak_ne hbk_ne
      hpi1' hpj1' hpk1' hmid_k.1 hmid_k.2 htk0 htk1 rfl
  · exact putnam_1966_b1_horizontal_crossing_contra K hK
      (L k) (L (k + 1)) pj pi pk y tk
      (hmem k) (hmem (k + 1)) hpjK hpiK
      (by simpa [K] using hconvex k) hak_ne hbk_ne
      hpj1' hpi1' hpk1' hmid_k.1 hmid_k.2 htk0 htk1 rfl
  · rcases heq with heq | heq | heq
    · exact hdup_ij heq
    · exact hdup_ik heq
    · exact hdup_jk heq

private lemma putnam_1966_b1_sum_abs_le_two_of_open_interval_multiplicity
    {n : ℕ}
    (a b : Fin n → ℝ)
    (ha : ∀ i, a i ∈ Set.Icc (0 : ℝ) 1)
    (hb : ∀ i, b i ∈ Set.Icc (0 : ℝ) 1)
    (hmult : ∀ x : ℝ,
      (Finset.univ.filter fun i : Fin n => x ∈ Set.uIoo (a i) (b i)).card ≤ 2) :
    ∑ i : Fin n, |b i - a i| ≤ 2 := by
  classical
  have hsubset (i : Fin n) : Set.uIoo (a i) (b i) ⊆ Set.Icc (0 : ℝ) 1 := by
    have hsubcc : Set.uIcc (a i) (b i) ⊆ Set.Icc (0 : ℝ) 1 := by
      intro x hx
      simp only [Set.uIcc, Set.mem_Icc] at hx ⊢
      constructor
      · exact le_trans (le_min (ha i).1 (hb i).1) hx.1
      · exact le_trans hx.2 (max_le (ha i).2 (hb i).2)
    exact Set.uIoo_subset_uIcc_self.trans hsubcc
  have hmeas (i : Fin n) : MeasurableSet (Set.uIoo (a i) (b i)) := by
    simp [Set.uIoo]
  have hpoint (x : ℝ) :
      (∑ i : Fin n, (Set.uIoo (a i) (b i)).indicator
        (fun _ => (1 : ℝ≥0∞)) x) ≤
        (Set.Icc (0 : ℝ) 1).indicator (fun _ => (2 : ℝ≥0∞)) x := by
    by_cases hx01 : x ∈ Set.Icc (0 : ℝ) 1
    · have hsum :
        (∑ i : Fin n, (Set.uIoo (a i) (b i)).indicator
          (fun _ => (1 : ℝ≥0∞)) x) =
          ((Finset.univ.filter fun i : Fin n =>
            x ∈ Set.uIoo (a i) (b i)).card : ℝ≥0∞) := by
          simp [Set.indicator, Finset.sum_boole]
      rw [hsum]
      simp [hx01]
      exact_mod_cast hmult x
    · have hnot (i : Fin n) : x ∉ Set.uIoo (a i) (b i) :=
        fun hx => hx01 (hsubset i hx)
      simp [Set.indicator, hx01, hnot]
  have hlintegral :
      (∑ i : Fin n, volume (Set.uIoo (a i) (b i))) =
        ∫⁻ x : ℝ, ∑ i : Fin n, (Set.uIoo (a i) (b i)).indicator
          (fun _ => (1 : ℝ≥0∞)) x := by
    rw [MeasureTheory.lintegral_finset_sum]
    · simp_rw [show ∀ i : Fin n,
          (∫⁻ x : ℝ, (Set.uIoo (a i) (b i)).indicator
            (fun _ => (1 : ℝ≥0∞)) x) =
            volume (Set.uIoo (a i) (b i)) by
          intro i
          change (∫⁻ x : ℝ, (Set.uIoo (a i) (b i)).indicator
            (1 : ℝ → ℝ≥0∞) x) = volume (Set.uIoo (a i) (b i))
          rw [MeasureTheory.lintegral_indicator_one (hmeas i)]]
    · intro i _
      exact measurable_const.indicator (hmeas i)
  have hlen_enn : ENNReal.ofReal (∑ i : Fin n, |b i - a i|) ≤ (2 : ℝ≥0∞) := by
    calc
      ENNReal.ofReal (∑ i : Fin n, |b i - a i|)
          = ∑ i : Fin n, ENNReal.ofReal |b i - a i| := by
              rw [ENNReal.ofReal_sum_of_nonneg]
              intro i _
              exact abs_nonneg _
      _ = ∑ i : Fin n, volume (Set.uIoo (a i) (b i)) := by
              simp [Real.volume_uIoo]
      _ = ∫⁻ x : ℝ, ∑ i : Fin n, (Set.uIoo (a i) (b i)).indicator
            (fun _ => (1 : ℝ≥0∞)) x := hlintegral
      _ ≤ ∫⁻ x : ℝ, (Set.Icc (0 : ℝ) 1).indicator
            (fun _ => (2 : ℝ≥0∞)) x := MeasureTheory.lintegral_mono hpoint
      _ = (2 : ℝ≥0∞) := by
              rw [MeasureTheory.lintegral_indicator_const measurableSet_Icc]
              simp [Real.volume_Icc]
  rw [← ENNReal.ofReal_le_ofReal_iff (by norm_num : (0 : ℝ) ≤ 2)]
  simpa using hlen_enn

private lemma putnam_1966_b1_edge_sq_le_coord_abs_sum
    {n : ℕ}
    (L : ZMod n → EuclideanSpace ℝ (Fin 2))
    (hsq : ∀ i : ZMod n, L i 0 ∈ Set.Icc 0 1 ∧ L i 1 ∈ Set.Icc 0 1)
    (i : ZMod n) :
    (dist (L i) (L (i + 1))) ^ 2 ≤
      |L i 0 - L (i + 1) 0| + |L i 1 - L (i + 1) 1| := by
  rw [EuclideanSpace.dist_sq_eq]
  simp only [Fin.sum_univ_two]
  have h0a := (hsq i).1
  have h0b := (hsq (i + 1)).1
  have h1a := (hsq i).2
  have h1b := (hsq (i + 1)).2
  rw [Real.dist_eq, Real.dist_eq]
  have hx_abs : |L i 0 - L (i + 1) 0| ≤ 1 := by
    rw [abs_sub_le_iff]
    constructor <;> nlinarith [h0a.1, h0a.2, h0b.1, h0b.2]
  have hy_abs : |L i 1 - L (i + 1) 1| ≤ 1 := by
    rw [abs_sub_le_iff]
    constructor <;> nlinarith [h1a.1, h1a.2, h1b.1, h1b.2]
  have hx_nonneg : 0 ≤ |L i 0 - L (i + 1) 0| := abs_nonneg _
  have hy_nonneg : 0 ≤ |L i 1 - L (i + 1) 1| := abs_nonneg _
  nlinarith [sq_nonneg (|L i 0 - L (i + 1) 0|),
    sq_nonneg (|L i 1 - L (i + 1) 1|)]

private lemma putnam_1966_b1_of_coord_variation
    {n : ℕ}
    (L : ZMod n → EuclideanSpace ℝ (Fin 2))
    (hsq : ∀ i : ZMod n, L i 0 ∈ Set.Icc 0 1 ∧ L i 1 ∈ Set.Icc 0 1)
    (hvar0 : ∑ i : Fin n, |L i 0 - L (i + 1) 0| ≤ 2)
    (hvar1 : ∑ i : Fin n, |L i 1 - L (i + 1) 1| ≤ 2) :
    ∑ i : Fin n, (dist (L i) (L (i + 1))) ^ 2 ≤ 4 := by
  have hsum_le :
      (∑ i : Fin n, (dist (L i) (L (i + 1))) ^ 2) ≤
        ∑ i : Fin n, (|L i 0 - L (i + 1) 0| + |L i 1 - L (i + 1) 1|) := by
    exact Finset.sum_le_sum fun i _ =>
      putnam_1966_b1_edge_sq_le_coord_abs_sum L hsq i
  calc
    ∑ i : Fin n, (dist (L i) (L (i + 1))) ^ 2
        ≤ ∑ i : Fin n, (|L i 0 - L (i + 1) 0| + |L i 1 - L (i + 1) 1|) := hsum_le
    _ = (∑ i : Fin n, |L i 0 - L (i + 1) 0|) +
        (∑ i : Fin n, |L i 1 - L (i + 1) 1|) := by
          simp [Finset.sum_add_distrib]
    _ ≤ 4 := by nlinarith

/--
If a convex polygon $L$ is contained entirely within a square of side length $1$, prove that the sum of the squares of the side lengths of $L$ is no greater than $4$.
-/
theorem putnam_1966_b1
(n : ℕ)
(hn : n ≥ 3)
(L : ZMod n → (EuclideanSpace ℝ (Fin 2)))
(hsq : ∀ i : ZMod n, L i 0 ∈ Set.Icc 0 1 ∧ L i 1 ∈ Set.Icc 0 1)
(hnoncol : ∀ i j k : ZMod n, i ≠ j ∧ j ≠ k ∧ k ≠ i → ¬Collinear ℝ {L i, L j, L k})
(hconvex : ∀ i : ZMod n, segment ℝ (L i) (L (i + 1)) ∩ interior (convexHull ℝ {L j | j : ZMod n}) = ∅)
: ∑ i : Fin n, (dist (L i) (L (i + 1)))^2 ≤ 4 :=
by
  have hvar0 : ∑ i : Fin n, |L i 0 - L (i + 1) 0| ≤ 2 := by
    apply putnam_1966_b1_sum_abs_le_two_of_open_interval_multiplicity
      (fun i : Fin n => L (i + 1) 0) (fun i : Fin n => L i 0)
    · intro i
      exact (hsq (i + 1)).1
    · intro i
      exact (hsq i).1
    · intro x
      simpa [Set.uIoo_comm] using
        putnam_1966_b1_vertical_open_interval_multiplicity hn L hnoncol hconvex x
  have hvar1 : ∑ i : Fin n, |L i 1 - L (i + 1) 1| ≤ 2 := by
    apply putnam_1966_b1_sum_abs_le_two_of_open_interval_multiplicity
      (fun i : Fin n => L (i + 1) 1) (fun i : Fin n => L i 1)
    · intro i
      exact (hsq (i + 1)).2
    · intro i
      exact (hsq i).2
    · intro y
      simpa [Set.uIoo_comm] using
        putnam_1966_b1_horizontal_open_interval_multiplicity hn L hnoncol hconvex y
  exact putnam_1966_b1_of_coord_variation L hsq hvar0 hvar1
