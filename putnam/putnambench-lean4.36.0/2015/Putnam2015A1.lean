import Mathlib

noncomputable section

set_option maxHeartbeats 1000000

private abbrev Putnam2015A1.V := Fin 2 → ℝ

private def Putnam2015A1.pt (x : ℝ) : Putnam2015A1.V := ![x, 1 / x]

private def Putnam2015A1.triDet (a t b : ℝ) : ℝ :=
  (t - a) * (1 / b - 1 / a) - (1 / t - 1 / a) * (b - a)

private def Putnam2015A1.triMatrix (a t b : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![t - a, b - a; 1 / t - 1 / a, 1 / b - 1 / a]

private lemma Putnam2015A1.det_triMatrix (a t b : ℝ) :
    (Putnam2015A1.triMatrix a t b).det = Putnam2015A1.triDet a t b := by
  simp [Putnam2015A1.triMatrix, Putnam2015A1.triDet, Matrix.det_fin_two]
  ring

private lemma Putnam2015A1.triDet_eq {a t b : ℝ}
    (ha : a ≠ 0) (ht : t ≠ 0) (hb : b ≠ 0) :
    Putnam2015A1.triDet a t b = (b - a) * (t - a) * (b - t) / (a * b * t) := by
  dsimp [Putnam2015A1.triDet]
  field_simp [ha, ht, hb]
  ring

private lemma Putnam2015A1.triDet_pos {a t b : ℝ}
    (ha : 0 < a) (hat : a < t) (htb : t < b) :
    0 < Putnam2015A1.triDet a t b := by
  have htpos : 0 < t := lt_trans ha hat
  have hbpos : 0 < b := lt_trans htpos htb
  rw [Putnam2015A1.triDet_eq (ne_of_gt ha) (ne_of_gt htpos) (ne_of_gt hbpos)]
  exact div_pos
    (mul_pos (mul_pos (sub_pos.mpr (lt_trans hat htb)) (sub_pos.mpr hat))
      (sub_pos.mpr htb))
    (mul_pos (mul_pos ha hbpos) htpos)

private lemma Putnam2015A1.col0 (a t b : ℝ) :
    (Putnam2015A1.triMatrix a t b).col 0 = Putnam2015A1.pt t - Putnam2015A1.pt a := by
  ext i
  fin_cases i <;> simp [Putnam2015A1.triMatrix, Putnam2015A1.pt]

private lemma Putnam2015A1.col1 (a t b : ℝ) :
    (Putnam2015A1.triMatrix a t b).col 1 = Putnam2015A1.pt b - Putnam2015A1.pt a := by
  ext i
  fin_cases i <;> simp [Putnam2015A1.triMatrix, Putnam2015A1.pt]

private def Putnam2015A1.anchoredAffine
    (A : Putnam2015A1.V) (L : Putnam2015A1.V →ₗ[ℝ] Putnam2015A1.V) :
    Putnam2015A1.V →ᵃ[ℝ] Putnam2015A1.V :=
  AffineMap.mk' (fun x : Putnam2015A1.V => A + L (x - A)) L A (by
    intro x
    ext i
    simp
    ring)

private lemma Putnam2015A1.anchoredAffine_apply_base
    (A : Putnam2015A1.V) (L : Putnam2015A1.V →ₗ[ℝ] Putnam2015A1.V) :
    Putnam2015A1.anchoredAffine A L A = A := by
  ext i
  simp [Putnam2015A1.anchoredAffine]

private lemma Putnam2015A1.anchoredAffine_apply_of_map_vsub
    (A X Y : Putnam2015A1.V) (L : Putnam2015A1.V →ₗ[ℝ] Putnam2015A1.V)
    (hL : L (X - A) = Y - A) :
    Putnam2015A1.anchoredAffine A L X = Y := by
  ext i
  change (A + L (X - A)) i = Y i
  rw [hL]
  simp

private lemma Putnam2015A1.affineMap_image_eq_translate_linear_image
    (f : Putnam2015A1.V →ᵃ[ℝ] Putnam2015A1.V) (s : Set Putnam2015A1.V) :
    f '' s = (fun y => f 0 + y) '' (f.linear '' s) := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    refine ⟨f.linear x, ⟨x, hx, rfl⟩, ?_⟩
    simpa [add_comm] using (f.map_vadd (0 : Putnam2015A1.V) x).symm
  · rintro ⟨_, ⟨x, hx, rfl⟩, hy⟩
    refine ⟨x, hx, ?_⟩
    rw [← hy]
    simpa [add_comm] using (f.map_vadd (0 : Putnam2015A1.V) x)

private lemma Putnam2015A1.linear_det_toLin' (M : Matrix (Fin 2) (Fin 2) ℝ) :
    LinearMap.det (Matrix.toLin' M : Putnam2015A1.V →ₗ[ℝ] Putnam2015A1.V) = M.det := by
  rw [← LinearMap.det_toMatrix (Pi.basisFun ℝ (Fin 2))
    (Matrix.toLin' M : Putnam2015A1.V →ₗ[ℝ] Putnam2015A1.V)]
  rw [LinearMap.toMatrix_eq_toMatrix']
  rw [LinearMap.toMatrix'_toLin']

private lemma Putnam2015A1.affineSpan_triangle_eq_top {a t b : ℝ}
    (hdet : (Putnam2015A1.triMatrix a t b).det ≠ 0) :
    affineSpan ℝ ({Putnam2015A1.pt a, Putnam2015A1.pt t, Putnam2015A1.pt b} :
      Set Putnam2015A1.V) = ⊤ := by
  let S : Set Putnam2015A1.V := Set.range (Putnam2015A1.triMatrix a t b).col
  have hspanS : Submodule.span ℝ S = (⊤ : Submodule ℝ Putnam2015A1.V) := by
    have hli : LinearIndependent ℝ (Putnam2015A1.triMatrix a t b).col :=
      Matrix.linearIndependent_cols_of_det_ne_zero hdet
    simpa [S] using hli.span_eq_top_of_card_eq_finrank (by norm_num)
  have hcoerange : Set.range ((↑) : S → Putnam2015A1.V) = S := by
    ext x
    constructor
    · rintro ⟨y, rfl⟩
      exact y.2
    · intro hx
      exact ⟨⟨x, hx⟩, rfl⟩
  have hspanSubtype :
      Submodule.span ℝ (Set.range ((↑) : S → Putnam2015A1.V)) =
        (⊤ : Submodule ℝ Putnam2015A1.V) := by
    rw [hcoerange]
    exact hspanS
  have htop := affineSpan_singleton_union_vadd_eq_top_of_span_eq_top
    (k := ℝ) (p := Putnam2015A1.pt a) (s := S) hspanSubtype
  have hset :
      ({Putnam2015A1.pt a} ∪ (fun v : Putnam2015A1.V => v +ᵥ Putnam2015A1.pt a) '' S) =
        ({Putnam2015A1.pt a, Putnam2015A1.pt t, Putnam2015A1.pt b} :
          Set Putnam2015A1.V) := by
    ext x
    constructor
    · intro hx
      rcases hx with hx | hx
      · simp at hx ⊢
        exact Or.inl hx
      · rcases hx with ⟨v, hv, rfl⟩
        rcases hv with ⟨i, rfl⟩
        fin_cases i <;> simp [Putnam2015A1.col0, Putnam2015A1.col1]
    · intro hx
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl | rfl
      · exact Or.inl rfl
      · refine Or.inr ⟨(Putnam2015A1.triMatrix a t b).col 0, by exact ⟨0, rfl⟩, ?_⟩
        simp [Putnam2015A1.col0]
      · refine Or.inr ⟨(Putnam2015A1.triMatrix a t b).col 1, by exact ⟨1, rfl⟩, ?_⟩
        simp [Putnam2015A1.col1]
  rw [hset] at htop
  exact htop

private lemma Putnam2015A1.triangle_volume_pos_ne_top {a t b : ℝ}
    (ha : 0 < a) (hat : a < t) (htb : t < b) :
    0 < MeasureTheory.volume
        (convexHull ℝ ({Putnam2015A1.pt a, Putnam2015A1.pt t, Putnam2015A1.pt b} :
          Set Putnam2015A1.V)) ∧
      MeasureTheory.volume
        (convexHull ℝ ({Putnam2015A1.pt a, Putnam2015A1.pt t, Putnam2015A1.pt b} :
          Set Putnam2015A1.V)) ≠ ⊤ := by
  have hdet : (Putnam2015A1.triMatrix a t b).det ≠ 0 := by
    rw [Putnam2015A1.det_triMatrix]
    exact (Putnam2015A1.triDet_pos ha hat htb).ne'
  have htop :
      affineSpan ℝ ({Putnam2015A1.pt a, Putnam2015A1.pt t, Putnam2015A1.pt b} :
        Set Putnam2015A1.V) = ⊤ :=
    Putnam2015A1.affineSpan_triangle_eq_top hdet
  have hInterior :
      (interior (convexHull ℝ
        ({Putnam2015A1.pt a, Putnam2015A1.pt t, Putnam2015A1.pt b} :
          Set Putnam2015A1.V))).Nonempty := by
    exact interior_convexHull_nonempty_iff_affineSpan_eq_top.mpr htop
  have hpos :
      0 < MeasureTheory.volume
        (convexHull ℝ ({Putnam2015A1.pt a, Putnam2015A1.pt t, Putnam2015A1.pt b} :
          Set Putnam2015A1.V)) :=
    MeasureTheory.Measure.measure_pos_of_nonempty_interior
      (μ := MeasureTheory.volume) hInterior
  have hne_top :
      MeasureTheory.volume
        (convexHull ℝ ({Putnam2015A1.pt a, Putnam2015A1.pt t, Putnam2015A1.pt b} :
          Set Putnam2015A1.V)) ≠ ⊤ := by
    exact ((by
      simp : ({Putnam2015A1.pt a, Putnam2015A1.pt t, Putnam2015A1.pt b} :
        Set Putnam2015A1.V).Finite).isCompact_convexHull ℝ).measure_ne_top
  exact ⟨hpos, hne_top⟩

private lemma Putnam2015A1.triangle_volume_scaling {a p q b : ℝ}
    (ha : 0 < a) (hap : a < p) (hpb : p < b) (haq : a < q) (hqb : q < b) :
    MeasureTheory.volume
        (convexHull ℝ ({Putnam2015A1.pt a, Putnam2015A1.pt q, Putnam2015A1.pt b} :
          Set Putnam2015A1.V)) =
      ENNReal.ofReal (Putnam2015A1.triDet a q b / Putnam2015A1.triDet a p b) *
        MeasureTheory.volume
          (convexHull ℝ ({Putnam2015A1.pt a, Putnam2015A1.pt p, Putnam2015A1.pt b} :
            Set Putnam2015A1.V)) := by
  let Mp := Putnam2015A1.triMatrix a p b
  let Mq := Putnam2015A1.triMatrix a q b
  let L : Putnam2015A1.V →ₗ[ℝ] Putnam2015A1.V := Matrix.toLin' (Mq * Mp⁻¹)
  let F : Putnam2015A1.V →ᵃ[ℝ] Putnam2015A1.V := Putnam2015A1.anchoredAffine (Putnam2015A1.pt a) L
  have hpdet_pos : 0 < Mp.det := by
    rw [Putnam2015A1.det_triMatrix]
    exact Putnam2015A1.triDet_pos ha hap hpb
  have hpdet_ne : Mp.det ≠ 0 := ne_of_gt hpdet_pos
  have hMinv : Mp⁻¹ * Mp = 1 := Matrix.nonsing_inv_mul Mp (isUnit_iff_ne_zero.mpr hpdet_ne)
  have hmat : (Mq * Mp⁻¹) * Mp = Mq := by
    rw [Matrix.mul_assoc, hMinv, Matrix.mul_one]
  have hL_P : L (Putnam2015A1.pt p - Putnam2015A1.pt a) = Putnam2015A1.pt q - Putnam2015A1.pt a := by
    have hcolp : Mp.col 0 = Putnam2015A1.pt p - Putnam2015A1.pt a := by
      simpa [Mp] using Putnam2015A1.col0 a p b
    have hcolq : Mq.col 0 = Putnam2015A1.pt q - Putnam2015A1.pt a := by
      simpa [Mq] using Putnam2015A1.col0 a q b
    calc
      L (Putnam2015A1.pt p - Putnam2015A1.pt a) = L (Mp.col 0) := by rw [hcolp]
      _ = Mq.col 0 := by
        change (Mq * Mp⁻¹).mulVec (Mp.col 0) = Mq.col 0
        rw [← Matrix.mulVec_single_one Mp 0, ← Matrix.mulVec_single_one Mq 0]
        rw [Matrix.mulVec_mulVec, hmat]
      _ = Putnam2015A1.pt q - Putnam2015A1.pt a := hcolq
  have hL_B : L (Putnam2015A1.pt b - Putnam2015A1.pt a) = Putnam2015A1.pt b - Putnam2015A1.pt a := by
    have hcolp : Mp.col 1 = Putnam2015A1.pt b - Putnam2015A1.pt a := by
      simpa [Mp] using Putnam2015A1.col1 a p b
    have hcolq : Mq.col 1 = Putnam2015A1.pt b - Putnam2015A1.pt a := by
      simpa [Mq] using Putnam2015A1.col1 a q b
    calc
      L (Putnam2015A1.pt b - Putnam2015A1.pt a) = L (Mp.col 1) := by rw [hcolp]
      _ = Mq.col 1 := by
        change (Mq * Mp⁻¹).mulVec (Mp.col 1) = Mq.col 1
        rw [← Matrix.mulVec_single_one Mp 1, ← Matrix.mulVec_single_one Mq 1]
        rw [Matrix.mulVec_mulVec, hmat]
      _ = Putnam2015A1.pt b - Putnam2015A1.pt a := hcolq
  have hFA : F (Putnam2015A1.pt a) = Putnam2015A1.pt a := by
    simp [F, Putnam2015A1.anchoredAffine_apply_base]
  have hFP : F (Putnam2015A1.pt p) = Putnam2015A1.pt q :=
    Putnam2015A1.anchoredAffine_apply_of_map_vsub (Putnam2015A1.pt a)
      (Putnam2015A1.pt p) (Putnam2015A1.pt q) L hL_P
  have hFB : F (Putnam2015A1.pt b) = Putnam2015A1.pt b :=
    Putnam2015A1.anchoredAffine_apply_of_map_vsub (Putnam2015A1.pt a)
      (Putnam2015A1.pt b) (Putnam2015A1.pt b) L hL_B
  have hverts :
      F '' ({Putnam2015A1.pt a, Putnam2015A1.pt p, Putnam2015A1.pt b} :
          Set Putnam2015A1.V) =
        ({Putnam2015A1.pt a, Putnam2015A1.pt q, Putnam2015A1.pt b} :
          Set Putnam2015A1.V) := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hy ⊢
      rcases hy with rfl | rfl | rfl <;> simp [hFA, hFP, hFB]
    · intro hx
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl | rfl
      · exact ⟨Putnam2015A1.pt a, by simp, hFA⟩
      · exact ⟨Putnam2015A1.pt p, by simp, hFP⟩
      · exact ⟨Putnam2015A1.pt b, by simp, hFB⟩
  have hHull :
      convexHull ℝ ({Putnam2015A1.pt a, Putnam2015A1.pt q, Putnam2015A1.pt b} :
          Set Putnam2015A1.V) =
        F '' (convexHull ℝ
          ({Putnam2015A1.pt a, Putnam2015A1.pt p, Putnam2015A1.pt b} :
            Set Putnam2015A1.V)) := by
    rw [← hverts, ← F.image_convexHull]
  have hmeasure_image (s : Set Putnam2015A1.V) :
      MeasureTheory.volume (F '' s) =
        ENNReal.ofReal |LinearMap.det F.linear| * MeasureTheory.volume s := by
    rw [Putnam2015A1.affineMap_image_eq_translate_linear_image F s]
    rw [Set.image_add_left]
    rw [MeasureTheory.measure_preimage_add]
    exact MeasureTheory.Measure.addHaar_image_linearMap MeasureTheory.volume F.linear s
  have hdetL : LinearMap.det F.linear = Putnam2015A1.triDet a q b / Putnam2015A1.triDet a p b := by
    change LinearMap.det (Matrix.toLin' (Putnam2015A1.triMatrix a q b *
      (Putnam2015A1.triMatrix a p b)⁻¹) : Putnam2015A1.V →ₗ[ℝ] Putnam2015A1.V) = _
    rw [Putnam2015A1.linear_det_toLin']
    rw [Matrix.det_mul, Matrix.det_nonsing_inv, Putnam2015A1.det_triMatrix,
      Putnam2015A1.det_triMatrix]
    rw [Ring.inverse_eq_inv]
    rfl
  have hdet_abs :
      |LinearMap.det F.linear| = Putnam2015A1.triDet a q b / Putnam2015A1.triDet a p b := by
    rw [hdetL]
    exact abs_of_nonneg
      (div_nonneg (Putnam2015A1.triDet_pos ha haq hqb).le
        (Putnam2015A1.triDet_pos ha hap hpb).le)
  rw [hHull]
  rw [hmeasure_image]
  rw [hdet_abs]

private lemma Putnam2015A1.triDet_le_of_volume_le {a p q b : ℝ}
    (ha : 0 < a) (hap : a < p) (hpb : p < b) (haq : a < q) (hqb : q < b)
    (hvol :
      MeasureTheory.volume
          (convexHull ℝ ({Putnam2015A1.pt a, Putnam2015A1.pt q, Putnam2015A1.pt b} :
            Set Putnam2015A1.V)) ≤
        MeasureTheory.volume
          (convexHull ℝ ({Putnam2015A1.pt a, Putnam2015A1.pt p, Putnam2015A1.pt b} :
            Set Putnam2015A1.V))) :
    Putnam2015A1.triDet a q b ≤ Putnam2015A1.triDet a p b := by
  let μ := MeasureTheory.volume
    (convexHull ℝ ({Putnam2015A1.pt a, Putnam2015A1.pt p, Putnam2015A1.pt b} :
      Set Putnam2015A1.V))
  have hμ := Putnam2015A1.triangle_volume_pos_ne_top ha hap hpb
  have hscale := Putnam2015A1.triangle_volume_scaling ha hap hpb haq hqb
  have hle_mul :
      ENNReal.ofReal (Putnam2015A1.triDet a q b / Putnam2015A1.triDet a p b) * μ ≤
        (1 : ENNReal) * μ := by
    dsimp [μ]
    rw [← hscale]
    simpa using hvol
  have hle_enn :
      ENNReal.ofReal (Putnam2015A1.triDet a q b / Putnam2015A1.triDet a p b) ≤
        (1 : ENNReal) := by
    exact (ENNReal.mul_le_mul_iff_left hμ.1.ne' hμ.2).mp (by simpa using hle_mul)
  have hle_real : Putnam2015A1.triDet a q b / Putnam2015A1.triDet a p b ≤ 1 := by
    have hle_ofReal :
        ENNReal.ofReal (Putnam2015A1.triDet a q b / Putnam2015A1.triDet a p b) ≤
          ENNReal.ofReal (1 : ℝ) := by
      simpa using hle_enn
    exact (ENNReal.ofReal_le_ofReal_iff (by norm_num : 0 ≤ (1 : ℝ))).mp hle_ofReal
  have hpdet_pos : 0 < Putnam2015A1.triDet a p b := Putnam2015A1.triDet_pos ha hap hpb
  have hmul := mul_le_mul_of_nonneg_right hle_real hpdet_pos.le
  field_simp [hpdet_pos.ne'] at hmul
  exact hmul

private lemma Putnam2015A1.triDet_mid_conjugate_sub {a p b : ℝ}
    (ha : 0 < a) (hap : a < p) (hpb : p < b) :
    let r := a * b / p
    let q := (p + r) / 2
    Putnam2015A1.triDet a q b - Putnam2015A1.triDet a p b =
      (b - a) / (a * b) * ((p - r) ^ 2 / (2 * (p + r))) := by
  intro r q
  have hp : 0 < p := lt_trans ha hap
  have hb : 0 < b := lt_trans hp hpb
  have hr : 0 < r := by positivity
  have hq : 0 < q := by positivity
  have hp_r : p + r ≠ 0 := by positivity
  have hab : a * b ≠ 0 := mul_ne_zero (ne_of_gt ha) (ne_of_gt hb)
  rw [Putnam2015A1.triDet_eq (ne_of_gt ha) (ne_of_gt hq) (ne_of_gt hb),
    Putnam2015A1.triDet_eq (ne_of_gt ha) (ne_of_gt hp) (ne_of_gt hb)]
  dsimp [q, r]
  field_simp [ne_of_gt ha, ne_of_gt hp, ne_of_gt hb, hab, hp_r]
  ring

private lemma Putnam2015A1.conjugate_mid_mem {a p b : ℝ}
    (ha : 0 < a) (hap : a < p) (hpb : p < b) :
    let r := a * b / p
    let q := (p + r) / 2
    a < q ∧ q < b := by
  intro r q
  have hp : 0 < p := lt_trans ha hap
  have hb : 0 < b := lt_trans hp hpb
  have ha_lt_r : a < r := by
    dsimp [r]
    rw [lt_div_iff₀ hp]
    nlinarith [mul_lt_mul_of_pos_left hpb ha]
  have hr_lt_b : r < b := by
    dsimp [r]
    rw [div_lt_iff₀ hp]
    nlinarith [mul_lt_mul_of_pos_right hap hb]
  constructor <;> dsimp [q] <;> nlinarith

private lemma Putnam2015A1.conjugate_mid_det_gt {a p b : ℝ}
    (ha : 0 < a) (hap : a < p) (hpb : p < b) (hne : p ^ 2 ≠ a * b) :
    let r := a * b / p
    let q := (p + r) / 2
    Putnam2015A1.triDet a p b < Putnam2015A1.triDet a q b := by
  intro r q
  have hp : 0 < p := lt_trans ha hap
  have hb : 0 < b := lt_trans hp hpb
  have hr : 0 < r := by positivity
  have hpr : p - r ≠ 0 := by
    intro hzero
    have hpeq : p = r := sub_eq_zero.mp hzero
    have hsquare : p ^ 2 = a * b := by
      dsimp [r] at hpeq
      field_simp [hp.ne'] at hpeq
      nlinarith
    exact hne hsquare
  have hdiff := Putnam2015A1.triDet_mid_conjugate_sub ha hap hpb
  dsimp [r, q] at hdiff
  have hdiff_pos : 0 < Putnam2015A1.triDet a q b - Putnam2015A1.triDet a p b := by
    rw [hdiff]
    have hconst : 0 < (b - a) / (a * b) := by
      exact div_pos (sub_pos.mpr (lt_trans hap hpb)) (mul_pos ha hb)
    have hsq : 0 < (p - r) ^ 2 := sq_pos_of_ne_zero hpr
    have hden : 0 < 2 * (p + r) := by positivity
    exact mul_pos hconst (div_pos hsq hden)
  linarith

private lemma Putnam2015A1.sq_eq_of_triDet_max {a p b : ℝ}
    (ha : 0 < a) (hap : a < p) (hpb : p < b)
    (hmax : ∀ q, a < q → q < b → Putnam2015A1.triDet a q b ≤ Putnam2015A1.triDet a p b) :
    p ^ 2 = a * b := by
  by_contra hne
  let r := a * b / p
  let q := (p + r) / 2
  have hq := Putnam2015A1.conjugate_mid_mem ha hap hpb
  have hle := hmax q hq.1 hq.2
  have hgt := Putnam2015A1.conjugate_mid_det_gt ha hap hpb hne
  dsimp [r, q] at hgt
  linarith

private def Putnam2015A1.chordIntegrand (u v : ℝ) (x : ℝ) : ℝ :=
  (u + v - x) / (u * v) - 1 / x

private def Putnam2015A1.chordPrimitive (u v : ℝ) (x : ℝ) : ℝ :=
  ((u + v) / (u * v)) * x - (1 / (2 * u * v)) * x ^ 2 - Real.log x

private def Putnam2015A1.chordFormula (u v : ℝ) : ℝ :=
  (v ^ 2 - u ^ 2) / (2 * u * v) - Real.log v + Real.log u

private lemma Putnam2015A1.line_integrand_eq_chord {u v x : ℝ}
    (hu : u ≠ 0) (hv : v ≠ 0) (huv : u ≠ v) :
    (((1 / v - 1 / u) / (v - u)) * (x - u) + 1 / u) - 1 / x =
      Putnam2015A1.chordIntegrand u v x := by
  dsimp [Putnam2015A1.chordIntegrand]
  field_simp [hu, hv, sub_ne_zero.mpr (Ne.symm huv)]
  ring

private lemma Putnam2015A1.chordIntegrand_continuousOn {u v : ℝ}
    (hu : 0 < u) (huv : u < v) :
    ContinuousOn (Putnam2015A1.chordIntegrand u v) (Set.uIcc u v) := by
  rw [Set.uIcc_of_le huv.le]
  have hv : 0 < v := lt_trans hu huv
  have huvden : u * v ≠ 0 := mul_ne_zero (ne_of_gt hu) (ne_of_gt hv)
  have hnum : ContinuousOn (fun x : ℝ => u + v - x) (Set.Icc u v) :=
    (continuous_const.sub continuous_id).continuousOn
  have hden : ContinuousOn (fun _x : ℝ => u * v) (Set.Icc u v) :=
    continuous_const.continuousOn
  have hfrac : ContinuousOn (fun x : ℝ => (u + v - x) / (u * v)) (Set.Icc u v) :=
    hnum.div hden (fun _ _ => huvden)
  have hone : ContinuousOn (fun _x : ℝ => (1 : ℝ)) (Set.Icc u v) :=
    continuous_const.continuousOn
  have hid : ContinuousOn (fun x : ℝ => x) (Set.Icc u v) := continuous_id.continuousOn
  have hinv : ContinuousOn (fun x : ℝ => 1 / x) (Set.Icc u v) :=
    hone.div hid (fun x hx => ne_of_gt (lt_of_lt_of_le hu hx.1))
  exact hfrac.sub hinv

private lemma Putnam2015A1.chordPrimitive_continuousOn {u v : ℝ} (hu : 0 < u) :
    ContinuousOn (Putnam2015A1.chordPrimitive u v) (Set.Icc u v) := by
  have hlog : ContinuousOn (fun x : ℝ => Real.log x) (Set.Icc u v) := by
    exact continuous_id.continuousOn.log (fun x hx => ne_of_gt (lt_of_lt_of_le hu hx.1))
  have hlin : ContinuousOn (fun x : ℝ => ((u + v) / (u * v)) * x) (Set.Icc u v) :=
    (continuous_const.mul continuous_id).continuousOn
  have hsq : ContinuousOn (fun x : ℝ => (1 / (2 * u * v)) * x ^ 2) (Set.Icc u v) :=
    (continuous_const.mul (continuous_id.pow 2)).continuousOn
  exact (hlin.sub hsq).sub hlog

private lemma Putnam2015A1.chordPrimitive_hasDerivAt {u v x : ℝ}
    (hu : 0 < u) (huv : u < v) (hx : x ∈ Set.Ioo u v) :
    HasDerivAt (Putnam2015A1.chordPrimitive u v)
      (Putnam2015A1.chordIntegrand u v x) x := by
  have hx0 : x ≠ 0 := ne_of_gt (lt_trans hu hx.1)
  unfold Putnam2015A1.chordPrimitive Putnam2015A1.chordIntegrand
  have h1 :
      HasDerivAt (fun y : ℝ => ((u + v) / (u * v)) * y)
        ((u + v) / (u * v)) x := by
    simpa using (hasDerivAt_id x).const_mul ((u + v) / (u * v))
  have h2 :
      HasDerivAt (fun y : ℝ => (1 / (2 * u * v)) * y ^ 2)
        ((1 / (2 * u * v)) * (2 * x)) x := by
    simpa using ((hasDerivAt_id x).pow 2).const_mul (1 / (2 * u * v))
  have hlog : HasDerivAt Real.log (x⁻¹) x := Real.hasDerivAt_log hx0
  have h := (h1.sub h2).sub hlog
  convert h using 1
  field_simp [ne_of_gt hu, ne_of_gt (lt_trans hu huv), hx0]

private lemma Putnam2015A1.chord_integral_eq_formula {u v : ℝ}
    (hu : 0 < u) (huv : u < v) :
    ∫ x in Set.Ioo u v, Putnam2015A1.chordIntegrand u v x =
      Putnam2015A1.chordFormula u v := by
  have hInt : IntervalIntegrable (Putnam2015A1.chordIntegrand u v) MeasureTheory.volume u v :=
    (Putnam2015A1.chordIntegrand_continuousOn hu huv).intervalIntegrable
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (a := u) (b := v)
    huv.le (Putnam2015A1.chordPrimitive_continuousOn (u := u) (v := v) hu)
    (fun x hx => Putnam2015A1.chordPrimitive_hasDerivAt hu huv hx) hInt
  rw [intervalIntegral.integral_of_le huv.le] at hFTC
  rw [MeasureTheory.integral_Ioc_eq_integral_Ioo] at hFTC
  rw [hFTC]
  have hv : 0 < v := lt_trans hu huv
  unfold Putnam2015A1.chordPrimitive Putnam2015A1.chordFormula
  field_simp [ne_of_gt hu, ne_of_gt hv]
  ring

private lemma Putnam2015A1.line_integral_eq_formula {u v : ℝ}
    (hu : 0 < u) (huv : u < v) :
    ∫ x in Set.Ioo u v,
        (((1 / v - 1 / u) / (v - u)) * (x - u) + 1 / u) - 1 / x =
      Putnam2015A1.chordFormula u v := by
  have hv : 0 < v := lt_trans hu huv
  calc
    ∫ x in Set.Ioo u v,
        (((1 / v - 1 / u) / (v - u)) * (x - u) + 1 / u) - 1 / x
        = ∫ x in Set.Ioo u v, Putnam2015A1.chordIntegrand u v x := by
      apply MeasureTheory.setIntegral_congr_ae measurableSet_Ioo
      filter_upwards with x hx
      exact Putnam2015A1.line_integrand_eq_chord (ne_of_gt hu) (ne_of_gt hv) (ne_of_lt huv) (x := x)
    _ = Putnam2015A1.chordFormula u v := Putnam2015A1.chord_integral_eq_formula hu huv

private lemma Putnam2015A1.chordFormula_eq_of_sq {a p b : ℝ}
    (ha : 0 < a) (hap : a < p) (hpb : p < b) (hp2 : p ^ 2 = a * b) :
    Putnam2015A1.chordFormula a p = Putnam2015A1.chordFormula p b := by
  have hp : 0 < p := lt_trans ha hap
  have hb : 0 < b := lt_trans hp hpb
  have hratio : p / a = b / p := by
    field_simp [ne_of_gt ha, ne_of_gt hp]
    nlinarith
  have hlogeq : Real.log p - Real.log a = Real.log b - Real.log p := by
    have hlogratio : Real.log (p / a) = Real.log (b / p) := by rw [hratio]
    rw [Real.log_div (ne_of_gt hp) (ne_of_gt ha),
      Real.log_div (ne_of_gt hb) (ne_of_gt hp)] at hlogratio
    exact hlogratio
  have hrat : (p ^ 2 - a ^ 2) / (2 * a * p) = (b ^ 2 - p ^ 2) / (2 * p * b) := by
    field_simp [ne_of_gt ha, ne_of_gt hp, ne_of_gt hb]
    nlinarith
  unfold Putnam2015A1.chordFormula
  linarith

/--
Let $A$ and $B$ be points on the same branch of the hyperbola $xy=1$. Suppose that $P$ is a point lying between $A$ and $B$ on this hyperbola, such that the area of the triangle $APB$ is as large as possible. Show that the region bounded by the hyperbola and the chord $AP$ has the same area as the region bounded by the hyperbola and the chord $PB$.
-/
theorem putnam_2015_a1
  (hyperbola : Set (Fin 2 → ℝ))
  (hhyperbola : hyperbola = {p | p 1 = 1 / p 0 ∧ p 0 > 0})
  (A B P : Fin 2 → ℝ)
  (PPline : (Fin 2 → ℝ) → (Fin 2 → ℝ) → (ℝ → ℝ))
  (hAB : A ∈ hyperbola ∧ B ∈ hyperbola ∧ A 0 < B 0)
  (hP : P ∈ hyperbola ∧ A 0 < P 0 ∧ P 0 < B 0 ∧ (∀ P', (P' ∈ hyperbola ∧ A 0 < P' 0 ∧ P' 0 < B 0) → MeasureTheory.volume (convexHull ℝ {A, P', B}) ≤ MeasureTheory.volume (convexHull ℝ {A, P, B})))
  (hPPline : ∀ P1 P2, P1 0 ≠ P2 0 → PPline P1 P2 = (fun x : ℝ => ((P2 1 - P1 1) / (P2 0 - P1 0)) * (x - P1 0) + P1 1)) :
  ∫ x in Set.Ioo (A 0) (P 0), (PPline A P) x - 1 / x = ∫ x in Set.Ioo (P 0) (B 0), (PPline P B) x - 1 / x :=
by
  classical
  let a := A 0
  let p := P 0
  let b := B 0
  have hAhyper : A 1 = 1 / A 0 ∧ A 0 > 0 := by
    simpa [hhyperbola] using hAB.1
  have hBhyper : B 1 = 1 / B 0 ∧ B 0 > 0 := by
    simpa [hhyperbola] using hAB.2.1
  have hPhyper : P 1 = 1 / P 0 ∧ P 0 > 0 := by
    simpa [hhyperbola] using hP.1
  have ha : 0 < a := by simpa [a] using hAhyper.2
  have hap : a < p := by simpa [a, p] using hP.2.1
  have hpb : p < b := by simpa [p, b] using hP.2.2.1
  have hp : 0 < p := lt_trans ha hap
  have hAeq : A = Putnam2015A1.pt a := by
    ext i
    fin_cases i <;> simp [Putnam2015A1.pt, a, hAhyper.1]
  have hBeq : B = Putnam2015A1.pt b := by
    ext i
    fin_cases i <;> simp [Putnam2015A1.pt, b, hBhyper.1]
  have hPeq : P = Putnam2015A1.pt p := by
    ext i
    fin_cases i <;> simp [Putnam2015A1.pt, p, hPhyper.1]
  have htriMax : ∀ q, a < q → q < b → Putnam2015A1.triDet a q b ≤ Putnam2015A1.triDet a p b := by
    intro q haq hqb
    have hqpos : 0 < q := lt_trans ha haq
    have hqmem : Putnam2015A1.pt q ∈ hyperbola := by
      rw [hhyperbola]
      simp [Putnam2015A1.pt, hqpos]
    have hvol := hP.2.2.2 (Putnam2015A1.pt q) (by
      refine ⟨hqmem, ?_, ?_⟩ <;> simpa [a, b] using ‹_›)
    have hvol' :
        MeasureTheory.volume
            (convexHull ℝ ({Putnam2015A1.pt a, Putnam2015A1.pt q, Putnam2015A1.pt b} :
              Set Putnam2015A1.V)) ≤
          MeasureTheory.volume
            (convexHull ℝ ({Putnam2015A1.pt a, Putnam2015A1.pt p, Putnam2015A1.pt b} :
              Set Putnam2015A1.V)) := by
      rw [hAeq, hBeq, hPeq] at hvol
      simpa [a, p, b] using hvol
    exact Putnam2015A1.triDet_le_of_volume_le ha hap hpb haq hqb hvol'
  have hp2 : p ^ 2 = a * b := Putnam2015A1.sq_eq_of_triDet_max ha hap hpb htriMax
  have hAPline := hPPline A P (ne_of_lt hap)
  have hPBline := hPPline P B (ne_of_lt hpb)
  have hleft :
      ∫ x in Set.Ioo (A 0) (P 0), (PPline A P) x - 1 / x =
        ∫ x in Set.Ioo a p,
          (((1 / p - 1 / a) / (p - a)) * (x - a) + 1 / a) - 1 / x := by
    dsimp [a, p]
    rw [hAPline]
    simp [hAeq, hPeq, Putnam2015A1.pt]
  have hright :
      ∫ x in Set.Ioo (P 0) (B 0), (PPline P B) x - 1 / x =
        ∫ x in Set.Ioo p b,
          (((1 / b - 1 / p) / (b - p)) * (x - p) + 1 / p) - 1 / x := by
    dsimp [p, b]
    rw [hPBline]
    simp [hPeq, hBeq, Putnam2015A1.pt]
  rw [hleft, hright]
  rw [Putnam2015A1.line_integral_eq_formula ha hap,
    Putnam2015A1.line_integral_eq_formula hp hpb]
  exact Putnam2015A1.chordFormula_eq_of_sq ha hap hpb hp2
