import Mathlib

noncomputable section

open scoped Real
open EuclideanGeometry

private lemma sqrt_three_pos : 0 < Real.sqrt 3 := by
  exact Real.sqrt_pos.2 (by norm_num)

private lemma sqrt_three_le_two : Real.sqrt 3 ≤ 2 := by
  have hsq := Real.sq_sqrt (show 0 ≤ (3 : ℝ) by norm_num)
  have hnon := Real.sqrt_nonneg (3 : ℝ)
  nlinarith

private lemma half_le_div_sqrt_three {x D : ℝ} (hD : 0 ≤ D) (hxD : x ≤ D) :
    x / 2 ≤ D / Real.sqrt 3 := by
  calc
    x / 2 ≤ D / 2 := by nlinarith
    _ ≤ D / Real.sqrt 3 := by
      exact div_le_div_of_nonneg_left hD sqrt_three_pos sqrt_three_le_two

private lemma dist_left_midpoint_eq_half
    {a b : EuclideanSpace ℝ (Fin 2)} :
    dist a (midpoint ℝ a b) = dist a b / 2 := by
  rw [dist_left_midpoint]
  norm_num [Real.norm_eq_abs]
  ring

private lemma dist_right_midpoint_eq_half
    {a b : EuclideanSpace ℝ (Fin 2)} :
    dist b (midpoint ℝ a b) = dist a b / 2 := by
  rw [dist_right_midpoint]
  norm_num [Real.norm_eq_abs]
  ring

private lemma exists_pair_argDiff_le_pi_div_three
    (θ : Fin 6 → ℝ)
    (hlo : ∀ i, -Real.pi < θ i)
    (hhi : ∀ i, θ i ≤ Real.pi) :
    ∃ i j : Fin 6, i ≠ j ∧
      |toIocMod Real.two_pi_pos (-Real.pi) (θ i - θ j)| ≤ Real.pi / 3 := by
  classical
  let s : Finset ℝ := Finset.univ.image θ
  by_cases hcard : s.card = 6
  · let a : Fin 6 → ℝ := s.orderEmbOfFin hcard
    have hmem : ∀ i : Fin 6, a i ∈ s := fun i => Finset.orderEmbOfFin_mem s hcard i
    have hmono : StrictMono a := (s.orderEmbOfFin hcard).strictMono
    have hlt01 : a 0 < a 1 := hmono (by decide)
    have hlt12 : a 1 < a 2 := hmono (by decide)
    have hlt23 : a 2 < a 3 := hmono (by decide)
    have hlt34 : a 3 < a 4 := hmono (by decide)
    have hlt45 : a 4 < a 5 := hmono (by decide)
    have hlo_a : ∀ i : Fin 6, -Real.pi < a i := by
      intro i
      rcases Finset.mem_image.mp (hmem i) with ⟨j, -, hj⟩
      simpa [a, hj.symm] using hlo j
    have hhi_a : ∀ i : Fin 6, a i ≤ Real.pi := by
      intro i
      rcases Finset.mem_image.mp (hmem i) with ⟨j, -, hj⟩
      simpa [a, hj.symm] using hhi j
    have hgap :
        a 1 - a 0 ≤ Real.pi / 3 ∨
        a 2 - a 1 ≤ Real.pi / 3 ∨
        a 3 - a 2 ≤ Real.pi / 3 ∨
        a 4 - a 3 ≤ Real.pi / 3 ∨
        a 5 - a 4 ≤ Real.pi / 3 ∨
        a 0 + 2 * Real.pi - a 5 ≤ Real.pi / 3 := by
      by_contra h
      have h0 : Real.pi / 3 < a 1 - a 0 := by
        exact lt_of_not_ge fun h0 => h (Or.inl h0)
      have h1 : Real.pi / 3 < a 2 - a 1 := by
        exact lt_of_not_ge fun h1 => h (Or.inr (Or.inl h1))
      have h2 : Real.pi / 3 < a 3 - a 2 := by
        exact lt_of_not_ge fun h2 => h (Or.inr (Or.inr (Or.inl h2)))
      have h3 : Real.pi / 3 < a 4 - a 3 := by
        exact lt_of_not_ge fun h3 => h (Or.inr (Or.inr (Or.inr (Or.inl h3))))
      have h4 : Real.pi / 3 < a 5 - a 4 := by
        exact lt_of_not_ge fun h4 => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h4)))))
      have h5 : Real.pi / 3 < a 0 + 2 * Real.pi - a 5 := by
        exact lt_of_not_ge fun h5 => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h5)))))
      have hsum :
          (a 1 - a 0) + (a 2 - a 1) + (a 3 - a 2) +
            (a 4 - a 3) + (a 5 - a 4) + (a 0 + 2 * Real.pi - a 5) =
            2 * Real.pi := by
        ring
      nlinarith [Real.pi_pos, h0, h1, h2, h3, h4, h5, hsum]
    have adjacent {m n : Fin 6} (hmn : m ≠ n) (hlt : a m < a n)
        (hgapmn : a n - a m ≤ Real.pi / 3) :
        ∃ i j : Fin 6, i ≠ j ∧
          |toIocMod Real.two_pi_pos (-Real.pi) (θ i - θ j)| ≤ Real.pi / 3 := by
      rcases Finset.mem_image.mp (hmem n) with ⟨i, -, hi⟩
      rcases Finset.mem_image.mp (hmem m) with ⟨j, -, hj⟩
      refine ⟨i, j, ?_, ?_⟩
      · intro hij
        have : a n = a m := hi.symm.trans ((congrArg θ hij).trans hj)
        exact hlt.ne this.symm
      · have hdelta_nonneg : 0 ≤ a n - a m := sub_nonneg.mpr hlt.le
        have hdelta_mem :
            a n - a m ∈ Set.Ioc (-Real.pi) (-Real.pi + 2 * Real.pi) := by
          constructor
          · nlinarith [Real.pi_pos, hdelta_nonneg]
          · nlinarith [Real.pi_pos, hgapmn]
        have hmod :
            toIocMod Real.two_pi_pos (-Real.pi) (a n - a m) = a n - a m := by
          exact (toIocMod_eq_self Real.two_pi_pos).2 (by simpa [two_mul] using hdelta_mem)
        have hrewrite : θ i - θ j = a n - a m := by
          rw [hi, hj]
        rw [hrewrite, hmod, abs_of_nonneg hdelta_nonneg]
        exact hgapmn
    rcases hgap with hgap | hgap | hgap | hgap | hgap | hgap
    · exact adjacent (by decide : (0 : Fin 6) ≠ 1) hlt01 hgap
    · exact adjacent (by decide : (1 : Fin 6) ≠ 2) hlt12 hgap
    · exact adjacent (by decide : (2 : Fin 6) ≠ 3) hlt23 hgap
    · exact adjacent (by decide : (3 : Fin 6) ≠ 4) hlt34 hgap
    · exact adjacent (by decide : (4 : Fin 6) ≠ 5) hlt45 hgap
    · rcases Finset.mem_image.mp (hmem 0) with ⟨i, -, hi⟩
      rcases Finset.mem_image.mp (hmem 5) with ⟨j, -, hj⟩
      refine ⟨i, j, ?_, ?_⟩
      · intro hij
        have : a 0 = a 5 := hi.symm.trans ((congrArg θ hij).trans hj)
        exact (hlt01.trans (hlt12.trans (hlt23.trans (hlt34.trans hlt45)))).ne this
      · have hwrap_nonneg : 0 ≤ a 0 + 2 * Real.pi - a 5 := by
          nlinarith [hlo_a 0, hhi_a 5, Real.pi_pos]
        have hwrap_mem :
            a 0 + 2 * Real.pi - a 5 ∈ Set.Ioc (-Real.pi) (-Real.pi + 2 * Real.pi) := by
          constructor
          · nlinarith [Real.pi_pos, hwrap_nonneg]
          · nlinarith [Real.pi_pos, hgap]
        have hmod_wrap :
            toIocMod Real.two_pi_pos (-Real.pi) (a 0 + 2 * Real.pi - a 5) =
              a 0 + 2 * Real.pi - a 5 := by
          exact (toIocMod_eq_self Real.two_pi_pos).2 (by simpa [two_mul] using hwrap_mem)
        have hperiod :
            toIocMod Real.two_pi_pos (-Real.pi) (a 0 - a 5) =
              toIocMod Real.two_pi_pos (-Real.pi) (a 0 + 2 * Real.pi - a 5) := by
          have h := (toIocMod_add_right Real.two_pi_pos (-Real.pi) (a 0 - a 5)).symm
          convert h using 2
          ring
        have hrewrite : θ i - θ j = a 0 - a 5 := by
          rw [hi, hj]
        rw [hrewrite, hperiod, hmod_wrap, abs_of_nonneg hwrap_nonneg]
        exact hgap
  · have hle : s.card ≤ 6 := by
      calc
        s.card = (Finset.univ.image θ).card := rfl
        _ ≤ (Finset.univ : Finset (Fin 6)).card := Finset.card_image_le
        _ = 6 := by simp
    have hlt : s.card < (Finset.univ : Finset (Fin 6)).card := by
      have : s.card < 6 := lt_of_le_of_ne hle hcard
      simpa using this
    rcases Finset.exists_ne_map_eq_of_card_image_lt (s := (Finset.univ : Finset (Fin 6)))
        (f := θ) (by simpa [s] using hlt) with ⟨i, -, j, -, hij, hθ⟩
    refine ⟨i, j, hij, ?_⟩
    rw [hθ, sub_self]
    have hzero : toIocMod Real.two_pi_pos (-Real.pi) (0 : ℝ) = 0 := by
      exact (toIocMod_eq_self Real.two_pi_pos).2 (by
        constructor <;> nlinarith [Real.pi_pos])
    rw [hzero, abs_zero]
    nlinarith [Real.pi_pos]

private lemma exists_pair_complex_angle_le_pi_div_three
    (z : Fin 6 → ℂ) (hz : ∀ i, z i ≠ 0) :
    ∃ i j : Fin 6, i ≠ j ∧
      InnerProductGeometry.angle (z i) (z j) ≤ Real.pi / 3 := by
  rcases exists_pair_argDiff_le_pi_div_three (fun i => (z i).arg)
      (fun i => Complex.neg_pi_lt_arg (z i))
      (fun i => Complex.arg_le_pi (z i)) with ⟨i, j, hij, hle⟩
  refine ⟨i, j, hij, ?_⟩
  rw [Complex.angle_eq_abs_arg (hz i) (hz j)]
  have harg :
      (z i / z j).arg =
        toIocMod Real.two_pi_pos (-Real.pi) ((z i).arg - (z j).arg) := by
    have hcoe :
        (((z i / z j).arg : ℝ) : Real.Angle) =
          (((z i).arg - (z j).arg : ℝ) : Real.Angle) := by
      rw [Complex.arg_div_coe_angle (hz i) (hz j)]
      rfl
    have htr := congrArg Real.Angle.toReal hcoe
    calc
      (z i / z j).arg =
          ((((z i / z j).arg : ℝ) : Real.Angle).toReal) := by
            exact (Real.Angle.toReal_coe_eq_self_iff_mem_Ioc.2
              (Complex.arg_mem_Ioc (z i / z j))).symm
      _ = ((((z i).arg - (z j).arg : ℝ) : Real.Angle).toReal) := htr
      _ = toIocMod Real.two_pi_pos (-Real.pi) ((z i).arg - (z j).arg) := by
            rw [Real.Angle.toReal_coe]
  rw [harg]
  exact hle

private lemma dist_le_of_angle_le_pi_div_three
    {a b c : EuclideanSpace ℝ (Fin 2)} {r : ℝ}
    (ha : dist a c ≤ r) (hb : dist b c ≤ r) (hr : 0 ≤ r)
    (hang : ∠ a c b ≤ Real.pi / 3) :
    dist a b ≤ r := by
  have hcos : (1 / 2 : ℝ) ≤ Real.cos (∠ a c b) := by
    have h := Real.cos_le_cos_of_nonneg_of_le_pi
      (angle_nonneg a c b) (by nlinarith [Real.pi_pos]) hang
    simpa [Real.cos_pi_div_three] using h
  have hsq : dist a b ^ 2 ≤ r ^ 2 := by
    rw [pow_two, pow_two, EuclideanGeometry.law_cos a c b]
    by_cases hxy : dist a c ≤ dist b c
    · have hprod : 0 ≤ dist a c * dist b c :=
        mul_nonneg (dist_nonneg : 0 ≤ dist a c) (dist_nonneg : 0 ≤ dist b c)
      have hcross :
          dist a c * dist b c ≤
            2 * dist a c * dist b c * Real.cos (∠ a c b) := by
        nlinarith [hprod, hcos]
      nlinarith [ha, hb, hr, hxy, (dist_nonneg : 0 ≤ dist a c),
        (dist_nonneg : 0 ≤ dist b c), hcross]
    · have hyx : dist b c ≤ dist a c := le_of_not_ge hxy
      have hprod : 0 ≤ dist a c * dist b c :=
        mul_nonneg (dist_nonneg : 0 ≤ dist a c) (dist_nonneg : 0 ≤ dist b c)
      have hcross :
          dist a c * dist b c ≤
            2 * dist a c * dist b c * Real.cos (∠ a c b) := by
        nlinarith [hprod, hcos]
      nlinarith [ha, hb, hr, hyx, (dist_nonneg : 0 ≤ dist a c),
        (dist_nonneg : 0 ≤ dist b c), hcross]
  exact (sq_le_sq₀ dist_nonneg hr).mp hsq

private lemma exists_pair_dist_lt_of_six_mem_closedBall
    {A : Finset (EuclideanSpace ℝ (Fin 2))}
    (hAcard : A.card = 6) {c : EuclideanSpace ℝ (Fin 2)} {r d : ℝ}
    (hr : 0 ≤ r) (hrd : r < d)
    (hball : ∀ a ∈ A, dist a c ≤ r) :
    ∃ a ∈ A, ∃ b ∈ A, a ≠ b ∧ dist a b < d := by
  classical
  obtain ⟨emb, hmap⟩ := Function.Embedding.exists_of_card_eq_finset
    (α := Fin 6) (s := A) (by simp [Fintype.card_fin, hAcard])
  let p : Fin 6 → EuclideanSpace ℝ (Fin 2) := fun i => emb i
  have hp_mem : ∀ i, p i ∈ A := by
    intro i
    have : p i ∈ Finset.univ.map emb := by
      exact Finset.mem_map.2 ⟨i, by simp, rfl⟩
    simpa [hmap, p] using this
  have hp_inj : Function.Injective p := emb.injective
  by_cases hc_exists : ∃ i, p i = c
  · rcases hc_exists with ⟨i, hi⟩
    let j : Fin 6 := if i = 0 then 1 else 0
    have hji : j ≠ i := by
      by_cases hi0 : i = 0
      · simp [j, hi0]
      · simp [j, hi0, Ne.symm hi0]
    refine ⟨p i, hp_mem i, p j, hp_mem j, hp_inj.ne hji.symm, ?_⟩
    rw [hi, dist_comm]
    exact lt_of_le_of_lt (hball (p j) (hp_mem j)) hrd
  · let L : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] ℂ := Complex.orthonormalBasisOneI.repr.symm
    let z : Fin 6 → ℂ := fun i => L (p i - c)
    have hz : ∀ i, z i ≠ 0 := by
      intro i hzi
      have hv : p i - c = 0 := (map_eq_zero_iff L L.injective).mp (by simpa [z] using hzi)
      exact hc_exists ⟨i, sub_eq_zero.mp hv⟩
    rcases exists_pair_complex_angle_le_pi_div_three z hz with ⟨i, j, hij, hangz⟩
    refine ⟨p i, hp_mem i, p j, hp_mem j, hp_inj.ne hij, ?_⟩
    have hangle_vec :
        InnerProductGeometry.angle (p i - c) (p j - c) ≤ Real.pi / 3 := by
      rw [← LinearIsometry.angle_map L.toLinearIsometry (p i - c) (p j - c)]
      simpa [z, map_sub] using hangz
    have hangle : ∠ (p i) c (p j) ≤ Real.pi / 3 := by
      simpa [EuclideanGeometry.angle, vsub_eq_sub] using hangle_vec
    have hle := dist_le_of_angle_le_pi_div_three
      (hball (p i) (hp_mem i)) (hball (p j) (hp_mem j)) hr hangle
    exact lt_of_le_of_lt hle hrd

private lemma dist_midpoint_le_half_of_angle_ge_pi_div_two
    {a b c : EuclideanSpace ℝ (Fin 2)}
    (hang : Real.pi / 2 ≤ ∠ a b c) :
    dist b (midpoint ℝ a c) ≤ dist a c / 2 := by
  have hcos : Real.cos (∠ a b c) ≤ 0 := by
    have h := Real.cos_le_cos_of_nonneg_of_le_pi
      (by nlinarith [Real.pi_pos]) (angle_le_pi a b c) hang
    simpa [Real.cos_pi_div_two] using h
  have hterm :
      2 * dist a b * dist c b * Real.cos (∠ a b c) ≤ 0 := by
    have hnonneg : 0 ≤ 2 * dist a b * dist c b := by positivity
    exact mul_nonpos_of_nonneg_of_nonpos hnonneg hcos
  have hsum_le :
      dist a b ^ 2 + dist c b ^ 2 ≤ dist a c ^ 2 := by
    have hcoslaw := EuclideanGeometry.law_cos a b c
    nlinarith [hcoslaw, hterm]
  have happ :
      dist a b ^ 2 + dist c b ^ 2 =
        2 * (dist b (midpoint ℝ a c) ^ 2 + (dist a c / 2) ^ 2) := by
    simpa [dist_comm, add_comm, add_left_comm, add_assoc] using
      EuclideanGeometry.dist_sq_add_dist_sq_eq_two_mul_dist_midpoint_sq_add_half_dist_sq b a c
  have hsq : dist b (midpoint ℝ a c) ^ 2 ≤ (dist a c / 2) ^ 2 := by
    nlinarith [hsum_le, happ]
  exact (sq_le_sq₀ dist_nonneg (div_nonneg dist_nonneg (by norm_num : (0 : ℝ) ≤ 2))).mp hsq

private lemma not_collinear_of_angle_lt_pi_div_two_of_ac_longest
    {a b c : EuclideanSpace ℝ (Fin 2)}
    (hab_ne : a ≠ b) (hbc_ne : b ≠ c)
    (hab_le_hac : dist a b ≤ dist a c)
    (hbc_le_hac : dist b c ≤ dist a c)
    (hacute : ∠ a b c < Real.pi / 2) :
    ¬ Collinear ℝ ({a, b, c} : Set (EuclideanSpace ℝ (Fin 2))) := by
  intro hcol
  rcases (EuclideanGeometry.collinear_iff_eq_or_eq_or_angle_eq_zero_or_angle_eq_pi.mp hcol) with
    hab | hcb | hzero | hpi
  · exact hab_ne hab
  · exact hbc_ne hcb.symm
  · have hdist := EuclideanGeometry.dist_eq_abs_sub_dist_of_angle_eq_zero hzero
    have hab_pos : 0 < dist a b := dist_pos.mpr hab_ne
    have hcb_pos : 0 < dist c b := dist_pos.mpr hbc_ne.symm
    by_cases hle : dist a b ≤ dist c b
    · have hdist' : dist a c = dist c b - dist a b := by
        rw [hdist, abs_of_nonpos (sub_nonpos.mpr hle)]
        ring
      have hcb_le_hac : dist c b ≤ dist a c := by
        simpa [dist_comm] using hbc_le_hac
      nlinarith
    · have hle' : dist c b ≤ dist a b := le_of_not_ge hle
      have hdist' : dist a c = dist a b - dist c b := by
        rw [hdist, abs_of_nonneg (sub_nonneg.mpr hle')]
      nlinarith
  · rw [hpi] at hacute
    nlinarith [Real.pi_pos]

private lemma exists_center_three_le_div_sqrt_three_of_ac_longest
    {a b c : EuclideanSpace ℝ (Fin 2)} {D : ℝ}
    (hD : 0 ≤ D) (hacD : dist a c ≤ D)
    (hab_ne : a ≠ b) (hbc_ne : b ≠ c)
    (hab_le_hac : dist a b ≤ dist a c)
    (hbc_le_hac : dist b c ≤ dist a c) :
    ∃ o : EuclideanSpace ℝ (Fin 2),
      dist a o ≤ D / Real.sqrt 3 ∧
      dist b o ≤ D / Real.sqrt 3 ∧
      dist c o ≤ D / Real.sqrt 3 := by
  by_cases hright : Real.pi / 2 ≤ ∠ a b c
  · refine ⟨midpoint ℝ a c, ?_, ?_, ?_⟩
    · rw [dist_left_midpoint_eq_half]
      exact half_le_div_sqrt_three hD hacD
    · exact (dist_midpoint_le_half_of_angle_ge_pi_div_two hright).trans
        (half_le_div_sqrt_three hD hacD)
    · rw [dist_right_midpoint_eq_half]
      exact half_le_div_sqrt_three hD hacD
  · have hacute : ∠ a b c < Real.pi / 2 := lt_of_not_ge hright
    have hncol : ¬ Collinear ℝ ({a, b, c} : Set (EuclideanSpace ℝ (Fin 2))) :=
      not_collinear_of_angle_lt_pi_div_two_of_ac_longest
        hab_ne hbc_ne hab_le_hac hbc_le_hac hacute
    have hangle_bca : ∠ b c a ≤ ∠ a b c := by
      have h := (EuclideanGeometry.angle_le_iff_dist_le hncol).2 hab_le_hac
      simpa [angle_comm] using h
    have hncol_cba : ¬ Collinear ℝ ({c, b, a} : Set (EuclideanSpace ℝ (Fin 2))) := by
      have hset : ({c, b, a} : Set (EuclideanSpace ℝ (Fin 2))) = {a, b, c} := by
        ext x
        simp [or_comm, or_left_comm]
      rw [hset]
      exact hncol
    have hangle_cab : ∠ c a b ≤ ∠ a b c := by
      have hdist : dist c b ≤ dist c a := by
        simpa [dist_comm] using hbc_le_hac
      have h := (EuclideanGeometry.angle_le_iff_dist_le hncol_cba).2 hdist
      simpa [angle_comm] using h
    have hge : Real.pi / 3 ≤ ∠ a b c :=
      EuclideanGeometry.pi_div_three_le_angle_of_le_of_le hangle_bca hangle_cab
    have hsin_ge : Real.sqrt 3 / 2 ≤ Real.sin (∠ a b c) := by
      rw [← Real.sin_pi_div_three]
      exact Real.sin_le_sin_of_le_of_le_pi_div_two
        (by nlinarith [Real.pi_pos]) hacute.le hge
    have hsin_pos : 0 < Real.sin (∠ a b c) := by
      nlinarith [sqrt_three_pos, hsin_ge]
    let t : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)) :=
      ⟨![a, b, c], (affineIndependent_iff_not_collinear_set).2 hncol⟩
    have hformula :
        dist a c / Real.sin (∠ a b c) = 2 * t.circumradius := by
      simpa [t] using
        (Affine.Triangle.dist_div_sin_angle_eq_two_mul_circumradius
          (t := t) (i₁ := 0) (i₂ := 1) (i₃ := 2)
          (by decide) (by decide) (by decide))
    rw [div_eq_iff hsin_pos.ne'] at hformula
    have htwo_sin : Real.sqrt 3 ≤ 2 * Real.sin (∠ a b c) := by
      nlinarith [hsin_ge]
    have hR_sqrt_le_hac : t.circumradius * Real.sqrt 3 ≤ dist a c := by
      have hR_nonneg : 0 ≤ t.circumradius := t.circumradius_nonneg
      nlinarith [hformula, htwo_sin, hR_nonneg]
    have hR_le : t.circumradius ≤ D / Real.sqrt 3 := by
      rw [le_div_iff₀ sqrt_three_pos]
      exact hR_sqrt_le_hac.trans hacD
    refine ⟨t.circumcenter, ?_, ?_, ?_⟩
    · have hdist : dist a t.circumcenter = t.circumradius := by
        simpa [t] using t.dist_circumcenter_eq_circumradius 0
      rw [hdist]
      exact hR_le
    · have hdist : dist b t.circumcenter = t.circumradius := by
        simpa [t] using t.dist_circumcenter_eq_circumradius 1
      rw [hdist]
      exact hR_le
    · have hdist : dist c t.circumcenter = t.circumradius := by
        simpa [t] using t.dist_circumcenter_eq_circumradius 2
      rw [hdist]
      exact hR_le

private lemma exists_center_three_le_div_sqrt_three
    {a b c : EuclideanSpace ℝ (Fin 2)} {D : ℝ}
    (hD : 0 ≤ D)
    (habD : dist a b ≤ D) (hbcD : dist b c ≤ D) (hcaD : dist c a ≤ D) :
    ∃ o : EuclideanSpace ℝ (Fin 2),
      dist a o ≤ D / Real.sqrt 3 ∧
      dist b o ≤ D / Real.sqrt 3 ∧
      dist c o ≤ D / Real.sqrt 3 := by
  by_cases hab_eq : a = b
  · refine ⟨midpoint ℝ a c, ?_, ?_, ?_⟩
    · rw [dist_left_midpoint_eq_half]
      exact half_le_div_sqrt_three hD (by simpa [dist_comm] using hcaD)
    · rw [← hab_eq]
      rw [dist_left_midpoint_eq_half]
      exact half_le_div_sqrt_three hD (by simpa [dist_comm] using hcaD)
    · rw [dist_right_midpoint_eq_half]
      exact half_le_div_sqrt_three hD (by simpa [dist_comm] using hcaD)
  by_cases hbc_eq : b = c
  · refine ⟨midpoint ℝ a b, ?_, ?_, ?_⟩
    · rw [dist_left_midpoint_eq_half]
      exact half_le_div_sqrt_three hD habD
    · rw [dist_right_midpoint_eq_half]
      exact half_le_div_sqrt_three hD habD
    · rw [← hbc_eq]
      rw [dist_right_midpoint_eq_half]
      exact half_le_div_sqrt_three hD habD
  by_cases hac_eq : a = c
  · refine ⟨midpoint ℝ a b, ?_, ?_, ?_⟩
    · rw [dist_left_midpoint_eq_half]
      exact half_le_div_sqrt_three hD habD
    · rw [dist_right_midpoint_eq_half]
      exact half_le_div_sqrt_three hD habD
    · rw [← hac_eq]
      rw [dist_left_midpoint_eq_half]
      exact half_le_div_sqrt_three hD habD
  by_cases hac_long : dist a b ≤ dist a c ∧ dist b c ≤ dist a c
  · exact exists_center_three_le_div_sqrt_three_of_ac_longest
      hD (by simpa [dist_comm] using hcaD) hab_eq hbc_eq hac_long.1 hac_long.2
  by_cases hab_long : dist a c ≤ dist a b ∧ dist b c ≤ dist a b
  · rcases exists_center_three_le_div_sqrt_three_of_ac_longest
      (a := a) (b := c) (c := b) hD habD hac_eq (fun h => hbc_eq h.symm)
      hab_long.1 (by simpa [dist_comm] using hab_long.2) with
      ⟨o, hao, hco, hbo⟩
    exact ⟨o, hao, hbo, hco⟩
  · have hbc_long : dist a b ≤ dist b c ∧ dist a c ≤ dist b c := by
      constructor
      · by_contra h
        have hbcltab : dist b c < dist a b := lt_of_not_ge h
        have hnot_ac_le_ab : ¬ dist a c ≤ dist a b := by
          intro hacle
          exact hab_long ⟨hacle, hbcltab.le⟩
        have hab_lt_ac : dist a b < dist a c := lt_of_not_ge hnot_ac_le_ab
        exact hac_long ⟨hab_lt_ac.le, (hbcltab.trans hab_lt_ac).le⟩
      · by_contra h
        have hbcltac : dist b c < dist a c := lt_of_not_ge h
        have hnot_ab_le_ac : ¬ dist a b ≤ dist a c := by
          intro hable
          exact hac_long ⟨hable, hbcltac.le⟩
        have hac_lt_ab : dist a c < dist a b := lt_of_not_ge hnot_ab_le_ac
        exact hab_long ⟨hac_lt_ab.le, (hbcltac.trans hac_lt_ab).le⟩
    rcases exists_center_three_le_div_sqrt_three_of_ac_longest
      (a := b) (b := a) (c := c) hD hbcD (fun h => hab_eq h.symm) hac_eq
      (by simpa [dist_comm] using hbc_long.1) hbc_long.2 with
      ⟨o, hbo, hao, hco⟩
    exact ⟨o, hao, hbo, hco⟩

private lemma exists_common_closedBall_of_card_le_three
    {I : Finset (EuclideanSpace ℝ (Fin 2))} {D : ℝ}
    (hD : 0 ≤ D) (hIcard : I.card ≤ 3)
    (hpair : ∀ a ∈ I, ∀ b ∈ I, dist a b ≤ D) :
    (⋂ a ∈ I, Metric.closedBall a (D / Real.sqrt 3)).Nonempty := by
  classical
  have hR_nonneg : 0 ≤ D / Real.sqrt 3 := div_nonneg hD sqrt_three_pos.le
  have hcases : I.card = 0 ∨ I.card = 1 ∨ I.card = 2 ∨ I.card = 3 := by
    omega
  rcases hcases with h0 | h1 | h2 | h3
  · have hIempty : I = ∅ := Finset.card_eq_zero.mp h0
    refine ⟨0, ?_⟩
    simp [hIempty]
  · rcases Finset.card_eq_one.mp h1 with ⟨a, hI⟩
    refine ⟨a, ?_⟩
    simp only [Set.mem_iInter]
    intro x hx
    rw [hI] at hx
    simp only [Finset.mem_singleton] at hx
    subst x
    exact Metric.mem_closedBall_self hR_nonneg
  · rcases Finset.card_eq_two.mp h2 with ⟨a, b, hab, hI⟩
    let m := midpoint ℝ a b
    have habD : dist a b ≤ D := hpair a (by simp [hI]) b (by simp [hI])
    refine ⟨m, ?_⟩
    simp only [Set.mem_iInter]
    intro x hx
    rw [hI] at hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with hx | hx
    · rw [Metric.mem_closedBall, dist_comm]
      subst x
      dsimp [m]
      rw [dist_left_midpoint_eq_half]
      exact half_le_div_sqrt_three hD habD
    · rw [Metric.mem_closedBall, dist_comm]
      subst x
      dsimp [m]
      rw [dist_right_midpoint_eq_half]
      exact half_le_div_sqrt_three hD habD
  · rcases Finset.card_eq_three.mp h3 with ⟨a, b, c, hab, hac, hbc, hI⟩
    have haI : a ∈ I := by simp [hI]
    have hbI : b ∈ I := by simp [hI]
    have hcI : c ∈ I := by simp [hI]
    have habD : dist a b ≤ D := hpair a haI b hbI
    have hbcD : dist b c ≤ D := hpair b hbI c hcI
    have hcaD : dist c a ≤ D := hpair c hcI a haI
    rcases exists_center_three_le_div_sqrt_three hD habD hbcD hcaD with
      ⟨o, hao, hbo, hco⟩
    refine ⟨o, ?_⟩
    simp only [Set.mem_iInter]
    intro x hx
    rw [hI] at hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    · rw [Metric.mem_closedBall, dist_comm]
      exact hao
    · rw [Metric.mem_closedBall, dist_comm]
      exact hbo
    · rw [Metric.mem_closedBall, dist_comm]
      exact hco

private lemma exists_center_finset_le_div_sqrt_three
    {A : Finset (EuclideanSpace ℝ (Fin 2))} {D : ℝ}
    (hD : 0 ≤ D)
    (hpair : ∀ a ∈ A, ∀ b ∈ A, dist a b ≤ D) :
    ∃ o : EuclideanSpace ℝ (Fin 2), ∀ a ∈ A, dist a o ≤ D / Real.sqrt 3 := by
  classical
  let F : EuclideanSpace ℝ (Fin 2) → Set (EuclideanSpace ℝ (Fin 2)) :=
    fun a => Metric.closedBall a (D / Real.sqrt 3)
  have hconvex : ∀ a ∈ A, Convex ℝ (F a) := by
    intro a ha
    exact convex_closedBall a (D / Real.sqrt 3)
  have hinter :
      ∀ I ⊆ A, I.card ≤ Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) + 1 →
        (⋂ a ∈ I, F a).Nonempty := by
    intro I hIA hIcard
    have hIcard3 : I.card ≤ 3 := by
      simpa [finrank_euclideanSpace_fin] using hIcard
    exact exists_common_closedBall_of_card_le_three hD hIcard3
      (fun a ha b hb => hpair a (hIA ha) b (hIA hb))
  rcases Convex.helly_theorem' (𝕜 := ℝ) (E := EuclideanSpace ℝ (Fin 2))
      (F := F) (s := A) hconvex hinter with ⟨o, ho⟩
  refine ⟨o, ?_⟩
  have hmem : ∀ a, a ∈ A → o ∈ F a := by
    simpa [Set.mem_iInter] using ho
  intro a ha
  have hoa : o ∈ Metric.closedBall a (D / Real.sqrt 3) := by
    simpa [F] using hmem a ha
  rw [Metric.mem_closedBall] at hoa
  simpa [dist_comm] using hoa

/--
Let $A_1, A_2, A_3, A_4, A_5, A_6$ be distinct points in the plane. Let $D$ be the longest distance between any pair, and let $d$ the shortest distance. Show that $\frac{D}{d} \geq \sqrt 3$.
-/
theorem putnam_1964_a1
(A : Finset (EuclideanSpace ℝ (Fin 2)))
(hAcard : A.card = 6)
(dists : Set ℝ)
(hdists : dists = {d : ℝ | ∃ a b : EuclideanSpace ℝ (Fin 2), a ∈ A ∧ b ∈ A ∧ a ≠ b ∧ d = dist a b})
: (sSup dists / sInf dists ≥ Real.sqrt 3) :=
by
  classical
  let pairFin : Finset ((EuclideanSpace ℝ (Fin 2)) × (EuclideanSpace ℝ (Fin 2))) :=
    (A ×ˢ A).filter (fun p => p.1 ≠ p.2)
  let distFin : Finset ℝ := pairFin.image (fun p => dist p.1 p.2)
  have hdistFin : ∀ x, x ∈ distFin ↔ x ∈ dists := by
    intro x
    simp only [distFin, pairFin, Finset.mem_image, Finset.mem_filter, Finset.mem_product,
      Prod.exists, hdists, Set.mem_setOf_eq]
    constructor
    · rintro ⟨a, b, ⟨⟨ha, hb⟩, hne⟩, hdist⟩
      exact ⟨a, b, ha, hb, hne, hdist.symm⟩
    · rintro ⟨a, b, ha, hb, hne, hdist⟩
      exact ⟨a, b, ⟨⟨ha, hb⟩, hne⟩, hdist.symm⟩
  have htwo : ∃ a ∈ A, ∃ b ∈ A, a ≠ b := by
    by_contra h
    push_neg at h
    have hle : A.card ≤ 1 := Finset.card_le_one.2 h
    omega
  rcases htwo with ⟨a₀, ha₀, b₀, hb₀, ha₀b₀⟩
  have hdmem₀ : dist a₀ b₀ ∈ dists := by
    rw [hdists]
    exact ⟨a₀, b₀, ha₀, hb₀, ha₀b₀, rfl⟩
  have hdistFin_nonempty : distFin.Nonempty := by
    exact ⟨dist a₀ b₀, (hdistFin (dist a₀ b₀)).2 hdmem₀⟩
  have hdists_nonempty : dists.Nonempty := ⟨dist a₀ b₀, hdmem₀⟩
  have hdists_finite : dists.Finite := by
    exact Set.Finite.ofFinset distFin (fun x => hdistFin x)
  have hbddAbove : BddAbove dists := hdists_finite.bddAbove
  have hbddBelow : BddBelow dists := hdists_finite.bddBelow
  let dmin : ℝ := distFin.min' hdistFin_nonempty
  let dmax : ℝ := distFin.max' hdistFin_nonempty
  have hsInf_eq : sInf dists = dmin := by
    apply le_antisymm
    · exact csInf_le hbddBelow ((hdistFin dmin).1 (Finset.min'_mem distFin hdistFin_nonempty))
    · exact le_csInf hdists_nonempty fun x hx =>
        Finset.min'_le distFin x ((hdistFin x).2 hx)
  have hsSup_eq : sSup dists = dmax := by
    apply le_antisymm
    · exact csSup_le hdists_nonempty fun x hx =>
        Finset.le_max' distFin x ((hdistFin x).2 hx)
    · exact le_csSup hbddAbove ((hdistFin dmax).1 (Finset.max'_mem distFin hdistFin_nonempty))
  have hsInf_pos : 0 < sInf dists := by
    rw [hsInf_eq]
    have hmem : dmin ∈ dists := (hdistFin dmin).1 (Finset.min'_mem distFin hdistFin_nonempty)
    rw [hdists] at hmem
    rcases hmem with ⟨a, b, ha, hb, hne, hdist⟩
    rw [hdist]
    exact dist_pos.mpr hne
  have hsSup_nonneg : 0 ≤ sSup dists := by
    rw [hsSup_eq]
    have hmem : dmax ∈ dists := (hdistFin dmax).1 (Finset.max'_mem distFin hdistFin_nonempty)
    rw [hdists] at hmem
    rcases hmem with ⟨a, b, ha, hb, hne, hdist⟩
    rw [hdist]
    exact dist_nonneg
  by_contra hnot
  have hratio_lt : sSup dists / sInf dists < Real.sqrt 3 := lt_of_not_ge hnot
  have hD_lt_sqrt_d : sSup dists < Real.sqrt 3 * sInf dists := by
    rwa [div_lt_iff₀ hsInf_pos] at hratio_lt
  have hrad_lt : sSup dists / Real.sqrt 3 < sInf dists := by
    rw [div_lt_iff₀ sqrt_three_pos]
    simpa [mul_comm] using hD_lt_sqrt_d
  have hpair_le_sup :
      ∀ a ∈ A, ∀ b ∈ A, dist a b ≤ sSup dists := by
    intro a ha b hb
    by_cases hne : a ≠ b
    · exact le_csSup hbddAbove (by
        rw [hdists]
        exact ⟨a, b, ha, hb, hne, rfl⟩)
    · have hab : a = b := not_not.mp hne
      rw [hab, dist_self]
      exact hsSup_nonneg
  rcases exists_center_finset_le_div_sqrt_three hsSup_nonneg hpair_le_sup with
    ⟨o, hball⟩
  have hrad_nonneg : 0 ≤ sSup dists / Real.sqrt 3 :=
    div_nonneg hsSup_nonneg sqrt_three_pos.le
  rcases exists_pair_dist_lt_of_six_mem_closedBall
      (A := A) (c := o) (r := sSup dists / Real.sqrt 3) (d := sInf dists)
      hAcard hrad_nonneg hrad_lt hball with
    ⟨a, ha, b, hb, hne, hdist_lt⟩
  have hdist_mem : dist a b ∈ dists := by
    rw [hdists]
    exact ⟨a, b, ha, hb, hne, rfl⟩
  have hInf_le : sInf dists ≤ dist a b := csInf_le hbddBelow hdist_mem
  linarith
