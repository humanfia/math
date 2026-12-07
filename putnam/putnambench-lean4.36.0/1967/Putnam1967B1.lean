import Mathlib

open Nat Topology Filter
open scoped Real RealInnerProductSpace

private abbrev Plane := EuclideanSpace ℝ (Fin 2)

private instance : Fact (Module.finrank ℝ Plane = 2) := ⟨by simp [Plane]⟩

private lemma putnam_1967_b1_rotation_pi_div_three_quadratic
    (o : Orientation ℝ Plane (Fin 2)) :
    ∀ v : Plane, o.rotation (π / 3 : ℝ) (o.rotation (π / 3 : ℝ) v) =
      o.rotation (π / 3 : ℝ) v - v := by
  intro v
  rw [Orientation.rotation_rotation]
  simp only [Orientation.rotation_apply]
  have hcos2 :
      Real.Angle.cos (((π / 3 : ℝ) : Real.Angle) + ((π / 3 : ℝ) : Real.Angle)) =
        -(1 / 2 : ℝ) := by
    rw [← Real.Angle.coe_add, Real.Angle.cos_coe]
    have h : (π / 3 + π / 3 : ℝ) = π - π / 3 := by ring
    rw [h, Real.cos_pi_sub, Real.cos_pi_div_three]
  have hsin2 :
      Real.Angle.sin (((π / 3 : ℝ) : Real.Angle) + ((π / 3 : ℝ) : Real.Angle)) =
        Real.sqrt 3 / 2 := by
    rw [← Real.Angle.coe_add, Real.Angle.sin_coe]
    have h : (π / 3 + π / 3 : ℝ) = π - π / 3 := by ring
    rw [h, Real.sin_pi_sub, Real.sin_pi_div_three]
  rw [hcos2, hsin2, Real.Angle.cos_coe, Real.Angle.sin_coe, Real.cos_pi_div_three,
    Real.sin_pi_div_three]
  module

private lemma putnam_1967_b1_rotation_neg_pi_div_three_quadratic
    (o : Orientation ℝ Plane (Fin 2)) :
    ∀ v : Plane, o.rotation (-π / 3 : ℝ) (o.rotation (-π / 3 : ℝ) v) =
      o.rotation (-π / 3 : ℝ) v - v := by
  intro v
  simpa only [Orientation.rotation_neg_orientation_eq_neg, Real.Angle.coe_neg, neg_div] using
    putnam_1967_b1_rotation_pi_div_three_quadratic (-o) v

private lemma putnam_1967_b1_inner_eq_half_sq_of_radius_chord
    {O X Y : Plane} {r : ℝ}
    (hX : dist O X = r) (hY : dist O Y = r) (hXY : dist X Y = r) :
    ⟪X -ᵥ O, Y -ᵥ O⟫ = r ^ 2 / 2 := by
  let x : Plane := X -ᵥ O
  let y : Plane := Y -ᵥ O
  have hxnorm : ‖x‖ = r := by
    have hXO : dist X O = r := by rwa [dist_comm X O]
    dsimp [x]
    simpa using (by rwa [dist_eq_norm_vsub] at hXO : ‖X -ᵥ O‖ = r)
  have hynorm : ‖y‖ = r := by
    have hYO : dist Y O = r := by rwa [dist_comm Y O]
    dsimp [y]
    simpa using (by rwa [dist_eq_norm_vsub] at hYO : ‖Y -ᵥ O‖ = r)
  have hvec : x - y = X -ᵥ Y := by
    dsimp [x, y]
    simp
  have hxynorm : ‖x - y‖ = r := by
    rw [hvec]
    simpa using (by rwa [dist_eq_norm_vsub] at hXY : ‖X -ᵥ Y‖ = r)
  have hsq := congrArg (fun t : ℝ => t ^ 2) hxynorm
  change ‖x - y‖ ^ 2 = r ^ 2 at hsq
  rw [norm_sub_pow_two_real, hxnorm, hynorm] at hsq
  change ⟪x, y⟫ = r ^ 2 / 2
  nlinarith

private lemma putnam_1967_b1_signed_rotation_of_radius_chord
    (o : Orientation ℝ Plane (Fin 2)) {O X Y : Plane} {r : ℝ}
    (hr : 0 < r) (hX : dist O X = r) (hY : dist O Y = r) (hXY : dist X Y = r) :
    Y -ᵥ O = o.rotation (π / 3 : ℝ) (X -ᵥ O) ∨
    Y -ᵥ O = o.rotation (-π / 3 : ℝ) (X -ᵥ O) := by
  let x : Plane := X -ᵥ O
  let y : Plane := Y -ᵥ O
  have hxnorm : ‖x‖ = r := by
    have hXO : dist X O = r := by rwa [dist_comm X O]
    dsimp [x]
    simpa using (by rwa [dist_eq_norm_vsub] at hXO : ‖X -ᵥ O‖ = r)
  have hynorm : ‖y‖ = r := by
    have hYO : dist Y O = r := by rwa [dist_comm Y O]
    dsimp [y]
    simpa using (by rwa [dist_eq_norm_vsub] at hYO : ‖Y -ᵥ O‖ = r)
  have hxne : x ≠ 0 := by
    exact norm_ne_zero_iff.1 (by rw [hxnorm]; exact hr.ne')
  have hyne : y ≠ 0 := by
    exact norm_ne_zero_iff.1 (by rw [hynorm]; exact hr.ne')
  have hinner : ⟪x, y⟫ = r ^ 2 / 2 := by
    simpa [x, y] using putnam_1967_b1_inner_eq_half_sq_of_radius_chord hX hY hXY
  have hcos : Real.Angle.cos (o.oangle x y) = Real.cos (π / 3) := by
    rw [o.cos_oangle_eq_inner_div_norm_mul_norm hxne hyne, hinner, hxnorm, hynorm,
      Real.cos_pi_div_three]
    field_simp [hr.ne']
  have hangle := (Real.Angle.cos_eq_real_cos_iff_eq_or_eq_neg).1 hcos
  have hrot : o.rotation (o.oangle x y) x = y := by
    exact (o.rotation_oangle_eq_iff_norm_eq x y).2 (by rw [hxnorm, hynorm])
  rcases hangle with hangle | hangle
  · left
    change y = o.rotation (π / 3 : ℝ) x
    rw [← hrot, hangle]
  · right
    change y = o.rotation (-π / 3 : ℝ) x
    rw [← hrot]
    have hangle' : o.oangle x y = ((-π / 3 : ℝ) : Real.Angle) := by
      simpa only [Real.Angle.coe_neg, neg_div] using hangle
    rw [hangle']

private noncomputable def putnam_1967_b1_angleGap (a b : Real.Angle) : ℝ :=
  (QuotientAddGroup.equivIocMod Real.two_pi_pos 0 (b - a)).1

private noncomputable def putnam_1967_b1_vecGap
    (o : Orientation ℝ Plane (Fin 2)) (x y : Plane) : ℝ :=
  (QuotientAddGroup.equivIocMod Real.two_pi_pos 0 (o.oangle x y)).1

private lemma putnam_1967_b1_angleGap_coe_coe (x y : ℝ) :
    putnam_1967_b1_angleGap (x : Real.Angle) (y : Real.Angle) =
      toIocMod Real.two_pi_pos 0 (y - x) := by
  unfold putnam_1967_b1_angleGap
  rw [← Real.Angle.coe_sub]
  exact congrArg Subtype.val
    (QuotientAddGroup.equivIocMod_coe (p := 2 * π) (hp := Real.two_pi_pos) 0 (y - x))

private lemma putnam_1967_b1_angleGap_pos (a b : Real.Angle) :
    0 < putnam_1967_b1_angleGap a b := by
  exact (QuotientAddGroup.equivIocMod Real.two_pi_pos 0 (b - a)).2.1

private lemma putnam_1967_b1_angleGap_le_two_pi (a b : Real.Angle) :
    putnam_1967_b1_angleGap a b ≤ 2 * π := by
  simpa [putnam_1967_b1_angleGap, zero_add] using
    (QuotientAddGroup.equivIocMod Real.two_pi_pos 0 (b - a)).2.2

private lemma putnam_1967_b1_angleGap_self (a : Real.Angle) :
    putnam_1967_b1_angleGap a a = 2 * π := by
  unfold putnam_1967_b1_angleGap
  simp only [sub_self]
  change (QuotientAddGroup.equivIocMod Real.two_pi_pos 0 (0 : Real.Angle)).1 = 2 * π
  have h : (QuotientAddGroup.equivIocMod Real.two_pi_pos (0 : ℝ) (0 : Real.Angle)).1 =
      toIocMod Real.two_pi_pos 0 0 := rfl
  rw [h]
  simp [toIocMod_apply_left]

private lemma putnam_1967_b1_angleGap_lt_self_of_ne {a b : Real.Angle} (h : a ≠ b) :
    putnam_1967_b1_angleGap a b < 2 * π := by
  induction a using Real.Angle.induction_on with
  | h x =>
  induction b using Real.Angle.induction_on with
  | h y =>
    rw [putnam_1967_b1_angleGap_coe_coe]
    have hnot : ¬ (0 : ℝ) ≡ y - x [PMOD (2 * π)] := by
      intro hmod
      apply h
      rw [Real.Angle.angle_eq_iff_two_pi_dvd_sub]
      have hmod' : x ≡ y [PMOD (2 * π)] := by
        have hmod0 : y - x ≡ 0 [PMOD (2 * π)] := hmod.symm
        exact (AddCommGroup.sub_modEq_zero).1 hmod0 |>.symm
      rcases (AddCommGroup.modEq_iff_eq_add_zsmul.mp hmod') with ⟨k, hk⟩
      use -k
      rw [hk]
      simp [zsmul_eq_mul]
      ring
    have hIco :
        toIcoMod Real.two_pi_pos 0 (y - x) =
          toIocMod Real.two_pi_pos 0 (y - x) :=
      (AddCommGroup.not_modEq_iff_toIcoMod_eq_toIocMod Real.two_pi_pos).1 hnot
    have hltIco : toIcoMod Real.two_pi_pos 0 (y - x) < 0 + 2 * π :=
      (toIcoMod_mem_Ico Real.two_pi_pos 0 (y - x)).2
    simpa [zero_add, ← hIco] using hltIco

private lemma putnam_1967_b1_angleGap_add_of_lt {a b c : Real.Angle}
    (h : putnam_1967_b1_angleGap a b < putnam_1967_b1_angleGap a c) :
    putnam_1967_b1_angleGap a b + putnam_1967_b1_angleGap b c =
      putnam_1967_b1_angleGap a c := by
  induction a using Real.Angle.induction_on with
  | h x =>
  induction b using Real.Angle.induction_on with
  | h y =>
  induction c using Real.Angle.induction_on with
  | h z =>
    rw [putnam_1967_b1_angleGap_coe_coe (x := x) (y := y),
      putnam_1967_b1_angleGap_coe_coe (x := x) (y := z)] at h
    rw [putnam_1967_b1_angleGap_coe_coe (x := x) (y := y),
      putnam_1967_b1_angleGap_coe_coe (x := y) (y := z),
      putnam_1967_b1_angleGap_coe_coe (x := x) (y := z)]
    let u := toIocMod Real.two_pi_pos 0 (y - x)
    let w := toIocMod Real.two_pi_pos 0 (z - x)
    have hu_pos : 0 < u := by
      exact (toIocMod_mem_Ioc Real.two_pi_pos 0 (y - x)).1
    have hwu_pos : 0 < w - u := sub_pos.2 h
    have hw_le : w ≤ 2 * π := by
      simpa [w, zero_add] using (toIocMod_mem_Ioc Real.two_pi_pos 0 (z - x)).2
    have hwu_le : w - u ≤ 2 * π := by linarith
    have hgap : toIocMod Real.two_pi_pos 0 (z - y) = w - u := by
      rw [toIocMod_eq_iff]
      constructor
      · exact ⟨hwu_pos, by simpa [zero_add] using hwu_le⟩
      · refine ⟨toIocDiv Real.two_pi_pos 0 (z - x) -
            toIocDiv Real.two_pi_pos 0 (y - x), ?_⟩
        have hy : u + toIocDiv Real.two_pi_pos 0 (y - x) • (2 * π : ℝ) = y - x := by
          change toIocMod Real.two_pi_pos 0 (y - x) +
            toIocDiv Real.two_pi_pos 0 (y - x) • (2 * π : ℝ) = y - x
          exact toIocMod_add_toIocDiv_zsmul Real.two_pi_pos 0 (y - x)
        have hz : w + toIocDiv Real.two_pi_pos 0 (z - x) • (2 * π : ℝ) = z - x := by
          change toIocMod Real.two_pi_pos 0 (z - x) +
            toIocDiv Real.two_pi_pos 0 (z - x) • (2 * π : ℝ) = z - x
          exact toIocMod_add_toIocDiv_zsmul Real.two_pi_pos 0 (z - x)
        calc
          z - y = (z - x) - (y - x) := by ring
          _ = (w + toIocDiv Real.two_pi_pos 0 (z - x) • (2 * π : ℝ)) -
              (u + toIocDiv Real.two_pi_pos 0 (y - x) • (2 * π : ℝ)) := by rw [hz, hy]
          _ = w - u + (toIocDiv Real.two_pi_pos 0 (z - x) -
              toIocDiv Real.two_pi_pos 0 (y - x)) • (2 * π : ℝ) := by
                simp
                ring
    rw [hgap]
    ring

private lemma putnam_1967_b1_angleGap_add_reverse_of_ne {a b : Real.Angle} (h : a ≠ b) :
    putnam_1967_b1_angleGap a b + putnam_1967_b1_angleGap b a = 2 * π := by
  have hlt : putnam_1967_b1_angleGap a b < putnam_1967_b1_angleGap a a := by
    rw [putnam_1967_b1_angleGap_self]
    exact putnam_1967_b1_angleGap_lt_self_of_ne h
  simpa [putnam_1967_b1_angleGap_self] using
    putnam_1967_b1_angleGap_add_of_lt (a := a) (b := b) (c := a) hlt

private lemma putnam_1967_b1_angleGap_left_injective {a b c : Real.Angle}
    (h : putnam_1967_b1_angleGap a b = putnam_1967_b1_angleGap a c) :
    b = c := by
  unfold putnam_1967_b1_angleGap at h
  have hq : QuotientAddGroup.equivIocMod Real.two_pi_pos 0 (b - a) =
      QuotientAddGroup.equivIocMod Real.two_pi_pos 0 (c - a) :=
    Subtype.ext h
  have hdiff : b - a = c - a :=
    (QuotientAddGroup.equivIocMod Real.two_pi_pos 0).injective hq
  exact sub_left_inj.1 hdiff

private lemma putnam_1967_b1_not_radius_gap_of_two_large_base_gaps
    {a b c : Real.Angle}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hb : 5 * π / 3 ≤ putnam_1967_b1_angleGap a b)
    (hc : 5 * π / 3 ≤ putnam_1967_b1_angleGap a c)
    (hgap : putnam_1967_b1_angleGap b c = π / 3 ∨
      putnam_1967_b1_angleGap b c = 5 * π / 3) :
    False := by
  have hb_lt : putnam_1967_b1_angleGap a b < 2 * π :=
    putnam_1967_b1_angleGap_lt_self_of_ne hab
  have hc_lt : putnam_1967_b1_angleGap a c < 2 * π :=
    putnam_1967_b1_angleGap_lt_self_of_ne hac
  have hne : putnam_1967_b1_angleGap a b ≠ putnam_1967_b1_angleGap a c := by
    intro h
    exact hbc (putnam_1967_b1_angleGap_left_injective h)
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hadd := putnam_1967_b1_angleGap_add_of_lt hlt
    have hbc_lt : putnam_1967_b1_angleGap b c < π / 3 := by
      nlinarith [hadd, hb, hc_lt]
    rcases hgap with hgap | hgap
    · rw [hgap] at hbc_lt
      linarith
    · rw [hgap] at hbc_lt
      nlinarith [Real.pi_pos]
  · have hadd := putnam_1967_b1_angleGap_add_of_lt hgt
    have hcb_lt : putnam_1967_b1_angleGap c b < π / 3 := by
      nlinarith [hadd, hc, hb_lt]
    have hsum := putnam_1967_b1_angleGap_add_reverse_of_ne hbc
    rcases hgap with hgap | hgap
    · rw [hgap] at hsum
      nlinarith [hsum, hcb_lt, Real.pi_pos]
    · rw [hgap] at hsum
      nlinarith [hsum, hcb_lt, Real.pi_pos]

private lemma putnam_1967_b1_angleGap_lt_of_sbtw {a b c : Real.Angle}
    (h : sbtw a b c) :
    putnam_1967_b1_angleGap a b < putnam_1967_b1_angleGap a c := by
  induction a using Real.Angle.induction_on with
  | h x =>
  induction b using Real.Angle.induction_on with
  | h y =>
  induction c using Real.Angle.induction_on with
  | h z =>
    rw [putnam_1967_b1_angleGap_coe_coe, putnam_1967_b1_angleGap_coe_coe]
    have hbtw : btw (x : Real.Angle) (y : Real.Angle) (z : Real.Angle) :=
      btw_of_sbtw h
    change toIcoMod Real.two_pi_pos 0 (y - x) ≤
      toIocMod Real.two_pi_pos 0 (z - x) at hbtw
    have hyx_angle : (y : Real.Angle) ≠ (x : Real.Angle) := by
      intro hyx
      rw [hyx] at h
      exact (sbtw_irrefl_left (a := (x : Real.Angle)) (b := (z : Real.Angle))) h
    have hyz_angle : (y : Real.Angle) ≠ (z : Real.Angle) := by
      intro hyz
      rw [hyz] at h
      exact (sbtw_irrefl_right (a := (x : Real.Angle)) (b := (z : Real.Angle))) h
    have hnot_yx : ¬ (0 : ℝ) ≡ y - x [PMOD (2 * π)] := by
      intro hmod
      apply hyx_angle
      rw [Real.Angle.angle_eq_iff_two_pi_dvd_sub]
      have hmod' : y ≡ x [PMOD (2 * π)] := by
        have hmod0 : y - x ≡ 0 [PMOD (2 * π)] := hmod.symm
        exact (AddCommGroup.sub_modEq_zero).1 hmod0
      rcases (AddCommGroup.modEq_iff_eq_add_zsmul.mp hmod') with ⟨k, hk⟩
      use -k
      rw [hk]
      simp [zsmul_eq_mul]
      ring
    have hIco :
        toIcoMod Real.two_pi_pos 0 (y - x) =
          toIocMod Real.two_pi_pos 0 (y - x) :=
      (AddCommGroup.not_modEq_iff_toIcoMod_eq_toIocMod Real.two_pi_pos).1 hnot_yx
    rw [hIco] at hbtw
    refine lt_of_le_of_ne hbtw ?_
    intro heq
    apply hyz_angle
    rw [Real.Angle.angle_eq_iff_two_pi_dvd_sub]
    rcases (toIocMod_eq_toIocMod Real.two_pi_pos).1 heq with ⟨k, hk⟩
    use -k
    have hz : z = y + k • (2 * π : ℝ) := by linarith
    rw [hz]
    simp [zsmul_eq_mul]
    ring

private lemma putnam_1967_b1_vecGap_coe
    (o : Orientation ℝ Plane (Fin 2)) (x y : Plane) :
    ((putnam_1967_b1_vecGap o x y : ℝ) : Real.Angle) = o.oangle x y := by
  unfold putnam_1967_b1_vecGap
  change (QuotientAddGroup.equivIocMod Real.two_pi_pos 0).symm
      ((QuotientAddGroup.equivIocMod Real.two_pi_pos 0) (o.oangle x y)) =
    o.oangle x y
  exact (QuotientAddGroup.equivIocMod Real.two_pi_pos 0).symm_apply_apply (o.oangle x y)

private lemma putnam_1967_b1_vecGap_pos
    (o : Orientation ℝ Plane (Fin 2)) (x y : Plane) :
    0 < putnam_1967_b1_vecGap o x y := by
  exact (QuotientAddGroup.equivIocMod Real.two_pi_pos 0 (o.oangle x y)).2.1

private lemma putnam_1967_b1_vecGap_le_two_pi
    (o : Orientation ℝ Plane (Fin 2)) (x y : Plane) :
    putnam_1967_b1_vecGap o x y ≤ 2 * π := by
  simpa [putnam_1967_b1_vecGap, zero_add] using
    (QuotientAddGroup.equivIocMod Real.two_pi_pos 0 (o.oangle x y)).2.2

private lemma putnam_1967_b1_angleGap_eq_vecGap
    (o : Orientation ℝ Plane (Fin 2)) {u x y : Plane}
    (hu : u ≠ 0) (hx : x ≠ 0) (hy : y ≠ 0) :
    putnam_1967_b1_angleGap (o.oangle u x) (o.oangle u y) =
      putnam_1967_b1_vecGap o x y := by
  unfold putnam_1967_b1_angleGap putnam_1967_b1_vecGap
  rw [o.oangle_sub_left hu hx hy]

private lemma putnam_1967_b1_rotation_vecGap_eq_of_norm_eq
    (o : Orientation ℝ Plane (Fin 2)) {x y : Plane}
    (hxy : ‖x‖ = ‖y‖) :
    o.rotation (putnam_1967_b1_vecGap o x y : Real.Angle) x = y := by
  rw [putnam_1967_b1_vecGap_coe]
  exact (o.rotation_oangle_eq_iff_norm_eq x y).2 hxy

private lemma putnam_1967_b1_vecGap_eq_pi_div_three_of_rotation
    (o : Orientation ℝ Plane (Fin 2)) {x : Plane} (hx : x ≠ 0) :
    putnam_1967_b1_vecGap o x (o.rotation (π / 3 : ℝ) x) = π / 3 := by
  unfold putnam_1967_b1_vecGap
  have hangle : o.oangle x (o.rotation (π / 3 : ℝ) x) =
      ((π / 3 : ℝ) : Real.Angle) := by
    simpa using o.oangle_rotation_self_right hx ((π / 3 : ℝ) : Real.Angle)
  rw [hangle]
  change (QuotientAddGroup.equivIocMod Real.two_pi_pos 0
    (((π / 3 : ℝ) : Real.Angle))).1 = π / 3
  calc
    (QuotientAddGroup.equivIocMod Real.two_pi_pos 0 (((π / 3 : ℝ) : Real.Angle))).1 =
        toIocMod Real.two_pi_pos 0 (π / 3) := by
          exact congrArg Subtype.val
            (QuotientAddGroup.equivIocMod_coe (p := 2 * π)
              (hp := Real.two_pi_pos) 0 (π / 3))
    _ = π / 3 := by
      rw [toIocMod_eq_self]
      constructor <;> linarith [Real.pi_pos]

private lemma putnam_1967_b1_vecGap_eq_five_pi_div_three_of_rotation_neg
    (o : Orientation ℝ Plane (Fin 2)) {x : Plane} (hx : x ≠ 0) :
    putnam_1967_b1_vecGap o x (o.rotation (-π / 3 : ℝ) x) = 5 * π / 3 := by
  unfold putnam_1967_b1_vecGap
  have hangle : o.oangle x (o.rotation (-π / 3 : ℝ) x) =
      ((-π / 3 : ℝ) : Real.Angle) := by
    simpa using o.oangle_rotation_self_right hx ((-π / 3 : ℝ) : Real.Angle)
  rw [hangle]
  change (QuotientAddGroup.equivIocMod Real.two_pi_pos 0
    (((-π / 3 : ℝ) : Real.Angle))).1 = 5 * π / 3
  calc
    (QuotientAddGroup.equivIocMod Real.two_pi_pos 0 (((-π / 3 : ℝ) : Real.Angle))).1 =
        toIocMod Real.two_pi_pos 0 (-π / 3) := by
          exact congrArg Subtype.val
            (QuotientAddGroup.equivIocMod_coe (p := 2 * π)
              (hp := Real.two_pi_pos) 0 (-π / 3))
    _ = 5 * π / 3 := by
      rw [toIocMod_eq_iff]
      constructor
      · constructor <;> linarith [Real.pi_pos]
      · use -1
        simp
        ring

private lemma putnam_1967_b1_trig_det (a b : ℝ) :
    (Real.cos a - 1) * Real.sin b - Real.sin a * (Real.cos b - 1) =
      4 * Real.sin (a / 2) * Real.sin ((b - a) / 2) * Real.sin (b / 2) := by
  have h : (Real.cos (2 * (a / 2)) - 1) * Real.sin (2 * (b / 2)) -
        Real.sin (2 * (a / 2)) * (Real.cos (2 * (b / 2)) - 1) =
      4 * Real.sin (a / 2) * Real.sin (b / 2 - a / 2) * Real.sin (b / 2) := by
    rw [Real.sin_two_mul, Real.sin_two_mul, Real.cos_two_mul', Real.cos_two_mul',
      Real.sin_sub]
    rw [show Real.cos (a / 2) ^ 2 - Real.sin (a / 2) ^ 2 - 1 =
        -2 * Real.sin (a / 2) ^ 2 by
      nlinarith [Real.sin_sq_add_cos_sq (a / 2)]]
    rw [show Real.cos (b / 2) ^ 2 - Real.sin (b / 2) ^ 2 - 1 =
        -2 * Real.sin (b / 2) ^ 2 by
      nlinarith [Real.sin_sq_add_cos_sq (b / 2)]]
    ring
  ring_nf at h ⊢
  exact h

private lemma putnam_1967_b1_area_rot_formula
    (o : Orientation ℝ Plane (Fin 2)) (x : Plane) (a b : ℝ) :
    o.areaForm (o.rotation (a : Real.Angle) x - x) (o.rotation (b : Real.Angle) x - x) =
      ((Real.cos a - 1) * Real.sin b - Real.sin a * (Real.cos b - 1)) * ‖x‖ ^ 2 := by
  rw [Orientation.rotation_apply, Orientation.rotation_apply]
  simp only [Real.Angle.cos_coe, Real.Angle.sin_coe]
  simp [sub_eq_add_neg, add_comm, add_left_comm,
    Orientation.areaForm_apply_self, Orientation.areaForm_rightAngleRotation_right,
    Orientation.areaForm_rightAngleRotation_left, inner_add_right, inner_smul_right,
    inner_neg_right, Orientation.inner_rightAngleRotation_right]
  ring

private lemma putnam_1967_b1_area_rot_nonneg_of_le
    (o : Orientation ℝ Plane (Fin 2)) (x : Plane) {a b : ℝ}
    (ha0 : 0 ≤ a) (hab : a ≤ b) (hb2 : b ≤ 2 * π) :
    0 ≤ o.areaForm (o.rotation (a : Real.Angle) x - x)
      (o.rotation (b : Real.Angle) x - x) := by
  rw [putnam_1967_b1_area_rot_formula, putnam_1967_b1_trig_det]
  have hb0 : 0 ≤ b := ha0.trans hab
  have ha2 : a ≤ 2 * π := hab.trans hb2
  have hsina : 0 ≤ Real.sin (a / 2) := by
    apply Real.sin_nonneg_of_nonneg_of_le_pi <;> linarith
  have hsinba : 0 ≤ Real.sin ((b - a) / 2) := by
    apply Real.sin_nonneg_of_nonneg_of_le_pi <;> linarith
  have hsinb : 0 ≤ Real.sin (b / 2) := by
    apply Real.sin_nonneg_of_nonneg_of_le_pi <;> linarith
  positivity

private lemma putnam_1967_b1_centered_midpoint_vsub (X Y O : Plane) :
    midpoint ℝ X Y -ᵥ O = midpoint ℝ (X -ᵥ O : Plane) (Y -ᵥ O : Plane) := by
  have h := midpoint_vsub_midpoint (R := ℝ) (V := Plane) (P := Plane) X Y O O
  simpa [midpoint_self] using h

private lemma putnam_1967_b1_side_vector_of_quadratic
    (T : Plane ≃ₗᵢ[ℝ] Plane)
    (hTquad : ∀ v : Plane, T (T v) = T v - v)
    (a c e : Plane) :
    midpoint ℝ (T e) a -ᵥ midpoint ℝ (T a) c =
      T (midpoint ℝ (T c) e -ᵥ midpoint ℝ (T a) c) := by
  rw [midpoint_vsub_midpoint, midpoint_vsub_midpoint]
  simp [midpoint, AffineMap.lineMap_apply_module, map_sub, map_add, map_smul, hTquad]
  module

private lemma putnam_1967_b1_midpoint_dist_eq_of_quadratic_isometry
    (T : Plane ≃ₗᵢ[ℝ] Plane)
    (hTquad : ∀ v : Plane, T (T v) = T v - v)
    {O A B C D E F : Plane}
    (hB : B -ᵥ O = T (A -ᵥ O))
    (hD : D -ᵥ O = T (C -ᵥ O))
    (hF : F -ᵥ O = T (E -ᵥ O)) :
    dist (midpoint ℝ B C) (midpoint ℝ D E) =
      dist (midpoint ℝ F A) (midpoint ℝ B C) ∧
    dist (midpoint ℝ D E) (midpoint ℝ F A) =
      dist (midpoint ℝ B C) (midpoint ℝ D E) := by
  let P₀ : Plane := midpoint ℝ B C
  let Q₀ : Plane := midpoint ℝ D E
  let R₀ : Plane := midpoint ℝ F A
  let a : Plane := A -ᵥ O
  let c : Plane := C -ᵥ O
  let e : Plane := E -ᵥ O
  have hPcent : P₀ -ᵥ O = midpoint ℝ (T a) c := by
    change midpoint ℝ B C -ᵥ O = midpoint ℝ (T (A -ᵥ O)) (C -ᵥ O)
    rw [putnam_1967_b1_centered_midpoint_vsub, hB]
  have hQcent : Q₀ -ᵥ O = midpoint ℝ (T c) e := by
    change midpoint ℝ D E -ᵥ O = midpoint ℝ (T (C -ᵥ O)) (E -ᵥ O)
    rw [putnam_1967_b1_centered_midpoint_vsub, hD]
  have hRcent : R₀ -ᵥ O = midpoint ℝ (T e) a := by
    change midpoint ℝ F A -ᵥ O = midpoint ℝ (T (E -ᵥ O)) (A -ᵥ O)
    rw [putnam_1967_b1_centered_midpoint_vsub, hF]
  have hRP : R₀ -ᵥ P₀ = T (Q₀ -ᵥ P₀) := by
    rw [← vsub_sub_vsub_cancel_right R₀ P₀ O, hRcent, hPcent,
      ← vsub_sub_vsub_cancel_right Q₀ P₀ O, hQcent, hPcent]
    exact putnam_1967_b1_side_vector_of_quadratic T hTquad a c e
  have hPQ : P₀ -ᵥ Q₀ = T (R₀ -ᵥ Q₀) := by
    rw [← vsub_sub_vsub_cancel_right P₀ Q₀ O, hPcent, hQcent,
      ← vsub_sub_vsub_cancel_right R₀ Q₀ O, hRcent, hQcent]
    exact putnam_1967_b1_side_vector_of_quadratic T hTquad c e a
  constructor
  · dsimp [P₀, Q₀, R₀] at hRP ⊢
    rw [dist_comm (midpoint ℝ B C) (midpoint ℝ D E), dist_eq_norm_vsub,
      dist_eq_norm_vsub]
    change ‖midpoint ℝ D E - midpoint ℝ B C‖ =
      ‖midpoint ℝ F A - midpoint ℝ B C‖
    rw [hRP, LinearIsometryEquiv.norm_map]
  · dsimp [P₀, Q₀, R₀] at hPQ ⊢
    rw [dist_comm (midpoint ℝ D E) (midpoint ℝ F A), dist_eq_norm_vsub,
      dist_eq_norm_vsub]
    change ‖midpoint ℝ F A - midpoint ℝ D E‖ =
      ‖midpoint ℝ B C - midpoint ℝ D E‖
    rw [hPQ, LinearIsometryEquiv.norm_map]

private lemma putnam_1967_b1_convexHull_range_subset_closedBall
    {O : Plane} {r : ℝ} {L : ZMod 6 → Plane}
    (hO : ∀ i : ZMod 6, dist O (L i) = r) :
    convexHull ℝ {L k | k : ZMod 6} ⊆ Metric.closedBall O r := by
  refine convexHull_min ?_ (convex_closedBall O r)
  rintro x ⟨k, rfl⟩
  rw [Metric.mem_closedBall, _root_.dist_comm (L k) O, hO k]

private lemma putnam_1967_b1_circle_point_not_mem_interior_convexHull
    {O : Plane} {r : ℝ} {L : ZMod 6 → Plane}
    (hr : 0 < r) (hO : ∀ i : ZMod 6, dist O (L i) = r) (i : ZMod 6) :
    L i ∉ interior (convexHull ℝ {L k | k : ZMod 6}) := by
  intro hi
  have hi_ball :
      L i ∈ interior (Metric.closedBall O r) :=
    interior_mono (putnam_1967_b1_convexHull_range_subset_closedBall hO) hi
  rw [interior_closedBall _ hr.ne'] at hi_ball
  have hlt : dist (L i) O < r := Metric.mem_ball.1 hi_ball
  have heq : dist (L i) O = r := by rw [_root_.dist_comm (L i) O, hO i]
  linarith

private lemma putnam_1967_b1_circle_point_mem_extremePoints_convexHull
    {O : Plane} {r : ℝ} {L : ZMod 6 → Plane}
    (hr : 0 < r) (hO : ∀ i : ZMod 6, dist O (L i) = r) (i : ZMod 6) :
    L i ∈ (convexHull ℝ {L k | k : ZMod 6}).extremePoints ℝ := by
  rw [mem_extremePoints_iff_forall_segment]
  constructor
  · exact subset_convexHull ℝ _ ⟨i, rfl⟩
  intro x hx y hy hseg
  rw [← insert_endpoints_openSegment] at hseg
  rcases hseg with rfl | rfl | hopen
  · exact Or.inl rfl
  · exact Or.inr rfl
  · by_cases hxy : x = y
    · rw [hxy, openSegment_same] at hopen
      exact Or.inr (Set.mem_singleton_iff.1 hopen).symm
    exfalso
    have hxball : x ∈ Metric.closedBall O r :=
      putnam_1967_b1_convexHull_range_subset_closedBall hO hx
    have hyball : y ∈ Metric.closedBall O r :=
      putnam_1967_b1_convexHull_range_subset_closedBall hO hy
    have hint : L i ∈ interior (Metric.closedBall O r) :=
      (strictConvex_closedBall ℝ O r).openSegment_subset hxball hyball hxy hopen
    rw [interior_closedBall _ hr.ne'] at hint
    have hlt : dist (L i) O < r := Metric.mem_ball.1 hint
    have heq : dist (L i) O = r := by rw [_root_.dist_comm (L i) O, hO i]
    linarith

private lemma putnam_1967_b1_vertices_convexIndependent
    {O : Plane} {r : ℝ} {L : ZMod 6 → Plane}
    (hr : 0 < r) (hO : ∀ i : ZMod 6, dist O (L i) = r)
    (hLinj : Function.Injective L) :
    ConvexIndependent ℝ L := by
  rw [convexIndependent_iff_notMem_convexHull_diff]
  intro i s hi
  have hext := putnam_1967_b1_circle_point_mem_extremePoints_convexHull hr hO i
  rw [(convex_convexHull ℝ {L k | k : ZMod 6}).mem_extremePoints_iff_mem_diff_convexHull_diff]
    at hext
  have hsub :
      L '' (s \ {i}) ⊆
        (convexHull ℝ {L k | k : ZMod 6}) \ {L i} := by
    rintro x ⟨j, hj, rfl⟩
    exact ⟨subset_convexHull ℝ _ ⟨j, rfl⟩,
      fun h => hj.2 (Set.mem_singleton_iff.2 (hLinj (Set.mem_singleton_iff.1 h)))⟩
  exact hext.2 (convexHull_mono (𝕜 := ℝ) hsub hi)

private lemma putnam_1967_b1_not_mem_interior_convexHull_of_subset_halfspace
    {S : Set Plane} {a n x : Plane}
    (hn : n ≠ 0)
    (hsub : convexHull ℝ S ⊆ {y | ⟪n, y - a⟫ ≤ 0})
    (hx : ⟪n, x - a⟫ = 0) :
    x ∉ interior (convexHull ℝ S) := by
  intro hxint
  let f : Plane →ᵃ[ℝ] ℝ :=
    { toFun := fun y => ⟪n, y - a⟫
      linear := innerSL ℝ n
      map_vadd' := by
        intro p v
        simp [vadd_eq_add, sub_eq_add_neg, inner_add_right, add_comm, add_left_comm, add_assoc] }
  have hf_cont : Continuous f := by
    change Continuous fun y : Plane => ⟪n, y - a⟫
    fun_prop
  have hf_surj : Function.Surjective f := by
    intro t
    refine ⟨a + (t / ‖n‖ ^ 2) • n, ?_⟩
    simp [f, inner_add_right, sub_eq_add_neg, inner_smul_right]
    have hn_norm : ‖n‖ ^ 2 ≠ 0 := by
      exact pow_ne_zero 2 (norm_ne_zero_iff.mpr hn)
    field_simp [hn_norm]
  have hf_open : IsOpenMap f := AffineMap.isOpenMap f hf_cont hf_surj
  have hxhalf : x ∈ interior ({y | ⟪n, y - a⟫ ≤ 0} : Set Plane) :=
    interior_mono hsub hxint
  have hpre : ({y | ⟪n, y - a⟫ ≤ 0} : Set Plane) = f ⁻¹' (Set.Iic (0 : ℝ)) := by
    rfl
  have hxhalf' : x ∈ f ⁻¹' interior (Set.Iic (0 : ℝ)) := by
    rw [hf_open.preimage_interior_eq_interior_preimage hf_cont, ← hpre]
    exact hxhalf
  rw [interior_Iic] at hxhalf'
  simp [f, hx] at hxhalf'

private lemma putnam_1967_b1_segment_inter_interior_convexHull_eq_empty_of_halfspace
    {S : Set Plane} {a n X Y : Plane}
    (hn : n ≠ 0)
    (hsub : convexHull ℝ S ⊆ {z | ⟪n, z - a⟫ ≤ 0})
    (hseg : segment ℝ X Y ⊆ {z | ⟪n, z - a⟫ = 0}) :
    segment ℝ X Y ∩ interior (convexHull ℝ S) = ∅ := by
  rw [Set.eq_empty_iff_forall_notMem]
  rintro z ⟨hzseg, hzint⟩
  exact putnam_1967_b1_not_mem_interior_convexHull_of_subset_halfspace hn hsub
    (hseg hzseg) hzint

private lemma putnam_1967_b1_adjacent_of_segment_inter_interior_eq_empty
    {L : ZMod 6 → Plane} {i j : ZMod 6}
    (horder : ∀ i j : ZMod 6, i ≠ j →
      i + 1 = j ∨ i = j + 1 ∨
        segment ℝ (L i) (L j) ∩ interior (convexHull ℝ {L k | k : ZMod 6}) ≠ ∅)
    (hij : i ≠ j)
    (hempty : segment ℝ (L i) (L j) ∩
      interior (convexHull ℝ {L k | k : ZMod 6}) = ∅) :
    i + 1 = j ∨ i = j + 1 := by
  rcases horder i j hij with hsucc | hpred | hseg
  · exact Or.inl hsucc
  · exact Or.inr hpred
  · exact False.elim (hseg hempty)

private lemma putnam_1967_b1_index_adjacent_of_supporting_chord
    {L : ZMod 6 → Plane} {i j : ZMod 6} {a n : Plane}
    (horder : ∀ i j : ZMod 6, i ≠ j →
      i + 1 = j ∨ i = j + 1 ∨
        segment ℝ (L i) (L j) ∩ interior (convexHull ℝ {L k | k : ZMod 6}) ≠ ∅)
    (hij : i ≠ j)
    (hn : n ≠ 0)
    (hsub : convexHull ℝ {L k | k : ZMod 6} ⊆ {z | ⟪n, z - a⟫ ≤ 0})
    (hi : ⟪n, L i - a⟫ = 0)
    (hj : ⟪n, L j - a⟫ = 0) :
    i + 1 = j ∨ i = j + 1 := by
  let f : Plane →ᵃ[ℝ] ℝ :=
    { toFun := fun z => ⟪n, z - a⟫
      linear := innerSL ℝ n
      map_vadd' := by
        intro p v
        simp [vadd_eq_add, sub_eq_add_neg, inner_add_right, add_comm, add_left_comm, add_assoc] }
  have hline : Convex ℝ ({z : Plane | ⟪n, z - a⟫ = 0}) := by
    exact ((convex_singleton (𝕜 := ℝ) (0 : ℝ)).affine_preimage f)
  have hseg : segment ℝ (L i) (L j) ⊆ {z : Plane | ⟪n, z - a⟫ = 0} :=
    hline.segment_subset hi hj
  exact putnam_1967_b1_adjacent_of_segment_inter_interior_eq_empty horder hij
    (putnam_1967_b1_segment_inter_interior_convexHull_eq_empty_of_halfspace hn hsub hseg)

private lemma putnam_1967_b1_zmod6_pred_of_eq_add_one {i x : ZMod 6}
    (h : i = x + 1) : x = i - 1 := by
  calc
    x = (x + 1) - 1 := by abel
    _ = i - 1 := by rw [← h]

private lemma putnam_1967_b1_zmod6_neighbor_cycle_orientation
    (f : ZMod 6 → ZMod 6)
    (hfadj : ∀ i : ZMod 6, f i = i + 1 ∨ i = f i + 1)
    (hfinj : Function.Injective f)
    (hno2 : ∀ i : ZMod 6, f (f i) ≠ i) :
    (∀ i : ZMod 6, f i = i + 1) ∨ (∀ i : ZMod 6, i = f i + 1) := by
  rcases hfadj 0 with h0 | h0
  · have h0' : f 0 = (1 : ZMod 6) := by simpa using h0
    have h1' : f 1 = (2 : ZMod 6) := by
      rcases hfadj 1 with h | h
      · rw [h]; decide
      · have hf1 : f 1 = (0 : ZMod 6) := by
          calc
            f 1 = (1 : ZMod 6) - 1 := putnam_1967_b1_zmod6_pred_of_eq_add_one h
            _ = 0 := by norm_num
        exact False.elim ((hno2 0) (by rw [h0', hf1]))
    have h2' : f 2 = (3 : ZMod 6) := by
      rcases hfadj 2 with h | h
      · rw [h]; decide
      · have hf2 : f 2 = (1 : ZMod 6) := by
          calc
            f 2 = (2 : ZMod 6) - 1 := putnam_1967_b1_zmod6_pred_of_eq_add_one h
            _ = 1 := by norm_num
        have h02 : (0 : ZMod 6) = 2 := hfinj (by rw [h0', hf2])
        exact False.elim ((by decide : (0 : ZMod 6) ≠ 2) h02)
    have h3' : f 3 = (4 : ZMod 6) := by
      rcases hfadj 3 with h | h
      · rw [h]; decide
      · have hf3 : f 3 = (2 : ZMod 6) := by
          calc
            f 3 = (3 : ZMod 6) - 1 := putnam_1967_b1_zmod6_pred_of_eq_add_one h
            _ = 2 := by norm_num
        have h13 : (1 : ZMod 6) = 3 := hfinj (by rw [h1', hf3])
        exact False.elim ((by decide : (1 : ZMod 6) ≠ 3) h13)
    have h4' : f 4 = (5 : ZMod 6) := by
      rcases hfadj 4 with h | h
      · rw [h]; decide
      · have hf4 : f 4 = (3 : ZMod 6) := by
          calc
            f 4 = (4 : ZMod 6) - 1 := putnam_1967_b1_zmod6_pred_of_eq_add_one h
            _ = 3 := by norm_num
        have h24 : (2 : ZMod 6) = 4 := hfinj (by rw [h2', hf4])
        exact False.elim ((by decide : (2 : ZMod 6) ≠ 4) h24)
    have h5' : f 5 = (0 : ZMod 6) := by
      rcases hfadj 5 with h | h
      · rw [h]; decide
      · have hf5 : f 5 = (4 : ZMod 6) := by
          calc
            f 5 = (5 : ZMod 6) - 1 := putnam_1967_b1_zmod6_pred_of_eq_add_one h
            _ = 4 := by norm_num
        have h35 : (3 : ZMod 6) = 5 := hfinj (by rw [h3', hf5])
        exact False.elim ((by decide : (3 : ZMod 6) ≠ 5) h35)
    left
    intro i
    fin_cases i
    · change f (0 : ZMod 6) = (0 : ZMod 6) + 1
      rw [h0']; decide
    · change f (1 : ZMod 6) = (1 : ZMod 6) + 1
      rw [h1']; norm_num
    · change f (2 : ZMod 6) = (2 : ZMod 6) + 1
      rw [h2']; norm_num
    · change f (3 : ZMod 6) = (3 : ZMod 6) + 1
      rw [h3']; norm_num
    · change f (4 : ZMod 6) = (4 : ZMod 6) + 1
      rw [h4']; norm_num
    · change f (5 : ZMod 6) = (5 : ZMod 6) + 1
      rw [h5']; decide
  · have h0' : f 0 = (5 : ZMod 6) := by
      calc
        f 0 = (0 : ZMod 6) - 1 := putnam_1967_b1_zmod6_pred_of_eq_add_one h0
        _ = 5 := by decide
    have h5' : f 5 = (4 : ZMod 6) := by
      rcases hfadj 5 with h | h
      · have hf5 : f 5 = (0 : ZMod 6) := by rw [h]; decide
        exact False.elim ((hno2 0) (by rw [h0', hf5]))
      · calc
          f 5 = (5 : ZMod 6) - 1 := putnam_1967_b1_zmod6_pred_of_eq_add_one h
          _ = 4 := by norm_num
    have h4' : f 4 = (3 : ZMod 6) := by
      rcases hfadj 4 with h | h
      · have hf4 : f 4 = (5 : ZMod 6) := by rw [h]; decide
        have h04 : (0 : ZMod 6) = 4 := hfinj (by rw [h0', hf4])
        exact False.elim ((by decide : (0 : ZMod 6) ≠ 4) h04)
      · calc
          f 4 = (4 : ZMod 6) - 1 := putnam_1967_b1_zmod6_pred_of_eq_add_one h
          _ = 3 := by norm_num
    have h3' : f 3 = (2 : ZMod 6) := by
      rcases hfadj 3 with h | h
      · have hf3 : f 3 = (4 : ZMod 6) := by rw [h]; decide
        have h53 : (5 : ZMod 6) = 3 := hfinj (by rw [h5', hf3])
        exact False.elim ((by decide : (5 : ZMod 6) ≠ 3) h53)
      · calc
          f 3 = (3 : ZMod 6) - 1 := putnam_1967_b1_zmod6_pred_of_eq_add_one h
          _ = 2 := by norm_num
    have h2' : f 2 = (1 : ZMod 6) := by
      rcases hfadj 2 with h | h
      · have hf2 : f 2 = (3 : ZMod 6) := by rw [h]; decide
        have h42 : (4 : ZMod 6) = 2 := hfinj (by rw [h4', hf2])
        exact False.elim ((by decide : (4 : ZMod 6) ≠ 2) h42)
      · calc
          f 2 = (2 : ZMod 6) - 1 := putnam_1967_b1_zmod6_pred_of_eq_add_one h
          _ = 1 := by norm_num
    have h1' : f 1 = (0 : ZMod 6) := by
      rcases hfadj 1 with h | h
      · have hf1 : f 1 = (2 : ZMod 6) := by rw [h]; decide
        have h31 : (3 : ZMod 6) = 1 := hfinj (by rw [h3', hf1])
        exact False.elim ((by decide : (3 : ZMod 6) ≠ 1) h31)
      · calc
          f 1 = (1 : ZMod 6) - 1 := putnam_1967_b1_zmod6_pred_of_eq_add_one h
          _ = 0 := by norm_num
    right
    intro i
    fin_cases i
    · change (0 : ZMod 6) = f (0 : ZMod 6) + 1
      rw [h0']; decide
    · change (1 : ZMod 6) = f (1 : ZMod 6) + 1
      rw [h1']; decide
    · change (2 : ZMod 6) = f (2 : ZMod 6) + 1
      rw [h2']; norm_num
    · change (3 : ZMod 6) = f (3 : ZMod 6) + 1
      rw [h3']; norm_num
    · change (4 : ZMod 6) = f (4 : ZMod 6) + 1
      rw [h4']; norm_num
    · change (5 : ZMod 6) = f (5 : ZMod 6) + 1
      rw [h5']; norm_num

private lemma putnam_1967_b1_zmod6_neighbor_cycle_orientation_no2
    (f : ZMod 6 → ZMod 6)
    (hfadj : ∀ i : ZMod 6, f i = i + 1 ∨ i = f i + 1)
    (hno2 : ∀ i : ZMod 6, f (f i) ≠ i) :
    (∀ i : ZMod 6, f i = i + 1) ∨ (∀ i : ZMod 6, i = f i + 1) := by
  rcases hfadj 0 with h0 | h0
  · have h0' : f 0 = (1 : ZMod 6) := by simpa using h0
    have h1' : f 1 = (2 : ZMod 6) := by
      rcases hfadj 1 with h | h
      · rw [h]; decide
      · have hf1 : f 1 = (0 : ZMod 6) := by
          calc
            f 1 = (1 : ZMod 6) - 1 := putnam_1967_b1_zmod6_pred_of_eq_add_one h
            _ = 0 := by norm_num
        exact False.elim ((hno2 0) (by rw [h0', hf1]))
    have h2' : f 2 = (3 : ZMod 6) := by
      rcases hfadj 2 with h | h
      · rw [h]; decide
      · have hf2 : f 2 = (1 : ZMod 6) := by
          calc
            f 2 = (2 : ZMod 6) - 1 := putnam_1967_b1_zmod6_pred_of_eq_add_one h
            _ = 1 := by norm_num
        exact False.elim ((hno2 1) (by rw [h1', hf2]))
    have h3' : f 3 = (4 : ZMod 6) := by
      rcases hfadj 3 with h | h
      · rw [h]; decide
      · have hf3 : f 3 = (2 : ZMod 6) := by
          calc
            f 3 = (3 : ZMod 6) - 1 := putnam_1967_b1_zmod6_pred_of_eq_add_one h
            _ = 2 := by norm_num
        exact False.elim ((hno2 2) (by rw [h2', hf3]))
    have h4' : f 4 = (5 : ZMod 6) := by
      rcases hfadj 4 with h | h
      · rw [h]; decide
      · have hf4 : f 4 = (3 : ZMod 6) := by
          calc
            f 4 = (4 : ZMod 6) - 1 := putnam_1967_b1_zmod6_pred_of_eq_add_one h
            _ = 3 := by norm_num
        exact False.elim ((hno2 3) (by rw [h3', hf4]))
    have h5' : f 5 = (0 : ZMod 6) := by
      rcases hfadj 5 with h | h
      · rw [h]; decide
      · have hf5 : f 5 = (4 : ZMod 6) := by
          calc
            f 5 = (5 : ZMod 6) - 1 := putnam_1967_b1_zmod6_pred_of_eq_add_one h
            _ = 4 := by norm_num
        exact False.elim ((hno2 4) (by rw [h4', hf5]))
    left
    intro i
    fin_cases i
    · change f (0 : ZMod 6) = (0 : ZMod 6) + 1
      rw [h0']; decide
    · change f (1 : ZMod 6) = (1 : ZMod 6) + 1
      rw [h1']; norm_num
    · change f (2 : ZMod 6) = (2 : ZMod 6) + 1
      rw [h2']; norm_num
    · change f (3 : ZMod 6) = (3 : ZMod 6) + 1
      rw [h3']; norm_num
    · change f (4 : ZMod 6) = (4 : ZMod 6) + 1
      rw [h4']; norm_num
    · change f (5 : ZMod 6) = (5 : ZMod 6) + 1
      rw [h5']; decide
  · have h0' : f 0 = (5 : ZMod 6) := by
      calc
        f 0 = (0 : ZMod 6) - 1 := putnam_1967_b1_zmod6_pred_of_eq_add_one h0
        _ = 5 := by decide
    have h5' : f 5 = (4 : ZMod 6) := by
      rcases hfadj 5 with h | h
      · have hf5 : f 5 = (0 : ZMod 6) := by rw [h]; decide
        exact False.elim ((hno2 0) (by rw [h0', hf5]))
      · calc
          f 5 = (5 : ZMod 6) - 1 := putnam_1967_b1_zmod6_pred_of_eq_add_one h
          _ = 4 := by norm_num
    have h4' : f 4 = (3 : ZMod 6) := by
      rcases hfadj 4 with h | h
      · have hf4 : f 4 = (5 : ZMod 6) := by rw [h]; decide
        exact False.elim ((hno2 5) (by rw [h5', hf4]))
      · calc
          f 4 = (4 : ZMod 6) - 1 := putnam_1967_b1_zmod6_pred_of_eq_add_one h
          _ = 3 := by norm_num
    have h3' : f 3 = (2 : ZMod 6) := by
      rcases hfadj 3 with h | h
      · have hf3 : f 3 = (4 : ZMod 6) := by rw [h]; decide
        exact False.elim ((hno2 4) (by rw [h4', hf3]))
      · calc
          f 3 = (3 : ZMod 6) - 1 := putnam_1967_b1_zmod6_pred_of_eq_add_one h
          _ = 2 := by norm_num
    have h2' : f 2 = (1 : ZMod 6) := by
      rcases hfadj 2 with h | h
      · have hf2 : f 2 = (3 : ZMod 6) := by rw [h]; decide
        exact False.elim ((hno2 3) (by rw [h3', hf2]))
      · calc
          f 2 = (2 : ZMod 6) - 1 := putnam_1967_b1_zmod6_pred_of_eq_add_one h
          _ = 1 := by norm_num
    have h1' : f 1 = (0 : ZMod 6) := by
      rcases hfadj 1 with h | h
      · have hf1 : f 1 = (2 : ZMod 6) := by rw [h]; decide
        exact False.elim ((hno2 2) (by rw [h2', hf1]))
      · calc
          f 1 = (1 : ZMod 6) - 1 := putnam_1967_b1_zmod6_pred_of_eq_add_one h
          _ = 0 := by norm_num
    right
    intro i
    fin_cases i
    · change (0 : ZMod 6) = f (0 : ZMod 6) + 1
      rw [h0']; decide
    · change (1 : ZMod 6) = f (1 : ZMod 6) + 1
      rw [h1']; decide
    · change (2 : ZMod 6) = f (2 : ZMod 6) + 1
      rw [h2']; norm_num
    · change (3 : ZMod 6) = f (3 : ZMod 6) + 1
      rw [h3']; norm_num
    · change (4 : ZMod 6) = f (4 : ZMod 6) + 1
      rw [h4']; norm_num
    · change (5 : ZMod 6) = f (5 : ZMod 6) + 1
      rw [h5']; norm_num

private lemma putnam_1967_b1_zmod6_exists_third (i j : ZMod 6) :
    ∃ k : ZMod 6, k ≠ i ∧ k ≠ j := by
  revert i j
  decide

private lemma putnam_1967_b1_sbtw_of_btw_of_ne {α : Type*} [CircularOrder α]
    {a b c : α} (h : btw a b c) (hab : a ≠ b) (hbc : b ≠ c) (hca : c ≠ a) :
    sbtw a b c := by
  refine sbtw_of_btw_not_btw h ?_
  intro hrev
  rcases btw_antisymm h hrev with hEq | hEq | hEq
  · exact hab hEq
  · exact hbc hEq
  · exact hca hEq

private lemma putnam_1967_b1_no_two_cycle_of_successor_nobetween
    {θ : ZMod 6 → Real.Angle} (hθinj : Function.Injective θ)
    {f : ZMod 6 → ZMod 6}
    (hf_ne : ∀ i : ZMod 6, f i ≠ i)
    (hf_nobetween : ∀ i k : ZMod 6, k ≠ i → k ≠ f i →
      ¬ sbtw (θ i) (θ k) (θ (f i))) :
    ∀ i : ZMod 6, f (f i) ≠ i := by
  intro i hcycle
  obtain ⟨k, hki, hkj⟩ := putnam_1967_b1_zmod6_exists_third i (f i)
  have hθ_i_k : θ i ≠ θ k := fun h => hki (hθinj h.symm)
  have hθ_k_fi : θ k ≠ θ (f i) := fun h => hkj (hθinj h)
  have hθ_fi_i : θ (f i) ≠ θ i := fun h => (hf_ne i) (hθinj h)
  rcases btw_total (θ i) (θ k) (θ (f i)) with hbtw | hbtw
  · have hs : sbtw (θ i) (θ k) (θ (f i)) :=
      putnam_1967_b1_sbtw_of_btw_of_ne hbtw hθ_i_k hθ_k_fi hθ_fi_i
    exact (hf_nobetween i k hki hkj) hs
  · have hs0 : sbtw (θ (f i)) (θ k) (θ i) :=
      putnam_1967_b1_sbtw_of_btw_of_ne hbtw hθ_k_fi.symm hθ_i_k.symm hθ_fi_i.symm
    have hs : sbtw (θ (f i)) (θ k) (θ (f (f i))) := by
      simpa [hcycle] using hs0
    exact (hf_nobetween (f i) k hkj (by simpa [hcycle] using hki)) hs

set_option maxHeartbeats 800000 in
private lemma putnam_1967_b1_adjacent_vertices_ne
    {L : ZMod 6 → Plane} {r : ℝ}
    (hr : 0 < r)
    (hlens : dist (L 0) (L 1) = r ∧ dist (L 2) (L 3) = r ∧ dist (L 4) (L 5) = r)
    (hdist : L 1 ≠ L 2 ∧ L 3 ≠ L 4 ∧ L 5 ≠ L 0) :
    ∀ i j : ZMod 6, i ≠ j → i + 1 = j ∨ i = j + 1 → L i ≠ L j := by
  rcases hlens with ⟨h01, h23, h45⟩
  rcases hdist with ⟨h12, h34, h50⟩
  have h01ne : L 0 ≠ L 1 := by
    intro h
    have : (0 : ℝ) = r := by simpa [h] using h01
    linarith
  have h23ne : L 2 ≠ L 3 := by
    intro h
    have : (0 : ℝ) = r := by simpa [h] using h23
    linarith
  have h45ne : L 4 ≠ L 5 := by
    intro h
    have : (0 : ℝ) = r := by simpa [h] using h45
    linarith
  intro i j hij hadj
  rcases hadj with hsucc | hpred
  · subst j
    fin_cases i
    · change L 0 ≠ L 1
      exact h01ne
    · change L 1 ≠ L 2
      exact h12
    · change L 2 ≠ L 3
      exact h23ne
    · change L 3 ≠ L 4
      exact h34
    · change L 4 ≠ L 5
      exact h45ne
    · change L 5 ≠ L 0
      exact h50
  · subst i
    fin_cases j
    · change L 1 ≠ L 0
      exact h01ne.symm
    · change L 2 ≠ L 1
      exact h12.symm
    · change L 3 ≠ L 2
      exact h23ne.symm
    · change L 4 ≠ L 3
      exact h34.symm
    · change L 5 ≠ L 4
      exact h45ne.symm
    · change L 0 ≠ L 5
      exact h50.symm

private lemma putnam_1967_b1_vertices_injective
    {O : Plane} {r : ℝ} {L : ZMod 6 → Plane}
    (hr : 0 < r)
    (hO : ∀ i : ZMod 6, dist O (L i) = r)
    (horder : ∀ i j : ZMod 6, i ≠ j →
      i + 1 = j ∨ i = j + 1 ∨
        segment ℝ (L i) (L j) ∩ interior (convexHull ℝ {L k | k : ZMod 6}) ≠ ∅)
    (hlens : dist (L 0) (L 1) = r ∧ dist (L 2) (L 3) = r ∧ dist (L 4) (L 5) = r)
    (hdist : L 1 ≠ L 2 ∧ L 3 ≠ L 4 ∧ L 5 ≠ L 0) :
    Function.Injective L := by
  intro i j hij'
  by_contra hij
  have hij_ne : i ≠ j := hij
  by_cases hadj : i + 1 = j ∨ i = j + 1
  · exact putnam_1967_b1_adjacent_vertices_ne hr hlens hdist i j hij_ne hadj hij'
  · rcases horder i j hij_ne with hsucc | hpred | hseg
    · exact hadj (Or.inl hsucc)
    · exact hadj (Or.inr hpred)
    · have hseg_nonempty : (segment ℝ (L i) (L j) ∩
          interior (convexHull ℝ {L k | k : ZMod 6})).Nonempty :=
        Set.nonempty_iff_ne_empty.2 hseg
      rcases hseg_nonempty with ⟨x, hxseg, hxint⟩
      have hx_eq : x = L i := by
        simpa [hij'] using hxseg
      exact putnam_1967_b1_circle_point_not_mem_interior_convexHull hr hO i (hx_eq ▸ hxint)

private lemma putnam_1967_b1_norm_centered_eq
    {O : Plane} {r : ℝ} {L : ZMod 6 → Plane}
    (hO : ∀ i : ZMod 6, dist O (L i) = r) (i : ZMod 6) :
    ‖L i -ᵥ O‖ = r := by
  have hdist : dist (L i) O = r := by
    rw [_root_.dist_comm, hO i]
  simpa [dist_eq_norm_vsub] using hdist

private lemma putnam_1967_b1_index_adjacent_of_min_gap
    (o : Orientation ℝ Plane (Fin 2))
    {O : Plane} {r : ℝ} {L : ZMod 6 → Plane}
    (hO : ∀ i : ZMod 6, dist O (L i) = r)
    (horder : ∀ i j : ZMod 6, i ≠ j →
      i + 1 = j ∨ i = j + 1 ∨
        segment ℝ (L i) (L j) ∩ interior (convexHull ℝ {L k | k : ZMod 6}) ≠ ∅)
    (hLinj : Function.Injective L)
    {i j : ZMod 6}
    (hij : j ≠ i)
    (hmin : ∀ k : ZMod 6, k ≠ i →
      putnam_1967_b1_vecGap o (L i -ᵥ O) (L j -ᵥ O) ≤
        putnam_1967_b1_vecGap o (L i -ᵥ O) (L k -ᵥ O)) :
    i + 1 = j ∨ i = j + 1 := by
  let x : Plane := L i -ᵥ O
  let y : Plane := L j -ᵥ O
  let n : Plane := -o.rightAngleRotation (y - x)
  have hnorm : ∀ k : ZMod 6, ‖L k -ᵥ O‖ = r :=
    putnam_1967_b1_norm_centered_eq hO
  have hxy_norm : ‖x‖ = ‖y‖ := by
    change ‖L i -ᵥ O‖ = ‖L j -ᵥ O‖
    rw [hnorm i, hnorm j]
  have hyrot :
      o.rotation (putnam_1967_b1_vecGap o x y : Real.Angle) x = y :=
    putnam_1967_b1_rotation_vecGap_eq_of_norm_eq o hxy_norm
  have hn : n ≠ 0 := by
    intro hn0
    have hJ0 : o.rightAngleRotation (y - x) = 0 := by
      simpa [n] using congrArg Neg.neg hn0
    have hv0 : y - x = 0 := by
      apply norm_eq_zero.1
      rw [← LinearIsometryEquiv.norm_map o.rightAngleRotation, hJ0, norm_zero]
    have hLji : L j = L i := by
      simpa [x, y, sub_eq_zero] using hv0
    exact hij (hLinj hLji)
  have hsub_points : {L k | k : ZMod 6} ⊆ {z : Plane | ⟪n, z - L i⟫ ≤ 0} := by
    rintro z ⟨k, rfl⟩
    by_cases hki : k = i
    · subst k
      simp [n]
    · let zk : Plane := L k -ᵥ O
      have hxz_norm : ‖x‖ = ‖zk‖ := by
        change ‖L i -ᵥ O‖ = ‖L k -ᵥ O‖
        rw [hnorm i, hnorm k]
      have hzrot :
          o.rotation (putnam_1967_b1_vecGap o x zk : Real.Angle) x = zk :=
        putnam_1967_b1_rotation_vecGap_eq_of_norm_eq o hxz_norm
      have harea : 0 ≤ o.areaForm (y - x) (zk - x) := by
        rw [← hyrot, ← hzrot]
        exact putnam_1967_b1_area_rot_nonneg_of_le o x
          (putnam_1967_b1_vecGap_pos o x y).le
          (hmin k hki)
          (putnam_1967_b1_vecGap_le_two_pi o x zk)
      have hvki : L k - L i = zk - x := by
        dsimp [x, zk]
        simp
      calc
        ⟪n, L k - L i⟫ =
            -o.areaForm (y - x) (zk - x) := by
              rw [hvki]
              change ⟪-o.rightAngleRotation (y - x), zk - x⟫ =
                -o.areaForm (y - x) (zk - x)
              rw [inner_neg_left, Orientation.inner_rightAngleRotation_left]
        _ ≤ 0 := by linarith
  have hhalf_convex : Convex ℝ ({z : Plane | ⟪n, z - L i⟫ ≤ 0}) := by
    let f : Plane →ᵃ[ℝ] ℝ :=
      { toFun := fun z => ⟪n, z - L i⟫
        linear := innerSL ℝ n
        map_vadd' := by
          intro p v
          simp [vadd_eq_add, sub_eq_add_neg, inner_add_right, add_comm, add_left_comm,
            add_assoc] }
    exact ((convex_Iic (0 : ℝ)).affine_preimage f)
  have hsub : convexHull ℝ {L k | k : ZMod 6} ⊆ {z : Plane | ⟪n, z - L i⟫ ≤ 0} :=
    convexHull_min hsub_points hhalf_convex
  have hi : ⟪n, L i - L i⟫ = 0 := by simp
  have hj : ⟪n, L j - L i⟫ = 0 := by
    have hvji : L j - L i = y - x := by
      dsimp [x, y]
      simp
    calc
      ⟪n, L j - L i⟫ =
          -o.areaForm (y - x) (y - x) := by
            rw [hvji]
            change ⟪-o.rightAngleRotation (y - x), y - x⟫ =
              -o.areaForm (y - x) (y - x)
            rw [inner_neg_left, Orientation.inner_rightAngleRotation_left]
      _ = 0 := by rw [Orientation.areaForm_apply_self, neg_zero]
  exact putnam_1967_b1_index_adjacent_of_supporting_chord horder hij.symm hn hsub hi hj

set_option maxHeartbeats 2000000 in
/--
Let $\hexagon ABCDEF$ be a hexagon inscribed in a circle of radius $r$. If $AB = CD = EF = r$, prove that the midpoints of $\overline{BC}$, $\overline{DE}$, and $\overline{FA}$ form the vertices of an equilateral triangle.
-/
theorem putnam_1967_b1
(r : ℝ)
(L : ZMod 6 → (EuclideanSpace ℝ (Fin 2)))
(P Q R: EuclideanSpace ℝ (Fin 2))
(hP : P = midpoint ℝ (L 1) (L 2))
(hQ : Q = midpoint ℝ (L 3) (L 4))
(hR : R = midpoint ℝ (L 5) (L 0))
(hr : r > 0)
(hcyclic : ∃ (O : EuclideanSpace ℝ (Fin 2)), ∀ i : ZMod 6, dist O (L i) = r)
(horder : ∀ i j : ZMod 6, i ≠ j → i + 1 = j ∨ i = j + 1 ∨ segment ℝ (L i) (L j) ∩ interior (convexHull ℝ {L k | k : ZMod 6}) ≠ ∅)
(hlens : dist (L 0) (L 1) = r ∧ dist (L 2) (L 3) = r ∧ dist (L 4) (L 5) = r)
(hdist : L 1 ≠ L 2 ∧ L 3 ≠ L 4 ∧ L 5 ≠ L 0)
: dist P Q = dist R P ∧ dist Q R = dist P Q :=
by
  classical
  rcases hcyclic with ⟨O, hO⟩
  have hLinj : Function.Injective L :=
    putnam_1967_b1_vertices_injective hr hO horder hlens hdist
  have hLconvexIndependent : ConvexIndependent ℝ L :=
    putnam_1967_b1_vertices_convexIndependent hr hO hLinj
  let o : Orientation ℝ Plane (Fin 2) :=
    (Orientation.map (Fin 2) (EuclideanSpace.equiv (Fin 2) ℝ).symm)
      (Pi.basisFun ℝ (Fin 2)).orientation
  rcases hlens with ⟨h01, h23, h45⟩
  have h01sign :
      L 1 -ᵥ O = o.rotation (π / 3 : ℝ) (L 0 -ᵥ O) ∨
      L 1 -ᵥ O = o.rotation (-π / 3 : ℝ) (L 0 -ᵥ O) :=
    putnam_1967_b1_signed_rotation_of_radius_chord o hr (hO 0) (hO 1) h01
  have h23sign :
      L 3 -ᵥ O = o.rotation (π / 3 : ℝ) (L 2 -ᵥ O) ∨
      L 3 -ᵥ O = o.rotation (-π / 3 : ℝ) (L 2 -ᵥ O) :=
    putnam_1967_b1_signed_rotation_of_radius_chord o hr (hO 2) (hO 3) h23
  have h45sign :
      L 5 -ᵥ O = o.rotation (π / 3 : ℝ) (L 4 -ᵥ O) ∨
      L 5 -ᵥ O = o.rotation (-π / 3 : ℝ) (L 4 -ᵥ O) :=
    putnam_1967_b1_signed_rotation_of_radius_chord o hr (hO 4) (hO 5) h45
  have hTquad :
      ∀ v : Plane, o.rotation (π / 3 : ℝ) (o.rotation (π / 3 : ℝ) v) =
        o.rotation (π / 3 : ℝ) v - v :=
    putnam_1967_b1_rotation_pi_div_three_quadratic o
  have hTnegquad :
      ∀ v : Plane, o.rotation (-π / 3 : ℝ) (o.rotation (-π / 3 : ℝ) v) =
        o.rotation (-π / 3 : ℝ) v - v :=
    putnam_1967_b1_rotation_neg_pi_div_three_quadratic o
  have hfinish_pos
      (hB : L 1 -ᵥ O = o.rotation (π / 3 : ℝ) (L 0 -ᵥ O))
      (hD : L 3 -ᵥ O = o.rotation (π / 3 : ℝ) (L 2 -ᵥ O))
      (hF : L 5 -ᵥ O = o.rotation (π / 3 : ℝ) (L 4 -ᵥ O)) :
      dist P Q = dist R P ∧ dist Q R = dist P Q := by
    subst P
    subst Q
    subst R
    exact putnam_1967_b1_midpoint_dist_eq_of_quadratic_isometry
      (o.rotation (π / 3 : ℝ)) hTquad hB hD hF
  have hfinish_neg
      (hB : L 1 -ᵥ O = o.rotation (-π / 3 : ℝ) (L 0 -ᵥ O))
      (hD : L 3 -ᵥ O = o.rotation (-π / 3 : ℝ) (L 2 -ᵥ O))
      (hF : L 5 -ᵥ O = o.rotation (-π / 3 : ℝ) (L 4 -ᵥ O)) :
      dist P Q = dist R P ∧ dist Q R = dist P Q := by
    subst P
    subst Q
    subst R
    exact putnam_1967_b1_midpoint_dist_eq_of_quadratic_isometry
      (o.rotation (-π / 3 : ℝ)) hTnegquad hB hD hF
  have hcommon :
      (L 1 -ᵥ O = o.rotation (π / 3 : ℝ) (L 0 -ᵥ O) ∧
        L 3 -ᵥ O = o.rotation (π / 3 : ℝ) (L 2 -ᵥ O) ∧
        L 5 -ᵥ O = o.rotation (π / 3 : ℝ) (L 4 -ᵥ O)) ∨
      (L 1 -ᵥ O = o.rotation (-π / 3 : ℝ) (L 0 -ᵥ O) ∧
        L 3 -ᵥ O = o.rotation (-π / 3 : ℝ) (L 2 -ᵥ O) ∧
        L 5 -ᵥ O = o.rotation (-π / 3 : ℝ) (L 4 -ᵥ O)) := by
    let x₀ : Plane := L 0 -ᵥ O
    have hnorm : ∀ i : ZMod 6, ‖L i -ᵥ O‖ = r :=
      putnam_1967_b1_norm_centered_eq hO
    have hcenter_ne : ∀ i : ZMod 6, L i -ᵥ O ≠ 0 := by
      intro i
      exact norm_ne_zero_iff.1 (by rw [hnorm i]; exact hr.ne')
    have hx₀_ne : x₀ ≠ 0 := by
      dsimp [x₀]
      exact hcenter_ne 0
    let θ : ZMod 6 → Real.Angle := fun i => o.oangle x₀ (L i -ᵥ O)
    have hθ_gap_eq : ∀ i j : ZMod 6,
        putnam_1967_b1_angleGap (θ i) (θ j) =
          putnam_1967_b1_vecGap o (L i -ᵥ O) (L j -ᵥ O) := by
      intro i j
      dsimp [θ]
      exact putnam_1967_b1_angleGap_eq_vecGap o hx₀_ne (hcenter_ne i) (hcenter_ne j)
    have hθinj : Function.Injective θ := by
      intro i j hijθ
      have hi_rot : o.rotation (θ i) x₀ = L i -ᵥ O := by
        dsimp [θ, x₀]
        exact (o.rotation_oangle_eq_iff_norm_eq (L 0 -ᵥ O) (L i -ᵥ O)).2
          (by rw [hnorm 0, hnorm i])
      have hj_rot : o.rotation (θ j) x₀ = L j -ᵥ O := by
        dsimp [θ, x₀]
        exact (o.rotation_oangle_eq_iff_norm_eq (L 0 -ᵥ O) (L j -ᵥ O)).2
          (by rw [hnorm 0, hnorm j])
      have hvec : L i -ᵥ O = L j -ᵥ O := by
        rw [← hi_rot, ← hj_rot, hijθ]
      have hpoint : L i = L j := by
        simpa using congrArg (fun v : Plane => v +ᵥ O) hvec
      exact hLinj hpoint
    have hθne : ∀ {i j : ZMod 6}, i ≠ j → θ i ≠ θ j := by
      intro i j hij hθ
      exact hij (hθinj hθ)
    let gapIdx : ZMod 6 → ZMod 6 → ℝ :=
      fun i j => putnam_1967_b1_angleGap (θ i) (θ j)
    let cand : ZMod 6 → Finset (ZMod 6) := fun i => Finset.univ.erase i
    have hsucc_ne : ∀ i : ZMod 6, i + 1 ≠ i := by
      intro i h
      have h0 : (1 : ZMod 6) = 0 := by
        calc
          (1 : ZMod 6) = i + 1 - i := by abel
          _ = 0 := by rw [h]; abel
      exact (by decide : (1 : ZMod 6) ≠ 0) h0
    have hcand : ∀ i : ZMod 6, (cand i).Nonempty := by
      intro i
      refine ⟨i + 1, ?_⟩
      simp [cand, hsucc_ne i]
    let spec : ∀ i : ZMod 6, ∃ x ∈ cand i, ∀ y ∈ cand i, gapIdx i x ≤ gapIdx i y :=
      fun i => Finset.exists_min_image (cand i) (gapIdx i) (hcand i)
    let f : ZMod 6 → ZMod 6 := fun i => Classical.choose (spec i)
    have hf_mem : ∀ i : ZMod 6, f i ∈ cand i :=
      fun i => (Classical.choose_spec (spec i)).1
    have hf_ne : ∀ i : ZMod 6, f i ≠ i := by
      intro i
      have hm := hf_mem i
      simpa [cand] using hm
    have hf_min_angle : ∀ i k : ZMod 6, k ≠ i → gapIdx i (f i) ≤ gapIdx i k := by
      intro i k hki
      exact (Classical.choose_spec (spec i)).2 k (by simp [cand, hki])
    have hf_nobetween : ∀ i k : ZMod 6, k ≠ i → k ≠ f i →
        ¬ sbtw (θ i) (θ k) (θ (f i)) := by
      intro i k hki hkf hs
      have hlt := putnam_1967_b1_angleGap_lt_of_sbtw hs
      have hle := hf_min_angle i k hki
      exact not_lt_of_ge hle hlt
    have hno2 : ∀ i : ZMod 6, f (f i) ≠ i :=
      putnam_1967_b1_no_two_cycle_of_successor_nobetween hθinj hf_ne hf_nobetween
    have hfadj : ∀ i : ZMod 6, f i = i + 1 ∨ i = f i + 1 := by
      intro i
      have hmin_vec : ∀ k : ZMod 6, k ≠ i →
          putnam_1967_b1_vecGap o (L i -ᵥ O) (L (f i) -ᵥ O) ≤
            putnam_1967_b1_vecGap o (L i -ᵥ O) (L k -ᵥ O) := by
        intro k hki
        rw [← hθ_gap_eq i (f i), ← hθ_gap_eq i k]
        exact hf_min_angle i k hki
      rcases putnam_1967_b1_index_adjacent_of_min_gap o hO horder hLinj (hf_ne i)
          hmin_vec with hsucc | hpred
      · exact Or.inl hsucc.symm
      · exact Or.inr hpred
    have hgap01 : putnam_1967_b1_angleGap (θ 0) (θ 1) = π / 3 ∨
        putnam_1967_b1_angleGap (θ 0) (θ 1) = 5 * π / 3 := by
      rw [hθ_gap_eq]
      rcases h01sign with hpos | hneg
      · left
        rw [hpos]
        exact putnam_1967_b1_vecGap_eq_pi_div_three_of_rotation o (hcenter_ne 0)
      · right
        rw [hneg]
        exact putnam_1967_b1_vecGap_eq_five_pi_div_three_of_rotation_neg o (hcenter_ne 0)
    have hgap23 : putnam_1967_b1_angleGap (θ 2) (θ 3) = π / 3 ∨
        putnam_1967_b1_angleGap (θ 2) (θ 3) = 5 * π / 3 := by
      rw [hθ_gap_eq]
      rcases h23sign with hpos | hneg
      · left
        rw [hpos]
        exact putnam_1967_b1_vecGap_eq_pi_div_three_of_rotation o (hcenter_ne 2)
      · right
        rw [hneg]
        exact putnam_1967_b1_vecGap_eq_five_pi_div_three_of_rotation_neg o (hcenter_ne 2)
    have hgap45 : putnam_1967_b1_angleGap (θ 4) (θ 5) = π / 3 ∨
        putnam_1967_b1_angleGap (θ 4) (θ 5) = 5 * π / 3 := by
      rw [hθ_gap_eq]
      rcases h45sign with hpos | hneg
      · left
        rw [hpos]
        exact putnam_1967_b1_vecGap_eq_pi_div_three_of_rotation o (hcenter_ne 4)
      · right
        rw [hneg]
        exact putnam_1967_b1_vecGap_eq_five_pi_div_three_of_rotation_neg o (hcenter_ne 4)
    rcases putnam_1967_b1_zmod6_neighbor_cycle_orientation_no2 f hfadj hno2 with hforw | hback
    · have hB : L 1 -ᵥ O = o.rotation (π / 3 : ℝ) (L 0 -ᵥ O) := by
        rcases h01sign with hpos | hneg
        · exact hpos
        · exfalso
          have hf0 : f 0 = (1 : ZMod 6) := by simpa using hforw 0
          have h01long : putnam_1967_b1_angleGap (θ 0) (θ 1) = 5 * π / 3 := by
            rw [hθ_gap_eq]
            rw [hneg]
            exact putnam_1967_b1_vecGap_eq_five_pi_div_three_of_rotation_neg o (hcenter_ne 0)
          have h02large : 5 * π / 3 ≤ putnam_1967_b1_angleGap (θ 0) (θ 2) := by
            have hmin := hf_min_angle 0 2 (by decide : (2 : ZMod 6) ≠ 0)
            rw [hf0] at hmin
            change putnam_1967_b1_angleGap (θ 0) (θ 1) ≤
              putnam_1967_b1_angleGap (θ 0) (θ 2) at hmin
            rw [h01long] at hmin
            simpa using hmin
          have h03large : 5 * π / 3 ≤ putnam_1967_b1_angleGap (θ 0) (θ 3) := by
            have hmin := hf_min_angle 0 3 (by decide : (3 : ZMod 6) ≠ 0)
            rw [hf0] at hmin
            change putnam_1967_b1_angleGap (θ 0) (θ 1) ≤
              putnam_1967_b1_angleGap (θ 0) (θ 3) at hmin
            rw [h01long] at hmin
            simpa using hmin
          exact putnam_1967_b1_not_radius_gap_of_two_large_base_gaps
            (hθne (by decide : (0 : ZMod 6) ≠ 2))
            (hθne (by decide : (0 : ZMod 6) ≠ 3))
            (hθne (by decide : (2 : ZMod 6) ≠ 3))
            h02large h03large hgap23
      have hD : L 3 -ᵥ O = o.rotation (π / 3 : ℝ) (L 2 -ᵥ O) := by
        rcases h23sign with hpos | hneg
        · exact hpos
        · exfalso
          have hf2 : f 2 = (3 : ZMod 6) := by
            change f (2 : ZMod 6) = (2 : ZMod 6) + 1
            exact hforw 2
          have h23long : putnam_1967_b1_angleGap (θ 2) (θ 3) = 5 * π / 3 := by
            rw [hθ_gap_eq]
            rw [hneg]
            exact putnam_1967_b1_vecGap_eq_five_pi_div_three_of_rotation_neg o (hcenter_ne 2)
          have h24large : 5 * π / 3 ≤ putnam_1967_b1_angleGap (θ 2) (θ 4) := by
            have hmin := hf_min_angle 2 4 (by decide : (4 : ZMod 6) ≠ 2)
            rw [hf2] at hmin
            change putnam_1967_b1_angleGap (θ 2) (θ 3) ≤
              putnam_1967_b1_angleGap (θ 2) (θ 4) at hmin
            rw [h23long] at hmin
            simpa using hmin
          have h25large : 5 * π / 3 ≤ putnam_1967_b1_angleGap (θ 2) (θ 5) := by
            have hmin := hf_min_angle 2 5 (by decide : (5 : ZMod 6) ≠ 2)
            rw [hf2] at hmin
            change putnam_1967_b1_angleGap (θ 2) (θ 3) ≤
              putnam_1967_b1_angleGap (θ 2) (θ 5) at hmin
            rw [h23long] at hmin
            simpa using hmin
          exact putnam_1967_b1_not_radius_gap_of_two_large_base_gaps
            (hθne (by decide : (2 : ZMod 6) ≠ 4))
            (hθne (by decide : (2 : ZMod 6) ≠ 5))
            (hθne (by decide : (4 : ZMod 6) ≠ 5))
            h24large h25large hgap45
      have hF : L 5 -ᵥ O = o.rotation (π / 3 : ℝ) (L 4 -ᵥ O) := by
        rcases h45sign with hpos | hneg
        · exact hpos
        · exfalso
          have hf4 : f 4 = (5 : ZMod 6) := by
            change f (4 : ZMod 6) = (4 : ZMod 6) + 1
            exact hforw 4
          have h45long : putnam_1967_b1_angleGap (θ 4) (θ 5) = 5 * π / 3 := by
            rw [hθ_gap_eq]
            rw [hneg]
            exact putnam_1967_b1_vecGap_eq_five_pi_div_three_of_rotation_neg o (hcenter_ne 4)
          have h40large : 5 * π / 3 ≤ putnam_1967_b1_angleGap (θ 4) (θ 0) := by
            have hmin := hf_min_angle 4 0 (by decide : (0 : ZMod 6) ≠ 4)
            rw [hf4] at hmin
            change putnam_1967_b1_angleGap (θ 4) (θ 5) ≤
              putnam_1967_b1_angleGap (θ 4) (θ 0) at hmin
            rw [h45long] at hmin
            simpa using hmin
          have h41large : 5 * π / 3 ≤ putnam_1967_b1_angleGap (θ 4) (θ 1) := by
            have hmin := hf_min_angle 4 1 (by decide : (1 : ZMod 6) ≠ 4)
            rw [hf4] at hmin
            change putnam_1967_b1_angleGap (θ 4) (θ 5) ≤
              putnam_1967_b1_angleGap (θ 4) (θ 1) at hmin
            rw [h45long] at hmin
            simpa using hmin
          exact putnam_1967_b1_not_radius_gap_of_two_large_base_gaps
            (hθne (by decide : (4 : ZMod 6) ≠ 0))
            (hθne (by decide : (4 : ZMod 6) ≠ 1))
            (hθne (by decide : (0 : ZMod 6) ≠ 1))
            h40large h41large hgap01
      exact Or.inl ⟨hB, hD, hF⟩
    · have hB : L 1 -ᵥ O = o.rotation (-π / 3 : ℝ) (L 0 -ᵥ O) := by
        rcases h01sign with hpos | hneg
        · exfalso
          have hf1 : f 1 = (0 : ZMod 6) := by
            calc
              f 1 = (1 : ZMod 6) - 1 := putnam_1967_b1_zmod6_pred_of_eq_add_one (hback 1)
              _ = 0 := by norm_num
          have h01short : putnam_1967_b1_angleGap (θ 0) (θ 1) = π / 3 := by
            rw [hθ_gap_eq]
            rw [hpos]
            exact putnam_1967_b1_vecGap_eq_pi_div_three_of_rotation o (hcenter_ne 0)
          have h10long : putnam_1967_b1_angleGap (θ 1) (θ 0) = 5 * π / 3 := by
            have hsum := putnam_1967_b1_angleGap_add_reverse_of_ne
              (hθne (by decide : (1 : ZMod 6) ≠ 0))
            rw [h01short] at hsum
            nlinarith
          have h12large : 5 * π / 3 ≤ putnam_1967_b1_angleGap (θ 1) (θ 2) := by
            have hmin := hf_min_angle 1 2 (by decide : (2 : ZMod 6) ≠ 1)
            rw [hf1] at hmin
            change putnam_1967_b1_angleGap (θ 1) (θ 0) ≤
              putnam_1967_b1_angleGap (θ 1) (θ 2) at hmin
            rw [h10long] at hmin
            simpa using hmin
          have h13large : 5 * π / 3 ≤ putnam_1967_b1_angleGap (θ 1) (θ 3) := by
            have hmin := hf_min_angle 1 3 (by decide : (3 : ZMod 6) ≠ 1)
            rw [hf1] at hmin
            change putnam_1967_b1_angleGap (θ 1) (θ 0) ≤
              putnam_1967_b1_angleGap (θ 1) (θ 3) at hmin
            rw [h10long] at hmin
            simpa using hmin
          exact putnam_1967_b1_not_radius_gap_of_two_large_base_gaps
            (hθne (by decide : (1 : ZMod 6) ≠ 2))
            (hθne (by decide : (1 : ZMod 6) ≠ 3))
            (hθne (by decide : (2 : ZMod 6) ≠ 3))
            h12large h13large hgap23
        · exact hneg
      have hD : L 3 -ᵥ O = o.rotation (-π / 3 : ℝ) (L 2 -ᵥ O) := by
        rcases h23sign with hpos | hneg
        · exfalso
          have hf3 : f 3 = (2 : ZMod 6) := by
            calc
              f 3 = (3 : ZMod 6) - 1 := putnam_1967_b1_zmod6_pred_of_eq_add_one (hback 3)
              _ = 2 := by norm_num
          have h23short : putnam_1967_b1_angleGap (θ 2) (θ 3) = π / 3 := by
            rw [hθ_gap_eq]
            rw [hpos]
            exact putnam_1967_b1_vecGap_eq_pi_div_three_of_rotation o (hcenter_ne 2)
          have h32long : putnam_1967_b1_angleGap (θ 3) (θ 2) = 5 * π / 3 := by
            have hsum := putnam_1967_b1_angleGap_add_reverse_of_ne
              (hθne (by decide : (3 : ZMod 6) ≠ 2))
            rw [h23short] at hsum
            nlinarith
          have h34large : 5 * π / 3 ≤ putnam_1967_b1_angleGap (θ 3) (θ 4) := by
            have hmin := hf_min_angle 3 4 (by decide : (4 : ZMod 6) ≠ 3)
            rw [hf3] at hmin
            change putnam_1967_b1_angleGap (θ 3) (θ 2) ≤
              putnam_1967_b1_angleGap (θ 3) (θ 4) at hmin
            rw [h32long] at hmin
            simpa using hmin
          have h35large : 5 * π / 3 ≤ putnam_1967_b1_angleGap (θ 3) (θ 5) := by
            have hmin := hf_min_angle 3 5 (by decide : (5 : ZMod 6) ≠ 3)
            rw [hf3] at hmin
            change putnam_1967_b1_angleGap (θ 3) (θ 2) ≤
              putnam_1967_b1_angleGap (θ 3) (θ 5) at hmin
            rw [h32long] at hmin
            simpa using hmin
          exact putnam_1967_b1_not_radius_gap_of_two_large_base_gaps
            (hθne (by decide : (3 : ZMod 6) ≠ 4))
            (hθne (by decide : (3 : ZMod 6) ≠ 5))
            (hθne (by decide : (4 : ZMod 6) ≠ 5))
            h34large h35large hgap45
        · exact hneg
      have hF : L 5 -ᵥ O = o.rotation (-π / 3 : ℝ) (L 4 -ᵥ O) := by
        rcases h45sign with hpos | hneg
        · exfalso
          have hf5 : f 5 = (4 : ZMod 6) := by
            calc
              f 5 = (5 : ZMod 6) - 1 := putnam_1967_b1_zmod6_pred_of_eq_add_one (hback 5)
              _ = 4 := by norm_num
          have h45short : putnam_1967_b1_angleGap (θ 4) (θ 5) = π / 3 := by
            rw [hθ_gap_eq]
            rw [hpos]
            exact putnam_1967_b1_vecGap_eq_pi_div_three_of_rotation o (hcenter_ne 4)
          have h54long : putnam_1967_b1_angleGap (θ 5) (θ 4) = 5 * π / 3 := by
            have hsum := putnam_1967_b1_angleGap_add_reverse_of_ne
              (hθne (by decide : (5 : ZMod 6) ≠ 4))
            rw [h45short] at hsum
            nlinarith
          have h50large : 5 * π / 3 ≤ putnam_1967_b1_angleGap (θ 5) (θ 0) := by
            have hmin := hf_min_angle 5 0 (by decide : (0 : ZMod 6) ≠ 5)
            rw [hf5] at hmin
            change putnam_1967_b1_angleGap (θ 5) (θ 4) ≤
              putnam_1967_b1_angleGap (θ 5) (θ 0) at hmin
            rw [h54long] at hmin
            simpa using hmin
          have h51large : 5 * π / 3 ≤ putnam_1967_b1_angleGap (θ 5) (θ 1) := by
            have hmin := hf_min_angle 5 1 (by decide : (1 : ZMod 6) ≠ 5)
            rw [hf5] at hmin
            change putnam_1967_b1_angleGap (θ 5) (θ 4) ≤
              putnam_1967_b1_angleGap (θ 5) (θ 1) at hmin
            rw [h54long] at hmin
            simpa using hmin
          exact putnam_1967_b1_not_radius_gap_of_two_large_base_gaps
            (hθne (by decide : (5 : ZMod 6) ≠ 0))
            (hθne (by decide : (5 : ZMod 6) ≠ 1))
            (hθne (by decide : (0 : ZMod 6) ≠ 1))
            h50large h51large hgap01
        · exact hneg
      exact Or.inr ⟨hB, hD, hF⟩
  rcases hcommon with ⟨hB, hD, hF⟩ | ⟨hB, hD, hF⟩
  · exact hfinish_pos hB hD hF
  · exact hfinish_neg hB hD hF
