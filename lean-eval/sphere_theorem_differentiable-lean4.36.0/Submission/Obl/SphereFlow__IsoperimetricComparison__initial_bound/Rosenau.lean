import Mathlib

/-!
# The squared Rosenau isoperimetric profile

The profile is normalized by `(4 * pi)^2` and squared. In this form its
parabolic equation is polynomial in the profile and its spatial derivatives.
-/

open Set

namespace Submission.Obl.SphereFlow__IsoperimetricComparison__initial_bound

/-- The normalized squared Rosenau profile at parameter `z > 0`. -/
noncomputable def rosenauProfile (z x : ℝ) : ℝ :=
  (Real.cosh z - Real.cosh ((1 - 2 * x) * z)) / (2 * z * Real.sinh z)

lemma rosenauProfile_zero (z : ℝ) : rosenauProfile z 0 = 0 := by
  simp [rosenauProfile]

lemma rosenauProfile_one (z : ℝ) : rosenauProfile z 1 = 0 := by
  norm_num [rosenauProfile]

lemma rosenauProfile_symm (z x : ℝ) : rosenauProfile z (1 - x) = rosenauProfile z x := by
  unfold rosenauProfile
  rw [show (1 - 2 * (1 - x)) * z = -((1 - 2 * x) * z) by ring, Real.cosh_neg]

lemma rosenauProfile_pos {z x : ℝ} (hz : 0 < z) (hx : x ∈ Ioo (0 : ℝ) 1) :
    0 < rosenauProfile z x := by
  apply div_pos _ (mul_pos (mul_pos (by norm_num) hz) (Real.sinh_pos_iff.mpr hz))
  apply sub_pos.mpr
  apply Real.cosh_lt_cosh.mpr
  rw [abs_of_pos hz, abs_mul]
  have ha : |1 - 2 * x| < 1 := abs_lt.mpr ⟨by linarith [hx.2], by linarith [hx.1]⟩
  simpa [abs_of_pos hz] using mul_lt_mul_of_pos_right ha hz

lemma rosenauProfile_hasDerivAt (z : ℝ) (hz : 0 < z) (x : ℝ) :
    HasDerivAt (rosenauProfile z)
      (Real.sinh ((1 - 2 * x) * z) / Real.sinh z) x := by
  have hlin : HasDerivAt (fun y : ℝ => (1 - 2 * y) * z) (-2 * z) x := by
    simpa only [id_eq, mul_one, zero_sub] using
      (((hasDerivAt_id x).const_mul 2).const_sub 1).mul_const z
  have h := ((hasDerivAt_const x (Real.cosh z)).sub hlin.cosh).div_const
    (2 * z * Real.sinh z)
  refine h.congr_deriv ?_
  field_simp [ne_of_gt hz]
  ring

lemma rosenauProfile_deriv (z : ℝ) (hz : 0 < z) :
    deriv (rosenauProfile z) = fun x => Real.sinh ((1 - 2 * x) * z) / Real.sinh z := by
  funext x
  exact (rosenauProfile_hasDerivAt z hz x).deriv

lemma rosenauProfile_hasDerivAt_deriv (z : ℝ) (hz : 0 < z) (x : ℝ) :
    HasDerivAt (deriv (rosenauProfile z))
      (-2 * z * Real.cosh ((1 - 2 * x) * z) / Real.sinh z) x := by
  rw [rosenauProfile_deriv z hz]
  have hlin : HasDerivAt (fun y : ℝ => (1 - 2 * y) * z) (-2 * z) x := by
    simpa only [id_eq, mul_one, zero_sub] using
      (((hasDerivAt_id x).const_mul 2).const_sub 1).mul_const z
  refine (hlin.sinh.div_const (Real.sinh z)).congr_deriv ?_
  ring


private lemma antitoneOn_Ici_of_derivative {f f' : ℝ → ℝ}
    (hd : ∀ x, 0 ≤ x → HasDerivAt f (f' x) x)
    (hn : ∀ x, 0 ≤ x → f' x ≤ 0) : AntitoneOn f (Ici 0) := by
  apply antitoneOn_of_deriv_nonpos (convex_Ici 0)
  · exact fun x hx => (hd x hx).continuousAt.continuousWithinAt
  · exact fun x hx => (hd x (interior_subset hx)).differentiableAt.differentiableWithinAt
  · intro x hx
    rw [(hd x (interior_subset hx)).deriv]
    exact hn x (interior_subset hx)

/-- A convenient rational upper bound on the explicit profile. -/
lemma rosenauProfile_le_rational {z x : ℝ} (hz : 0 < z) (hx : 0 ≤ x) :
    rosenauProfile z x ≤ x / (1 + x * z) := by
  let h : ℝ → ℝ := fun y =>
    (1 + y * z) * deriv (rosenauProfile z) y + z * rosenauProfile z y - 1
  have hd : ∀ y, HasDerivAt h
      ((1 + y * z) * deriv (deriv (rosenauProfile z)) y +
        2 * z * deriv (rosenauProfile z) y) y := by
    intro y
    have hq := rosenauProfile_hasDerivAt z hz y
    have hqd := rosenauProfile_hasDerivAt_deriv z hz y
    rw [← hq.deriv] at hq
    rw [← hqd.deriv] at hqd
    convert (((((hasDerivAt_id' y).mul_const z).const_add 1).mul hqd).add
      (hq.const_mul z)).sub_const 1 using 1
    ring
  have hnonpos : ∀ y, 0 ≤ y →
      (1 + y * z) * deriv (deriv (rosenauProfile z)) y +
        2 * z * deriv (rosenauProfile z) y ≤ 0 := by
    intro y hy
    rw [(rosenauProfile_hasDerivAt_deriv z hz y).deriv,
      (rosenauProfile_hasDerivAt z hz y).deriv]
    have hs := Real.sinh_pos_iff.mpr hz
    have hcs : 0 < Real.cosh ((1 - 2 * y) * z) - Real.sinh ((1 - 2 * y) * z) := by
      rw [Real.cosh_sub_sinh]
      exact Real.exp_pos _
    have hnon : 0 ≤ y * z * Real.cosh ((1 - 2 * y) * z) :=
      mul_nonneg (mul_nonneg hy hz.le) (Real.cosh_pos _).le
    have hp : 0 ≤ 2 * z * ((1 + y * z) * Real.cosh ((1 - 2 * y) * z) -
        Real.sinh ((1 - 2 * y) * z)) :=
      mul_nonneg (by positivity) (by nlinarith)
    apply (mul_le_mul_iff_left₀ hs).mp
    field_simp
    ring_nf at hp ⊢
    linarith
  have hmono := antitoneOn_Ici_of_derivative (fun y _ => hd y) hnonpos
  have hle : ∀ y, 0 ≤ y → h y ≤ 0 := by
    intro y hy
    have hh := hmono (show 0 ∈ Ici (0 : ℝ) by simp) hy hy
    simpa [h, rosenauProfile_zero, (rosenauProfile_hasDerivAt z hz 0).deriv,
      ne_of_gt (Real.sinh_pos_iff.mpr hz)] using hh
  let G : ℝ → ℝ := fun y => rosenauProfile z y * (1 + y * z) - y
  have hGd : ∀ y, HasDerivAt G (h y) y := by
    intro y
    have hq := rosenauProfile_hasDerivAt z hz y
    rw [← hq.deriv] at hq
    convert (hq.mul (((hasDerivAt_id' y).mul_const z).const_add 1)).sub
      (hasDerivAt_id' y) using 1
    dsimp [G, h]
    ring
  have hGmono := antitoneOn_Ici_of_derivative (fun y _ => hGd y) hle
  have hGle := hGmono (show 0 ∈ Ici (0 : ℝ) by simp) hx hx
  have hdpos : 0 < 1 + x * z := by positivity
  apply (le_div_iff₀ hdpos).mpr
  simpa [G, rosenauProfile_zero] using hGle

/-- A uniform small upper bound for large Rosenau parameter. -/
lemma rosenauProfile_le_inv {z x : ℝ} (hz : 0 < z) (hx : 0 ≤ x) :
    rosenauProfile z x ≤ z⁻¹ := by
  apply (rosenauProfile_le_rational hz hx).trans
  apply (div_le_iff₀ (show 0 < 1 + x * z by positivity)).mpr
  apply (mul_le_mul_iff_left₀ hz).mp
  field_simp
  nlinarith

/-- Near an endpoint, large Rosenau parameter gives any prescribed quadratic
curvature coefficient on a sufficiently small fixed interval. -/
lemma rosenauProfile_le_quadratic {z x C : ℝ} (hz : 0 < z) (hx : 0 ≤ x)
    (hC : 0 ≤ C) (hzC : 2 * C ≤ z) (hsmall : 2 * C * x ≤ 1) :
    rosenauProfile z x ≤ x - C * x ^ 2 := by
  apply (rosenauProfile_le_rational hz hx).trans
  have hden : 0 < 1 + x * (2 * C) := by positivity
  have hrat : x / (1 + x * z) ≤ x / (1 + x * (2 * C)) := by
    apply div_le_div_of_nonneg_left hx hden
    nlinarith
  apply hrat.trans
  apply (div_le_iff₀ hden).mpr
  have hprod := mul_nonneg (mul_nonneg hC (sq_nonneg x)) (sub_nonneg.mpr hsmall)
  nlinarith


/-- An area fraction outside the unit interval gives no positive constraint. -/
lemma rosenauProfile_nonpos_of_nonpos {z x : ℝ} (hz : 0 < z) (hx : x ≤ 0) :
    rosenauProfile z x ≤ 0 := by
  apply div_nonpos_of_nonpos_of_nonneg _ (by
    exact le_of_lt (mul_pos (mul_pos (by norm_num) hz) (Real.sinh_pos_iff.mpr hz)))
  apply sub_nonpos.mpr
  apply Real.cosh_le_cosh.mpr
  have harg : z ≤ (1 - 2 * x) * z := by nlinarith
  rw [abs_of_pos hz, abs_of_nonneg (hz.le.trans harg)]
  exact harg

lemma rosenauProfile_nonpos_of_one_le {z x : ℝ} (hz : 0 < z) (hx : 1 ≤ x) :
    rosenauProfile z x ≤ 0 := by
  rw [← rosenauProfile_symm z x]
  exact rosenauProfile_nonpos_of_nonpos hz (by linarith)

/-- The rational bound is preserved when the parameter is increased. -/
lemma rosenauProfile_le_rational_of_le {z C x : ℝ}
    (hz : 0 < z) (hx : 0 ≤ x) (hC : 0 ≤ C) (hCz : C ≤ z) :
    rosenauProfile z x ≤ x / (1 + C * x) := by
  apply (rosenauProfile_le_rational hz hx).trans
  apply div_le_div_of_nonneg_left hx (by positivity)
  nlinarith

/-- Endpoint estimates and a middle gap choose one comparison parameter for
an arbitrary family. No infimum, minimizer, or continuous profile is needed. -/
theorem exists_parameter_of_rational_bounds {α : Type*}
    (area perimeterSq : α → ℝ) {C δ m : ℝ}
    (hC : 0 ≤ C) (hm : 0 < m)
    (hnonneg : ∀ a, 0 ≤ perimeterSq a)
    (hleft : ∀ a, area a ∈ Set.Icc 0 δ →
      area a / (1 + C * area a) ≤ perimeterSq a)
    (hright : ∀ a, area a ∈ Set.Icc (1 - δ) 1 →
      (1 - area a) / (1 + C * (1 - area a)) ≤ perimeterSq a)
    (hmiddle : ∀ a, area a ∈ Set.Icc δ (1 - δ) → m ≤ perimeterSq a) :
    ∃ z : ℝ, 0 < z ∧ ∀ a, rosenauProfile z (area a) ≤ perimeterSq a := by
  let z := max C (1 / m) + 1
  have hCz : C ≤ z := by dsimp [z]; linarith [le_max_left C (1 / m)]
  have hmz : 1 / m ≤ z := by dsimp [z]; linarith [le_max_right C (1 / m)]
  have hz : 0 < z := lt_of_lt_of_le (by positivity) hmz
  have hinv : z⁻¹ ≤ m := by
    rw [inv_eq_one_div]
    apply (div_le_iff₀ hz).mpr
    have h := (div_le_iff₀ hm).mp hmz
    nlinarith
  refine ⟨z, hz, fun a => ?_⟩
  by_cases ha0 : area a ≤ 0
  · exact (rosenauProfile_nonpos_of_nonpos hz ha0).trans (hnonneg a)
  by_cases ha1 : 1 ≤ area a
  · exact (rosenauProfile_nonpos_of_one_le hz ha1).trans (hnonneg a)
  have ha0' : 0 ≤ area a := (lt_of_not_ge ha0).le
  have ha1' : area a ≤ 1 := (lt_of_not_ge ha1).le
  by_cases hsmall : area a ≤ δ
  · exact (rosenauProfile_le_rational_of_le hz ha0' hC hCz).trans
      (hleft a ⟨ha0', hsmall⟩)
  by_cases hlarge : 1 - δ ≤ area a
  · rw [← rosenauProfile_symm z (area a)]
    exact (rosenauProfile_le_rational_of_le hz (sub_nonneg.mpr ha1') hC hCz).trans
      (hright a ⟨hlarge, ha1'⟩)
  · exact (rosenauProfile_le_inv hz ha0').trans
      (hinv.trans (hmiddle a ⟨(lt_of_not_ge hsmall).le, (lt_of_not_ge hlarge).le⟩))

/-- Version using quadratic endpoint bounds, as in the small-area asymptotic
inequality. The normalization is purely scalar. -/
theorem exists_parameter_of_quadratic_bounds {α : Type*}
    (area perimeterSq : α → ℝ) {C δ m : ℝ}
    (hC : 0 ≤ C) (hm : 0 < m) (hsmall : 2 * C * δ ≤ 1)
    (hnonneg : ∀ a, 0 ≤ perimeterSq a)
    (hleft : ∀ a, area a ∈ Set.Icc 0 δ →
      area a - C * area a ^ 2 ≤ perimeterSq a)
    (hright : ∀ a, area a ∈ Set.Icc (1 - δ) 1 →
      (1 - area a) - C * (1 - area a) ^ 2 ≤ perimeterSq a)
    (hmiddle : ∀ a, area a ∈ Set.Icc δ (1 - δ) → m ≤ perimeterSq a) :
    ∃ z : ℝ, 0 < z ∧ ∀ a, rosenauProfile z (area a) ≤ perimeterSq a := by
  let z := max (2 * C) (1 / m) + 1
  have hCz : 2 * C ≤ z := by dsimp [z]; linarith [le_max_left (2 * C) (1 / m)]
  have hmz : 1 / m ≤ z := by dsimp [z]; linarith [le_max_right (2 * C) (1 / m)]
  have hz : 0 < z := lt_of_lt_of_le (by positivity) hmz
  have hinv : z⁻¹ ≤ m := by
    rw [inv_eq_one_div]
    apply (div_le_iff₀ hz).mpr
    have h := (div_le_iff₀ hm).mp hmz
    nlinarith
  refine ⟨z, hz, fun a => ?_⟩
  by_cases ha0 : area a ≤ 0
  · exact (rosenauProfile_nonpos_of_nonpos hz ha0).trans (hnonneg a)
  by_cases ha1 : 1 ≤ area a
  · exact (rosenauProfile_nonpos_of_one_le hz ha1).trans (hnonneg a)
  have ha0' : 0 ≤ area a := (lt_of_not_ge ha0).le
  have ha1' : area a ≤ 1 := (lt_of_not_ge ha1).le
  by_cases hleft' : area a ≤ δ
  · apply (rosenauProfile_le_quadratic hz ha0' hC hCz ?_).trans
      (hleft a ⟨ha0', hleft'⟩)
    exact (mul_le_mul_of_nonneg_left hleft' (by positivity : 0 ≤ 2 * C)).trans hsmall
  by_cases hright' : 1 - δ ≤ area a
  · rw [← rosenauProfile_symm z (area a)]
    apply (rosenauProfile_le_quadratic hz (sub_nonneg.mpr ha1') hC hCz ?_).trans
      (hright a ⟨hright', ha1'⟩)
    exact (mul_le_mul_of_nonneg_left (by linarith : 1 - area a ≤ δ)
      (by positivity : 0 ≤ 2 * C)).trans hsmall
  · exact (rosenauProfile_le_inv hz ha0').trans
      (hinv.trans (hmiddle a ⟨(lt_of_not_ge hleft').le, (lt_of_not_ge hright').le⟩))

/-- A short-boundary area estimate can be stated in terms of perimeter,
which is convenient when coordinate distortion is controlled by loop diameter. -/
lemma rosenauProfile_le_of_area_le_perimeter {z C x p : ℝ}
    (hz : 0 < z) (hC : 0 ≤ C) (hCz : C ≤ z) (hx : 0 ≤ x) (hp : 0 ≤ p)
    (harea : x ≤ p + C * p ^ 2) : rosenauProfile z x ≤ p := by
  apply (rosenauProfile_le_rational_of_le hz hx hC hCz).trans
  apply (div_le_iff₀ (by positivity : 0 < 1 + C * x)).mpr
  by_cases hxp : x ≤ p
  · have hprod : 0 ≤ p * (C * x) := by positivity
    nlinarith
  · have hpC := mul_le_mul_of_nonneg_left (le_of_lt (lt_of_not_ge hxp))
      (mul_nonneg hC hp)
    nlinarith

/-- Uniform small-boundary control of either enclosed side is sufficient.
This absorbs the middle-area case into the elementary large-perimeter estimate. -/
theorem exists_parameter_of_short_perimeter {α : Type*}
    (area perimeterSq : α → ℝ) {C ε : ℝ}
    (hC : 0 ≤ C) (hε : 0 < ε) (hnonneg : ∀ a, 0 ≤ perimeterSq a)
    (hshort : ∀ a, perimeterSq a < ε →
      area a ≤ perimeterSq a + C * perimeterSq a ^ 2 ∨
      1 - area a ≤ perimeterSq a + C * perimeterSq a ^ 2) :
    ∃ z : ℝ, 0 < z ∧ ∀ a, rosenauProfile z (area a) ≤ perimeterSq a := by
  let z := max C (1 / ε) + 1
  have hCz : C ≤ z := by dsimp [z]; linarith [le_max_left C (1 / ε)]
  have hεz : 1 / ε ≤ z := by dsimp [z]; linarith [le_max_right C (1 / ε)]
  have hz : 0 < z := lt_of_lt_of_le (by positivity) hεz
  have hinv : z⁻¹ ≤ ε := by
    rw [inv_eq_one_div]
    apply (div_le_iff₀ hz).mpr
    have h := (div_le_iff₀ hε).mp hεz
    nlinarith
  refine ⟨z, hz, fun a => ?_⟩
  by_cases ha0 : area a ≤ 0
  · exact (rosenauProfile_nonpos_of_nonpos hz ha0).trans (hnonneg a)
  by_cases ha1 : 1 ≤ area a
  · exact (rosenauProfile_nonpos_of_one_le hz ha1).trans (hnonneg a)
  have harea0 : 0 ≤ area a := (lt_of_not_ge ha0).le
  have harea1 : 0 ≤ 1 - area a := by linarith [lt_of_not_ge ha1]
  by_cases hper : perimeterSq a < ε
  · rcases hshort a hper with hleft | hright
    · exact rosenauProfile_le_of_area_le_perimeter hz hC hCz harea0 (hnonneg a) hleft
    · rw [← rosenauProfile_symm z (area a)]
      exact rosenauProfile_le_of_area_le_perimeter hz hC hCz harea1 (hnonneg a) hright
  · exact (rosenauProfile_le_inv hz harea0).trans (hinv.trans (le_of_not_gt hper))

end Submission.Obl.SphereFlow__IsoperimetricComparison__initial_bound
