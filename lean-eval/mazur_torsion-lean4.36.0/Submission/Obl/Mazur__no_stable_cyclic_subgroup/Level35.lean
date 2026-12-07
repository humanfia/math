import Submission.Obl.Mazur__no_stable_cyclic_subgroup.RationalRoot
namespace Submission.Obl.Mazur__no_stable_cyclic_subgroup
namespace Level35
open Polynomial
private def den (s : ℚ) := (s^2+10*s+5)^2*(s^2+4*s-1)
private def power1 (s t : ℚ) : ℚ :=
    (-1225 - 125*t)
    + s * t*(39375 + 88699*t + 66913*t^2 + 24749*t^3 + 5101*t^4 + 601*t^5 + 38*t^6 + t^7)
    + s^2 * t*(32435 + 24805*t + 8445*t^2 + 1495*t^3 + 135*t^4 + 5*t^5)
    + s^3 * t*(7798 + 3146*t + 590*t^2 + 56*t^3 + 2*t^4)
    + s^4 * t*(733 + 175*t + 18*t^2 + t^3)
    + s^5 * t*(24 + 3*t)
private def power2 (s t : ℚ) : ℚ :=
    (-60025 - 12250*t - 625*t^2)
    + s * t*(1929375 + 4535002*t + 3705589*t^2 + 1537032*t^3 + 370768*t^4 + 54518*t^5 + 4834*t^6 +
        238*t^7 + 5*t^8)
    + s^2 * t*(1592500 + 1374389*t + 548198*t^2 + 124634*t^3 + 16956*t^4 + 1356*t^5 + 58*t^6 + t^7)
    + s^3 * t*(385875 + 188260*t + 41395*t^2 + 5100*t^3 + 345*t^4 + 10*t^5)
    + s^4 * t*(36750 + 12126*t + 1512*t^2 + 85*t^3 + 2*t^4)
    + s^5 * t*(1225 + 300*t + 20*t^2)
private def power3 (s t : ℚ) : ℚ :=
    (-2941225 - 900375*t - 91875*t^2 - 2750*t^3)
    + s * t*(94539375 + 231861875*t + 204250625*t^2 + 93833528*t^3 + 25828371*t^4 + 4507773*t^5 +
        503772*t^6 + 34867*t^7 + 1351*t^8 + 22*t^9)
    + s^2 * t*(78032500 + 75306875*t + 33736872*t^2 + 8837269*t^3 + 1444607*t^4 + 147843*t^5 + 9013*t^6
        + 284*t^7 + 3*t^8)
    + s^3 * t*(18907875 + 11153625*t + 2975124*t^2 + 457413*t^3 + 42450*t^4 + 2223*t^5 + 51*t^6)
    + s^4 * t*(1800750 + 777875*t + 135875*t^2 + 11870*t^3 + 525*t^4 + 9*t^5)
    + s^5 * t*(60025 + 20825*t + 2550*t^2 + 113*t^3 + t^4)
private def power5 (s t : ℚ) : ℚ :=
    (-7061881225 - 3603000625*t - 735306250*t^2 - 73530625*t^3 - 3521875*t^4 - 63125*t^5 - 125*t^6)
    + s * t*(226989039375 + 603024655625*t + 606381553750*t^2 + 331154341875*t^3 + 113053234374*t^4 +
        25787855268*t^5 + 4048748833*t^6 + 439588394*t^7 + 32393095*t^8 + 1541659*t^9 + 42637*t^10 +
        533*t^11 + t^12)
    + s^2 * t*(187356032500 + 219047731875*t + 119853418125*t^2 + 39616101875*t^3 + 8628562500*t^4 +
        1278393680*t^5 + 128991765*t^6 + 8631195*t^7 + 358630*t^8 + 8005*t^9 + 65*t^10)
    + s^3 * t*(45397807875 + 36044712375*t + 13081248250*t^2 + 2830993375*t^3 + 398537500*t^4 +
        37181090*t^5 + 2232915*t^6 + 79125*t^7 + 1340*t^8 + 5*t^9)
    + s^4 * t*(4323600750 + 2750045375*t + 752413375*t^2 + 114145500*t^3 + 10340625*t^4 + 557239*t^5 +
        16315*t^6 + 190*t^7)
    + s^5 * t*(144120025 + 79413075*t + 17827425*t^2 + 2028600*t^3 + 118125*t^4 + 3039*t^5 + 20*t^6)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
private theorem identities {s t : ℚ} (h : (s^2+10*s+5)^3*t = (t^2+13*t+49)*(t^2+5*t+1)^3*s) :
    let D := den s
    let a := power1 s t
    let b := power2 s t
    let c := power3 s t
    let e := power5 s t
    a^2 = D*b ∧ a*b = D*c ∧ b*c = D*e ∧
    c^2 = D*((5*t+49)*e - 5*t^3*c + (5+t)*t^5*a + t^6*D) := by
  dsimp only
  refine ⟨?_,?_,?_,?_⟩
  · unfold power1 power2 den
    grobner (ringSteps := 1000000)
  · unfold power1 power2 power3 den
    grobner (ringSteps := 1000000)
  · unfold power2 power3 power5 den
    grobner (ringSteps := 1000000)
  · unfold power1 power3 power5 den
    grobner (ringSteps := 1000000)
private theorem den_ne (s : ℚ) : den s ≠ 0 := by
  have h1 := no_rat_root_mod 3 ((X : Polynomial ℤ)^2+10*X+5) (by monicity!)
    (by intro z; simp only [map_add,map_pow,map_mul,map_ofNat,aeval_X]; revert z; decide) s
  have h2 := no_rat_root_mod 3 ((X : Polynomial ℤ)^2+4*X-1) (by monicity!)
    (by intro z; simp only [map_sub,map_add,map_pow,map_mul,map_ofNat,map_one,aeval_X]; revert z; decide) s
  simp only [map_sub,map_add,map_pow,map_mul,map_ofNat,map_one,aeval_X] at h1 h2
  exact mul_ne_zero (pow_ne_zero 2 h1) h2
private theorem model_point {s t : ℚ} (ht : t ≠ 0)
    (h : (s^2+10*s+5)^3*t = (t^2+13*t+49)*(t^2+5*t+1)^3*s) :
    ∃ z w : ℚ, z ≠ 0 ∧
      w^2 = z^8-4*z^7-6*z^6-4*z^5-9*z^4+4*z^3-6*z^2+4*z+1 := by
  let D := den s
  have hD : D ≠ 0 := den_ne s
  let v := power1 s t / D
  have h1 : D*v = power1 s t := by dsimp only [v]; field_simp
  obtain ⟨h2,h3,h5,h6⟩ := identities h
  have v2 : D*v^2 = power2 s t := by
    apply mul_left_cancel₀ hD
    rw [← h1] at h2
    linear_combination h2
  have v3 : D*v^3 = power3 s t := by
    apply mul_left_cancel₀ hD
    rw [← h1,← v2] at h3
    linear_combination h3
  have v5 : D*v^5 = power5 s t := by
    apply mul_left_cancel₀ hD
    rw [← v2,← v3] at h5
    linear_combination h5
  have v6 : v^6 = (5*t+49)*v^5 - 5*t^3*v^3 + (5+t)*t^5*v + t^6 := by
    apply mul_left_cancel₀ (pow_ne_zero 2 hD)
    rw [← v3,← v5,← h1] at h6
    linear_combination h6
  let z := v/t
  have hz : t*(z^6-5*z^5+5*z^3-5*z-1) = t^2*z+49*z^5 := by
    dsimp only [z]
    field_simp
    linear_combination v6
  have hz₀ : z ≠ 0 := by intro he; simp [he,ht] at hz
  have hb : 1+3*z-z^2 ≠ 0 := by
    have he := no_rat_root_mod 2 ((X : Polynomial ℤ)^2-3*X-1) (by monicity!)
      (by intro r; simp only [map_sub,map_pow,map_mul,map_ofNat,map_one,aeval_X]; revert r; decide) z
    simp only [map_sub,map_pow,map_mul,map_ofNat,map_one,aeval_X] at he
    intro he'
    exact he (by linear_combination -he')
  let w := (2*t*z-(z^6-5*z^5+5*z^3-5*z-1))/(1+3*z-z^2)
  refine ⟨z,w,hz₀,?_⟩
  dsimp only [w]
  rw [div_pow, div_eq_iff (pow_ne_zero 2 hb)]
  linear_combination -4*z*hz
/-- The involution z ↦ −1/z sends the smooth model of X₀(35) to an elliptic
quotient. The marked affine coordinate on the quotient is −7/(z−1/z+1). -/
theorem quotient_point {s t : ℚ} (ht : t ≠ 0)
    (h : (s^2+10*s+5)^3*t = (t^2+13*t+49)*(t^2+5*t+1)^3*s) :
    ∃ x y : ℚ, x ≠ 0 ∧ y^2+(4*x+7)*y = x^3 := by
  obtain ⟨z,w,hz,hw⟩ := model_point ht h
  let u := z - 1/z
  let v := w/z^2
  have hu : u+1 ≠ 0 := by
    have he := no_rat_root_mod 2 ((X : Polynomial ℤ)^2+X-1) (by monicity!)
      (by intro r; simp only [map_sub,map_add,map_pow,map_one,aeval_X]; revert r; decide) z
    simp only [map_sub,map_add,map_pow,map_one,aeval_X] at he
    intro h
    dsimp only [u] at h
    field_simp at h
    exact he (by linear_combination h)
  have hv : v^2 = ((u+1)*(u-3))^2 - 28*(u+1) := by
    dsimp only [u,v]
    field_simp
    linear_combination hw
  refine ⟨-7/(u+1), (7/2)*(v/(u+1)^2+4/(u+1)-1), div_ne_zero (by norm_num) hu, ?_⟩
  field_simp
  linear_combination hv
end Level35
end Submission.Obl.Mazur__no_stable_cyclic_subgroup
