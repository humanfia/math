-- Adapted from this LOT tree, o014 (x0096, x0043), f1bea47, Submission/Obl/Piccirillo__vertexMovesOfTopEquivalence/ShellMotion.lean.
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression.EssentialLongitude
import Submission.Lib.RoundTorusWinding

/-! A torus knot of primitive longitudinal degree moves to the core through
embeddings of its solid torus. At each intermediate time the normal radius
records the real correction to the longitude, so that coincident points have
the same original circle parameter. -/

noncomputable section
namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression

open Set Function Metric Topology
open Submission.Lib.RoundTorusWinding (signedCircle signedCircle_apply)

def straightRadius (a s l : ℝ) : ℝ := a * (1-s) / (1+s*Real.exp l)

private theorem radiusDen {s : ℝ} (hs : 0 ≤ s) (l : ℝ) : 0 < 1+s*Real.exp l :=
  add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg hs (Real.exp_pos _).le)

theorem straightRadius_nonneg {a : ℝ} (ha : 0 ≤ a) (s : unitInterval) (l : ℝ) :
    0 ≤ straightRadius a s l := div_nonneg (mul_nonneg ha (sub_nonneg.mpr s.property.2))
      (radiusDen s.property.1 l).le

theorem straightRadius_le {a : ℝ} (ha : 0 ≤ a) (s : unitInterval) (l : ℝ) :
    straightRadius a s l ≤ a := by
  apply (div_le_iff₀ (radiusDen s.property.1 l)).mpr
  calc
    a*(1-(s:ℝ)) ≤ a*1 := mul_le_mul_of_nonneg_left (sub_le_self _ s.property.1) ha
    _ ≤ a*(1+(s:ℝ)*Real.exp l) := mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_right (mul_nonneg s.property.1 (Real.exp_pos _).le)) ha

theorem straightRadius_lt {a : ℝ} (ha : 0 < a) {s : unitInterval} (hs : 0 < s) (l : ℝ) :
    straightRadius a s l < a := by
  apply (div_lt_iff₀ (radiusDen s.property.1 l)).mpr
  calc
    a*(1-(s:ℝ)) < a*1 := mul_lt_mul_of_pos_left (sub_lt_self _ (show 0 < (s:ℝ) from hs)) ha
    _ ≤ a*(1+(s:ℝ)*Real.exp l) := mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_right (mul_nonneg s.property.1 (Real.exp_pos _).le)) ha.le

theorem straightRadius_injective {a s : ℝ} (ha : 0 < a) (hs : 0 < s) (h1 : s < 1) :
    Injective (straightRadius a s) := by
  intro x y h
  have num : a*(1-s) ≠ 0 := (mul_pos ha (sub_pos.mpr h1)).ne'
  have eq := (div_eq_div_iff (radiusDen hs.le x).ne' (radiusDen hs.le y).ne').mp h
  exact Real.exp_injective (mul_left_cancel₀ hs.ne' (add_left_cancel (mul_left_cancel₀ num eq).symm))

def shellMotion (a : ℝ) (k : ℤˣ) (L : C(Circle,ℝ)) (v : C(Circle,Circle)) :
    C(unitInterval × Circle,Circle × ℂ) where
  toFun p := (signedCircle k p.2 * Circle.exp ((1-(p.1:ℝ))*L p.2),
    straightRadius a p.1 (L p.2) • (v p.2:ℂ))
  continuous_toFun := by
    apply Continuous.prodMk
    · exact ((signedCircle k).continuous.comp continuous_snd).mul
        (Circle.exp.continuous.comp ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
          (L.continuous.comp continuous_snd)))
    · have cr : Continuous (fun p : unitInterval × Circle => straightRadius a p.1 (L p.2)) := by
        unfold straightRadius
        apply Continuous.div₀ (by fun_prop) (by fun_prop)
        intro p
        exact (radiusDen p.1.property.1 (L p.2)).ne'
      have cv : Continuous (fun p : unitInterval × Circle => (v p.2 : ℂ)) :=
        (show Continuous (fun z : Circle => (z:ℂ)) from continuous_subtype_val).comp
          (v.continuous.comp continuous_snd)
      exact cr.smul cv

theorem shellMotion_start (a : ℝ) (k : ℤˣ) (L : C(Circle,ℝ)) (v : C(Circle,Circle)) (z : Circle) :
    shellMotion a k L v (0,z) = (z^(k:ℤ)*Circle.exp (L z),a • (v z:ℂ)) := by
  simp [shellMotion,straightRadius,signedCircle_apply]

theorem shellMotion_end (a : ℝ) (k : ℤˣ) (L : C(Circle,ℝ)) (v : C(Circle,Circle)) (z : Circle) :
    shellMotion a k L v (1,z) = (signedCircle k z,0) := by
  simp [shellMotion,straightRadius]

theorem shellMotion_radius {a : ℝ} (ha : 0 ≤ a) (k : ℤˣ) (L : C(Circle,ℝ)) (v : C(Circle,Circle))
    (s : unitInterval) (z : Circle) : ‖(shellMotion a k L v (s,z)).2‖ = straightRadius a s (L z) := by
  change ‖straightRadius a s (L z) • (v z:ℂ)‖ = _
  rw [norm_smul,Real.norm_of_nonneg (straightRadius_nonneg ha s _),Circle.norm_coe,mul_one]

theorem shellMotion_injective {a : ℝ} (ha : 0 < a) (k : ℤˣ) (L : C(Circle,ℝ)) (v : C(Circle,Circle))
    (hi : Injective (fun z => (z^(k:ℤ)*Circle.exp (L z),v z))) (s : unitInterval) :
    Injective (fun z => shellMotion a k L v (s,z)) := by
  rintro x y h
  by_cases h0 : s = 0
  · subst s
    simp only [shellMotion_start] at h
    exact hi (Prod.ext (congrArg (fun q : Circle × ℂ => q.1) h) (Subtype.ext
      (smul_right_injective _ ha.ne' (congrArg (fun q : Circle × ℂ => q.2) h))))
  by_cases h1 : s = 1
  · subst s
    simp only [shellMotion_end] at h
    exact (signedCircle k).injective (congrArg Prod.fst h)
  have rd := congrArg (fun q : Circle × ℂ => ‖q.2‖) h
  change ‖(shellMotion a k L v (s,x)).2‖ = ‖(shellMotion a k L v (s,y)).2‖ at rd
  rw [shellMotion_radius ha.le,shellMotion_radius ha.le] at rd
  have lv := straightRadius_injective ha (lt_of_le_of_ne s.property.1 (fun e => h0 (Subtype.ext e.symm)))
    (lt_of_le_of_ne s.property.2 (fun e => h1 (Subtype.ext e))) rd
  have ang := congrArg (fun q : Circle × ℂ => q.1) h
  change signedCircle k x * Circle.exp ((1-(s:ℝ))*L x) = signedCircle k y * Circle.exp ((1-(s:ℝ))*L y) at ang
  rw [lv] at ang
  exact (signedCircle k).injective (mul_right_cancel ang)

end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression
