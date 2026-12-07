import Submission.Port.RealIrreducible
import Mathlib
import Submission.Obl.normalized_fatou_coordinates_five.Coords

open Set Filter Topology Function Metric Polynomial

namespace Submission.Obl.parabolic_basin_covering_of_jordan

open normalized_fatou_coordinates_five

/-- Factor off the double zero of the displacement at a simple parabolic point. -/
lemma parabolic_polynomial_factor {p : Polynomial ℂ} {z : ℂ}
    (hfix : p.eval z = z) (hd : p.derivative.eval z = 1)
    (hd2 : p.derivative.derivative.eval z ≠ 0) :
    ∃ R : Polynomial ℂ, R.eval z ≠ 0 ∧
      ∀ w : ℂ, p.eval w = w + (w - z)^2 * R.eval w := by
  have hroot : (p - X).IsRoot z := by simp [IsRoot, hfix]
  obtain ⟨Q, hQ⟩ := (dvd_iff_isRoot.mpr hroot)
  have hQzero : Q.eval z = 0 := by
    have hh := congrArg (fun P : Polynomial ℂ => P.derivative.eval z) hQ
    simpa [hd] using hh.symm
  obtain ⟨R, hR⟩ := (dvd_iff_isRoot.mpr (show Q.IsRoot z from hQzero))
  have he : p - X = (X - C z)^2 * R := by rw [hQ, hR]; ring
  refine ⟨R, ?_, ?_⟩
  · have hh := congrArg (fun P : Polynomial ℂ => P.derivative.derivative.eval z) he
    have hval : p.derivative.derivative.eval z = 2 * R.eval z := by
      simpa [derivative_mul, derivative_pow, derivative_sub] using hh
    intro hzero
    apply hd2
    rw [hval, hzero, mul_zero]
  · intro w
    have hh := congrArg (fun P : Polynomial ℂ => P.eval w) he
    simpa only [eval_sub, eval_X, eval_mul, eval_pow, eval_C, sub_eq_iff_eq_add,
      add_comm ((w - z)^2 * R.eval w) w] using hh

/-- Reciprocal coordinates turn a simple parabolic polynomial into a translation
up to an error tending to zero. -/
lemma parabolic_coordinate_increment {p R : Polynomial ℂ} {a z : ℂ}
    (ha : a ≠ 0) (haR : R.eval z = a)
    (hformula : ∀ w : ℂ, p.eval w = w + (w - z)^2 * R.eval w) :
    Tendsto (fun u : ℂ => kap a z (p.eval (kapInv a z u)) - u)
      (cocompact ℂ) (𝓝 1) := by
  let d : ℂ → ℂ := fun u => 1 + (kapInv a z u - z) * R.eval (kapInv a z u)
  have hw := tendsto_kapInv (z := z) ha
  have hR : Tendsto (fun u : ℂ => R.eval (kapInv a z u)) (cocompact ℂ) (𝓝 a) := by
    simpa only [haR, Function.comp_def] using (R.continuous.tendsto z).comp hw
  have hd : Tendsto d (cocompact ℂ) (𝓝 1) := by
    simpa only [sub_self, zero_mul, add_zero] using (hw.sub_const z).mul hR |>.const_add 1
  have hlim : Tendsto (fun u : ℂ => R.eval (kapInv a z u) / (a * d u))
      (cocompact ℂ) (𝓝 1) := by
    simpa only [mul_one, div_self ha, Pi.div_def] using hR.div (hd.const_mul a) (by simpa using ha)
  apply hlim.congr'
  have hu0 : ∀ᶠ u : ℂ in cocompact ℂ, u ≠ 0 :=
    (isCompact_singleton (x := (0 : ℂ))).compl_mem_cocompact
  filter_upwards [hu0, hd.eventually_ne one_ne_zero] with u hu hdu
  have he : p.eval (kapInv a z u) - z = (kapInv a z u - z) * d u := by
    rw [hformula]
    dsimp only [d]
    ring
  have hkap : kap a z (p.eval (kapInv a z u)) = u / d u := by
    rw [kap, he, ← mul_assoc, div_mul_eq_div_div]
    change kap a z (kapInv a z u) / d u = _
    rw [kap_kapInv ha hu]
  rw [hkap]
  have hwu : u * (kapInv a z u - z) = -a⁻¹ := by
    dsimp [kapInv]
    field_simp
    ring
  have hwu' : a * u * (kapInv a z u - z) = -1 := by
    calc
      _ = a * (u * (kapInv a z u - z)) := by ring
      _ = a * -a⁻¹ := by rw [hwu]
      _ = -1 := by simp [ha]
  symm
  apply (eq_div_iff (mul_ne_zero ha hdu)).mpr
  calc
    (u / d u - u) * (a * d u) = a * u - a * u * d u := by field_simp
    _ = -(a * u * (kapInv a z u - z)) * R.eval (kapInv a z u) := by dsimp [d]; ring
    _ = R.eval (kapInv a z u) := by rw [hwu']; ring

end Submission.Obl.parabolic_basin_covering_of_jordan
