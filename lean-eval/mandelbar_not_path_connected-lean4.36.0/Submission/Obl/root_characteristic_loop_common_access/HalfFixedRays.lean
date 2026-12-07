import Submission.Port.RealIrreducible
import Submission.Obl.root_characteristic_loop_common_access.GlideCrossing

open Set Filter Topology Function Complex
open LeanEval.ComplexAnalysis
open scoped ComplexConjugate

namespace Submission.Obl.root_characteristic_loop_common_access

open periodic_escaping_access_fundamental_loop

lemma rayRadius_add_half (s : ℝ) : rayRadius (s + 1 / 2) = rayRadius s ^ 32 := by
  have hlog : Real.log (1024 : ℝ) = 2 * Real.log 32 := by
    rw [show (1024 : ℝ) = 32 ^ 2 by norm_num, Real.log_pow]
    norm_num
  unfold rayRadius
  rw [show (s + 1 / 2) * Real.log 1024 = s * Real.log 1024 + Real.log 32 by
    rw [hlog]; ring, Real.exp_add, Real.exp_log (by norm_num : (0 : ℝ) < 32),
    ← Real.exp_nat_mul]
  congr 1
  norm_num
  ring

lemma BoettcherData.externalRay_half {c : ℂ} {b : OpenPartialHomeomorph ℂ ℂ}
    (hb : BoettcherData c b) (ξ : Circle) (s : ℝ) :
    (Tantibar c)^[5] (externalRay b ξ s) = externalRay b (ξ⁻¹ ^ 32) (s + 1 / 2) := by
  unfold externalRay
  rw [hb.inverse_half (by rw [norm_rayRadius_mul]; exact rayRadius_gt_one s)]
  simp only [map_mul, conj_ofReal, mul_pow, ← Complex.ofReal_pow,
    rayRadius_add_half, Circle.coe_pow, Circle.coe_inv_eq_conj]

lemma lift_sub_nat {η : ℝ → ℂ} (hη1 : ∀ s, η (s + 1) = η s + 1) (s : ℝ) (n : ℕ) :
    η (s - (n : ℝ)) = η s - (n : ℂ) := by
  simpa only [Int.cast_neg, Int.cast_natCast, ← sub_eq_add_neg] using lift_add_int hη1 s (-(n : ℤ))

/-- A half-fixed physical access lifts to a curve invariant under glide reflection. -/
lemma lift_half_equivariant {c : ℂ} {γ η : ℝ → ℂ} {Ψ : ℂ → ℂ} {R a : ℝ}
    (h : RepellingData c Ψ R)
    (hη1 : ∀ s, η (s + 1) = η s + 1)
    (hηa : ∀ s ≤ a, (η s).re < -R - 2 ∧ Ψ (η s) = γ s)
    (hγhalf : ∀ s, (Tantibar c)^[5] (γ s) = γ (s + 1 / 2)) :
    ∀ s : ℝ, η (s + 1 / 2) = conj (η s) + 1 / 2 := by
  intro s
  obtain ⟨n, hn⟩ := exists_nat_gt (s + 1 - a)
  have hs : s - (n : ℝ) ≤ a := by linarith
  have hs' : s + 1 / 2 - (n : ℝ) ≤ a := by linarith
  have hm := (hηa _ hs).1
  have hm' := (hηa _ hs').1
  have he : Ψ (η (s + 1 / 2 - (n : ℝ))) =
      Ψ (conj (η (s - (n : ℝ))) + 1 / 2) := by
    rw [(hηa _ hs').2, ← h.half _ (by linarith), (hηa _ hs).2, hγhalf]
    congr 1
    ring
  have hei := h.inj (by linarith : (η (s + 1 / 2 - (n : ℝ))).re < -R)
    (by
      change (conj (η (s - (n : ℝ))) + 1 / 2).re < -R
      simp only [add_re, conj_re, Complex.div_ofNat_re, one_re]
      linarith) he
  rw [lift_sub_nat hη1, lift_sub_nat hη1, map_sub, map_natCast] at hei
  linear_combination hei

lemma half_fixed_return_fixed {ξ : Circle} (hξ : ξ⁻¹ ^ 32 = ξ) : ξ ^ 1024 = ξ := by
  calc ξ ^ 1024 = (ξ⁻¹ ^ 32)⁻¹ ^ 32 := by group
       _ = ξ⁻¹ ^ 32 := congrArg (fun θ : Circle => θ⁻¹ ^ 32) hξ
       _ = ξ := hξ

/-- A simple odd parabolic point has at most one external ray individually
fixed by its antiholomorphic first return. -/
lemma BoettcherData.half_fixed_root_unique {c z : ℂ} {Ψ : ℂ → ℂ} {R : ℝ}
    {b : OpenPartialHomeomorph ℂ ℂ} (hb : BoettcherData c b)
    (hl : UniformRadialLanding b.symm) (h : RepellingData c Ψ R)
    (ht : Tendsto Ψ (cocompact ℂ ⊓ 𝓟 {w : ℂ | w.re < -R}) (𝓝 z))
    (hf : (Tantibar c)^[5] z = z)
    (hd : deriv ((Tantibar c)^[10]) z = 1)
    (hd2 : deriv (deriv ((Tantibar c)^[10])) z ≠ 0)
    {ξ ζ : Circle} (hξ : externalLanding b.symm ξ = z) (hζ : externalLanding b.symm ζ = z)
    (hξhalf : ξ⁻¹ ^ 32 = ξ) (hζhalf : ζ⁻¹ ^ 32 = ζ) : ξ = ζ := by
  obtain ⟨P⟩ := exists_standard_repelling_petal hf hd hd2
  have hg : Continuous ((Tantibar c)^[5]) :=
    (parabolic_characteristic_component_properties.continuous_tantibar c).iterate 5
  have hOut : Outgoing ((Tantibar c)^[5]) z Ψ R := ⟨h.diff, h.inj, h.half, ht⟩
  obtain ⟨a, η, hηc, hη1, -, hηa⟩ := exists_lift hg hf P hOut
    (hb.externalRay_access hl hξ (half_fixed_return_fixed hξhalf))
  obtain ⟨d, χ, hχc, hχ1, -, hχd⟩ := exists_lift hg hf P hOut
    (hb.externalRay_access hl hζ (half_fixed_return_fixed hζhalf))
  have hηhalf := lift_half_equivariant h hη1 hηa
    (fun s => by simpa only [hξhalf] using hb.externalRay_half ξ s)
  have hχhalf := lift_half_equivariant h hχ1 hχd
    (fun s => by simpa only [hζhalf] using hb.externalRay_half ζ s)
  obtain ⟨s, t, he⟩ := glide_curves_intersect hηc hχc hηhalf hχhalf
  obtain ⟨n, hn⟩ := exists_nat_gt (max (s - a) (t - d))
  have hs : s - (n : ℝ) ≤ a := by linarith [le_max_left (s - a) (t - d)]
  have ht' : t - (n : ℝ) ≤ d := by linarith [le_max_right (s - a) (t - d)]
  have hray : externalRay b ξ (s - (n : ℝ)) = externalRay b ζ (t - (n : ℝ)) := by
    rw [← (hηa _ hs).2, ← (hχd _ ht').2, lift_sub_nat hη1, lift_sub_nat hχ1, he]
  exact hb.inverse_radial_angle (rayRadius_gt_one _) (rayRadius_gt_one _) hray

/-- Root separation supplies a ray that is not individually half-return fixed.
Showing that its full-return period is one remains a separate portrait step. -/
lemma BoettcherData.exists_not_half_fixed_root {c z : ℂ} {Ψ : ℂ → ℂ} {R : ℝ}
    {b : OpenPartialHomeomorph ℂ ℂ} (hb : BoettcherData c b)
    (hl : UniformRadialLanding b.symm) (h : RepellingData c Ψ R)
    (ht : Tendsto Ψ (cocompact ℂ ⊓ 𝓟 {w : ℂ | w.re < -R}) (𝓝 z))
    (hf : (Tantibar c)^[5] z = z)
    (hd : deriv ((Tantibar c)^[10]) z = 1)
    (hd2 : deriv (deriv ((Tantibar c)^[10])) z ≠ 0)
    (hroot : ¬ IsPreconnected (filledSet c \ {z})) :
    ∃ ξ : Circle, externalLanding b.symm ξ = z ∧ ξ ≠ ξ⁻¹ ^ 32 := by
  obtain ⟨ξ, ζ, hne, hξ, hζ⟩ := hb.two_root_landings hl hroot
  by_cases hξhalf : ξ⁻¹ ^ 32 = ξ
  · refine ⟨ζ, hζ, fun hz => ?_⟩
    exact hne (hb.half_fixed_root_unique hl h ht hf hd hd2 hξ hζ hξhalf hz.symm)
  · exact ⟨ξ, hξ, Ne.symm hξhalf⟩

end Submission.Obl.root_characteristic_loop_common_access
