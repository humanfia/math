import Mathlib
import Submission.Obl.SphereFlow__SurfaceParabolic__short_time.Charts

/-!
# Two-dimensional linear algebra for the geometric identification

* `gram_relations`, `trace_two_real`: for a pair `ξ = (p, q)`, `η = (r, s)` orthonormal for the
  Gram matrix `g = (g00 g01; g01 g11)`, the matrix `P = (p r; q s)` satisfies `P Pᵀ = g⁻¹`, so the
  trace of a bilinear form along the pair is its contraction with `g⁻¹`, and
  `(p s - q r)² det g = 1`.
* `sectional_two`: a four-linear form, skew in the first and in the last two arguments, evaluated
  on `(u, v, v, u)` with `u = p a + q b`, `v = r a + s b`.
* `eR2_expand`, `R2_expand`: coordinate expansions in the basis `ebE hdim j = (eR2 hdim).symm (eb j)`.
-/

open Set Filter Topology
open scoped ContDiff

namespace Submission.Obl.SphereFlow__SurfaceParabolic__short_time.Ident

section RealAlgebra

variable {g00 g01 g11 p q r s : ℝ}

/-- The relations `det P ^ 2 * det g = 1` and `P Pᵀ * det g = adj g` for a `g`-orthonormal pair
given by the columns of `P = (p r; q s)`. -/
theorem gram_relations
    (h1 : g00 * p * p + g01 * p * q + g01 * q * p + g11 * q * q = 1)
    (h2 : g00 * r * r + g01 * r * s + g01 * s * r + g11 * s * s = 1)
    (h3 : g00 * p * r + g01 * p * s + g01 * q * r + g11 * q * s = 0) :
    (p * s - q * r) ^ 2 * (g00 * g11 - g01 ^ 2) = 1 ∧
      q ^ 2 + s ^ 2 = g00 * (p * s - q * r) ^ 2 ∧
      p ^ 2 + r ^ 2 = g11 * (p * s - q * r) ^ 2 ∧
      p * q + r * s = -(g01 * (p * s - q * r) ^ 2) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · linear_combination (g00 * r * r + g01 * r * s + g01 * s * r + g11 * s * s) * h1 + h2 -
      (g00 * p * r + g01 * p * s + g01 * q * r + g11 * q * s) * h3
  · linear_combination (-s ^ 2) * h1 + (2 * s * q) * h3 + (-q ^ 2) * h2
  · linear_combination (-r ^ 2) * h1 + (2 * r * p) * h3 + (-p ^ 2) * h2
  · linear_combination (-s * r) * h1 + (s * p + q * r) * h3 + (-q * p) * h2

/-- The trace of a bilinear form along a `g`-orthonormal pair is its contraction with `g⁻¹`. -/
theorem trace_two_real {B00 B01 B10 B11 : ℝ}
    (h1 : g00 * p * p + g01 * p * q + g01 * q * p + g11 * q * q = 1)
    (h2 : g00 * r * r + g01 * r * s + g01 * s * r + g11 * s * s = 1)
    (h3 : g00 * p * r + g01 * p * s + g01 * q * r + g11 * q * s = 0) :
    p * p * B00 + p * q * B01 + q * p * B10 + q * q * B11 +
      (r * r * B00 + r * s * B01 + s * r * B10 + s * s * B11) =
    g11 / (g00 * g11 - g01 ^ 2) * B00 + -g01 / (g00 * g11 - g01 ^ 2) * B01 +
      (-g01 / (g00 * g11 - g01 ^ 2) * B10 + g00 / (g00 * g11 - g01 ^ 2) * B11) := by
  obtain ⟨hD, e00, e11, e01⟩ := gram_relations h1 h2 h3
  have hi : (g00 * g11 - g01 ^ 2)⁻¹ = (p * s - q * r) ^ 2 := (eq_inv_of_mul_eq_one_left hD).symm
  simp only [div_eq_mul_inv, hi]
  linear_combination B00 * e11 + (B01 + B10) * e01 + B11 * e00

end RealAlgebra

/-- A four-linear form which is skew in its first two and in its last two arguments, evaluated on
`(u, v, v, u)` for `u = p a + q b`, `v = r a + s b`. -/
theorem sectional_two {V : Type*} [AddCommGroup V] [Module ℝ V]
    (R : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ)
    (h₁ : ∀ a b c d, R a b c d = -R b a c d) (h₂ : ∀ a b c d, R a b c d = -R a b d c)
    (a b : V) (p q r s : ℝ) :
    R (p • a + q • b) (r • a + s • b) (r • a + s • b) (p • a + q • b) =
      (p * s - q * r) ^ 2 * R a b b a := by
  have haa : ∀ c d, R a a c d = 0 := fun c d => by linarith [h₁ a a c d]
  have hbb : ∀ c d, R b b c d = 0 := fun c d => by linarith [h₁ b b c d]
  have hcaa : ∀ c d, R c d a a = 0 := fun c d => by linarith [h₂ c d a a]
  have hcbb : ∀ c d, R c d b b = 0 := fun c d => by linarith [h₂ c d b b]
  have hba : ∀ c d, R b a c d = -R a b c d := fun c d => by linarith [h₁ a b c d]
  have hab' : ∀ c d, R c d a b = -R c d b a := fun c d => h₂ c d a b
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, haa, hbb,
    hcaa, hcbb, hba, hab']
  ring

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- The basis of the model space corresponding to the standard basis of `R2`. -/
noncomputable abbrev ebE (hdim : Module.finrank ℝ E = 2) (j : Fin 2) : E :=
  (eR2 hdim).symm (eb j)

theorem eR2_expand (hdim : Module.finrank ℝ E = 2) (v : E) :
    v = (eR2 hdim v) 0 • ebE hdim 0 + (eR2 hdim v) 1 • ebE hdim 1 := by
  apply (eR2 hdim).injective
  simp only [map_add, map_smul, ContinuousLinearEquiv.apply_symm_apply]
  ext i
  fin_cases i <;> simp

theorem R2_expand (v : R2) : v = v 0 • eb 0 + v 1 • eb 1 := by
  ext i
  fin_cases i <;> simp

/-- Expansion of a bilinear form in the basis `ebE`. -/
theorem bilin_expand (hdim : Module.finrank ℝ E = 2) (B : E →L[ℝ] E →L[ℝ] ℝ) (u v : E) :
    B u v = (eR2 hdim u) 0 * (eR2 hdim v) 0 * B (ebE hdim 0) (ebE hdim 0) +
      (eR2 hdim u) 0 * (eR2 hdim v) 1 * B (ebE hdim 0) (ebE hdim 1) +
      (eR2 hdim u) 1 * (eR2 hdim v) 0 * B (ebE hdim 1) (ebE hdim 0) +
      (eR2 hdim u) 1 * (eR2 hdim v) 1 * B (ebE hdim 1) (ebE hdim 1) := by
  conv_lhs => rw [eR2_expand hdim u, eR2_expand hdim v]
  simp only [map_add, map_smul, add_apply, smul_apply,
    smul_eq_mul]
  ring

section Gram

variable (hdim : Module.finrank ℝ E = 2)

/-- The determinant of a bilinear form in the basis `ebE`. -/
noncomputable def detB (G : E →L[ℝ] E →L[ℝ] ℝ) : ℝ :=
  G (ebE hdim 0) (ebE hdim 0) * G (ebE hdim 1) (ebE hdim 1) - G (ebE hdim 0) (ebE hdim 1) ^ 2

/-- The inverse matrix of a symmetric bilinear form in the basis `ebE`. -/
noncomputable def invB (G : E →L[ℝ] E →L[ℝ] ℝ) : Fin 2 → Fin 2 → ℝ :=
  ![![G (ebE hdim 1) (ebE hdim 1) / detB hdim G, -G (ebE hdim 0) (ebE hdim 1) / detB hdim G],
    ![-G (ebE hdim 0) (ebE hdim 1) / detB hdim G, G (ebE hdim 0) (ebE hdim 0) / detB hdim G]]

theorem invB_symm (G : E →L[ℝ] E →L[ℝ] ℝ) (j l : Fin 2) : invB hdim G j l = invB hdim G l j := by
  fin_cases j <;> fin_cases l <;> rfl

theorem invB_sum (G : E →L[ℝ] E →L[ℝ] ℝ) (c : Fin 2 → Fin 2 → ℝ) :
    ∑ j, ∑ l, invB hdim G j l * c j l =
      G (ebE hdim 1) (ebE hdim 1) / detB hdim G * c 0 0 +
        -G (ebE hdim 0) (ebE hdim 1) / detB hdim G * c 0 1 +
        (-G (ebE hdim 0) (ebE hdim 1) / detB hdim G * c 1 0 +
          G (ebE hdim 0) (ebE hdim 0) / detB hdim G * c 1 1) := by
  simp [invB, Fin.sum_univ_two]

/-- Coordinates of an orthonormal pair: `(p s - q r) ^ 2 * det G = 1`. -/
theorem det_orthonormal (G : E →L[ℝ] E →L[ℝ] ℝ) (hG : ∀ u v, G u v = G v u) {ξ η : E}
    (h1 : G ξ ξ = 1) (h2 : G η η = 1) (h3 : G ξ η = 0) :
    ((eR2 hdim ξ) 0 * (eR2 hdim η) 1 - (eR2 hdim ξ) 1 * (eR2 hdim η) 0) ^ 2 * detB hdim G = 1 := by
  rw [bilin_expand hdim G] at h1 h2 h3
  rw [hG (ebE hdim 1) (ebE hdim 0)] at h1 h2 h3
  exact (gram_relations (by linear_combination h1) (by linear_combination h2)
    (by linear_combination h3)).1

/-- The trace of a bilinear form along a `G`-orthonormal pair. -/
theorem trace_orthonormal (G B : E →L[ℝ] E →L[ℝ] ℝ) (hG : ∀ u v, G u v = G v u) {ξ η : E}
    (h1 : G ξ ξ = 1) (h2 : G η η = 1) (h3 : G ξ η = 0) :
    B ξ ξ + B η η = ∑ j, ∑ l, invB hdim G j l * B (ebE hdim j) (ebE hdim l) := by
  rw [bilin_expand hdim G] at h1 h2 h3
  rw [hG (ebE hdim 1) (ebE hdim 0)] at h1 h2 h3
  rw [bilin_expand hdim B ξ ξ, bilin_expand hdim B η η, invB_sum, detB]
  linear_combination trace_two_real (g00 := G (ebE hdim 0) (ebE hdim 0))
    (g01 := G (ebE hdim 0) (ebE hdim 1)) (g11 := G (ebE hdim 1) (ebE hdim 1))
    (p := (eR2 hdim ξ) 0) (q := (eR2 hdim ξ) 1) (r := (eR2 hdim η) 0) (s := (eR2 hdim η) 1)
    (B00 := B (ebE hdim 0) (ebE hdim 0))
    (B01 := B (ebE hdim 0) (ebE hdim 1)) (B10 := B (ebE hdim 1) (ebE hdim 0))
    (B11 := B (ebE hdim 1) (ebE hdim 1)) (by linear_combination h1) (by linear_combination h2)
    (by linear_combination h3)

theorem ebE_ne_zero (j : Fin 2) : ebE hdim j ≠ 0 := by
  intro h
  have h' := congrArg (fun v => (eR2 hdim v) j) h
  simp at h'

theorem detB_pos (G : E →L[ℝ] E →L[ℝ] ℝ) (hG : ∀ u v, G u v = G v u)
    (hpos : ∀ v, v ≠ 0 → 0 < G v v) : 0 < detB hdim G := by
  set g00 := G (ebE hdim 0) (ebE hdim 0) with hg00
  set g01 := G (ebE hdim 0) (ebE hdim 1) with hg01
  have h0 : 0 < g00 := hpos _ (ebE_ne_zero hdim 0)
  set w : E := g00 • ebE hdim 1 - g01 • ebE hdim 0 with hw
  have hw1 : (eR2 hdim w) 1 = g00 := by simp [hw]
  have hwne : w ≠ 0 := by
    intro h
    rw [h] at hw1
    simp at hw1
    linarith
  have hww := hpos w hwne
  have hexp : G w w = g00 * detB hdim G := by
    simp only [hw, map_sub, map_smul, sub_apply, smul_apply, smul_eq_mul, detB]
    rw [hG (ebE hdim 1) (ebE hdim 0)]
    ring
  rw [hexp] at hww
  exact pos_of_mul_pos_right hww h0.le

theorem invB_pos (G : E →L[ℝ] E →L[ℝ] ℝ) (hG : ∀ u v, G u v = G v u)
    (hpos : ∀ v, v ≠ 0 → 0 < G v v) (ξ : Fin 2 → ℝ) (hξ : ξ ≠ 0) :
    0 < ∑ j, ∑ l, invB hdim G j l * ξ j * ξ l := by
  set u : E := ξ 0 • ebE hdim 1 - ξ 1 • ebE hdim 0 with hu
  have hune : u ≠ 0 := by
    intro h
    apply hξ
    have h0 := congrArg (fun v => (eR2 hdim v) 0) h
    have h1 := congrArg (fun v => (eR2 hdim v) 1) h
    simp [hu] at h0 h1
    funext i
    fin_cases i
    · simpa using h1
    · simpa using h0
  have hd := detB_pos hdim G hG hpos
  have huu := hpos u hune
  have hexp : ∑ j, ∑ l, invB hdim G j l * ξ j * ξ l = G u u / detB hdim G := by
    simp only [invB, Fin.sum_univ_two, hu, map_sub, map_smul, sub_apply, smul_apply, smul_eq_mul]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    rw [hG (ebE hdim 1) (ebE hdim 0)]
    field_simp
    ring
  rw [hexp]
  exact div_pos huu hd

end Gram

end Submission.Obl.SphereFlow__SurfaceParabolic__short_time.Ident
