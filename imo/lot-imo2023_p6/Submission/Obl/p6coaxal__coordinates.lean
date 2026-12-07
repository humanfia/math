import Mathlib
import ChallengeDeps
import Submission.Obl.p6coaxal__coordinates.Basic
set_option linter.unusedVariables false
set_option maxHeartbeats 2000000

/-!
# `Submission.p6coaxal.coordinates`

Given a similarity `f` of the configuration to the model triangle `(1, ω, ω²)`, the points
`A₁, B₁, C₁` have model coordinates `p, q·ω, r·ω²` with `p, q, r ∈ (-1/2, 1)` pairwise distinct,
and the intersection points `A₂, B₂, C₂` have the explicit model coordinates.

The proof is a direct computation in the model `ℂ`: the equidistance hypotheses put
`f A₁, f B₁, f C₁` on the three medians (the perpendicular bisectors of the sides of the model
triangle), the interior hypotheses give the range and scaleneness gives the distinctness; the
definitions of `A₂, B₂, C₂` as intersections of lines are then solved in the real coordinates
`z = X + Y·ω`.
-/

namespace Submission.Obl.p6coaxal__coordinates

/-- The image under an affine map of a point on a line lies on the image line. -/
lemma image_mem_line {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [MetricSpace P] [NormedAddTorsor V P] (f : P →ᵃ[ℝ] ℂ) {X Y Z : P} {a b : ℂ}
    (h : Z ∈ affineSpan ℝ ({X, Y} : Set P)) (hX : f X = a) (hY : f Y = b) :
    f Z ∈ affineSpan ℝ ({a, b} : Set ℂ) := by
  have h1 : f Z ∈ AffineSubspace.map f (affineSpan ℝ ({X, Y} : Set P)) :=
    AffineSubspace.mem_map_of_mem f h
  rw [AffineSubspace.map_span] at h1
  have himg : f '' ({X, Y} : Set P) = ({a, b} : Set ℂ) := by
    ext z
    simp only [Set.mem_image, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨w, rfl | rfl, rfl⟩
      · exact Or.inl hX
      · exact Or.inr hY
    · rintro (rfl | rfl)
      · exact ⟨X, Or.inl rfl, hX⟩
      · exact ⟨Y, Or.inr rfl, hY⟩
  rwa [himg] at h1

/-- If the image distances agree, then the original distances agree (for a similarity). -/
lemma dist_eq_of_similarity {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [MetricSpace P] [NormedAddTorsor V P] {f : P →ᵃ[ℝ] ℂ} {c : ℝ} (hc : 0 < c)
    (hf : ∀ x y : P, dist (f x) (f y) = c * dist x y) {x y u v : P}
    (h : dist (f x) (f y) = dist (f u) (f v)) : dist x y = dist u v := by
  have h1 := hf x y
  have h2 := hf u v
  nlinarith

end Submission.Obl.p6coaxal__coordinates

open Submission.Obl.p6coaxal__coordinates

theorem Submission.p6coaxal.coordinates : ∀ {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace P] [NormedAddTorsor V P] [Fact (Module.finrank ℝ V = 2)] (A B C A₁ B₁ C₁ A₂ B₂ C₂ : P) (hABC : AffineIndependent ℝ ![A, B, C]) (hA₁ : A₁ ∈ (⟨![A, B, C], hABC⟩ : Affine.Triangle ℝ P).interior) (hB₁ : B₁ ∈ (⟨![A, B, C], hABC⟩ : Affine.Triangle ℝ P).interior) (hC₁ : C₁ ∈ (⟨![A, B, C], hABC⟩ : Affine.Triangle ℝ P).interior) (hBA : dist B A₁ = dist A₁ C) (hCB : dist C B₁ = dist B₁ A) (hAC : dist A C₁ = dist C₁ B) (hA₂ : A₂ ∈ affineSpan ℝ ({B, C₁} : Set P) ⊓ affineSpan ℝ ({C, B₁} : Set P)) (hB₂ : B₂ ∈ affineSpan ℝ ({C, A₁} : Set P) ⊓ affineSpan ℝ ({A, C₁} : Set P)) (hC₂ : C₂ ∈ affineSpan ℝ ({A, B₁} : Set P) ⊓ affineSpan ℝ ({B, A₁} : Set P)) (hInd : AffineIndependent ℝ ![A₁, B₁, C₁]) (hSc : (⟨![A₁, B₁, C₁], hInd⟩ : Affine.Triangle ℝ P).Scalene) (f : P →ᵃ[ℝ] Complex) (c : ℝ) (hc : 0 < c) (hf : ∀ x y : P, dist (f x) (f y) = c * dist x y) (hfA : f A = 1) (hfB : f B = (Complex.exp ((2 * Real.pi / 3) * Complex.I))) (hfC : f C = (Complex.exp ((2 * Real.pi / 3) * Complex.I)) ^ 2), ∃ p q r : ℝ, p ∈ Set.Ioo (-1/2 : ℝ) 1 ∧ q ∈ Set.Ioo (-1/2 : ℝ) 1 ∧ r ∈ Set.Ioo (-1/2 : ℝ) 1 ∧ p ≠ q ∧ q ≠ r ∧ r ≠ p ∧ f A₁ = (p : ℂ) ∧ f B₁ = (q : ℂ) * (Complex.exp ((2 * Real.pi / 3) * Complex.I)) ∧ f C₁ = (r : ℂ) * (Complex.exp ((2 * Real.pi / 3) * Complex.I)) ^ 2 ∧ f A₂ = (((-(r * (1 - q)) / (1 - q * r) : ℝ) : ℂ) + (((q - r) / (1 - q * r) : ℝ) : ℂ) * (Complex.exp ((2 * Real.pi / 3) * Complex.I))) ∧ f B₂ = ((((p - r) / (1 - p * r) : ℝ) : ℂ) + ((-(r * (1 - p)) / (1 - p * r) : ℝ) : ℂ) * (Complex.exp ((2 * Real.pi / 3) * Complex.I))) ∧ f C₂ = (((p * (1 - q) / (1 - p * q) : ℝ) : ℂ) + ((q * (1 - p) / (1 - p * q) : ℝ) : ℂ) * (Complex.exp ((2 * Real.pi / 3) * Complex.I))) := by
  intro V P _ _ _ _ _ A B C A₁ B₁ C₁ A₂ B₂ C₂ hABC hA₁int hB₁int hC₁int hBA hCB hAC hA₂ hB₂ hC₂ hInd hSc f c hc hf hfA hfB hfC
  have hfA' : f A = 1 := hfA
  have hfB' : f B = w := by simpa [w] using hfB
  have hfC' : f C = w^2 := by simpa [w] using hfC
  -- injectivity of `f`
  have hf_inj : Function.Injective f := by
    intro x y hxy
    have h0 : dist (f x) (f y) = 0 := by rw [hxy, dist_self]
    rw [hf x y] at h0
    have hd : dist x y = 0 := by nlinarith
    exact dist_eq_zero.mp hd
  -- `f A₁`, `f B₁`, `f C₁` are real multiples of `1`, `ω`, `ω²`
  have hA₁_d : dist w (f A₁) = dist (f A₁) (w^2) := by
    have h : dist (f B) (f A₁) = dist (f A₁) (f C) := by rw [hf B A₁, hf A₁ C, hBA]
    simpa [hfB', hfC'] using h
  obtain ⟨p, hp⟩ := real_of_dist_eq (f A₁) hA₁_d
  have hB₁_d : dist (w^2) (f B₁) = dist (f B₁) 1 := by
    have h : dist (f C) (f B₁) = dist (f B₁) (f A) := by rw [hf C B₁, hf B₁ A, hCB]
    simpa [hfA', hfC'] using h
  obtain ⟨q, hq⟩ := exists_smul_w_of_dist (f B₁) hB₁_d
  have hC₁_d : dist 1 (f C₁) = dist (f C₁) w := by
    have h : dist (f A) (f C₁) = dist (f C₁) (f B) := by rw [hf A C₁, hf C₁ B, hAC]
    simpa [hfA', hfB'] using h
  obtain ⟨r, hr⟩ := exists_smul_w_sq_of_dist (f C₁) hC₁_d
  -- barycentric coordinates of the three points in the model triangle
  obtain ⟨wtA, hsumA, hIA, heqA⟩ := exists_weights_of_mem_interior f hf_inj hA₁int hfA' hfB' hfC'
  obtain ⟨wtB, hsumB, hIB, heqB⟩ := exists_weights_of_mem_interior f hf_inj hB₁int hfA' hfB' hfC'
  obtain ⟨wtC, hsumC, hIC, heqC⟩ := exists_weights_of_mem_interior f hf_inj hC₁int hfA' hfB' hfC'
  -- the range of `p`, `q`, `r`
  have hsumA3 : wtA 0 + wtA 1 + wtA 2 = 1 := by
    have h := hsumA; rw [Fin.sum_univ_three] at h; exact h
  have hsumB3 : wtB 0 + wtB 1 + wtB 2 = 1 := by
    have h := hsumB; rw [Fin.sum_univ_three] at h; exact h
  have hsumC3 : wtC 0 + wtC 1 + wtC 2 = 1 := by
    have h := hsumC; rw [Fin.sum_univ_three] at h; exact h
  have hAX : lcX (f A₁) = wtA 0 - wtA 2 := by
    rw [heqA, map_add, map_add, lcX_ofReal_mul, lcX_ofReal_mul, lcX_ofReal_mul, lcX_one,
      lcX_w, lcX_w_sq]
    ring
  have hAY : lcY (f A₁) = wtA 1 - wtA 2 := by
    rw [heqA, map_add, map_add, lcY_ofReal_mul, lcY_ofReal_mul, lcY_ofReal_mul, lcY_one,
      lcY_w, lcY_w_sq]
    ring
  have hpX : p = wtA 0 - wtA 2 := by
    rw [← hAX, hp, lcX_ofReal]
  have hpY : wtA 1 = wtA 2 := by
    have h : lcY (f A₁) = 0 := by rw [hp, lcY_ofReal]
    rw [hAY] at h
    linarith
  have hp_mem : p ∈ Set.Ioo (-1/2 : ℝ) 1 :=
    bounds_of_weights (wtA 0) (wtA 1) (wtA 2) p hsumA3 (hIA 0).1 (hIA 1).1 (hIA 2).1 hpY hpX
  have hBX : lcX (f B₁) = wtB 0 - wtB 2 := by
    rw [heqB, map_add, map_add, lcX_ofReal_mul, lcX_ofReal_mul, lcX_ofReal_mul, lcX_one,
      lcX_w, lcX_w_sq]
    ring
  have hBY : lcY (f B₁) = wtB 1 - wtB 2 := by
    rw [heqB, map_add, map_add, lcY_ofReal_mul, lcY_ofReal_mul, lcY_ofReal_mul, lcY_one,
      lcY_w, lcY_w_sq]
    ring
  have hqX : wtB 0 = wtB 2 := by
    have h : lcX (f B₁) = 0 := by rw [hq, lcX_ofReal_mul, lcX_w, mul_zero]
    rw [hBX] at h
    linarith
  have hqY : q = wtB 1 - wtB 2 := by
    have h : lcY (f B₁) = q := by rw [hq, lcY_ofReal_mul, lcY_w, mul_one]
    rw [hBY] at h
    exact h.symm
  have hq_mem : q ∈ Set.Ioo (-1/2 : ℝ) 1 :=
    bounds_of_weights (wtB 1) (wtB 0) (wtB 2) q (by linarith) (hIB 1).1 (hIB 0).1 (hIB 2).1
      hqX (by linarith)
  have hCX : lcX (f C₁) = wtC 0 - wtC 2 := by
    rw [heqC, map_add, map_add, lcX_ofReal_mul, lcX_ofReal_mul, lcX_ofReal_mul, lcX_one,
      lcX_w, lcX_w_sq]
    ring
  have hCY : lcY (f C₁) = wtC 1 - wtC 2 := by
    rw [heqC, map_add, map_add, lcY_ofReal_mul, lcY_ofReal_mul, lcY_ofReal_mul, lcY_one,
      lcY_w, lcY_w_sq]
    ring
  have hrX : -r = wtC 0 - wtC 2 := by
    have h : lcX (f C₁) = -r := by rw [hr, lcX_ofReal_mul, lcX_w_sq]; ring
    rw [hCX] at h
    exact h.symm
  have hrY : -r = wtC 1 - wtC 2 := by
    have h : lcY (f C₁) = -r := by rw [hr, lcY_ofReal_mul, lcY_w_sq]; ring
    rw [hCY] at h
    exact h.symm
  have hr_eq : wtC 0 = wtC 1 := by linarith
  have hr_mem : r ∈ Set.Ioo (-1/2 : ℝ) 1 :=
    bounds_of_weights (wtC 2) (wtC 1) (wtC 0) r (by linarith) (hIC 2).1 (hIC 1).1 (hIC 0).1
      (by linarith) (by linarith)
  -- pairwise distinctness from scaleneness
  have hpq : p ≠ q := by
    intro hpq
    have hd : dist ((q:ℂ)*w) ((r:ℂ)*(w^2)) = dist ((r:ℂ)*(w^2)) (q:ℂ) := by
      apply dist_eq_of_normSq_sub_eq
      rw [normSq_mul_w_sub_mul_w_sq, normSq_mul_w_sq_sub]
      ring
    have h1 : dist (f B₁) (f C₁) = dist (f C₁) (f A₁) := by
      rw [hq, hr, hp, hpq]
      exact hd
    have h3 : dist B₁ C₁ = dist C₁ A₁ :=
      dist_eq_of_similarity hc hf h1
    exact (hSc.dist_ne (i₁ := 1) (i₂ := 2) (i₃ := 2) (i₄ := 0)
      (by decide) (by decide) (by decide) (by decide)) h3
  have hqr : q ≠ r := by
    intro hqr
    have hd : dist (p:ℂ) ((q:ℂ)*w) = dist ((r:ℂ)*(w^2)) (p:ℂ) := by
      rw [hqr]
      apply dist_eq_of_normSq_sub_eq
      rw [normSq_sub_mul_w, normSq_mul_w_sq_sub]
      ring
    have h1 : dist (f A₁) (f B₁) = dist (f C₁) (f A₁) := by
      rw [hq, hr, hp]
      exact hd
    have h3 : dist A₁ B₁ = dist C₁ A₁ :=
      dist_eq_of_similarity hc hf h1
    exact (hSc.dist_ne (i₁ := 0) (i₂ := 1) (i₃ := 2) (i₄ := 0)
      (by decide) (by decide) (by decide) (by decide)) h3
  have hrp : r ≠ p := by
    intro hrp
    have hd : dist (p:ℂ) ((q:ℂ)*w) = dist ((q:ℂ)*w) ((r:ℂ)*(w^2)) := by
      rw [hrp]
      apply dist_eq_of_normSq_sub_eq
      rw [normSq_sub_mul_w, normSq_mul_w_sub_mul_w_sq]
      ring
    have h1 : dist (f A₁) (f B₁) = dist (f B₁) (f C₁) := by
      rw [hq, hr, hp]
      exact hd
    have h3 : dist A₁ B₁ = dist B₁ C₁ :=
      dist_eq_of_similarity hc hf h1
    exact (hSc.dist_ne (i₁ := 0) (i₂ := 1) (i₃ := 1) (i₄ := 2)
      (by decide) (by decide) (by decide) (by decide)) h3
  -- the coordinates of `A₂`
  have hA₂l1 : f A₂ ∈ affineSpan ℝ ({w, (r:ℂ)*(w^2)} : Set ℂ) :=
    image_mem_line f hA₂.1 hfB' hr
  have hA₂l2 : f A₂ ∈ affineSpan ℝ ({(w^2), (q:ℂ)*w} : Set ℂ) :=
    image_mem_line f hA₂.2 hfC' hq
  have eA1 : (1 + r) * lcX (f A₂) - r * lcY (f A₂) + r = 0 := by
    have h := line_equation hA₂l1
    simp only [lcX_ofReal_mul, lcY_ofReal_mul, lcX_w, lcY_w, lcX_w_sq, lcY_w_sq] at h
    nlinarith
  have eA2 : (1 + q) * lcX (f A₂) - lcY (f A₂) + q = 0 := by
    have h := line_equation hA₂l2
    simp only [lcX_ofReal_mul, lcY_ofReal_mul, lcX_w, lcY_w, lcX_w_sq, lcY_w_sq] at h
    nlinarith
  have hqr_ne : 1 - q * r ≠ 0 := (one_sub_mul_pos hq_mem hr_mem).ne'
  have hA2X : lcX (f A₂) = -(r * (1 - q)) / (1 - q * r) := by
    rw [eq_div_iff hqr_ne]
    linear_combination eA1 - r * eA2
  have hA2Y : lcY (f A₂) = (q - r) / (1 - q * r) := by
    rw [eq_div_iff hqr_ne]
    linear_combination (1 + q) * eA1 - (1 + r) * eA2
  have hA₂formula : f A₂ = ((-(r * (1 - q)) / (1 - q * r) : ℝ) : ℂ) +
      (((q - r) / (1 - q * r) : ℝ) : ℂ) * w := by
    have h := Submission.Obl.p6coaxal__coordinates.repr (f A₂)
    rw [hA2X, hA2Y] at h
    exact h.symm
  -- the coordinates of `B₂`
  have hB₂l1 : f B₂ ∈ affineSpan ℝ ({(w^2), (p:ℂ)} : Set ℂ) :=
    image_mem_line f hB₂.1 hfC' hp
  have hB₂l2 : f B₂ ∈ affineSpan ℝ ({(1:ℂ), (r:ℂ)*(w^2)} : Set ℂ) :=
    image_mem_line f hB₂.2 hfA' hr
  have eB1 : lcX (f B₂) - (p + 1) * lcY (f B₂) - p = 0 := by
    have h := line_equation hB₂l1
    simp only [lcX_ofReal_mul, lcY_ofReal_mul, lcX_w, lcY_w, lcX_w_sq, lcY_w_sq, lcX_ofReal,
      lcY_ofReal] at h
    nlinarith
  have eB2 : -r * (lcX (f B₂) - 1) + (r + 1) * lcY (f B₂) = 0 := by
    have h := line_equation hB₂l2
    simp only [lcX_ofReal_mul, lcY_ofReal_mul, lcX_w, lcY_w, lcX_w_sq, lcY_w_sq, lcX_one,
      lcY_one, lcX_ofReal, lcY_ofReal] at h
    nlinarith
  have hpr_ne : 1 - p * r ≠ 0 := (one_sub_mul_pos hp_mem hr_mem).ne'
  have hB2X : lcX (f B₂) = (p - r) / (1 - p * r) := by
    rw [eq_div_iff hpr_ne]
    linear_combination (r + 1) * eB1 + (p + 1) * eB2
  have hB2Y : lcY (f B₂) = -(r * (1 - p)) / (1 - p * r) := by
    rw [eq_div_iff hpr_ne]
    linear_combination r * eB1 + eB2
  have hB₂formula : f B₂ = (((p - r) / (1 - p * r) : ℝ) : ℂ) +
      ((-(r * (1 - p)) / (1 - p * r) : ℝ) : ℂ) * w := by
    have h := Submission.Obl.p6coaxal__coordinates.repr (f B₂)
    rw [hB2X, hB2Y] at h
    exact h.symm
  -- the coordinates of `C₂`
  have hC₂l1 : f C₂ ∈ affineSpan ℝ ({(1:ℂ), (q:ℂ)*w} : Set ℂ) :=
    image_mem_line f hC₂.1 hfA' hq
  have hC₂l2 : f C₂ ∈ affineSpan ℝ ({w, (p:ℂ)} : Set ℂ) :=
    image_mem_line f hC₂.2 hfB' hp
  have eC1 : q * (lcX (f C₂) - 1) + lcY (f C₂) = 0 := by
    have h := line_equation hC₂l1
    simp only [lcX_ofReal_mul, lcY_ofReal_mul, lcX_w, lcY_w, lcX_w_sq, lcY_w_sq, lcX_one,
      lcY_one, lcX_ofReal, lcY_ofReal] at h
    nlinarith
  have eC2 : lcX (f C₂) + p * lcY (f C₂) - p = 0 := by
    have h := line_equation hC₂l2
    simp only [lcX_ofReal_mul, lcY_ofReal_mul, lcX_w, lcY_w, lcX_w_sq, lcY_w_sq, lcX_ofReal,
      lcY_ofReal] at h
    nlinarith
  have hpq_ne : 1 - p * q ≠ 0 := (one_sub_mul_pos hp_mem hq_mem).ne'
  have hC2X : lcX (f C₂) = p * (1 - q) / (1 - p * q) := by
    rw [eq_div_iff hpq_ne]
    linear_combination eC2 - p * eC1
  have hC2Y : lcY (f C₂) = q * (1 - p) / (1 - p * q) := by
    rw [eq_div_iff hpq_ne]
    linear_combination eC1 - q * eC2
  have hC₂formula : f C₂ = ((p * (1 - q) / (1 - p * q) : ℝ) : ℂ) +
      ((q * (1 - p) / (1 - p * q) : ℝ) : ℂ) * w := by
    have h := Submission.Obl.p6coaxal__coordinates.repr (f C₂)
    rw [hC2X, hC2Y] at h
    exact h.symm
  refine ⟨p, q, r, hp_mem, hq_mem, hr_mem, hpq, hqr, hrp, hp, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [w] using hq
  · simpa [w] using hr
  · simpa [w] using hA₂formula
  · simpa [w] using hB₂formula
  · simpa [w] using hC₂formula
