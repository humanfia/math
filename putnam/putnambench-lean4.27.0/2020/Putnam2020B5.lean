import Mathlib

open Filter Topology Set

private lemma putnam_2020_b5_denom_ne (a : ℝ) : (a : ℂ) * Complex.I + 1 ≠ 0 := by
  intro h
  have hre := congrArg Complex.re h
  norm_num at hre

private lemma putnam_2020_b5_transform_identity (w0 w1 w2 w3 : ℂ)
    (h0 : w0 + 1 ≠ 0) (h1 : w1 + 1 ≠ 0) (h2 : w2 + 1 ≠ 0)
    (h3 : w3 + 1 ≠ 0) :
    3 - ((w0 - 1) / (w0 + 1)) - ((w1 - 1) / (w1 + 1))
      - ((w2 - 1) / (w2 + 1)) - ((w3 - 1) / (w3 + 1))
      + ((w0 - 1) / (w0 + 1)) * ((w1 - 1) / (w1 + 1))
        * ((w2 - 1) / (w2 + 1)) * ((w3 - 1) / (w3 + 1))
      = 4 * (2 + (w0 + w1 + w2 + w3)
          + (w0 * w1 + w0 * w2 + w0 * w3 + w1 * w2 + w1 * w3 + w2 * w3)) /
        ((w0 + 1) * (w1 + 1) * (w2 + 1) * (w3 + 1)) := by
  field_simp [h0, h1, h2, h3]
  ring

private lemma putnam_2020_b5_core_ne (a b c d : ℝ) :
    2 + ((a : ℂ) * Complex.I + (b : ℂ) * Complex.I + (c : ℂ) * Complex.I
        + (d : ℂ) * Complex.I)
      + (((a : ℂ) * Complex.I) * ((b : ℂ) * Complex.I)
        + ((a : ℂ) * Complex.I) * ((c : ℂ) * Complex.I)
        + ((a : ℂ) * Complex.I) * ((d : ℂ) * Complex.I)
        + ((b : ℂ) * Complex.I) * ((c : ℂ) * Complex.I)
        + ((b : ℂ) * Complex.I) * ((d : ℂ) * Complex.I)
        + ((c : ℂ) * Complex.I) * ((d : ℂ) * Complex.I)) ≠ 0 := by
  intro h
  have him := congrArg Complex.im h
  have hre := congrArg Complex.re h
  simp only [Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, zero_mul, mul_zero,
    mul_one, add_zero, sub_zero] at him hre
  norm_num at him hre
  ring_nf at him hre
  nlinarith [sq_nonneg a, sq_nonneg b, sq_nonneg c, sq_nonneg d]

private lemma putnam_2020_b5_transformed_ne (a b c d : ℝ) :
    3 - (((a : ℂ) * Complex.I - 1) / ((a : ℂ) * Complex.I + 1))
      - (((b : ℂ) * Complex.I - 1) / ((b : ℂ) * Complex.I + 1))
      - (((c : ℂ) * Complex.I - 1) / ((c : ℂ) * Complex.I + 1))
      - (((d : ℂ) * Complex.I - 1) / ((d : ℂ) * Complex.I + 1))
      + (((a : ℂ) * Complex.I - 1) / ((a : ℂ) * Complex.I + 1))
        * (((b : ℂ) * Complex.I - 1) / ((b : ℂ) * Complex.I + 1))
        * (((c : ℂ) * Complex.I - 1) / ((c : ℂ) * Complex.I + 1))
        * (((d : ℂ) * Complex.I - 1) / ((d : ℂ) * Complex.I + 1)) ≠ 0 := by
  intro h
  have ha := putnam_2020_b5_denom_ne a
  have hb := putnam_2020_b5_denom_ne b
  have hc := putnam_2020_b5_denom_ne c
  have hd := putnam_2020_b5_denom_ne d
  rw [putnam_2020_b5_transform_identity ((a : ℂ) * Complex.I) ((b : ℂ) * Complex.I)
    ((c : ℂ) * Complex.I) ((d : ℂ) * Complex.I) ha hb hc hd] at h
  have hden : ((a : ℂ) * Complex.I + 1) * ((b : ℂ) * Complex.I + 1)
      * ((c : ℂ) * Complex.I + 1) * ((d : ℂ) * Complex.I + 1) ≠ 0 := by
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero ha hb) hc) hd
  rcases div_eq_zero_iff.mp h with hnum | hdenzero
  · exact putnam_2020_b5_core_ne a b c d ((mul_eq_zero.mp hnum).resolve_left (by norm_num))
  · exact hden hdenzero

private lemma putnam_2020_b5_cayley_re_zero (u : ℂ) (hu : ‖u‖ = 1) (hu1 : u ≠ 1) :
    (((1 + u) / (1 - u)).re) = 0 := by
  have hnormSq : Complex.normSq u = 1 := by
    rw [Complex.normSq_eq_norm_sq, hu]
    norm_num
  have hcoords : u.re * u.re + u.im * u.im = 1 := by
    simpa [Complex.normSq_apply] using hnormSq
  have hden : Complex.normSq (1 - u) ≠ 0 := by
    intro h
    apply hu1
    have hsub : 1 - u = 0 := Complex.normSq_eq_zero.mp h
    exact (sub_eq_zero.mp hsub).symm
  rw [Complex.div_re]
  field_simp [hden]
  simp only [Complex.add_re, Complex.sub_re, Complex.one_re, Complex.add_im, Complex.sub_im,
    Complex.one_im]
  nlinarith

private lemma putnam_2020_b5_cayley_solve (u : ℂ) (hu1 : u ≠ 1) :
    u = (((1 + u) / (1 - u)) - 1) / (((1 + u) / (1 - u)) + 1) := by
  have hden : 1 - u ≠ 0 := by
    intro h
    apply hu1
    exact (sub_eq_zero.mp h).symm
  field_simp [hden]
  ring

private lemma putnam_2020_b5_cayley_param (u : ℂ) (hu : ‖u‖ = 1) (hu1 : u ≠ 1) :
    ∃ a : ℝ, u = ((a : ℂ) * Complex.I - 1) / ((a : ℂ) * Complex.I + 1) := by
  let w : ℂ := (1 + u) / (1 - u)
  refine ⟨w.im, ?_⟩
  have hwre : w.re = 0 := by
    simpa [w] using putnam_2020_b5_cayley_re_zero u hu hu1
  have hw : w = (w.im : ℂ) * Complex.I := by
    apply Complex.ext
    · simp [hwre]
    · simp
  calc
    u = (w - 1) / (w + 1) := by
      simpa [w] using putnam_2020_b5_cayley_solve u hu1
    _ = ((w.im : ℂ) * Complex.I - 1) / ((w.im : ℂ) * Complex.I + 1) := by
      conv_lhs => rw [hw]

/--
For $j \in \{1, 2, 3, 4\}$, let $z_j$ be a complex number with $|z_j| = 1$ and $z_j \neq 1$. Prove that \[ 3 - z_1 - z_2 - z_3 - z_4 + z_1 z_2 z_3 z_4 \neq 0. \]
-/
theorem putnam_2020_b5
(z : Fin 4 → ℂ)
(hzle1 : ∀ n, ‖z n‖ = 1)
(hzne1 : ∀ n, z n ≠ 1)
: 3 - z 0 - z 1 - z 2 - z 3 + (z 0) * (z 1) * (z 2) * (z 3) ≠ 0:=
by
  rcases putnam_2020_b5_cayley_param (z 0) (hzle1 0) (hzne1 0) with ⟨a, ha⟩
  rcases putnam_2020_b5_cayley_param (z 1) (hzle1 1) (hzne1 1) with ⟨b, hb⟩
  rcases putnam_2020_b5_cayley_param (z 2) (hzle1 2) (hzne1 2) with ⟨c, hc⟩
  rcases putnam_2020_b5_cayley_param (z 3) (hzle1 3) (hzne1 3) with ⟨d, hd⟩
  rw [ha, hb, hc, hd]
  exact putnam_2020_b5_transformed_ne a b c d
