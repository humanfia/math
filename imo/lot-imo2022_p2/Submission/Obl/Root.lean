import ChallengeDeps
import Submission.Helpers
open Imo2022P2

namespace Submission

/-! ## IMO 2022 Problem 2

Find all functions `f : ℝ+ → ℝ+` such that for each `x > 0` there is exactly one
`y > 0` with `x * f y + y * f x ≤ 2`. The answer is `f x = 1 / x`.

The proof writes `P x y` for the inequality and `g x` for the unique partner of `x`.
The key steps are:

* `P` is symmetric, hence `g (g x) = x`;
* if `x * f x ≤ 1` then `P x x` holds, so `g x = x`;
* if `x * f x > 1` then `x * f x * (g x * f (g x)) ≤ 1` (AM-GM), which forces
  `g x * f (g x) ≤ 1` and hence `g (g x) = g x`, a contradiction;
* so `x * f x ≤ 1` and `g x = x` for every `x`; then `x * f x < 1` is impossible
  by testing `y = x / (x * f x)`, so `x * f x = 1`.
-/

/-- AM-GM style estimate: if `a, b > 0` and `a + b ≤ 2`, then `a * b ≤ 1`. -/
private lemma mul_le_one_of_add_le_two {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (h : a + b ≤ 2) : a * b ≤ 1 := by
  nlinarith [sq_nonneg (a - b), sq_nonneg (a + b)]

/-- The problem's inequality, transported to `ℝ`. -/
private lemma posReal_ineq_iff {f : ℝ+ → ℝ+} {x y : ℝ+} :
    (x * f y + y * f x ≤ ⟨2, two_pos⟩) ↔
      ((x : ℝ) * (f y : ℝ) + (y : ℝ) * (f x : ℝ) ≤ 2) := by
  rw [← Subtype.coe_le_coe]
  simp

/-- Real-variable form of the problem: if `F` is positive on positives and for every
`x > 0` there is a unique `y > 0` with `x * F y + y * F x ≤ 2`, then `F x = 1 / x`
for every `x > 0`. -/
private lemma real_key (F : ℝ → ℝ) (hF : ∀ x, 0 < x → 0 < F x)
    (h : ∀ x, 0 < x → ∃! y, 0 < y ∧ x * F y + y * F x ≤ 2) :
    ∀ x, 0 < x → F x = 1 / x := by
  -- `G x` is the unique partner of `x` (junk value `0` for `x ≤ 0`).
  let G : ℝ → ℝ := fun x => if hx : 0 < x then (h x hx).choose else 0
  have G_pos : ∀ x (hx : 0 < x), 0 < G x := by
    intro x hx
    have := ((h x hx).choose_spec).1.1
    simpa [G, dif_pos hx] using this
  have G_spec : ∀ x (hx : 0 < x), x * F (G x) + G x * F x ≤ 2 := by
    intro x hx
    have := ((h x hx).choose_spec).1.2
    simpa [G, dif_pos hx] using this
  have G_unique : ∀ x (hx : 0 < x) (y : ℝ), 0 < y →
      x * F y + y * F x ≤ 2 → y = G x := by
    intro x hx y hy hxy
    have := ((h x hx).choose_spec).2 y ⟨hy, hxy⟩
    simpa [G, dif_pos hx] using this
  -- `G` is an involution on the positive reals.
  have G_invol : ∀ x (hx : 0 < x), G (G x) = x := by
    intro x hx
    have hgx : 0 < G x := G_pos x hx
    have hsym : G x * F x + x * F (G x) ≤ 2 := by
      have := G_spec x hx
      linarith
    have := G_unique (G x) hgx x hx hsym
    exact this.symm
  -- `H x = x * F x`.
  let H : ℝ → ℝ := fun x => x * F x
  have H_def : ∀ x, H x = x * F x := fun _ => rfl
  -- If `H x ≤ 1`, then `P x x` holds and so `G x = x`.
  have G_eq_self_of_le : ∀ x (hx : 0 < x), H x ≤ 1 → G x = x := by
    intro x hx hH
    have hP : x * F x + x * F x ≤ 2 := by
      have := H_def x
      linarith
    exact (G_unique x hx x hx hP).symm
  -- First main claim: `H x ≤ 1` for every `x > 0`.
  have H_le_one : ∀ x (hx : 0 < x), H x ≤ 1 := by
    intro x hx
    by_contra hcon
    have hxgt : 1 < H x := lt_of_not_ge hcon
    have hgx : 0 < G x := G_pos x hx
    have ha : 0 < x * F (G x) := mul_pos hx (hF (G x) hgx)
    have hb : 0 < G x * F x := mul_pos hgx (hF x hx)
    have hprod : (x * F (G x)) * (G x * F x) ≤ 1 :=
      mul_le_one_of_add_le_two ha hb (G_spec x hx)
    have hprod' : H x * H (G x) ≤ 1 := by
      have heq : (x * F (G x)) * (G x * F x) = H x * H (G x) := by
        simp only [H_def]
        ring
      linarith
    have hGlt : H (G x) < 1 := by
      by_contra hcon2
      push_neg at hcon2
      have hxpos : 0 < H x := by
        rw [H_def]
        exact mul_pos hx (hF x hx)
      nlinarith
    have hGy : G (G x) = G x := G_eq_self_of_le (G x) hgx hGlt.le
    have hGx_eq : G x = x := by
      have h1 := G_invol x hx
      rw [hGy] at h1
      exact h1
    have hPxx : x * F x + x * F x ≤ 2 := by
      have h2 := G_spec x hx
      rw [hGx_eq] at h2
      exact h2
    have hHle : H x ≤ 1 := by
      rw [H_def]
      linarith
    exact absurd hHle (not_le.mpr hxgt)
  -- Hence `G` is the identity on positives.
  have G_eq_self : ∀ x (hx : 0 < x), G x = x :=
    fun x hx => G_eq_self_of_le x hx (H_le_one x hx)
  -- Second main claim: `H x = 1` for every `x > 0`.
  have H_eq_one : ∀ x (hx : 0 < x), H x = 1 := by
    intro x hx
    have hHle : H x ≤ 1 := H_le_one x hx
    have hHpos : 0 < H x := by
      rw [H_def]
      exact mul_pos hx (hF x hx)
    refine le_antisymm hHle ?_
    by_contra hcon
    have hHlt : H x < 1 := lt_of_not_ge hcon
    have hy_pos : 0 < x / H x := div_pos hx hHpos
    have hy_ne : x / H x ≠ x := by
      intro hyx
      have hH1 : H x = 1 := by
        field_simp at hyx
        linarith
      linarith
    -- `y = x / H x` is not the unique partner, so `P x y` fails.
    have hQfalse : ¬ (x * F (x / H x) + (x / H x) * F x ≤ 2) := by
      intro hQ
      have hGy : x / H x = G x := G_unique x hx (x / H x) hy_pos hQ
      rw [G_eq_self x hx] at hGy
      exact hy_ne hGy
    have hQgt : 2 < x * F (x / H x) + (x / H x) * F x := lt_of_not_ge hQfalse
    have hxne : x ≠ 0 := ne_of_gt hx
    have hHne : H x ≠ 0 := ne_of_gt hHpos
    have hyFx : (x / H x) * F x = 1 := by
      have h1 : x * F x = H x := (H_def x).symm
      field_simp
      linarith
    have hxFy : x * F (x / H x) = H x * H (x / H x) := by
      have h1 : H (x / H x) = (x / H x) * F (x / H x) := H_def _
      rw [h1]
      field_simp
    have hprod_gt : 1 < H x * H (x / H x) := by
      rw [hyFx, hxFy] at hQgt
      linarith
    have hHy_le : H (x / H x) ≤ 1 := H_le_one (x / H x) hy_pos
    have hHy_pos : 0 < H (x / H x) := by
      rw [H_def]
      exact mul_pos hy_pos (hF _ hy_pos)
    nlinarith
  -- Conclude `F x = 1 / x`.
  intro x hx
  have hH : H x = 1 := H_eq_one x hx
  have hxne : x ≠ 0 := ne_of_gt hx
  rw [eq_div_iff hxne]
  show F x * x = 1
  rw [mul_comm]
  exact hH

theorem imo2022_p2 (f : ℝ+ → ℝ+) :
    f ∈ solution_set ↔
    ∀ x, ∃! y, x * f y + y * f x ≤ ⟨2, two_pos⟩ := by
  constructor
  · -- If `f x = 1 / x`, then for every `x` the only solution is `y = x`.
    intro hf
    simp only [solution_set, Set.mem_singleton_iff] at hf
    subst hf
    intro x
    refine ⟨x, ?_, ?_⟩
    · have h1 : x * (1 / x) = 1 := by rw [one_div, mul_inv_cancel]
      show x * (1 / x) + x * (1 / x) ≤ ⟨2, two_pos⟩
      rw [h1]
      rw [← Subtype.coe_le_coe]
      norm_num
    · intro y hy
      rw [posReal_ineq_iff] at hy
      have h1 : (x : ℝ) / (y : ℝ) + (y : ℝ) / (x : ℝ) ≤ 2 := by
        simpa [div_eq_mul_inv] using hy
      have hmain : (x : ℝ) ^ 2 + (y : ℝ) ^ 2 ≤ 2 * (x : ℝ) * (y : ℝ) := by
        have hxy : (0 : ℝ) < (x : ℝ) * (y : ℝ) := mul_pos x.2 y.2
        have hmul := mul_le_mul_of_nonneg_right h1 hxy.le
        have heq : ((x : ℝ) / (y : ℝ) + (y : ℝ) / (x : ℝ)) * ((x : ℝ) * (y : ℝ))
            = (x : ℝ) ^ 2 + (y : ℝ) ^ 2 := by
          have hx0 : (x : ℝ) ≠ 0 := ne_of_gt x.2
          have hy0 : (y : ℝ) ≠ 0 := ne_of_gt y.2
          field_simp
        rw [heq] at hmul
        linarith
      have hsq : ((x : ℝ) - (y : ℝ)) ^ 2 ≤ 0 := by nlinarith
      have hzero : (x : ℝ) - (y : ℝ) = 0 := by
        have h0 : ((x : ℝ) - (y : ℝ)) ^ 2 = 0 := le_antisymm hsq (sq_nonneg _)
        exact sq_eq_zero_iff.mp h0
      exact Subtype.ext (by linarith)
  · -- Conversely, the uniqueness forces `f x = 1 / x`.
    intro h
    let F : ℝ → ℝ := fun x => if hx : 0 < x then (f ⟨x, hx⟩ : ℝ) else 0
    have hF : ∀ x, 0 < x → 0 < F x := by
      intro x hx
      have hx' : F x = (f ⟨x, hx⟩ : ℝ) := by simp [F, dif_pos hx]
      rw [hx']
      exact (f ⟨x, hx⟩).2
    -- Transport the hypothesis to `ℝ`.
    have hR : ∀ x, 0 < x → ∃! y, 0 < y ∧ x * F y + y * F x ≤ 2 := by
      intro x hx
      obtain ⟨y, hyP, hyU⟩ := h ⟨x, hx⟩
      refine ⟨(y : ℝ), ⟨y.2, ?_⟩, ?_⟩
      · have hr : (x : ℝ) * (f y : ℝ) + (y : ℝ) * (f ⟨x, hx⟩ : ℝ) ≤ 2 := by
          have := (posReal_ineq_iff (f := f) (x := ⟨x, hx⟩) (y := y)).mp hyP
          simpa using this
        have hyF : F (y : ℝ) = (f y : ℝ) := by simp [F, dif_pos y.2]
        have hxF : F x = (f ⟨x, hx⟩ : ℝ) := by simp [F, dif_pos hx]
        rw [hyF, hxF]
        exact hr
      · intro z hz
        obtain ⟨hzpos, hzineq⟩ := hz
        have hPz : ⟨x, hx⟩ * f ⟨z, hzpos⟩ + ⟨z, hzpos⟩ * f ⟨x, hx⟩ ≤ ⟨2, two_pos⟩ := by
          rw [posReal_ineq_iff]
          have hzF : F z = (f ⟨z, hzpos⟩ : ℝ) := by simp [F, dif_pos hzpos]
          have hxF : F x = (f ⟨x, hx⟩ : ℝ) := by simp [F, dif_pos hx]
          rw [hzF, hxF] at hzineq
          simpa using hzineq
        have hzy : (⟨z, hzpos⟩ : ℝ+) = y := hyU ⟨z, hzpos⟩ hPz
        have := congrArg Subtype.val hzy
        simpa using this
    have key := real_key F hF hR
    funext x
    apply Subtype.ext
    have hval : F (x : ℝ) = (f x : ℝ) := by simp [F, dif_pos x.2]
    have hkx := key (x : ℝ) x.2
    rw [hval] at hkx
    rw [hkx]
    simp

end Submission
