import Submission.Port.RealIrreducible
import Mathlib
import Submission.LeanPool.Brouwer.BrouwerProduct

-- v4.36 port: noncomputable section
noncomputable section


set_option backward.isDefEq.respectTransparency false

namespace Submission.Obl.nonsymmetric_parabolic_five_witness

/-- Brouwer's theorem in the coordinate cube used by the numerical certificate. -/
theorem cube_fixedPoint (F : (Fin 3 → ℝ) → (Fin 3 → ℝ))
    (hF : Continuous F)
    (hbox : ∀ x : Fin 3 → ℝ, (∀ i, |x i| ≤ 1) → ∀ i, |F x i| ≤ 1) :
    ∃ x : Fin 3 → ℝ, (∀ i, |x i| ≤ 1) ∧ F x = x := by
  let S := ProductSimplices (fun _ : Fin 3 => (2 : ℕ+))
  let decode : S → (Fin 3 → ℝ) := fun s i => 2 * (s i).val 0 - 1
  have hd : ∀ s : S, ∀ i, |decode s i| ≤ 1 := by
    intro s i
    have hn := (s i).property.1
    have he := (s i).property.2
    change (∑ j : Fin 2, (s i).val j) = 1 at he
    rw [Fin.sum_univ_two] at he
    rw [abs_le]
    dsimp [decode]
    constructor <;> linarith [hn 0, hn 1]
  let encode : (x : Fin 3 → ℝ) → (∀ i, |x i| ≤ 1) → S := fun x hx i =>
    ⟨![(x i + 1) / 2, (1 - x i) / 2], by
      constructor
      · intro j
        change 0 ≤ (![ (x i + 1) / 2, (1 - x i) / 2] : Fin 2 → ℝ) j
        fin_cases j <;> dsimp <;> have := abs_le.mp (hx i) <;> linarith
      · change (∑ j : Fin 2, (![ (x i + 1) / 2, (1 - x i) / 2] : Fin 2 → ℝ) j) = 1
        rw [Fin.sum_univ_two]
        dsimp
        ring⟩
  let G : S → S := fun s => encode (F (decode s)) (hbox _ (hd s))
  have hdc : Continuous decode := by
    apply continuous_pi
    intro i
    change Continuous (fun s : S => 2 * (s i).val (0 : Fin 2) - 1)
    have hi : Continuous (fun s : S => s i) := continuous_apply i
    have hi0 : Continuous (fun s : S => (s i).val (0 : Fin 2)) :=
      (continuous_apply (0 : Fin 2)).comp (continuous_subtype_val.comp hi)
    exact (continuous_const.mul hi0).sub continuous_const
  have hGc : Continuous G := by
    apply continuous_pi
    intro i
    apply Continuous.subtype_mk
    apply continuous_pi
    intro j
    fin_cases j
    · change Continuous (fun s : S => (F (decode s) i + 1) / 2)
      exact (((continuous_apply i).comp (hF.comp hdc)).add continuous_const).div_const 2
    · change Continuous (fun s : S => (1 - F (decode s) i) / 2)
      exact (continuous_const.sub ((continuous_apply i).comp (hF.comp hdc))).div_const 2
  obtain ⟨s, hs⟩ := Brouwer_Product (fun _ : Fin 3 => (2 : ℕ+)) G hGc
  refine ⟨decode s, hd s, ?_⟩
  funext i
  have he := congrArg (fun q : S => (q i).val 0) hs
  change (F (decode s) i + 1) / 2 = (s i).val 0 at he
  change F (decode s) i = 2 * (s i).val 0 - 1
  linarith

/-- An affine expression in the three normalized coordinates. -/
def affine (x : Fin 3 → ℝ) (a b c d : ℝ) : ℝ :=
  a + b * x 0 + c * x 1 + d * x 2

lemma affine_linear_bound {x : Fin 3 → ℝ} (hx : ∀ i, |x i| ≤ 1)
    (b c d : ℝ) : |b * x 0 + c * x 1 + d * x 2| ≤ |b| + |c| + |d| := by
  calc
    _ ≤ |b * x 0| + |c * x 1| + |d * x 2| := abs_add_three _ _ _
    _ ≤ |b| * 1 + |c| * 1 + |d| * 1 := by simp only [abs_mul]; gcongr <;> apply hx
    _ = _ := by ring

lemma affine_round_bound {x : Fin 3 → ℝ} (hx : ∀ i, |x i| ≤ 1)
    {v a b c d e A B C D E : ℝ} (hv : |v - affine x a b c d| ≤ e)
    (he : e + (|a - A| + |b - B| + |c - C| + |d - D|) ≤ E) :
    |v - affine x A B C D| ≤ E := by
  have hlin := affine_linear_bound hx (b - B) (c - C) (d - D)
  calc
    _ = |(v - affine x a b c d) + ((a - A) +
        ((b - B) * x 0 + (c - C) * x 1 + (d - D) * x 2))| := by congr 1; simp only [affine]; ring
    _ ≤ |v - affine x a b c d| + (|a - A| +
        |(b - B) * x 0 + (c - C) * x 1 + (d - D) * x 2|) :=
      (abs_add_le _ _).trans (add_le_add le_rfl (abs_add_le _ _))
    _ ≤ e + (|a - A| + (|b - B| + |c - C| + |d - D|)) := by gcongr
    _ ≤ E := by linarith

lemma affine_add_bound {x : Fin 3 → ℝ} (hx : ∀ i, |x i| ≤ 1)
    {v a b c d e w p q r s t A B C D E : ℝ}
    (hv : |v - affine x a b c d| ≤ e)
    (hw : |w - affine x p q r s| ≤ t)
    (he : e + t + (|a + p - A| + |b + q - B| + |c + r - C| + |d + s - D|) ≤ E) :
    |v + w - affine x A B C D| ≤ E := by
  apply affine_round_bound hx (a := a + p) (b := b + q) (c := c + r)
    (d := d + s) (e := e + t) _ he
  calc
    _ = |(v - affine x a b c d) + (w - affine x p q r s)| := by congr 1; simp only [affine]; ring
    _ ≤ |v - affine x a b c d| + |w - affine x p q r s| := abs_add_le _ _
    _ ≤ e + t := add_le_add hv hw

lemma affine_sub_bound {x : Fin 3 → ℝ} (hx : ∀ i, |x i| ≤ 1)
    {v a b c d e w p q r s t A B C D E : ℝ}
    (hv : |v - affine x a b c d| ≤ e)
    (hw : |w - affine x p q r s| ≤ t)
    (he : e + t + (|a - p - A| + |b - q - B| + |c - r - C| + |d - s - D|) ≤ E) :
    |v - w - affine x A B C D| ≤ E := by
  apply affine_round_bound hx (a := a - p) (b := b - q) (c := c - r)
    (d := d - s) (e := e + t) _ he
  calc
    _ = |(v - affine x a b c d) - (w - affine x p q r s)| := by congr 1; simp only [affine]; ring
    _ ≤ |v - affine x a b c d| + |w - affine x p q r s| := by simpa only [sub_eq_add_neg, abs_neg] using abs_add_le (v - affine x a b c d) (-(w - affine x p q r s))
    _ ≤ e + t := add_le_add hv hw

lemma affine_mul_bound {x : Fin 3 → ℝ} (hx : ∀ i, |x i| ≤ 1)
    {v a b c d e w p q r s t A B C D E : ℝ}
    (hv : |v - affine x a b c d| ≤ e)
    (hw : |w - affine x p q r s| ≤ t)
    (he : |a| * t + |p| * e + (|b| + |c| + |d| + e) * (|q| + |r| + |s| + t) +
      (|a * p - A| + |a * q + p * b - B| + |a * r + p * c - C| +
        |a * s + p * d - D|) ≤ E) :
    |v * w - affine x A B C D| ≤ E := by
  have hve : |v - a| ≤ |b| + |c| + |d| + e := by
    calc
      _ = |(b * x 0 + c * x 1 + d * x 2) + (v - affine x a b c d)| := by
        congr 1; simp only [affine]; ring
      _ ≤ |b * x 0 + c * x 1 + d * x 2| + |v - affine x a b c d| := abs_add_le _ _
      _ ≤ _ := add_le_add (affine_linear_bound hx b c d) hv
  have hwe : |w - p| ≤ |q| + |r| + |s| + t := by
    calc
      _ = |(q * x 0 + r * x 1 + s * x 2) + (w - affine x p q r s)| := by
        congr 1; simp only [affine]; ring
      _ ≤ |q * x 0 + r * x 1 + s * x 2| + |w - affine x p q r s| := abs_add_le _ _
      _ ≤ _ := add_le_add (affine_linear_bound hx q r s) hw
  apply affine_round_bound hx (a := a * p) (b := a * q + p * b)
    (c := a * r + p * c) (d := a * s + p * d) _ he
  calc
    _ = |a * (w - affine x p q r s) + p * (v - affine x a b c d) +
        (v - a) * (w - p)| := by congr 1; simp only [affine]; ring
    _ ≤ |a * (w - affine x p q r s)| + |p * (v - affine x a b c d)| +
        |(v - a) * (w - p)| := abs_add_three _ _ _
    _ ≤ _ := by
      have he0 : 0 ≤ e := (abs_nonneg _).trans hv
      have ht0 : 0 ≤ t := (abs_nonneg _).trans hw
      simp only [abs_mul]
      gcongr

end Submission.Obl.nonsymmetric_parabolic_five_witness
