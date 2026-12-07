import Submission.Obl.br3_cartesian_projection_chart.Factors

namespace Submission.Obl.br3_cartesian_projection_chart

open Finset

theorem unit_mul_injective {ε : ℝ} (hε : |ε| = 1) :
    Function.Injective (fun x : ℝ => ε * x) := by
  apply mul_right_injective₀
  intro h
  simp [h] at hε

theorem unit_mul_card {ε : ℝ} (hε : |ε| = 1) (A : Finset ℝ) :
    (A.image (fun x => ε * x)).card = A.card :=
  card_image_of_injective _ (unit_mul_injective hε)

theorem unit_mul_abs_sub {ε : ℝ} (hε : |ε| = 1) (x y : ℝ) :
    |ε * x - ε * y| = |x - y| := by rw [← mul_sub, abs_mul, hε, one_mul]

theorem unit_mul_separated {δ ε : ℝ} (hε : |ε| = 1) (A : Finset ℝ)
    (hsep : ∀ x ∈ A, ∀ y ∈ A, x ≠ y → δ ≤ |x - y|) :
    ∀ x ∈ A.image (fun x => ε * x), ∀ y ∈ A.image (fun x => ε * x),
      x ≠ y → δ ≤ |x - y| := by
  classical
  intro x hx y hy hne
  obtain ⟨a, ha, rfl⟩ := mem_image.mp hx
  obtain ⟨b, hb, rfl⟩ := mem_image.mp hy
  rw [unit_mul_abs_sub hε]
  exact hsep a ha b hb (fun h => hne (congrArg (fun x => ε * x) h))

theorem unit_mul_interval {δ ε K q : ℝ} (hε : |ε| = 1) (A : Finset ℝ)
    (hA : ∀ y r : ℝ, δ ≤ r → r ≤ 1 →
      ((A.filter (fun x => |x - y| ≤ r)).card : ℝ) ≤ K * r ^ q * A.card) :
    ∀ y r : ℝ, δ ≤ r → r ≤ 1 →
      (((A.image (fun x => ε * x)).filter (fun x => |x - y| ≤ r)).card : ℝ) ≤
        K * r ^ q * (A.image (fun x => ε * x)).card := by
  classical
  intro y r hr hr1
  have hεsq : ε * ε = 1 := by
    rcases (abs_eq (show (0 : ℝ) ≤ 1 by norm_num)).mp hε with he | he <;> rw [he] <;> norm_num
  have heq (x : ℝ) : |ε * x - y| = |x - ε * y| := by
    calc
      |ε * x - y| = |ε * (x - ε * y)| := by rw [mul_sub, ← mul_assoc, hεsq, one_mul]
      _ = |x - ε * y| := by rw [abs_mul, hε, one_mul]
  rw [filter_image, card_image_of_injective _ (unit_mul_injective hε), unit_mul_card hε]
  simpa only [heq] using hA (ε * y) r hr hr1

theorem unit_mul_snd_injective {ε : ℝ} (hε : |ε| = 1) :
    Function.Injective (fun p : ℝ × ℝ => (p.1, ε * p.2)) := by
  intro x y hxy
  have h₁ : x.1 = y.1 := (Prod.mk.inj hxy).1
  have h₂ : ε * x.2 = ε * y.2 := (Prod.mk.inj hxy).2
  exact Prod.ext h₁ (unit_mul_injective hε h₂)

theorem unit_mul_graph_subset {ε : ℝ} {A B : Finset ℝ}
    {E : Finset (ℝ × ℝ)} (hE : E ⊆ A.product B) :
    E.image (fun p => (p.1, ε * p.2)) ⊆ A.product (B.image (fun x => ε * x)) := by
  classical
  intro e he
  obtain ⟨x, hx, rfl⟩ := mem_image.mp he
  have hx' := mem_product.mp (hE hx)
  exact mem_product.mpr ⟨hx'.1, mem_image_of_mem _ hx'.2⟩

end Submission.Obl.br3_cartesian_projection_chart
