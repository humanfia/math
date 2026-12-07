import Submission.Obl.SphereFlow__PIC__null_mixed_sum.Variation
import Submission.Obl.SphereFlow__PIC__null_mixed_sum.Algebra

namespace Submission.Obl.SphereFlow__PIC__null_mixed_sum

open Finset
open Submission.Obl.SphereFlow__PIC2__flat_extension_model

/-- The four first variations, normalized with the complementary index last. -/
theorem null_mixed_equations {n : ℕ} (R : Tensor n) (hR : Algebraic R) (hpic : PIC R)
    (r : Fin 4 → Fin n) (hr : Function.Injective r)
    (hnull : isotropic R (fun c => basis (r c)) = 0)
    (q : Fin n) (hq : ∀ c, r c ≠ q) :
    (-R (r 0) (r 2) (r 2) q - R (r 0) (r 3) (r 3) q +
      R (r 2) (r 3) (r 1) q = 0) ∧
    (-R (r 1) (r 2) (r 2) q - R (r 1) (r 3) (r 3) q -
      R (r 2) (r 3) (r 0) q = 0) ∧
    (R (r 0) (r 1) (r 3) q + R (r 0) (r 2) (r 0) q +
      R (r 1) (r 2) (r 1) q = 0) ∧
    (-R (r 0) (r 1) (r 2) q + R (r 0) (r 3) (r 0) q +
      R (r 1) (r 3) (r 1) q = 0) := by
  have hm := null_rotation_firstVariation R hpic r hr hnull q hq
  have move₁ (i j k : Fin n) : R q i j k = -R j k i q := by
    rw [hR.1 q i j k, hR.2.1 i q j k]
  have move₂ (i j k : Fin n) : R i q j k = R j k i q := hR.2.1 i q j k
  have move₃ (i j k : Fin n) : R i j q k = -R i j k q := right_skew R hR i j q k
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h := hm 0
    norm_num [firstVariation, contract, basis] at h
    simp only [move₁, move₃] at h
    linarith
  · have h := hm 1
    norm_num [firstVariation, contract, basis] at h
    simp only [move₁, move₂, move₃] at h
    linarith
  · have h := hm 2
    norm_num [firstVariation, contract, basis] at h
    simp only [move₂, move₃] at h
    linarith
  · have h := hm 3
    norm_num [firstVariation, contract, basis] at h
    simp only [move₂] at h
    linarith

theorem null_mixed_four {n : ℕ} (R : Tensor n) (hR : Algebraic R) (hpic : PIC R)
    (r : Fin 4 → Fin n) (hr : Function.Injective r)
    (hnull : isotropic R (fun c => basis (r c)) = 0)
    (q : Fin n) (hq : ∀ c, r c ≠ q) :
    (∑ p : Fin 4, (residual R r (r p) q + residual R r q (r p))) = 0 := by
  obtain ⟨h0,h1,h2,h3⟩ := null_mixed_equations R hR hpic r hr hnull q hq
  simp_rw [residual_symm R hR r q]
  rw [sum_add_distrib, residual_four_sum R hR r q h0 h1 h2 h3, zero_add]

/-- Reindex the coordinate four-plane by `Fin 4`. -/
theorem sum_first_four {n : ℕ} (hn : 4 ≤ n) (f : Fin n → ℝ) :
    (∑ p ∈ univ.filter (fun p : Fin n => p.val < 4), f p) =
      ∑ a : Fin 4, f (Fin.castLE hn a) := by
  symm
  apply sum_bij (fun a _ => Fin.castLE hn a)
  · intro a _
    simp only [mem_filter, mem_univ, true_and, Fin.val_castLE]
    exact a.isLt
  · intro a _ b _ h
    exact Fin.castLE_injective hn h
  · intro b hb
    refine ⟨⟨b.val, (mem_filter.mp hb).2⟩, mem_univ _, ?_⟩
    apply Fin.ext
    rfl
  · intro a _
    rfl

theorem null_mixed_sum_of_pic {n : ℕ} (hn : 4 ≤ n) (R : Tensor n)
    (hR : Algebraic R) (hpic : PIC R)
    (hnull : R (Fin.castLE hn 0) (Fin.castLE hn 2) (Fin.castLE hn 0) (Fin.castLE hn 2) +
      R (Fin.castLE hn 0) (Fin.castLE hn 3) (Fin.castLE hn 0) (Fin.castLE hn 3) +
      R (Fin.castLE hn 1) (Fin.castLE hn 2) (Fin.castLE hn 1) (Fin.castLE hn 2) +
      R (Fin.castLE hn 1) (Fin.castLE hn 3) (Fin.castLE hn 1) (Fin.castLE hn 3) -
      2 * R (Fin.castLE hn 0) (Fin.castLE hn 1) (Fin.castLE hn 2) (Fin.castLE hn 3) = 0) :
    (∑ p ∈ univ.filter (fun p : Fin n => p.val < 4),
      ∑ q ∈ univ.filter (fun q : Fin n => 4 ≤ q.val),
        (residual R (Fin.castLE hn) p q + residual R (Fin.castLE hn) q p)) = 0 := by
  rw [sum_comm]
  apply sum_eq_zero
  intro q hq
  rw [sum_first_four hn]
  apply null_mixed_four R hR hpic (Fin.castLE hn) (Fin.castLE_injective hn)
  · simpa [isotropic, eval, basis] using hnull
  · intro a heq
    have hqa : q.val = a.val := congrArg Fin.val heq.symm
    have ha := a.isLt
    have hq' := (mem_filter.mp hq).2
    omega

end Submission.Obl.SphereFlow__PIC__null_mixed_sum
