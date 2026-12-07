import Submission.Obl.SphereFlow__PIC2__flat_extension_model.Basic

namespace Submission.Obl.SphereFlow__PIC__null_inplane_sum

open Finset
open Submission.Obl.SphereFlow__PIC2__flat_extension_model

variable {n : ℕ}

noncomputable def restrict (hn : 4 ≤ n) (R : Tensor n) : Tensor 4 :=
  fun i j k l => R (Fin.castLE hn i) (Fin.castLE hn j) (Fin.castLE hn k) (Fin.castLE hn l)

noncomputable def liftVec (hn : 4 ≤ n) (v : Vec 4) : Vec n :=
  fun i => if h : i.val < 4 then v ⟨i.val, h⟩ else 0

@[simp] theorem liftVec_cast (hn : 4 ≤ n) (v : Vec 4) (i : Fin 4) :
    liftVec hn v (Fin.castLE hn i) = v i := by simp [liftVec]

theorem sum_head (hn : 4 ≤ n) (f : Fin n → ℝ) :
    (∑ p ∈ (univ.filter fun p : Fin n => p.val < 4), f p) =
      ∑ a : Fin 4, f (Fin.castLE hn a) := by
  symm
  refine Finset.sum_bij (fun a _ => Fin.castLE hn a) ?_ ?_ ?_ ?_
  · intro a ha
    simp [a.isLt]
  · intro a ha b hb hab
    exact (Fin.castLE_injective hn) hab
  · intro b hb
    have hb' : b.val < 4 := (Finset.mem_filter.mp hb).2
    exact ⟨⟨b.val, hb'⟩, Finset.mem_univ _, Fin.ext rfl⟩
  · intro a ha
    rfl

theorem sum_liftVec (hn : 4 ≤ n) (v : Vec 4) (f : Fin n → ℝ) :
    (∑ i, f i * liftVec hn v i) = ∑ a : Fin 4, f (Fin.castLE hn a) * v a := by
  calc
    (∑ i, f i * liftVec hn v i) =
        ∑ p ∈ (univ.filter fun p : Fin n => p.val < 4), f p * liftVec hn v p := by
      symm
      apply Finset.sum_subset (Finset.filter_subset _ _)
      intro i hi hnot
      have hnot' : ¬ i.val < 4 := by simpa using hnot
      simp [liftVec, hnot']
    _ = _ := by rw [sum_head hn]; simp only [liftVec_cast]

theorem liftVec_ortho (hn : 4 ≤ n) (e : Fin 4 → Vec 4) (he : Ortho e) :
    Ortho (fun c => liftVec hn (e c)) := by
  intro c d
  rw [sum_liftVec]
  simpa using he c d

theorem eval_nested (R : Tensor n) (x y z w : Vec n) :
    eval R x y z w =
      ∑ i, (∑ j, (∑ k, (∑ l, R i j k l * w l) * z k) * y j) * x i := by
  simp only [eval, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
  ring

theorem eval_restrict (hn : 4 ≤ n) (R : Tensor n) (x y z w : Vec 4) :
    eval R (liftVec hn x) (liftVec hn y) (liftVec hn z) (liftVec hn w) =
      eval (restrict hn R) x y z w := by
  simp only [eval_nested, sum_liftVec, restrict]

theorem restrict_algebraic (hn : 4 ≤ n) (R : Tensor n) (hR : Algebraic R) :
    Algebraic (restrict hn R) := by
  exact ⟨fun i j k l => hR.1 _ _ _ _, fun i j k l => hR.2.1 _ _ _ _,
    fun i j k l => hR.2.2 _ _ _ _⟩

theorem restrict_pic (hn : 4 ≤ n) (R : Tensor n) (hR : PIC R) : PIC (restrict hn R) := by
  intro e he
  have h := hR (fun c => liftVec hn (e c)) (liftVec_ortho hn e he)
  simpa only [isotropic, eval_restrict] using h

end Submission.Obl.SphereFlow__PIC__null_inplane_sum
