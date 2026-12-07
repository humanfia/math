import Submission.Obl.Surgery__movingMeridianMoment.MixedProduct
import Submission.Obl.Surgery__movingMeridianMoment.TypeIIOrdinaryArea
import Submission.Obl.Surgery__movingMeridianMoment.RelativePage

namespace Submission.Obl.Surgery__movingMeridianMoment.Triple

open Equiv MixedProduct TypeIIOrdinaryArea
open Submission.Obl.Configuration__tetrahedronIntegralProduct.Comparison
open scoped ContDiff

noncomputable section
variable {P Q : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup Q] [NormedSpace ℝ Q]

def degrees : Fin 3 → ℕ := Fin.cases 0 (fun _ ↦ 1)

def order : Slots degrees ≃ Fin 5 where
  toFun z := (if z.1 = 0 then 0 else if z.1 = 1 then 1 else 3) + Fin.ofNat 5 z.2.val
  invFun := ![⟨0,0⟩,⟨1,0⟩,⟨1,1⟩,⟨2,0⟩,⟨2,1⟩]
  left_inv := by
    rintro ⟨i,j⟩
    fin_cases i <;> fin_cases j <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

def three (a : P [⋀^Fin 1]→L[ℝ] ℝ) (b c : P [⋀^Fin 2]→L[ℝ] ℝ) : Factors P degrees :=
  Fin.cases a (Fin.cases b fun _ ↦ c)

def product (a : P [⋀^Fin 1]→L[ℝ] ℝ) (b c : P [⋀^Fin 2]→L[ℝ] ℝ) :=
  form order (three a b c)

theorem smoothAt_product {a : Prism.Form P 1} {b c : Prism.Form P 2} {p : P}
    (ha : ContDiffAt ℝ ∞ a p) (hb : ContDiffAt ℝ ∞ b p) (hc : ContDiffAt ℝ ∞ c p) :
    ContDiffAt ℝ ∞ (fun x ↦ product (a x) (b x) (c x)) p := by
  change ContDiffAt ℝ ∞ ((Submission.Lib.DiskGraphCalculus.reindexSlots order) ∘
    alternating ∘ fun x ↦ three (a x) (b x) (c x)) p
  have hh : ContDiffAt ℝ ∞ (fun x ↦ three (a x) (b x) (c x)) p := by
    apply contDiffAt_pi.mpr
    intro i
    fin_cases i <;> assumption
  exact (Submission.Lib.DiskGraphCalculus.reindexSlots (P := P) order).contDiff.contDiffAt.comp p
    (contDiff_alternating.contDiffAt.comp p hh)

theorem closed_product {a : Prism.Form P 1} {b c : Prism.Form P 2} {p : P}
    (ha : ContDiffAt ℝ ∞ a p) (hb : ContDiffAt ℝ ∞ b p) (hc : ContDiffAt ℝ ∞ c p)
    (da : extDeriv a p = 0) (db : extDeriv b p = 0) (dc : extDeriv c p = 0) :
    extDeriv (fun x ↦ product (a x) (b x) (c x)) p = 0 := by
  apply extDeriv_form (n := 4) order (fun i x ↦ three (a x) (b x) (c x) i)
  · intro i
    fin_cases i
    exacts [ha.differentiableAt (by simp),hb.differentiableAt (by simp),hc.differentiableAt (by simp)]
  · intro i
    fin_cases i <;> assumption

private def alt {n : ℕ} (f : (Fin n → P) → ℝ) (v : Fin n → P) :=
  ∑ σ : Perm (Fin n), Perm.sign σ • f (v ∘ σ)

private theorem alt_succ {n : ℕ} (f : (Fin (n+2) → P) → ℝ) (v : Fin (n+2) → P) :
    alt f v = ∑ i : Fin (n+2), (-1 : ℝ)^i.val *
      alt (fun w ↦ f (Fin.cons (v i) w)) (i.removeNth v) := by
  unfold alt
  rw [← Equiv.sum_comp Perm.decomposeFin'.symm
    (fun σ : Perm (Fin (n+2)) ↦ Perm.sign σ • f (v ∘ σ)), Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro σ _
  have he : v ∘ Perm.decomposeFin'.symm (i,σ) =
      Fin.cons (v i) (i.removeNth v ∘ σ) := by
    funext j
    cases j using Fin.cases <;> simp [Fin.removeNth]
  rw [he]
  simp [Perm.sign_decomposeFin'Symm, mul_smul, Units.smul_def, Units.val_pow_eq_pow_val,
    zsmul_eq_mul]

private theorem alt_one (f : (Fin 1 → P) → ℝ) (v : Fin 1 → P) : alt f v = f v := by
  simp [alt, Finset.univ_unique, Subsingleton.elim (default : Perm (Fin 1)) 1]

private theorem swap_two (b : P [⋀^Fin 2]→L[ℝ] ℝ) (x y : P) : b ![y,x] = -b ![x,y] := by
  have h := b.toAlternatingMap.map_swap ![x,y] (i := 0) (j := 1) (by decide)
  change b (![x,y] ∘ swap 0 1) = -b ![x,y] at h
  rwa [show ![x,y] ∘ swap 0 1 = ![y,x] by funext j; fin_cases j <;> simp] at h

private theorem alt_four (b c : P [⋀^Fin 2]→L[ℝ] ℝ) (v : Fin 4 → P) :
    alt (fun w : Fin 4 → P ↦ b ![w 0,w 1] * c ![w 2,w 3]) v =
    4 * fourValue (fun x y ↦ b ![x,y]) (fun x y ↦ c ![x,y]) v := by
  have pair (i j : Fin 4) (A : P [⋀^Fin 2]→L[ℝ] ℝ) (h : i < j) :
      A ![v j,v i] = -A ![v i,v j] := swap_two A _ _
  simp only [alt_succ (n := 2), alt_succ (n := 1), alt_succ (n := 0), alt_one,
    Fin.sum_univ_succ, Finset.univ_eq_empty, Finset.sum_empty,add_zero]
  have cons2 (x : P) (w : Fin 2 → P) :
      Fin.cons (α := fun _ ↦ P) x w 2 = w 1 := rfl
  have cons2' (x : P) (w : Fin 3 → P) : Fin.cons (α := fun _ ↦ P) x w 2 = w 1 := rfl
  have cons3 (x : P) (w : Fin 3 → P) :
      Fin.cons (α := fun _ ↦ P) x w 3 = w 2 := rfl
  norm_num [fourValue, cons2, cons2', cons3, Fin.tail, Fin.removeNth, Fin.succAbove,
    pair 0 1 _ (by decide),pair 0 2 _ (by decide),pair 0 3 _ (by decide),
    pair 1 2 _ (by decide),pair 1 3 _ (by decide),pair 2 3 _ (by decide)]
  <;> ring

theorem value (a : P [⋀^Fin 1]→L[ℝ] ℝ) (b c : P [⋀^Fin 2]→L[ℝ] ℝ) (v : Fin 5 → P) :
    product a b c v = 4 * fiveValue (fun x ↦ a ![x]) (fun x y ↦ b ![x,y])
      (fun x y ↦ c ![x,y]) v := by
  have ut (z : Fin 5 → P) : (∏ i, three a b c i (fun j ↦ z (order ⟨i,j⟩))) =
      a ![z 0] * (b ![z 1,z 2] * c ![z 3,z 4]) := by
    rw [Fin.prod_univ_three,mul_assoc]
    congr 1
    · apply congrArg a
      funext j
      fin_cases j <;> rfl
    · congr 1
      · apply congrArg b
        funext j
        fin_cases j <;> rfl
      · apply congrArg c
        funext j
        fin_cases j <;> rfl
  rw [product,form_apply]
  trans alt (fun z : Fin 5 → P ↦ a ![z 0] * (b ![z 1,z 2] * c ![z 3,z 4])) v
  · apply Finset.sum_congr rfl
    intro σ _
    exact congrArg (Perm.sign σ • ·) (ut (v ∘ σ))
  rw [alt_succ,fiveValue,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  change _ * alt (fun w : Fin 4 → P ↦ a ![v i] * (b ![w 0,w 1] * c ![w 2,w 3])) _ = _
  have scale (s : ℝ) (f : (Fin 4 → P) → ℝ) (u : Fin 4 → P) :
      alt (fun w ↦ s*f w) u = s * alt f u := by simp [alt,Finset.mul_sum,mul_smul_comm]
  rw [scale,alt_four]
  change _ * (_ * (4 * fourValue _ _ (v ∘ i.succAbove))) = _
  ring

theorem pull (L : P →L[ℝ] Q) (a : Q [⋀^Fin 1]→L[ℝ] ℝ) (b c : Q [⋀^Fin 2]→L[ℝ] ℝ) :
    product (a.compContinuousLinearMap L) (b.compContinuousLinearMap L) (c.compContinuousLinearMap L) =
      (product a b c).compContinuousLinearMap L := by
  ext v
  simp only [ContinuousAlternatingMap.compContinuousLinearMap_apply,product,form_apply]
  apply Finset.sum_congr rfl
  intro σ _
  congr 1

theorem scale (s : ℝ) (a : P [⋀^Fin 1]→L[ℝ] ℝ) (b c : P [⋀^Fin 2]→L[ℝ] ℝ) :
    product (s • a) (s • b) (s • c) = s^3 • product a b c := by
  ext v
  simp only [value,ContinuousAlternatingMap.smul_apply,smul_eq_mul,fiveValue,fourValue,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring

end
end Submission.Obl.Surgery__movingMeridianMoment.Triple
