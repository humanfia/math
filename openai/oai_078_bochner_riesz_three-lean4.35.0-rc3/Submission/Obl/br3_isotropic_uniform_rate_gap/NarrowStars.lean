import Submission.Obl.br3_isotropic_uniform_rate_gap.ReplicaObservations
import Submission.Obl.br3_isotropic_three_slope_strip.Geometry

namespace Submission.Obl.br3_isotropic_uniform_rate_gap

open Finset
open scoped Classical

/-- Three-coordinate vectors are equivalent to nested triples. -/
def tripleVectorEquiv (J : Type*) : (J × J × J) ≃ (Fin 3 → J) where
  toFun v := ![v.1, v.2.1, v.2.2]
  invFun v := (v 0, v 1, v 2)
  left_inv := by rintro ⟨a, b, c⟩; rfl
  right_inv := by intro v; funext j; fin_cases j <;> rfl

theorem sum_three_vectors {J : Type*} [Fintype J] (F : (Fin 3 → J) → ℝ) :
    (∑ v, F v) = ∑ a, ∑ b, ∑ c, F ![a, b, c] := by
  simpa only [Fintype.sum_prod_type, tripleVectorEquiv, Equiv.coe_fn_mk] using
    ((tripleVectorEquiv J).sum_comp F).symm

/-- Broad conditional slope fibers have few bad triples under the actual star
law; narrow point fibers are charged their original point mass. -/
theorem replicaLaw_bad_triple_bound {I J : Type*} [Fintype I] [Fintype J]
    (q : I → J → ℝ) (μ : I → ℝ) (v : J → Fin 2 → ℝ)
    (hq : ∀ i j, 0 ≤ q i j) (hrow : ∀ i, ∑ j, q i j = μ i) (hprob : ∑ i, μ i = 1)
    {δ t : ℝ} (hδ : 0 < δ) (ht : 0 ≤ t) (Narrow : I → Prop) [DecidablePred Narrow]
    (hstrip : ∀ i, 0 < μ i → ¬Narrow i → ∀ (n : Fin 2 → ℝ) (b : ℝ),
      (∑ k, (n k) ^ 2) = 1 →
      (∑ j ∈ univ.filter (fun j => |(∑ k, n k * v j k) - b| ≤ 8 * δ), q i j / μ i) ≤ t) :
    (∑ i, ∑ js : Fin 3 → J,
      if Submission.Obl.br3_isotropic_three_slope_strip.Transverse δ (v (js 0)) (v (js 1)) (v (js 2))
      then 0 else replicaLaw q μ 3 i js) ≤
        (∑ i, if Narrow i then μ i else 0) + 2 * t := by
  classical
  let Good (js : Fin 3 → J) : Prop :=
    Submission.Obl.br3_isotropic_three_slope_strip.Transverse δ (v (js 0)) (v (js 1)) (v (js 2))
  have hμ (i : I) : 0 ≤ μ i := by rw [← hrow]; exact sum_nonneg fun j _ => hq i j
  have hbroad (i : I) (hNi : ¬Narrow i) :
      (∑ js : Fin 3 → J, if Good js then 0 else replicaLaw q μ 3 i js) ≤ 2 * t * μ i := by
    by_cases hi : μ i = 0
    · simp [replicaLaw, hi]
    have hipos : 0 < μ i := lt_of_le_of_ne (hμ i) (Ne.symm hi)
    let p : J → ℝ := fun j => q i j / μ i
    have hp (j : J) : 0 ≤ p j := div_nonneg (hq i j) (hμ i)
    have hp1 : ∑ j, p j = 1 := by simp only [p, ← sum_div, hrow, div_self hi]
    have hh := Submission.Obl.br3_isotropic_three_slope_strip.bad_triple_mass v p hp hp1 hδ ht
      (hstrip i hipos hNi)
    have heq : (∑ js : Fin 3 → J, if Good js then 0 else replicaLaw q μ 3 i js) =
        μ i * (∑ a, p a * ∑ b, p b * ∑ c,
          if Submission.Obl.br3_isotropic_three_slope_strip.Transverse δ (v a) (v b) (v c)
          then 0 else p c) := by
      rw [sum_three_vectors]
      calc
        _ = ∑ a, ∑ b, ∑ c, μ i * (p a * (p b *
            (if Submission.Obl.br3_isotropic_three_slope_strip.Transverse δ (v a) (v b) (v c)
              then 0 else p c))) := by
          apply sum_congr rfl
          intro a ha
          apply sum_congr rfl
          intro b hb
          apply sum_congr rfl
          intro c hc
          by_cases hg : Submission.Obl.br3_isotropic_three_slope_strip.Transverse
            δ (v a) (v b) (v c)
          · simp [Good, replicaLaw, Fin.prod_univ_three, p, hg]
          · simp [Good, replicaLaw, Fin.prod_univ_three, p, hg] <;> ring <;> simp
        _ = _ := by simp only [← mul_sum, mul_assoc]
    rw [heq]
    have hh' := mul_le_mul_of_nonneg_left hh (hμ i)
    nlinarith only [hh']
  have hcell (i : I) :
      (∑ js : Fin 3 → J, if Good js then 0 else replicaLaw q μ 3 i js) ≤
        (if Narrow i then μ i else 0) + 2 * t * μ i := by
    by_cases hNi : Narrow i
    · have hh : (∑ js : Fin 3 → J, if Good js then 0 else replicaLaw q μ 3 i js) ≤ μ i := by
        calc
          _ ≤ ∑ js : Fin 3 → J, replicaLaw q μ 3 i js := by
            apply sum_le_sum
            intro js hjs
            split_ifs
            · exact replicaLaw_nonneg q μ 3 hq hμ i js
            · exact le_rfl
          _ = μ i := replicaLaw_point_marginal q μ 3 hrow i
      rw [if_pos hNi]
      nlinarith only [hh, mul_nonneg ht (hμ i)]
    · simpa only [if_neg hNi, zero_add] using hbroad i hNi
  have hh := sum_le_sum (s := univ) (fun i _ => hcell i)
  simp only [sum_add_distrib, ← mul_sum, hprob, mul_one] at hh
  exact hh

end Submission.Obl.br3_isotropic_uniform_rate_gap
