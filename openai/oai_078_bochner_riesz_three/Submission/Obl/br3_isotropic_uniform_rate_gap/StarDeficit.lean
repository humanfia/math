import Submission.Obl.br3_isotropic_uniform_rate_gap.NarrowStars
import Submission.Obl.br3_isotropic_uniform_rate_gap.ReplicaBridge
import Submission.Obl.br3_isotropic_uniform_rate_gap.ExceptionalProjection

namespace Submission.Obl.br3_isotropic_uniform_rate_gap

open Finset Submission.Lib.BR3Transport
open scoped Classical

/-- The integer intercept of one point in one velocity direction. -/
noncomputable def singleIntercept (v : Fin 2 → ℝ) (Q : Fin 3 → ℤ) : Fin 2 → ℤ :=
  fun k => ⌊(Q k.succ : ℝ) - v k * (Q 0 : ℝ)⌋

/-- A three-replica entropy deficit forces narrow conditional point fibers.
All weights are the actual joint law, including the exceptional-tuple charge. -/
theorem star_deficit_narrow {I J : Type*} [Fintype I] [Fintype J]
    [DecidableEq I] [DecidableEq J]
    (q : I → J → ℝ) (μ : I → ℝ) (Q : I → Fin 3 → ℤ) (hQ : Function.Injective Q)
    (v : J → Fin 2 → ℝ) (hv : ∀ j k, |v j k| ≤ 2)
    (hq : ∀ i j, 0 ≤ q i j) (hrow : ∀ i, ∑ j, q i j = μ i) (hprob : ∑ i, μ i = 1)
    {δ t : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) (ht : 0 ≤ t)
    (Narrow : I → Prop) [DecidablePred Narrow]
    (hstrip : ∀ i, 0 < μ i → ¬Narrow i → ∀ (n : Fin 2 → ℝ) (b : ℝ),
      (∑ k, (n k) ^ 2) = 1 →
      (∑ j ∈ univ.filter (fun j => |(∑ k, n k * v j k) - b| ≤ 8 * δ), q i j / μ i) ≤ t)
    (L Δ E : ℝ) (hL : 0 ≤ L)
    (hcap : ∀ js, 0 < fiberMass (Function.uncurry (replicaLaw q μ 3)) Prod.snd js →
      Obs.ent (Obs.condLaw (Function.uncurry (replicaLaw q μ 3)) Prod.snd js)
        (fun iv => Q iv.1) ≤ L)
    (hproj : Obs.condEnt (Function.uncurry q)
      (fun iv => singleIntercept (v iv.2) (Q iv.1)) Prod.snd ≤ massEntropy μ - Δ + E) :
    3 * Δ - massEntropy μ ≤ 6 * tableInformation q + 3 * E +
      (6 * Real.log (84 / δ ^ 2) + 3 * Real.log 441) +
        2 * L * ((∑ i, if Narrow i then μ i else 0) + 2 * t) := by
  classical
  let R := Function.uncurry (replicaLaw q μ 3)
  let Good (js : Fin 3 → J) : Prop :=
    Submission.Obl.br3_isotropic_three_slope_strip.Transverse
      δ (v (js 0)) (v (js 1)) (v (js 2))
  have hμ (i : I) : 0 ≤ μ i := by rw [← hrow]; exact sum_nonneg fun j _ => hq i j
  have hqprob : (∑ i, ∑ j, q i j) = 1 := by simp_rw [hrow]; exact hprob
  have hR (iv : I × (Fin 3 → J)) : 0 ≤ R iv :=
    replicaLaw_nonneg q μ 3 hq hμ iv.1 iv.2
  have hRprob : (∑ iv, R iv) = 1 := by
    rw [Fintype.sum_prod_type]
    exact replicaLaw_total q μ 3 hrow hprob
  have hid (js : Fin 3 → J) :
      Submission.Obl.br3_isotropic_grid_projections.directionDet (fun j => v (js j)) =
        Submission.Obl.br3_isotropic_three_slope_strip.triangleDet
          (v (js 0)) (v (js 1)) (v (js 2)) := by
    unfold Submission.Obl.br3_isotropic_grid_projections.directionDet
      Submission.Obl.br3_isotropic_three_slope_strip.triangleDet
    ring
  have hD1 : δ ^ 2 ≤ 1 := by nlinarith only [hδ, hδ1]
  have he := entropy_three_slopes_with_exception R hR hRprob (fun iv => Q iv.1)
    Prod.snd (fun js j => v (js j)) (fun js j k => hv (js j) k)
    (sq_pos_of_pos hδ) hD1 Good
    (fun iv _ hg => by rw [hid]; exact hg.2) L hcap
  have hbad := replicaLaw_bad_triple_bound q μ v hq hrow hprob hδ ht Narrow hstrip
  have hbadeq :
      (∑ js ∈ univ.image (Prod.snd : I × (Fin 3 → J) → (Fin 3 → J)),
        if Good js then 0 else fiberMass R Prod.snd js) =
      ∑ i, ∑ js : Fin 3 → J, if Good js then 0 else replicaLaw q μ 3 i js := by
    calc
      _ = ∑ js ∈ univ.image (Prod.snd : I × (Fin 3 → J) → (Fin 3 → J)),
          fiberMass R Prod.snd js * (if Good js then 0 else 1) := by
        apply sum_congr rfl
        intro js hjs
        by_cases h : Good js <;> simp [h]
      _ = ∑ iv, R iv * (if Good iv.2 then 0 else 1) :=
        sum_fiberMass_mul R Prod.snd (fun js => if Good js then 0 else 1)
      _ = _ := by
        rw [Fintype.sum_prod_type]
        apply sum_congr rfl
        intro i hi
        apply sum_congr rfl
        intro js hjs
        by_cases h : Good js <;> simp [h, R]
  rw [hbadeq] at he
  have hbade := mul_le_mul_of_nonneg_left hbad
    (mul_nonneg (show (0 : ℝ) ≤ 2 by norm_num) hL)
  have hpoint := replicaLaw_obs_conditional_point q μ (fun j => ∑ i, q i j) 3
    hq hqprob hrow (fun _ => rfl)
  have hpointQ : Obs.condEnt R (fun iv => Q iv.1) Prod.snd =
      Obs.condEnt R Prod.fst Prod.snd := by
    unfold Obs.condEnt
    congr 1
    apply Obs.ent_congr
    intro iv iv'
    simp only [Prod.mk.injEq]
    exact and_congr hQ.eq_iff Iff.rfl
  change massEntropy μ - 3 * tableInformation q ≤ Obs.condEnt R Prod.fst Prod.snd at hpoint
  rw [← hpointQ] at hpoint
  have hfeature (j : Fin 3) :
      Obs.condEnt R (fun iv =>
        Submission.Obl.br3_isotropic_grid_projections.interceptGrid
          (fun j => v (iv.2 j)) j (Q iv.1)) Prod.snd ≤ massEntropy μ - Δ + E := by
    exact (replicaLaw_obs_conditional_feature_le q μ 2 hq hqprob hrow
      (fun i j => singleIntercept (v j) (Q i)) j).trans hproj
  have hsum := sum_le_sum (s := univ) (fun j _ => hfeature j)
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
  norm_num only [Nat.cast_ofNat] at hsum
  change 2 * Obs.condEnt R (fun iv => Q iv.1) Prod.snd ≤ _ at he
  dsimp only [Good] at he
  linarith only [he, hsum, hpoint, hbade]

end Submission.Obl.br3_isotropic_uniform_rate_gap
