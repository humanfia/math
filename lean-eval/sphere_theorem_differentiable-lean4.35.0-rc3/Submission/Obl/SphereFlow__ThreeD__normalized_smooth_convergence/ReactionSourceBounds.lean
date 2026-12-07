import Submission.Obl.SphereFlow__ThreeD__normalized_smooth_convergence.ReactionSources
import Submission.Obl.SphereFlow__ThreeD__normalized_smooth_convergence.CoordinateGradientBounds

/-! Uniform constants for every source in the quadratic reaction formula. -/

namespace Submission.Obl.SphereFlow__ThreeD__normalized_smooth_convergence

open Finset
open Submission.Obl.SphereFlow__ThreeD__positive_ricci_finite_lifetime

def inducedConnectionCost : ℕ → ℝ
  | 0 => 10
  | k+1 => ((3:ℝ)^k*9)^2 * inducedConnectionCost k + 1

theorem inducedConnectionCost_nonneg : ∀ k, 0 ≤ inducedConnectionCost k := by
  intro k
  induction k with
  | zero => norm_num [inducedConnectionCost]
  | succ k ih => exact add_nonneg (mul_nonneg (sq_nonneg _) ih) (by norm_num)

variable {R : Type*} [CommRing R] [Algebra ℝ R]

theorem covariantJetConnectionRepresentation_bound
    (d : Fin 3 → Derivation ℝ R R) (dt : Derivation ℝ R R)
    (hd : ∀ i j f, d i (d j f) = d j (d i f))
    (Γ : Fin 3 → Fin 3 → Fin 3 → R) (good : (R →ₐ[ℝ] ℝ) → Prop) :
    ∀ k, (covariantJetConnectionRepresentation d dt hd Γ good k).operation.bound = inducedConnectionCost k := by
  intro k
  induction k with
  | zero =>
    norm_num [covariantJetConnectionRepresentation, covTwoConnectionRepresentation,
      cotangentConnectionRepresentation, cotangentEndOperation, InducedConnectionRepresentation.prolong,
      endomorphismOldOperation, endomorphismBaseOperation, BoundedParallelLinear.comp,
      BoundedParallelLinear.add, Fintype.card_prod, inducedConnectionCost]
  | succ k ih =>
    change (Fintype.card (JetIndex (Fin 3) (Fin 3 × Fin 3) k × JetIndex (Fin 3) (Fin 3 × Fin 3) k) : ℝ) *
      (1*(covariantJetConnectionRepresentation d dt hd Γ good k).operation.bound) + 1 = _
    rw [ih]
    simp only [Fintype.card_prod, card_jetIndex, Fintype.card_fin, Nat.cast_mul, Nat.cast_pow,
      Nat.cast_ofNat, one_mul, inducedConnectionCost]
    ring

def reactionSourceWeight : ReactionSource → ℝ
  | .tracefree => 1
  | .ricci => 3188673
  | .curvature k => 81 * inducedConnectionCost k * (6*3188673)
  | .variation k => 27 * inducedConnectionCost k * (2187*3188673)

theorem reactionSourceWeight_nonneg (s : ReactionSource) : 0 ≤ reactionSourceWeight s := by
  cases s with
  | tracefree => norm_num [reactionSourceWeight]
  | ricci => norm_num [reactionSourceWeight]
  | curvature k =>
    exact mul_nonneg (mul_nonneg (by norm_num) (inducedConnectionCost_nonneg k)) (by norm_num)
  | variation k =>
    exact mul_nonneg (mul_nonneg (by norm_num) (inducedConnectionCost_nonneg k)) (by norm_num)

set_option maxHeartbeats 1200000 in
theorem reactionSourceTensor_bound
    (d : Fin 3 → Derivation ℝ R R) (dt : Derivation ℝ R R)
    (hd : ∀ i j f, d i (d j f) = d j (d i f))
    (hdt : ∀ i f, dt (d i f) = d i (dt f))
    (g P : Fin 3 → Fin 3 → R) (hg : ∀ i j, g i j = g j i) (hP : ∀ i j, P i j = P j i)
    (hgP : ∀ i j, ∑ k, g i k * P k j = if i = j then 1 else 0)
    (hPg : ∀ i j, ∑ k, P i k * g k j = if i = j then 1 else 0)
    (hflow : ∀ i j, dt (g i j) = -2 * ricci (fun a => ⇑(d a)) g P i j)
    (φ : R →ₐ[ℝ] ℝ) (hg0 : ∀ i j, φ (g i j) = if i = j then 1 else 0)
    (hP0 : ∀ i j, φ (P i j) = if i = j then 1 else 0)
    (a : ℕ → ℝ) (ha : ∀ n, 0 ≤ a n)
    (hRc0 : ∀ i j, |φ (ricci (fun a => ⇑(d a)) g P i j)| ≤ a 0)
    (hA0 : ∀ i j, |φ (tracefreeTensor g (ricci (fun a => ⇑(d a)) g P)
      (scal (fun a => ⇑(d a)) g P) i j)| ≤ a 0)
    (hE : ∀ n, 0 < n → Real.sqrt (φ (jetSquare d (covTwoConnection (christ (fun a => ⇑(d a)) g P))
      (christ (fun a => ⇑(d a)) g P) P (prolongedMetric P P)
      (Function.uncurry (tracefreeTensor g (ricci (fun a => ⇑(d a)) g P) (scal (fun a => ⇑(d a)) g P))) n)) ≤ a n) :
    let Γ := christ (fun a => ⇑(d a)) g P
    let q := reactionSourceTensor d dt Γ g (ricci (fun a => ⇑(d a)) g P) (scal (fun a => ⇑(d a)) g P)
    ∀ s n p, |φ (jetSection d (reactionConnection Γ s) Γ (q s) n p)| ≤
      reactionSourceWeight s * a (reactionOffset s+n) := by
  let Γ := christ (fun a => ⇑(d a)) g P
  let Rc := ricci (fun a => ⇑(d a)) g P
  let S := scal (fun a => ⇑(d a)) g P
  let A := Function.uncurry (tracefreeTensor g Rc S)
  have hmet := christ_metric_compatible d g P hg hP hgP hPg
  have hPd := christ_inverse_compatible d g P hg hP hgP hPg
  have hG0 := prolongedMetric_eval_identity φ P P hP0 hP0
  have hrc : ∀ n p, |φ (jetSection d (covTwoConnection Γ) Γ (Function.uncurry Rc) n p)| ≤ 3188673*a n := by
    intro n
    cases n with
    | zero =>
      intro p
      exact (hRc0 p.1 p.2).trans (by nlinarith [ha 0])
    | succ n =>
      have hb := higher_ricci_bound d Γ g P Rc S hPg hmet hPd
        (coordinate_contracted_bianchi d hd g P hg hP hgP hPg) φ hg0 hP0 n
      rw [Nat.add_comm 1 n] at hb
      intro p
      exact (hb p).trans (mul_le_mul_of_nonneg_left (hE (n+1) (by omega)) (by norm_num))
  have hrm : ∀ n p, |φ (jetSection d
      (jetConnection (endomorphismConnection (fun m a b => Γ a m b)) Γ 2) Γ
      (curvatureSection d (fun m a b => Γ a m b)) n p)| ≤ 6*(3188673*a n) := by
    intro n p
    exact higher_coordinate_curvature_bound d hd g P hg hP hgP hPg φ hg0 hP0 n
      (mul_nonneg (by norm_num) (ha n)) (hrc n) p
  have hvar : ∀ n p, |φ (jetSection d
      (jetConnection (endomorphismConnection (fun m a b => Γ a m b)) Γ 1) Γ
      (variationSection dt (fun m a b => Γ a m b)) n p)| ≤ 2187*(3188673*a (1+n)) := by
    intro n p
    exact higher_connection_variation_bound d dt hdt g P Rc hg hPg Γ
      (BianchiAux.christ_symm d g P hg) hmet hPd hflow φ
      (fun i j => by rw [hP0]; split_ifs <;> norm_num) n (hrc (1+n)) p
  dsimp only
  intro s n p
  cases s with
  | tracefree =>
    change |φ (jetSection d (covTwoConnection Γ) Γ A n p)| ≤ 1*a (0+n)
    rw [zero_add, one_mul]
    cases n with
    | zero => exact hA0 p.1 p.2
    | succ n => exact (abs_jetSection_component_le_sqrt d (covTwoConnection Γ) Γ P
        (prolongedMetric P P) A φ hP0 hG0 (n+1) p).trans (hE (n+1) (by omega))
  | ricci =>
    change |φ (jetSection d (covTwoConnection Γ) Γ (Function.uncurry Rc) n p)| ≤ 3188673*a (0+n)
    simpa only [zero_add] using hrc n p
  | curvature k =>
    let T := covariantJetConnectionRepresentation d dt hd Γ (fun _ => True) k
    have hb := T.higher_curvature_bound φ trivial n (hrm n) p
    have hT : T.operation.bound = inducedConnectionCost k :=
      covariantJetConnectionRepresentation_bound d dt hd Γ (fun _ => True) k
    rw [hT] at hb
    norm_num only [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul, Nat.cast_ofNat] at hb
    change |φ (jetSection d (jetConnection (endomorphismConnection (jetConnection (covTwoConnection Γ) Γ k)) Γ 2) Γ
      (curvatureSection d (jetConnection (covTwoConnection Γ) Γ k)) n p)| ≤ _
    convert hb using 1
    all_goals first | rfl | (dsimp only [reactionSourceWeight, reactionOffset, Nat.zero_add]; ring)
  | variation k =>
    let T := covariantJetConnectionRepresentation d dt hd Γ (fun _ => True) k
    have hb := T.higher_variation_bound φ trivial n (hvar n) p
    have hT : T.operation.bound = inducedConnectionCost k :=
      covariantJetConnectionRepresentation_bound d dt hd Γ (fun _ => True) k
    rw [hT] at hb
    norm_num only [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul, Nat.cast_ofNat] at hb
    change |φ (jetSection d (jetConnection (endomorphismConnection (jetConnection (covTwoConnection Γ) Γ k)) Γ 1) Γ
      (variationSection dt (jetConnection (covTwoConnection Γ) Γ k)) n p)| ≤ _
    convert hb using 1
    all_goals first | rfl | (dsimp only [reactionSourceWeight, reactionOffset]; ring)

end Submission.Obl.SphereFlow__ThreeD__normalized_smooth_convergence
