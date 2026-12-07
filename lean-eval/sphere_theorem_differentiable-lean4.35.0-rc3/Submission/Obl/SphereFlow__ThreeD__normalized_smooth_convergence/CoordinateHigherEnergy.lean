import Submission.Obl.SphereFlow__ThreeD__normalized_smooth_convergence.CoordinateHigherReaction
import Submission.Obl.SphereFlow__ThreeD__normalized_smooth_convergence.QuadraticEnergy
import Submission.Obl.SphereFlow__ThreeD__normalized_smooth_convergence.JetEnergy

/-! All-order energy inequalities for the actual tracefree Ricci tensor. -/

namespace Submission.Obl.SphereFlow__ThreeD__normalized_smooth_convergence

open Finset
open Submission.Obl.SphereFlow__ThreeD__positive_ricci_finite_lifetime

def higherEnergyLinearCost (k : ℕ) : ℝ :=
  let N := (3:ℝ)^k*9
  13*N*reactionCost k + 3*N^2*(4+2*k)

def higherEnergySourceCost (k : ℕ) : ℝ := (3:ℝ)^k*9*reactionCost k*(k+1)

def higherEnergyCost (k : ℕ) : ℝ := higherEnergyLinearCost k + higherEnergySourceCost k + 1

theorem higherEnergyLinearCost_nonneg (k : ℕ) : 0 ≤ higherEnergyLinearCost k := by
  unfold higherEnergyLinearCost
  have h := reactionCost_nonneg k
  positivity

theorem higherEnergySourceCost_nonneg (k : ℕ) : 0 ≤ higherEnergySourceCost k := by
  unfold higherEnergySourceCost
  have h := reactionCost_nonneg k
  positivity

theorem higherEnergyCost_pos (k : ℕ) : 0 < higherEnergyCost k := by
  have h1 := higherEnergyLinearCost_nonneg k
  have h2 := higherEnergySourceCost_nonneg k
  unfold higherEnergyCost
  linarith

variable {R : Type*} [CommRing R] [Algebra ℝ R]

set_option maxHeartbeats 1600000 in
theorem coordinate_higher_energy_inequality
    (d : Fin 3 → Derivation ℝ R R) (dt : Derivation ℝ R R)
    (hd : ∀ i j f, d i (d j f) = d j (d i f))
    (hdt : ∀ i f, dt (d i f) = d i (dt f))
    (g P : Fin 3 → Fin 3 → R) (hg : ∀ i j, g i j = g j i) (hP : ∀ i j, P i j = P j i)
    (hgP : ∀ i j, ∑ k, g i k * P k j = if i = j then 1 else 0)
    (hPg : ∀ i j, ∑ k, P i k * g k j = if i = j then 1 else 0)
    (hflow : ∀ i j, dt (g i j) = -2 * ricci (fun a => ⇑(d a)) g P i j)
    (φ : R →ₐ[ℝ] ℝ) (hg0 : ∀ i j, φ (g i j) = if i = j then 1 else 0)
    (hP0 : ∀ i j, φ (P i j) = if i = j then 1 else 0)
    {r : ℝ} (hr : 0 < r)
    (hRc0 : ∀ i j, |φ (ricci (fun a => ⇑(d a)) g P i j)| ≤ 3/r)
    (hA0 : ∀ i j, |φ (tracefreeTensor g (ricci (fun a => ⇑(d a)) g P)
      (scal (fun a => ⇑(d a)) g P) i j)| ≤ 3/r)
    (k : ℕ) (hk : 0 < k) :
    let Γ := christ (fun a => ⇑(d a)) g P
    let A := Function.uncurry (tracefreeTensor g (ricci (fun a => ⇑(d a)) g P) (scal (fun a => ⇑(d a)) g P))
    let E := fun n => jetSquare d (covTwoConnection Γ) Γ P (prolongedMetric P P) A n
    φ (dt (E k)) ≤ φ (scalarLap d Γ P (E k)) - 2*φ (E (k+1)) +
      higherEnergyLinearCost k/r*φ (E k) +
        higherEnergySourceCost k*r*(∑ p ∈ positiveAntidiagonal k, φ (E p.1)*φ (E p.2)) := by
  let Γ := christ (fun a => ⇑(d a)) g P
  let Rc := ricci (fun a => ⇑(d a)) g P
  let A := Function.uncurry (tracefreeTensor g Rc (scal (fun a => ⇑(d a)) g P))
  let E := fun n => φ (jetSquare d (covTwoConnection Γ) Γ P (prolongedMetric P P) A n)
  let U := φ ∘ jetSection d (covTwoConnection Γ) Γ A k
  let J := fun p => φ (jetReaction d dt (covTwoConnection Γ) Γ P A k p)
  let G := fun p q => φ (dt (jetMetric P (prolongedMetric P P) k p q))
  let C := 3/r
  let L := ∑ p ∈ positiveAntidiagonal k, Real.sqrt (E p.1)*Real.sqrt (E p.2)
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hL : 0 ≤ L := sum_nonneg (fun p _ => mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  have hmet := christ_metric_compatible d g P hg hP hgP hPg
  have hPd := christ_inverse_compatible d g P hg hP hgP hPg
  have hG0 := prolongedMetric_eval_identity φ P P hP0 hP0
  have hEs (n : ℕ) : E n = arraySqNorm (φ ∘ jetSection d (covTwoConnection Γ) Γ A n) :=
    jetSquare_eval d (covTwoConnection Γ) Γ P (prolongedMetric P P) A φ hP0 hG0 n
  have hE (n : ℕ) : 0 ≤ E n := by rw [hEs]; exact arraySqNorm_nonneg _
  have hF := coordinate_higher_reaction_bound d dt hd hdt g P hg hP hgP hPg hflow φ hg0 hP0
    (derivativeMagnitude C E) (derivativeMagnitude_nonneg hC E)
    (by simpa only [derivativeMagnitude, ite_true] using hRc0)
    (by simpa only [derivativeMagnitude, ite_true] using hA0)
    (fun n hn => by simp only [derivativeMagnitude, if_neg (ne_of_gt hn)]; exact le_rfl) k
  have hJ : ∀ p, |J p| ≤ reactionCost k*(2*C*Real.sqrt (arraySqNorm U)+L) := by
    intro p
    have hb := hF p
    rw [magnitude_convolution_eq hk, hEs k] at hb
    exact hb
  have hdP (i j : Fin 3) : |φ (dt (P i j))| ≤ 2*C := by
    rw [inverse_metric_variation_at dt g P Rc hgP hPg hflow φ hP0, abs_mul]
    norm_num
    exact hRc0 i j
  have hdG2 (p q : Fin 3 × Fin 3) : |φ (dt (prolongedMetric P P p q))| ≤ 4*C := by
    have h := abs_prolongedMetric_variation_le dt φ P P hP0 hP0
      (mul_nonneg (by norm_num) hC) (mul_nonneg (by norm_num) hC) hdP hdP p q
    convert h using 1 <;> ring
  have hdG (p q : JetIndex (Fin 3) (Fin 3 × Fin 3) k) : |G p q| ≤ (4+2*k)*C := by
    have h := abs_jetMetric_variation_le dt φ P (prolongedMetric P P) hP0 hG0
      (mul_nonneg (by norm_num) hC) (mul_nonneg (by norm_num) hC) hdP hdG2 k p q
    convert h using 1 <;> ring
  have he := jetSquare_evolution_at d dt (covTwoConnection Γ) Γ P (prolongedMetric P P) hP
    (prolongedMetric_symm P hP P hP) hPd (covTwoMetric_compatible d Γ P hPd) A φ hP0 hG0 k
  have hb := energy_inequality_with_quadratic_source U J G (reactionCost_nonneg k) hC
    (mul_nonneg (by positivity) hC) hL hr he hJ hdG
  rw [← hEs k] at hb
  have hc : (Fintype.card (JetIndex (Fin 3) (Fin 3 × Fin 3) k) : ℝ) = (3:ℝ)^k*9 := by
    simp only [card_jetIndex, Fintype.card_prod, Fintype.card_fin, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    ring
  rw [hc] at hb
  have hlin : (4*((3:ℝ)^k*9)*reactionCost k*C + (3^k*9)*reactionCost k/r +
      (3^k*9)^2*((4+2*k)*C)) = higherEnergyLinearCost k/r := by
    dsimp only [higherEnergyLinearCost, C]
    simp only [div_eq_mul_inv]
    ring
  rw [hlin] at hb
  have hsq := lower_sqrt_convolution_sq_le E hE k
  have hforce := mul_le_mul_of_nonneg_left hsq
    (mul_nonneg (mul_nonneg (by positivity : (0:ℝ) ≤ 3^k*9) (reactionCost_nonneg k)) hr.le)
  have hforce' : (3:ℝ)^k*9*reactionCost k*r*L^2 ≤
      higherEnergySourceCost k*r*∑ p ∈ positiveAntidiagonal k, E p.1*E p.2 := by
    convert hforce using 1 <;> dsimp only [higherEnergySourceCost, L] <;> ring
  dsimp only
  change φ (dt (jetSquare d (covTwoConnection Γ) Γ P (prolongedMetric P P) A k)) ≤
    φ (scalarLap d Γ P (jetSquare d (covTwoConnection Γ) Γ P (prolongedMetric P P) A k)) -
      2*E (k+1) + higherEnergyLinearCost k/r*E k +
        higherEnergySourceCost k*r*(∑ p ∈ positiveAntidiagonal k, E p.1*E p.2)
  linarith only [hb, hforce']

end Submission.Obl.SphereFlow__ThreeD__normalized_smooth_convergence
