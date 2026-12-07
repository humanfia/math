/- Adapted from: here:o267
   Session x0945, commit83b193ae, Submission/Obl/k4_original_potential_reference_completion/NearbyPencilPlanes.lean.
   Actual witness/polynomial certificate export; earlier provenance retained. -/
import Submission.Lib.K4PotentialStripAtlas.Basic
import Submission.Lib.K4PotentialPlaneMenus.PencilQuadraticNorming
import Submission.Lib.K4ContactTransfer.ContactCorrection

namespace Submission.Lib.K4PotentialStripAtlas.NearbyPencilPlanes
open Submission.Lib.K4PotentialPlaneMenus

open MvPolynomial Set
open Submission.Lib.K4ChartLifting
open scoped BigOperators

noncomputable section

/-- Nearby original rows can have unrelated quadratic parts. After removing
one arbitrary quadratic polynomial, only the remaining coefficient norm
enters the transfer error. This is the relative error needed for plane labels. -/
theorem plane_tail_of_nearby_quadratic_rows (q : ℕ) (hq : 2 ≤ q) :
    ∃ C : ℝ, 0 < C ∧ ∀ (P Q G : MvPolynomial (Fin 3) ℝ),
      P = Q + G → Q.totalDegree ≤ 2 → G.totalDegree ≤ q →
      ∀ (x a b : Fin 3 → ℝ) (base dir : Fin (q + 1) → Fin 3 → ℝ)
      (v : Fin (q + 1) → ℝ) (fit : Fin (q + 1) → Polynomial ℝ) (K B L δ E : ℝ),
      1 ≤ K → 0 ≤ B → 0 ≤ L → 0 ≤ δ → 2 * δ ≤ 1 → 0 ≤ E → coeffL1 G ≤ L →
      (∀ i, (fit i).natDegree ≤ 2) → (∀ i, |v i| ≤ K) →
      (∀ i j, i ≠ j → K⁻¹ ≤ |v i - v j|) →
      (∀ i j, |base i j| ≤ B ∧ |dir i j| ≤ B) →
      (∀ i j, |x j - base i j| ≤ δ ∧ |a j + v i * b j - dir i j| ≤ δ) →
      (∀ i, ∀ t ∈ Icc (-1 : ℝ) 1,
        |eval (fun j => base i j + t * dir i j) G - (fit i).eval t| ≤ E) →
      ∀ m : Fin 2 →₀ ℕ, 3 ≤ m.degree →
        |(affinePlaneRestriction P x a b).coeff m| ≤
          C * K ^ (3 * q) * (E + 2 * L * (1 + 2 * B) ^ q * δ) := by
  obtain ⟨C, hC, hplane⟩ := PencilQuadraticNorming.plane_tail_of_quadratic_pencil q hq
  refine ⟨C, hC, ?_⟩
  intro P Q G hdecomp hQ hG x a b base dir v fit K B L δ E hK hB hL hδ hδ1 hE hGL
    hfitdeg hv hsep hsize hclose hfit m hm
  let R := affinePlaneRestriction G x a b
  have hR : R.totalDegree ≤ q := (affinePlaneRestriction_degree G x a b).trans hG
  have hnear (i : Fin (q + 1)) (t : ℝ) (ht : t ∈ Icc (-1 : ℝ) 1) :
      |eval ![t, t * v i] R - (fit i).eval t| ≤
        E + 2 * L * (1 + 2 * B) ^ q * δ := by
    let z (j : Fin 3) := x j + t * (a j + v i * b j)
    let y (j : Fin 3) := base i j + t * dir i j
    have ht1 : |t| ≤ 1 := abs_le.mpr ht
    have hy (j : Fin 3) : |y j| ≤ 2 * B := by
      have hh : |t * dir i j| ≤ B := by
        rw [abs_mul]
        simpa only [one_mul] using mul_le_mul ht1 (hsize i j).2 (abs_nonneg _) zero_le_one
      exact (abs_add_le _ _).trans ((add_le_add (hsize i j).1 hh).trans_eq (by ring))
    have hzy (j : Fin 3) : |z j - y j| ≤ 2 * δ := by
      have he : z j - y j = (x j - base i j) + t * (a j + v i * b j - dir i j) := by
        dsimp only [z, y]
        ring
      have hh : |t * (a j + v i * b j - dir i j)| ≤ δ := by
        rw [abs_mul]
        simpa only [one_mul] using mul_le_mul ht1 (hclose i j).2 (abs_nonneg _) zero_le_one
      rw [he]
      exact (abs_add_le _ _).trans ((add_le_add (hclose i j).1 hh).trans_eq (by ring))
    have hdiff := Submission.Lib.K4ContactTransfer.abs_eval_sub_le G z y (by positivity) hy
      (by positivity : 0 ≤ 2 * δ) hδ1 hzy
    have hpow : (1 + 2 * B) ^ G.totalDegree ≤ (1 + 2 * B) ^ q :=
      pow_le_pow_right₀ (by linarith) hG
    have hdiff' : |eval z G - eval y G| ≤ 2 * L * (1 + 2 * B) ^ q * δ := by
      apply hdiff.trans
      have hh := mul_le_mul hGL hpow (by positivity) hL
      exact (mul_le_mul_of_nonneg_right hh (by positivity : 0 ≤ 2 * δ)).trans_eq (by ring)
    have he : eval ![t, t * v i] R = eval z G := by
      rw [eval_affinePlaneRestriction]
      apply congrArg (fun z : Fin 3 → ℝ => eval z G)
      funext j
      dsimp only [z]
      ring
    rw [he]
    exact (abs_sub_le _ (eval y G) _).trans
      ((add_le_add hdiff' (hfit i t ht)).trans_eq (by ring))
  have hh := hplane R hR v fit K _ hK (by positivity) hfitdeg hv hsep hnear m hm
  have hQplane : (affinePlaneRestriction Q x a b).coeff m = 0 :=
    coeff_eq_zero_of_totalDegree_lt (lt_of_le_of_lt
      ((affinePlaneRestriction_degree Q x a b).trans hQ)
      (by simpa only [Finsupp.degree_apply, Finsupp.sum] using (show 2 < m.degree by omega)))
  have he : affinePlaneRestriction P x a b = affinePlaneRestriction Q x a b + R := by
    simp only [hdecomp, affinePlaneRestriction, map_add, R]
  rw [he]
  change |(affinePlaneRestriction Q x a b).coeff m + R.coeff m| ≤ _
  rw [hQplane, zero_add]
  exact hh

end

end Submission.Lib.K4PotentialStripAtlas.NearbyPencilPlanes
