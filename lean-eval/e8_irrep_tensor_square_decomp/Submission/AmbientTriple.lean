import Submission.AmbientDominant

namespace Submission.AmbientTriple

open Submission.E8RootSystem Submission.E8Killing
open Submission.AmbientDominant

abbrev AdjointWeight := Option E8RootSystem.Index

def weightVector : AdjointWeight → RootLattice
  | none => 0
  | some a => latticeRoot a

def weightCoeff : AdjointWeight → Fin 8 → ℤ
  | none => 0
  | some a => simpleCoeff a

def weightLabel : AdjointWeight → Fin 8 → ℤ
  | none => 0
  | some a => fun i => pairingInt a (simple i)

def tripleVector (a b c : AdjointWeight) : RootLattice :=
  weightVector a + weightVector b + weightVector c

def tripleCoeff (a b c : AdjointWeight) : Fin 8 → ℤ :=
  weightCoeff a + weightCoeff b + weightCoeff c

def tripleLabel (a b c : AdjointWeight) : Fin 8 → ℤ :=
  weightLabel a + weightLabel b + weightLabel c

def highestCoeff (i : Fin 8) : ℤ :=
  AmbientDominant.inverseCartan i 7

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem simpleCoeff_le_highestCoeff (a : E8RootSystem.Index) (i : Fin 8) :
    simpleCoeff a i ≤ highestCoeff i := by
  fin_cases i <;> decide +revert

theorem weightCoeff_le_highestCoeff (a : AdjointWeight) (i : Fin 8) :
    weightCoeff a i ≤ highestCoeff i := by
  cases a with
  | none =>
      simp [weightCoeff, highestCoeff, AmbientDominant.inverseCartan]
  | some a => exact simpleCoeff_le_highestCoeff a i

theorem tripleCoeff_le (a b c : AdjointWeight) (i : Fin 8) :
    tripleCoeff a b c i ≤ 3 * highestCoeff i := by
  have ha := weightCoeff_le_highestCoeff a i
  have hb := weightCoeff_le_highestCoeff b i
  have hc := weightCoeff_le_highestCoeff c i
  change weightCoeff a i + weightCoeff b i + weightCoeff c i ≤ _
  linarith

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem simpleCoeff_eq_inverse_pairing (a : E8RootSystem.Index) (i : Fin 8) :
    simpleCoeff a i =
      ∑ j, (AmbientDominant.inverseCartan i j : ℤ) *
        pairingInt a (simple j) := by
  fin_cases i <;> decide +revert

theorem weightCoeff_eq_inverse_label (a : AdjointWeight) (i : Fin 8) :
    weightCoeff a i =
      ∑ j, (AmbientDominant.inverseCartan i j : ℤ) * weightLabel a j := by
  cases a with
  | none => simp [weightCoeff, weightLabel]
  | some a => exact simpleCoeff_eq_inverse_pairing a i

theorem tripleCoeff_eq_inverse_label (a b c : AdjointWeight) (i : Fin 8) :
    tripleCoeff a b c i =
      ∑ j, (AmbientDominant.inverseCartan i j : ℤ) * tripleLabel a b c j := by
  rw [tripleCoeff, tripleLabel]
  change weightCoeff a i + weightCoeff b i + weightCoeff c i = _
  rw [weightCoeff_eq_inverse_label, weightCoeff_eq_inverse_label,
    weightCoeff_eq_inverse_label]
  simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]

def dominantNatLabel (a b c : AdjointWeight) : Label :=
  fun i => (tripleLabel a b c i).toNat

theorem dominantNatLabel_cast (a b c : AdjointWeight)
    (h : ∀ i, 0 ≤ tripleLabel a b c i) (i : Fin 8) :
    (dominantNatLabel a b c i : ℤ) = tripleLabel a b c i := by
  exact Int.natCast_toNat_eq_self.mpr (h i)

theorem dominantNatLabel_inverse_le (a b c : AdjointWeight)
    (h : ∀ i, 0 ≤ tripleLabel a b c i) (i : Fin 8) :
    ∑ j, AmbientDominant.inverseCartan i j * dominantNatLabel a b c j ≤
      3 * AmbientDominant.inverseCartan i 7 := by
  have hcoeff := tripleCoeff_eq_inverse_label a b c i
  have hle := tripleCoeff_le a b c i
  have heq :
      ((∑ j, AmbientDominant.inverseCartan i j *
        dominantNatLabel a b c j : ℕ) : ℤ) = tripleCoeff a b c i := by
    calc
      ((∑ j, AmbientDominant.inverseCartan i j *
          dominantNatLabel a b c j : ℕ) : ℤ) =
          ∑ j, (AmbientDominant.inverseCartan i j : ℤ) *
            (dominantNatLabel a b c j : ℤ) := by
        norm_cast
      _ = ∑ j, (AmbientDominant.inverseCartan i j : ℤ) *
          tripleLabel a b c j := by
        apply Finset.sum_congr rfl
        intro j _
        rw [dominantNatLabel_cast a b c h]
      _ = tripleCoeff a b c i := hcoeff.symm
  have hright : ((3 * AmbientDominant.inverseCartan i 7 : ℕ) : ℤ) =
      3 * highestCoeff i := by rfl
  exact_mod_cast heq.trans_le (hle.trans_eq hright.symm)

theorem dominantNatLabel_below (a b c : AdjointWeight)
    (h : ∀ i, 0 ≤ tripleLabel a b c i) :
    BelowTripleHighest (dominantNatLabel a b c) := by
  have hrow := dominantNatLabel_inverse_le a b c h (0 : Fin 8)
  simpa [BelowTripleHighest, AmbientDominant.inverseCartan,
    Fin.sum_univ_succ] using hrow

theorem dotInt_nonneg (v : RootLattice) : 0 ≤ dotInt v v := by
  apply Finset.sum_nonneg
  intro i _
  exact mul_self_nonneg (v i)

theorem dotInt_comm (u v : RootLattice) : dotInt u v = dotInt v u := by
  apply Finset.sum_congr rfl
  intro i _
  exact mul_comm _ _

theorem root_dot_le_eight (a b : E8RootSystem.Index) :
    dotInt (latticeRoot a) (latticeRoot b) ≤ 8 := by
  have hnonneg := dotInt_nonneg (latticeRoot a - latticeRoot b)
  have ha := root_norm a
  have hb := root_norm b
  have hexpand :
      dotInt (latticeRoot a - latticeRoot b)
          (latticeRoot a - latticeRoot b) =
        dotInt (latticeRoot a) (latticeRoot a) +
          dotInt (latticeRoot b) (latticeRoot b) -
            2 * dotInt (latticeRoot a) (latticeRoot b) := by
    simp only [dotInt, Pi.sub_apply]
    rw [show (∑ x, (latticeRoot a x - latticeRoot b x) *
        (latticeRoot a x - latticeRoot b x)) =
        ∑ x, (latticeRoot a x * latticeRoot a x +
          latticeRoot b x * latticeRoot b x -
            2 * (latticeRoot a x * latticeRoot b x)) by
      apply Finset.sum_congr rfl
      intro x _
      ring]
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib,
      ← Finset.mul_sum]
  rw [hexpand, ha, hb] at hnonneg
  omega

theorem weight_dot_self_le_eight (a : AdjointWeight) :
    dotInt (weightVector a) (weightVector a) ≤ 8 := by
  cases a with
  | none => simp [weightVector, dotInt]
  | some a => rw [weightVector, root_norm]

theorem weight_dot_le_eight (a b : AdjointWeight) :
    dotInt (weightVector a) (weightVector b) ≤ 8 := by
  cases a with
  | none => simp [weightVector, dotInt]
  | some a =>
      cases b with
      | none => simp [weightVector, dotInt]
      | some b => exact root_dot_le_eight a b

theorem tripleVector_norm_le (a b c : AdjointWeight) :
    dotInt (tripleVector a b c) (tripleVector a b c) ≤ 72 := by
  have ha := weight_dot_self_le_eight a
  have hb := weight_dot_self_le_eight b
  have hc := weight_dot_self_le_eight c
  have hab := weight_dot_le_eight a b
  have hac := weight_dot_le_eight a c
  have hbc := weight_dot_le_eight b c
  have hexpand :
      dotInt (tripleVector a b c) (tripleVector a b c) =
        dotInt (weightVector a) (weightVector a) +
          dotInt (weightVector b) (weightVector b) +
          dotInt (weightVector c) (weightVector c) +
          2 * dotInt (weightVector a) (weightVector b) +
          2 * dotInt (weightVector a) (weightVector c) +
          2 * dotInt (weightVector b) (weightVector c) := by
    simp only [tripleVector, dotInt, Pi.add_apply]
    rw [show (∑ x, ((weightVector a x + weightVector b x) +
        weightVector c x) * ((weightVector a x + weightVector b x) +
        weightVector c x)) = ∑ x,
        (weightVector a x * weightVector a x +
          weightVector b x * weightVector b x +
          weightVector c x * weightVector c x +
          2 * (weightVector a x * weightVector b x) +
          2 * (weightVector a x * weightVector c x) +
          2 * (weightVector b x * weightVector c x)) by
      apply Finset.sum_congr rfl
      intro x _
      ring]
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [hexpand]
  omega

theorem weightVector_reconstruct (a : AdjointWeight) (k : Fin 8) :
    weightVector a k =
      ∑ i, weightCoeff a i * latticeRoot (simple i) k := by
  cases a with
  | none => simp [weightVector, weightCoeff]
  | some a => exact simpleCoeff_reconstruct a k

theorem tripleVector_reconstruct (a b c : AdjointWeight) (k : Fin 8) :
    tripleVector a b c k =
      ∑ i, tripleCoeff a b c i * latticeRoot (simple i) k := by
  rw [tripleVector, tripleCoeff]
  change weightVector a k + weightVector b k + weightVector c k = _
  rw [weightVector_reconstruct, weightVector_reconstruct,
    weightVector_reconstruct]
  simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem dot_simple_root_eq_four_pairing (i : Fin 8)
    (a : E8RootSystem.Index) :
    dotInt (latticeRoot (simple i)) (latticeRoot a) =
      4 * pairingInt a (simple i) := by
  fin_cases i <;> decide +revert

theorem dot_simple_weight_eq_four_label (i : Fin 8) (a : AdjointWeight) :
    dotInt (latticeRoot (simple i)) (weightVector a) =
      4 * weightLabel a i := by
  cases a with
  | none => simp [weightVector, weightLabel, dotInt]
  | some a => exact dot_simple_root_eq_four_pairing i a

theorem dotInt_add_right (u v w : RootLattice) :
    dotInt u (v + w) = dotInt u v + dotInt u w := by
  simp [dotInt, mul_add, Finset.sum_add_distrib]

theorem dot_simple_triple_eq_four_label (i : Fin 8)
    (a b c : AdjointWeight) :
    dotInt (latticeRoot (simple i)) (tripleVector a b c) =
      4 * tripleLabel a b c i := by
  rw [tripleVector, tripleLabel, dotInt_add_right, dotInt_add_right,
    dot_simple_weight_eq_four_label, dot_simple_weight_eq_four_label,
    dot_simple_weight_eq_four_label]
  change 4 * weightLabel a i + 4 * weightLabel b i +
      4 * weightLabel c i =
    4 * (weightLabel a i + weightLabel b i + weightLabel c i)
  ring

theorem tripleVector_norm_eq_four_sum (a b c : AdjointWeight) :
    dotInt (tripleVector a b c) (tripleVector a b c) =
      4 * ∑ i, tripleCoeff a b c i * tripleLabel a b c i := by
  calc
    dotInt (tripleVector a b c) (tripleVector a b c) =
        dotInt (fun k => ∑ i, tripleCoeff a b c i *
          latticeRoot (simple i) k) (tripleVector a b c) := by
      congr 1
      funext k
      exact tripleVector_reconstruct a b c k
    _ = ∑ i, tripleCoeff a b c i *
        dotInt (latticeRoot (simple i)) (tripleVector a b c) := by
      simp only [dotInt]
      calc
        (∑ k, (∑ i, tripleCoeff a b c i *
              latticeRoot (simple i) k) * tripleVector a b c k) =
            ∑ k, ∑ i, (tripleCoeff a b c i *
              latticeRoot (simple i) k) * tripleVector a b c k := by
          apply Finset.sum_congr rfl
          intro k _
          rw [Finset.sum_mul]
        _ = ∑ i, ∑ k, (tripleCoeff a b c i *
              latticeRoot (simple i) k) * tripleVector a b c k :=
          Finset.sum_comm
        _ = ∑ i, tripleCoeff a b c i *
              ∑ k, latticeRoot (simple i) k * tripleVector a b c k := by
          apply Finset.sum_congr rfl
          intro i _
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro k _
          ring
    _ = ∑ i, tripleCoeff a b c i *
        (4 * tripleLabel a b c i) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [dot_simple_triple_eq_four_label]
    _ = 4 * ∑ i, tripleCoeff a b c i * tripleLabel a b c i := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      ring

theorem normForm_eq_coeff_label (a b c : AdjointWeight)
    (h : ∀ i, 0 ≤ tripleLabel a b c i) :
    (normForm (dominantNatLabel a b c) : ℤ) =
      ∑ i, tripleCoeff a b c i * tripleLabel a b c i := by
  rw [normForm, Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Nat.cast_sum]
  simp_rw [Nat.cast_mul, dominantNatLabel_cast a b c h]
  have hcoeff := tripleCoeff_eq_inverse_label a b c i
  calc
    (∑ j, (AmbientDominant.inverseCartan i j : ℤ) *
        tripleLabel a b c i * tripleLabel a b c j) =
        (∑ j, (AmbientDominant.inverseCartan i j : ℤ) *
          tripleLabel a b c j) * tripleLabel a b c i := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro j _
      ring
    _ = tripleCoeff a b c i * tripleLabel a b c i := by
      rw [← hcoeff]

theorem dominantNatLabel_norm_le (a b c : AdjointWeight)
    (h : ∀ i, 0 ≤ tripleLabel a b c i) :
    normForm (dominantNatLabel a b c) ≤ 18 := by
  have hupper := tripleVector_norm_le a b c
  have heq := tripleVector_norm_eq_four_sum a b c
  have hform := normForm_eq_coeff_label a b c h
  have heq' :
      dotInt (tripleVector a b c) (tripleVector a b c) =
        4 * (normForm (dominantNatLabel a b c) : ℤ) := by
    calc
      dotInt (tripleVector a b c) (tripleVector a b c) =
          4 * ∑ i, tripleCoeff a b c i * tripleLabel a b c i := heq
      _ = 4 * (normForm (dominantNatLabel a b c) : ℤ) := by
        rw [hform]
  rw [heq'] at hupper
  have hcast :
      (4 : ℤ) * (normForm (dominantNatLabel a b c) : ℤ) ≤ 72 := hupper
  omega

theorem dominant_triple_mem (a b c : AdjointWeight)
    (h : ∀ i, 0 ≤ tripleLabel a b c i) :
    dominantNatLabel a b c ∈ dominantLabels := by
  have hnorm := dominantNatLabel_norm_le a b c h
  exact mem_dominantLabels_of_sum_le_three (dominantNatLabel a b c)
    (sum_le_three_of_normForm_le _ hnorm) hnorm
      (dominantNatLabel_below a b c h)

end Submission.AmbientTriple
