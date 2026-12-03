-- Adapted from this LOT tree, obligation o150, session x0544, commit bae7eebb882e23c386e57fcf6615d29e5c91a9c4
-- Source: Submission/Obl/br3_critical_packet_forced_root_reduction/IsotropicTest.lean
-- Earlier attributions retained. Existing owned modules are imported unchanged.

import Submission.Obl.br3_forced_root_gap_rate_improvement.Model
import Submission.Obl.br3_forced_root_gap_rate_improvement.FiniteCut.RootClassTest

namespace Submission.Obl.br3_forced_root_gap_rate_improvement

open scoped BigOperators

noncomputable def diagonalLaw {m : ℕ} (s : Finset (Fin m)) (i j : Fin m) : ℝ := by
  classical
  exact if i ∈ s ∧ i = j then 1 / (s.card : ℝ) else 0

theorem diagonalLaw_nonneg {m : ℕ} (s : Finset (Fin m)) (i j : Fin m) :
    0 ≤ diagonalLaw s i j := by
  classical
  unfold diagonalLaw
  split_ifs <;> positivity

theorem diagonalLaw_row {m : ℕ} (s : Finset (Fin m)) (i : Fin m) :
    (∑ j, diagonalLaw s i j) = if i ∈ s then 1 / (s.card : ℝ) else 0 := by
  classical
  by_cases hi : i ∈ s <;> simp [diagonalLaw, hi]

theorem diagonalLaw_column {m : ℕ} (s : Finset (Fin m)) (j : Fin m) :
    (∑ i, diagonalLaw s i j) = if j ∈ s then 1 / (s.card : ℝ) else 0 := by
  classical
  have hsymm (i : Fin m) : diagonalLaw s i j = diagonalLaw s j i := by
    by_cases hij : i = j
    · subst j; rfl
    · simp [diagonalLaw, hij, Ne.symm hij]
  simp_rw [hsymm]
  exact diagonalLaw_row s j

theorem diagonalLaw_probability {m : ℕ} {s : Finset (Fin m)} (hs : s.Nonempty) :
    (∑ i, ∑ j, diagonalLaw s i j) = 1 := by
  classical
  simp_rw [diagonalLaw_row]
  rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
  have hN : (s.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hs.card_pos.ne'
  exact mul_one_div_cancel hN

noncomputable def isotropicTestAperture (S : PacketSystem) (v : ℝ) (i : Fin S.m) : Aperture :=
  ⟨S.box (S.c i), LinearIsometry.id, S.W i, S.refPos i, v, v⟩

theorem isotropic_endpointLaw {S : PacketSystem} {s : Finset (Fin S.m)}
    (hs : s.Nonempty) (hε : 0 < S.ε) {v : ℝ} (hv : 0 ≤ v)
    (hvH : v ≤ (S.HP - S.t) / 2) (hmass : ∀ i ∈ s, 0 < S.mass i) :
    S.EndpointLaw (diagonalLaw s) (isotropicTestAperture S v) := by
  classical
  refine ⟨diagonalLaw_nonneg s, diagonalLaw_probability hs, ?_⟩
  intro i j hij
  have hmem : i ∈ s ∧ i = j := by
    by_contra hn
    simpa [diagonalLaw, hn] using hij
  obtain ⟨hi, rfl⟩ := hmem
  refine ⟨⟨hv, le_rfl, hvH⟩, ?_, hmass i hi⟩
  refine ⟨rfl, ?_, ?_⟩ <;>
    simp [isotropicTestAperture, InRect, (Real.rpow_pos_of_pos hε v).le,
      (Real.rpow_pos_of_pos hε (v + S.t)).le]

/-- The exact isotropic law uses one actual physical observation per row.
Its conditional entropy is zero and its weight is exactly `2v`. -/
theorem isotropic_score {S : PacketSystem} {s : Finset (Fin S.m)}
    (hs : s.Nonempty) (γ v : ℝ) :
    S.scoreNat γ (diagonalLaw s) (isotropicTestAperture S v) =
      Real.log s.card + (3 / 2 : ℝ) *
        (∑ i ∈ s, (1 / (s.card : ℝ)) * Real.log (S.mass i)) + v * S.ℓ := by
  classical
  have hN : 0 < (s.card : ℝ) := Nat.cast_pos.mpr hs.card_pos
  have he (i : Fin S.m) : Real.negMulLog (∑ j, diagonalLaw s i j) =
      if i ∈ s then (1 / (s.card : ℝ)) * Real.log s.card else 0 := by
    rw [diagonalLaw_row]
    split_ifs
    · exact FiniteCut.negMulLog_inv_natCast hs.card_pos
    · simp
  have hent : (∑ i, Real.negMulLog (∑ j, diagonalLaw s i j)) = Real.log s.card := by
    simp_rw [he]
    rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
    field_simp
  have hc : (∑ i, ∑ j, diagonalLaw s i j *
      Real.log ((∑ l, diagonalLaw s l j) / diagonalLaw s i j)) = 0 := by
    apply Finset.sum_eq_zero
    intro i _
    apply Finset.sum_eq_zero
    intro j _
    by_cases hij : i ∈ s ∧ i = j
    · obtain ⟨hi, rfl⟩ := hij
      rw [diagonalLaw_column]
      simp [diagonalLaw, hi, hN.ne']
    · simp [diagonalLaw, hij]
  have hm : (∑ i, ∑ j, diagonalLaw s i j * Real.log (S.mass i)) =
      ∑ i ∈ s, (1 / (s.card : ℝ)) * Real.log (S.mass i) := by
    simp_rw [← Finset.sum_mul, diagonalLaw_row, ite_mul, zero_mul]
    rw [Finset.sum_ite_mem, Finset.univ_inter]
  have hweight : apWeight γ v v = 2 * v := by unfold apWeight; ring
  have hw : (∑ i, ∑ j, diagonalLaw s i j * apWeight γ v v) = 2 * v := by
    simp_rw [hweight, ← Finset.sum_mul]
    rw [diagonalLaw_probability hs, one_mul]
  change (∑ i, Real.negMulLog (∑ j, diagonalLaw s i j)) +
    (1 / 2 : ℝ) * (∑ i, ∑ j, diagonalLaw s i j *
      Real.log ((∑ l, diagonalLaw s l j) / diagonalLaw s i j)) +
    (3 / 2 : ℝ) * (∑ i, ∑ j, diagonalLaw s i j * Real.log (S.mass i)) +
    (S.ℓ / 2) * (∑ i, ∑ j, diagonalLaw s i j * apWeight γ v v) = _
  rw [hent, hc, hm, hw]
  ring

/-- A uniform retained population has an exact isotropic boundary test.
This lower bound needs no assigned-fiber entropy gain. -/
theorem exists_uniform_isotropic_endpoint (S : PacketSystem)
    {s : Finset (Fin S.m)} (hs : s.Nonempty) (hε : 0 < S.ε)
    (htH : S.t ≤ S.HP) (γ L : ℝ)
    (hmass : ∀ i ∈ s, 0 < S.mass i ∧ L ≤ Real.log (S.mass i)) :
    ∃ (π : Fin S.m → Fin S.m → ℝ) (D : Fin S.m → Aperture),
      S.EndpointLaw π D ∧
      (∀ i, (∑ j, π i j) = if i ∈ s then 1 / (s.card : ℝ) else 0) ∧
      (∀ j, (D j).b = (S.HP - S.t) / 2 ∧ (D j).a = (S.HP - S.t) / 2) ∧
      Real.log s.card + (3 / 2 : ℝ) * L + ((S.HP - S.t) / 2) * S.ℓ ≤
        S.scoreNat γ π D := by
  classical
  let v := (S.HP - S.t) / 2
  refine ⟨diagonalLaw s, isotropicTestAperture S v,
    isotropic_endpointLaw hs hε (by dsimp [v]; linarith) le_rfl
      (fun i hi => (hmass i hi).1), diagonalLaw_row s, fun _ => ⟨rfl, rfl⟩, ?_⟩
  rw [isotropic_score hs]
  have hN : 0 < (s.card : ℝ) := Nat.cast_pos.mpr hs.card_pos
  have havg : L ≤ ∑ i ∈ s, (1 / (s.card : ℝ)) * Real.log (S.mass i) := by
    calc
      L = ∑ _i ∈ s, (1 / (s.card : ℝ)) * L := by
        rw [Finset.sum_const, nsmul_eq_mul]
        field_simp
      _ ≤ _ := Finset.sum_le_sum fun i hi =>
        mul_le_mul_of_nonneg_left (hmass i hi).2 (by positivity)
  dsimp [v]
  linarith

end Submission.Obl.br3_forced_root_gap_rate_improvement
