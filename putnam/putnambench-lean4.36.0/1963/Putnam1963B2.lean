import Mathlib

open Topology Filter Polynomial

private lemma putnam_1963_b2_log_ratio_irrational :
    Irrational (Real.log (2 : ℝ) / Real.log (3 : ℝ)) := by
  rintro ⟨q, hq⟩
  have hlog2_pos : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  have hlog3_pos : 0 < Real.log (3 : ℝ) := Real.log_pos (by norm_num)
  have hqpos_real : 0 < (q : ℝ) := by
    rw [hq]
    exact div_pos hlog2_pos hlog3_pos
  have hqpos : 0 < q := by exact_mod_cast hqpos_real
  have hnumpos : 0 < q.num := Rat.num_pos.mpr hqpos
  have hlog : Real.log (2 : ℝ) = (q : ℝ) * Real.log (3 : ℝ) := by
    have hlog3_ne : Real.log (3 : ℝ) ≠ 0 := ne_of_gt hlog3_pos
    calc
      Real.log (2 : ℝ) =
          (Real.log (2 : ℝ) / Real.log (3 : ℝ)) * Real.log (3 : ℝ) := by
        field_simp [hlog3_ne]
      _ = (q : ℝ) * Real.log (3 : ℝ) := by rw [← hq]
  have hmul : (q.den : ℝ) * Real.log (2 : ℝ) = (q.num : ℝ) * Real.log (3 : ℝ) := by
    rw [Rat.cast_def] at hlog
    rw [hlog]
    field_simp [q.den_ne_zero]
  have hleft : Real.exp ((q.den : ℝ) * Real.log (2 : ℝ)) = (2 : ℝ) ^ q.den := by
    rw [mul_comm, Real.exp_mul, Real.exp_log (by norm_num : (0 : ℝ) < 2),
      Real.rpow_natCast]
  have hright : Real.exp ((q.num : ℝ) * Real.log (3 : ℝ)) = (3 : ℝ) ^ q.num := by
    rw [mul_comm, Real.exp_mul, Real.exp_log (by norm_num : (0 : ℝ) < 3),
      Real.rpow_intCast]
  have hpowreal : ((2 : ℝ) ^ q.den) = (3 : ℝ) ^ q.num := by
    exact hleft.symm.trans ((congrArg Real.exp hmul).trans hright)
  have hpowreal_nat : ((2 : ℝ) ^ q.den) = (3 : ℝ) ^ q.num.natAbs := by
    have hnum_nonneg : 0 ≤ q.num := le_of_lt hnumpos
    have hnum_eq : q.num = (q.num.natAbs : ℤ) :=
      (Int.natAbs_of_nonneg hnum_nonneg).symm
    rw [hnum_eq, zpow_natCast] at hpowreal
    exact hpowreal
  have hpowint : (2 : ℕ) ^ q.den = 3 ^ q.num.natAbs := by
    apply Nat.cast_injective (R := ℝ)
    simpa using hpowreal_nat
  have hdenpos : q.den ≠ 0 := q.den_ne_zero
  have hnumabspos : q.num.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr (ne_of_gt hnumpos)
  have hbase :=
    (Nat.Prime.pow_inj' Nat.prime_two Nat.prime_three hdenpos hnumabspos hpowint).1
  norm_num at hbase

private noncomputable abbrev putnam_1963_b2_logSubgroup : AddSubgroup ℝ :=
  AddSubgroup.closure ({Real.log (2 : ℝ), Real.log (3 : ℝ)} : Set ℝ)

private def putnam_1963_b2_logLattice : AddSubgroup ℝ where
  carrier := {x | ∃ m n : ℤ, Real.exp x = (2 : ℝ) ^ m * (3 : ℝ) ^ n}
  zero_mem' := by
    refine ⟨0, 0, ?_⟩
    simp
  add_mem' := by
    rintro x y ⟨m, n, hx⟩ ⟨p, q, hy⟩
    refine ⟨m + p, n + q, ?_⟩
    rw [Real.exp_add, hx, hy]
    simp [zpow_add₀, mul_assoc, mul_left_comm]
  neg_mem' := by
    rintro x ⟨m, n, hx⟩
    refine ⟨-m, -n, ?_⟩
    calc
      Real.exp (-x) = ((2 : ℝ) ^ m * (3 : ℝ) ^ n)⁻¹ := by rw [Real.exp_neg, hx]
      _ = (2 : ℝ) ^ (-m) * (3 : ℝ) ^ (-n) := by
        simp [zpow_neg, mul_comm]

private lemma putnam_1963_b2_logClosure_mapsTo
    (S : Set ℝ) (hS : S = {2 ^ m * 3 ^ n | (m : ℤ) (n : ℤ)}) :
    Set.MapsTo Real.exp
      (putnam_1963_b2_logSubgroup : Set ℝ) S := by
  intro x hx
  rw [hS]
  have hle : putnam_1963_b2_logSubgroup ≤ putnam_1963_b2_logLattice := by
    refine (AddSubgroup.closure_le putnam_1963_b2_logLattice).2 ?_
    intro y hy
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hy
    rcases hy with rfl | rfl
    · refine ⟨1, 0, ?_⟩
      simp [Real.exp_log (by norm_num : (0 : ℝ) < 2)]
    · refine ⟨0, 1, ?_⟩
      simp [Real.exp_log (by norm_num : (0 : ℝ) < 3)]
  rcases hle hx with ⟨m, n, hxexp⟩
  exact ⟨m, n, hxexp.symm⟩

abbrev putnam_1963_b2_solution : Prop := True
-- True
/--
Let $S$ be the set of all numbers of the form $2^m3^n$, where $m$ and $n$ are integers, and let $P$ be the set of all positive real numbers. Is $S$ dense in $P$?
-/
theorem putnam_1963_b2
(S : Set ℝ)
(hS : S = {2 ^ m * 3 ^ n | (m : ℤ) (n : ℤ)})
: closure S ⊇ Set.Ioi (0 : ℝ) ↔ putnam_1963_b2_solution :=
by
  constructor
  · intro _
    trivial
  · intro _ x hx
    have hDenseLog :
        Dense (putnam_1963_b2_logSubgroup : Set ℝ) :=
      dense_addSubgroupClosure_pair_iff.mpr putnam_1963_b2_log_ratio_irrational
    have hxlog : Real.log x ∈ closure
        (putnam_1963_b2_logSubgroup : Set ℝ) := by
      rw [hDenseLog.closure_eq]
      trivial
    have hxexp : Real.exp (Real.log x) ∈ closure S :=
      map_mem_closure Real.continuous_exp hxlog (putnam_1963_b2_logClosure_mapsTo S hS)
    simpa [Real.exp_log hx] using hxexp
