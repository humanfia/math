/-
Adapted from: here:o044

Finite packet preparation, session x0225, branch x0225.
Source: Submission/Obl/br3_endpoint_packet_moment_of_positive_transport/BufferedGrid.lean (commits 8b1788e and 0e2356f).
-/

import Mathlib

/-!
A finite version of the translated-grid preparation in Section 11.
Sixteen shifts suffice for four coordinates. A coordinate can be close to
a grid boundary for at most one shift, so averaging retains at least three
quarters of any finite nonnegative law. All points in the prescribed
coordinate neighbourhood then have exactly the same grid label.
-/

namespace Submission.Lib.BR3PacketPreparation

open scoped BigOperators

/-- Distinct fractional shifts cannot put a point near two boundaries. -/
theorem close_grid_boundaries_unique
    {N : ℕ} (hN : 0 < N) {δ x : ℝ} (hδ : 2 * (N : ℝ) * δ < 1)
    {j j' : Fin N} {k k' : ℤ}
    (hj : |x - ((k : ℝ) + (j : ℕ) / (N : ℝ))| ≤ δ)
    (hj' : |x - ((k' : ℝ) + (j' : ℕ) / (N : ℝ))| ≤ δ) : j = j' := by
  have hNr : 0 < (N : ℝ) := Nat.cast_pos.mpr hN
  have hdist : |(((N : ℤ) * k + (j : ℕ) : ℤ) : ℝ) -
      (((N : ℤ) * k' + (j' : ℕ) : ℤ) : ℝ)| < 1 := by
    push_cast
    have hdiff : |((k : ℝ) + (j : ℕ) / (N : ℝ)) -
        ((k' : ℝ) + (j' : ℕ) / (N : ℝ))| ≤ 2 * δ := by
      calc
        _ = |(x - ((k' : ℝ) + (j' : ℕ) / (N : ℝ))) -
            (x - ((k : ℝ) + (j : ℕ) / (N : ℝ)))| := by congr 1; ring
        _ ≤ |x - ((k' : ℝ) + (j' : ℕ) / (N : ℝ))| +
            |x - ((k : ℝ) + (j : ℕ) / (N : ℝ))| := abs_sub _ _
        _ ≤ 2 * δ := by linarith
    calc
      _ = |(N : ℝ) * (((k : ℝ) + (j : ℕ) / (N : ℝ)) -
          ((k' : ℝ) + (j' : ℕ) / (N : ℝ)))| := by
        congr 1
        field_simp
      _ = (N : ℝ) * |((k : ℝ) + (j : ℕ) / (N : ℝ)) -
          ((k' : ℝ) + (j' : ℕ) / (N : ℝ))| := by
        rw [abs_mul, abs_of_pos hNr]
      _ ≤ (N : ℝ) * (2 * δ) := mul_le_mul_of_nonneg_left hdiff hNr.le
      _ < 1 := by nlinarith
  have heq : (N : ℤ) * k + (j : ℕ) = (N : ℤ) * k' + (j' : ℕ) := by
    have hi : |((N : ℤ) * k + (j : ℕ)) - ((N : ℤ) * k' + (j' : ℕ))| < 1 := by
      exact_mod_cast hdist
    have hz : |((N : ℤ) * k + (j : ℕ)) - ((N : ℤ) * k' + (j' : ℕ))| = 0 := by
      have := abs_nonneg (((N : ℤ) * k + (j : ℕ)) - ((N : ℤ) * k' + (j' : ℕ)))
      omega
    exact sub_eq_zero.mp (abs_eq_zero.mp hz)
  have hjlt : (j : ℕ) < N := j.isLt
  have hj'lt : (j' : ℕ) < N := j'.isLt
  have hkk' : k = k' := by
    rcases lt_trichotomy k k' with hlt | he | hgt
    · have hstep : k + 1 ≤ k' := by omega
      have hm := mul_le_mul_of_nonneg_left hstep (by omega : 0 ≤ (N : ℤ))
      nlinarith
    · exact he
    · have hstep : k' + 1 ≤ k := by omega
      have hm := mul_le_mul_of_nonneg_left hstep (by omega : 0 ≤ (N : ℤ))
      nlinarith
  subst k'
  apply Fin.ext
  exact_mod_cast (by linarith : ((j : ℕ) : ℤ) = ((j' : ℕ) : ℤ))

/-- Avoiding the boundaries fixes the cell of every nearby point. -/
theorem floor_eq_of_no_near_boundary
    {δ x y s : ℝ}
    (hbuffer : ∀ k : ℤ, δ < |x - ((k : ℝ) + s)|)
    (hxy : |y - x| ≤ δ) : ⌊x - s⌋ = ⌊y - s⌋ := by
  have hxlo := Int.floor_le (x - s)
  have hxhi := Int.lt_floor_add_one (x - s)
  have hylo := Int.floor_le (y - s)
  have hyhi := Int.lt_floor_add_one (y - s)
  have hxy' := abs_le.mp hxy
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hsteps : ⌊x - s⌋ + 1 ≤ ⌊y - s⌋ := by omega
    have hsteps' : (⌊x - s⌋ : ℝ) + 1 ≤ (⌊y - s⌋ : ℝ) := by
      exact_mod_cast hsteps
    have hb := hbuffer ⌊y - s⌋
    rw [abs_of_nonpos (by linarith)] at hb
    linarith
  · have hsteps : ⌊y - s⌋ + 1 ≤ ⌊x - s⌋ := by omega
    have hsteps' : (⌊y - s⌋ : ℝ) + 1 ≤ (⌊x - s⌋ : ℝ) := by
      exact_mod_cast hsteps
    have hb := hbuffer ⌊x - s⌋
    rw [abs_of_nonneg (by linarith)] at hb
    linarith

/-- Shifts whose boundaries miss the entire coordinate neighbourhood. -/
noncomputable def bufferedShifts {I : Type*} (N : ℕ) (δ : ℝ) (x : I → ℝ) :
    Finset (Fin N) := by
  classical
  exact Finset.univ.filter fun j =>
    ∀ i : I, ∀ k : ℤ, δ < |x i - ((k : ℝ) + (j : ℕ) / (N : ℝ))|

/-- Each coordinate excludes at most one shift. -/
theorem bufferedShifts_card {I : Type*} [Fintype I]
    {N : ℕ} (hN : 0 < N) {δ : ℝ} (hδ : 2 * (N : ℝ) * δ < 1)
    (x : I → ℝ) : N ≤ (bufferedShifts N δ x).card + Fintype.card I := by
  classical
  let bad (i : I) : Finset (Fin N) := Finset.univ.filter fun j =>
    ∃ k : ℤ, |x i - ((k : ℝ) + (j : ℕ) / (N : ℝ))| ≤ δ
  have hbad (i : I) : (bad i).card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro j hj j' hj'
    obtain ⟨k, hk⟩ := (Finset.mem_filter.mp hj).2
    obtain ⟨k', hk'⟩ := (Finset.mem_filter.mp hj').2
    exact close_grid_boundaries_unique hN hδ hk hk'
  have hbadcard : (Finset.univ.biUnion bad).card ≤ Fintype.card I := by
    calc
      _ ≤ ∑ i : I, (bad i).card := Finset.card_biUnion_le
      _ ≤ ∑ _i : I, 1 := Finset.sum_le_sum fun i _ => hbad i
      _ = Fintype.card I := by simp
  have hpartition : (bufferedShifts N δ x).card +
      (Finset.univ.biUnion bad).card = N := by
    have heq : Finset.univ.biUnion bad =
        Finset.univ.filter (fun j : Fin N => j ∉ bufferedShifts N δ x) := by
      ext j
      simp [bad, bufferedShifts]
    rw [heq]
    have := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin N)))
      (p := fun j => j ∈ bufferedShifts N δ x)
    simpa only [Finset.filter_mem_eq_inter, Finset.univ_inter,
      Finset.card_univ, Fintype.card_fin] using this
  omega

/-- Finite averaging with a pointwise lower bound on the number of choices. -/
theorem exists_choice_retaining_mass
    {Ω J : Type*} [Fintype Ω] [Fintype J] [Nonempty J] [DecidableEq J]
    (p : Ω → ℝ) (hp : ∀ ω, 0 ≤ p ω) (good : Ω → Finset J)
    {c : ℝ} (hgood : ∀ ω, c ≤ ((good ω).card : ℝ)) :
    ∃ j : J, c / Fintype.card J * (∑ ω, p ω) ≤
      ∑ ω, if j ∈ good ω then p ω else 0 := by
  classical
  have hcard : 0 < (Fintype.card J : ℝ) := by
    exact_mod_cast Fintype.card_pos
  have hsum : c * (∑ ω, p ω) ≤
      ∑ j : J, ∑ ω, if j ∈ good ω then p ω else 0 := by
    rw [Finset.sum_comm, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro ω _
    calc
      c * p ω ≤ ((good ω).card : ℝ) * p ω :=
        mul_le_mul_of_nonneg_right (hgood ω) (hp ω)
      _ = ∑ j : J, if j ∈ good ω then p ω else 0 := by
        rw [Finset.sum_ite, Finset.sum_const_zero, add_zero,
          Finset.sum_const, nsmul_eq_mul]
        simp
  by_contra! hnone
  have hlt := Finset.sum_lt_sum_of_nonempty
    (Finset.univ_nonempty : (Finset.univ : Finset J).Nonempty)
    (fun j _ => hnone j)
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hlt
  have heq : (Fintype.card J : ℝ) *
      (c / Fintype.card J * ∑ ω, p ω) = c * ∑ ω, p ω := by
    field_simp [ne_of_gt hcard]
  linarith

/-- One of sixteen translated grids buffers at least three quarters of a
finite law in four coordinates. The neighbourhood is simultaneous: every
point satisfying all four displacement bounds has the same full label. -/
theorem exists_buffered_grid
    {Ω : Type*} [Fintype Ω]
    (p : Ω → ℝ) (hp : ∀ ω, 0 ≤ p ω)
    (width : Fin 4 → ℝ) (hwidth : ∀ i, 0 < width i)
    (x : Ω → Fin 4 → ℝ) :
    ∃ (j : Fin 16) (retained : Finset Ω),
      (3 / 4 : ℝ) * (∑ ω, p ω) ≤ ∑ ω ∈ retained, p ω ∧
      ∀ ω ∈ retained, ∀ y : Fin 4 → ℝ,
        (∀ i, |y i - x ω i| ≤ width i / 64) →
        ∀ i, ⌊x ω i / width i - (j : ℕ) / (16 : ℝ)⌋ =
          ⌊y i / width i - (j : ℕ) / (16 : ℝ)⌋ := by
  classical
  let good (ω : Ω) := bufferedShifts 16 (1 / 64) (fun i => x ω i / width i)
  have hgood (ω : Ω) : (12 : ℝ) ≤ ((good ω).card : ℝ) := by
    have hh := bufferedShifts_card (I := Fin 4) (by norm_num : 0 < 16)
      (by norm_num : 2 * (16 : ℝ) * (1 / 64) < 1)
      (fun i => x ω i / width i)
    simp only [Fintype.card_fin] at hh
    have hn : 12 ≤ (good ω).card := by dsimp [good]; omega
    exact_mod_cast hn
  obtain ⟨j, hj⟩ := exists_choice_retaining_mass p hp good hgood
  refine ⟨j, Finset.univ.filter (fun ω => j ∈ good ω), ?_, ?_⟩
  · norm_num only [Fintype.card_fin, Nat.cast_ofNat] at hj
    simpa only [Finset.sum_filter] using hj
  · intro ω hω y hy i
    have hmem := (Finset.mem_filter.mp hω).2
    have hb : ∀ k : ℤ,
        (1 / 64 : ℝ) < |x ω i / width i - ((k : ℝ) + (j : ℕ) / (16 : ℝ))| := by
      have hh : ∀ i : Fin 4, ∀ k : ℤ,
          (1 / 64 : ℝ) < |x ω i / width i - ((k : ℝ) + (j : ℕ) / (16 : ℝ))| := by
        simpa only [good, bufferedShifts, Finset.mem_filter,
          Finset.mem_univ, true_and, Nat.cast_ofNat] using hmem
      exact hh i
    apply floor_eq_of_no_near_boundary hb
    rw [← sub_div, abs_div, abs_of_pos (hwidth i)]
    apply (div_le_iff₀ (hwidth i)).mpr
    simpa only [div_eq_mul_inv, one_mul, mul_comm] using hy i

end Submission.Lib.BR3PacketPreparation
