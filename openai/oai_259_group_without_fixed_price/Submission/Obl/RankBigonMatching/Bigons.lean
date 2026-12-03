import Submission.Obl.RankBigonMatching.Ports

namespace Submission.Obl.RankBigonMatching

variable {D : Type*} {ρ α φ : Equiv.Perm D}

/-- On a genuine bigon the face has exactly two corners. -/
theorem bigon_minimalPeriod {i : D} (hb : φ (φ i) = i) (hn : φ i ≠ i) :
    Function.minimalPeriod φ i = 2 := by
  have hp : Function.IsPeriodicPt φ 2 i := by
    simpa only [Function.IsPeriodicPt, Function.IsFixedPt, Function.iterate_succ_apply,
      Function.iterate_zero_apply] using hb
  have hpos := hp.minimalPeriod_pos (by norm_num)
  have hle := hp.minimalPeriod_le (by norm_num)
  have hne : Function.minimalPeriod φ i ≠ 1 := by
    intro he
    exact hn (Function.minimalPeriod_eq_one_iff_isFixedPt.mp he)
  omega

/-- The two rotations run in opposite directions along a bigon. -/
theorem bigon_rotation (hα : ∀ i, α (α i) = i) (hφ : φ = α * ρ)
    {i : D} (hb : φ (φ i) = i) : ρ (α (ρ i)) = α i := by
  have he := congrArg α hb
  simpa only [hφ, Equiv.Perm.mul_apply, hα] using he

 theorem bigon_step (hα : ∀ i, α (α i) = i) (hφ : φ = α * ρ)
    {b : D} (hb : φ (φ (ρ⁻¹ b)) = ρ⁻¹ b) :
    ρ (α b) = α (ρ⁻¹ b) := by
  simpa using bigon_rotation hα hφ hb

 theorem bigon_gap {G : Type*} [Group G] (δ : D → G)
    (hface : ∀ i, ((List.range (Function.minimalPeriod φ i)).map
      (fun j => δ ((φ ^ j) i))).prod = 1)
    (hφ : φ = α * ρ) (hn : ∀ i, φ i ≠ i)
    {b : D} (hb : φ (φ (ρ⁻¹ b)) = ρ⁻¹ b) :
    δ (α b) = (δ (ρ⁻¹ b))⁻¹ := by
  have hf := hface (ρ⁻¹ b)
  rw [bigon_minimalPeriod hb (hn _)] at hf
  have he : δ (ρ⁻¹ b) * δ (α b) = 1 := by
    simpa [List.range_succ, hφ, Equiv.Perm.mul_apply] using hf
  exact eq_inv_of_mul_eq_one_right he

/-- Pairing along a finite backward string of inner bigons. -/
theorem bigon_run_pairing (hα : ∀ i, α (α i) = i) (hφ : φ = α * ρ)
    (b : D) (k : ℕ)
    (hb : ∀ j : ℕ, j + 1 < k →
      φ (φ ((ρ⁻¹ ^ (j + 1)) b)) = (ρ⁻¹ ^ (j + 1)) b) :
    ∀ j : ℕ, j < k → (ρ ^ j) (α b) = α ((ρ⁻¹ ^ j) b) := by
  intro j
  induction j with
  | zero => simp
  | succ j ih =>
    intro hj
    have he := hb j hj
    have hs : φ (φ (ρ⁻¹ ((ρ⁻¹ ^ j) b))) = ρ⁻¹ ((ρ⁻¹ ^ j) b) := by
      simpa only [pow_succ', Equiv.Perm.mul_apply] using he
    simpa only [pow_succ', Equiv.Perm.mul_apply, ih (by omega)]
      using bigon_step hα hφ hs

/-- A bigon run reads inverse signed letters and inverse intervening values. -/
theorem bigon_run_read {B G : Type*} [Group G] (l : D → B × Bool) (δ : D → G)
    (hα : ∀ i, α (α i) = i)
    (hl : ∀ i, l (α i) = ((l i).1, !(l i).2)) (hφ : φ = α * ρ)
    (hface : ∀ i, ((List.range (Function.minimalPeriod φ i)).map
      (fun j => δ ((φ ^ j) i))).prod = 1) (hn : ∀ i, φ i ≠ i)
    (b : D) (k : ℕ)
    (hb : ∀ j : ℕ, j + 1 < k →
      φ (φ ((ρ⁻¹ ^ (j + 1)) b)) = (ρ⁻¹ ^ (j + 1)) b) :
    (∀ j : ℕ, j < k → l ((ρ ^ j) (α b)) =
      ((l ((ρ⁻¹ ^ j) b)).1, !(l ((ρ⁻¹ ^ j) b)).2)) ∧
    ∀ j : ℕ, j + 1 < k → δ ((ρ ^ j) (α b)) = (δ ((ρ⁻¹ ^ (j + 1)) b))⁻¹ := by
  have hp := bigon_run_pairing hα hφ b k hb
  constructor
  · intro j hj
    rw [hp j hj, hl]
  · intro j hj
    rw [hp j (by omega)]
    have he := hb j hj
    have hs : φ (φ (ρ⁻¹ ((ρ⁻¹ ^ j) b))) = ρ⁻¹ ((ρ⁻¹ ^ j) b) := by
      simpa only [pow_succ', Equiv.Perm.mul_apply] using he
    simpa only [pow_succ', Equiv.Perm.mul_apply] using bigon_gap δ hface hφ hn hs

end Submission.Obl.RankBigonMatching
