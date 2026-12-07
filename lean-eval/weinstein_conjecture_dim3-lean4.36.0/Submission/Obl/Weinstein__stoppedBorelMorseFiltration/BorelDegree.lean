-- Adapted from this LOT tree, o064/x0160 at 1fe4f52, BorelDegree.lean.
-- Adapted from this LOT tree, o060/x0148 at 5fd0472, BorelDegree.lean.
import Submission.Obl.Weinstein__stoppedBorelMorseFiltration.FixedOrbit

/-! Degree selection for the two ends of the finite Borel model. -/

noncomputable section

namespace Submission.Obl.Weinstein__stoppedBorelMorseFiltration.BorelDegree

open CellHomology RealCell ProjectiveCell Filter Module Set

/-- The lower free-sphere copy requires odd physical grading, the upper copy even. -/
def shift (e : ℤ) : ℤ := if e = 1 then 0 else -1

/-- R is the reference Coulomb negative index. Its difference with the
phase-transverse negative index is one more than the physical grading. -/
def degree (e R d : ℤ) (N : ℕ) : ℤ := R-1-d + if e = 1 then 2*(N:ℤ)-1 else 0

def FreeDegree (s k : ℤ) (N : ℕ) : Prop := k = s ∨ k = s+2*(N:ℤ)-1

def FixedDegree (s k : ℤ) (N : ℕ) : Prop :=
  s ≤ k ∧ k < s+2*(N:ℤ) ∧ (k-s)%2 = 0

theorem fixed_degree_iff (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (d N k : ℕ) (h : 2 ≤ finrank ℝ E + 2*d) :
    ¬ ExactMod (exitSet E (axisSet (Coord d) (Coord N))) k ↔
      FixedDegree ((finrank ℝ E : ℤ)+2*d) (k+1) N := by
  rw [fixed_orbit E d N k h]
  dsimp only [FixedDegree]
  omega

theorem fixed_degree_all (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (d N k : ℕ) :
    ¬ ExactMod (exitSet E (axisSet (Coord d) (Coord N))) k ↔
      FixedDegree ((finrank ℝ E : ℤ)+2*d) (k+1) N := by
  rw [fixed_orbit_all E d N k]
  dsimp only [FixedDegree]
  omega

theorem free_degree_of_nonzero (E W : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    {N k : ℕ} (hN : finrank ℝ W = 2*N)
    (h : ¬ ExactMod (exitSet E (∅ : Set (Metric.sphere (0:W) 1))) k) :
    FreeDegree (finrank ℝ E) (k+1) N := by
  dsimp only [FreeDegree]
  by_contra! hn
  exact h (free_orbit E W k (by omega) (by omega))

/-- Simultaneously for every negative index in the finite-dimensional
model, only the chosen copy of the free-orbit sphere can meet the three
consecutive degrees of the reference test. -/
theorem cofinal_free {e : ℤ} (he : e = 1 ∨ e = -1) (R d D : ℤ) :
    ∀ᶠ N : ℕ in atTop, ∀ s : ℤ, 0 ≤ s → s ≤ D → ∀ l : ℤ, |l| ≤ 1 →
      (FreeDegree s (degree e R d N + l) N ↔ s = R-1-d+l) := by
  filter_upwards [eventually_ge_atTop (|R|+|d|+|D|+5).toNat] with N hN s hs hD l hl
  have hNl : |R|+|d|+|D|+5 ≤ (N:ℤ) := by omega
  have r₁ := le_abs_self R
  have r₂ := neg_le_abs R
  have d₁ := le_abs_self d
  have d₂ := neg_le_abs d
  have h₃ := le_abs_self D
  obtain ⟨hl₁,hl₂⟩ := abs_le.mp hl
  rcases he with rfl | rfl <;> simp [FreeDegree,degree] <;>
    omega

/-- The free layers in a unit fiber cannot kill or create the tested
class if all their normalized gradings have the stated unit bound. -/
theorem free_unit_exclusion {e : ℤ} (he : e = 1 ∨ e = -1) (R d D : ℤ) :
    ∀ᶠ N : ℕ in atTop, ∀ s : ℤ, 0 ≤ s → s ≤ D → |R-1-s|+1 < e*d →
      ∀ l : ℤ, |l| ≤ 1 → ¬FreeDegree s (degree e R d N+l) N := by
  filter_upwards [cofinal_free he R d D] with N hN s hs hD hunit l hl h
  have eqn := (hN s hs hD l hl).mp h
  have b₁ := le_abs_self (R-1-s)
  have b₂ := neg_le_abs (R-1-s)
  obtain ⟨hl₁,hl₂⟩ := abs_le.mp hl
  rcases he with rfl | rfl <;> simp at hunit <;> omega

/-- At a sampled irreducible critical orbit meeting the selected degree,
the finite index recovers precisely d. -/
theorem free_sample_index {e : ℤ} (he : e = 1 ∨ e = -1) (R d D : ℤ) :
    ∀ᶠ N : ℕ in atTop, ∀ s : ℤ, 0 ≤ s → s ≤ D → FreeDegree s (degree e R d N) N → R-1-s=d := by
  filter_upwards [cofinal_free he R d D] with N hN s hs hD h
  have eqn := (hN s hs hD 0 (by norm_num)).mp (by simpa using h)
  omega

/-- At unit coupling the unique fixed layer contains the tested class.
The reference and fixed indices have the same parity since their real
negative space is common and the spinor directions are complex. -/
theorem unit_fixed {e : ℤ} (he : e = 1 ∨ e = -1) (i R s : ℤ)
    (hpar : (R-s)%2 = 0) (hunit : |R-s| + 1 < e * (shift e - e*(2*i))) :
    ∀ᶠ N : ℕ in atTop, FixedDegree s (degree e R (shift e-e*(2*i)) N) N := by
  filter_upwards [eventually_ge_atTop (|R-s|+2*|i|+5).toNat] with N hN
  have hNl : |R-s|+2*|i|+5 ≤ (N:ℤ) := by omega
  have b₁ := le_abs_self (R-s)
  have b₂ := neg_le_abs (R-s)
  have i₁ := le_abs_self i
  have i₂ := neg_le_abs i
  rcases he with rfl | rfl <;> simp [degree,shift,FixedDegree] at * <;> omega

/-- At sampled parameters beyond the signed margin, no projective
fixed critical class can occupy the selected degree, even before the
auxiliary sphere is enlarged. -/
theorem sample_fixed_exclusion {e : ℤ} (he : e = 1 ∨ e = -1) {R d s : ℤ}
    (hmargin : e*d < e*(R-s)) (N : ℕ) : ¬FixedDegree s (degree e R d N) N := by
  rcases he with rfl | rfl <;> simp [FixedDegree,degree] at * <;> omega

end Submission.Obl.Weinstein__stoppedBorelMorseFiltration.BorelDegree
