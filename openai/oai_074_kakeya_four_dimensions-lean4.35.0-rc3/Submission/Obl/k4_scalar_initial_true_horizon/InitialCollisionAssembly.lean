import Submission.Obl.k4_scalar_initial_true_horizon.InitialFrostman

/-! Collision energy of the bad long trajectories at aligned fine meshes. -/

namespace Submission.Obl.k4_scalar_initial_true_horizon

open MeasureTheory Set
open scoped ENNReal BigOperators
open Submission.Obl.k4_scalar_terminal_chart_packet_extraction (Coeff)

/-- The three-regime plank cap gives a collision bound independent of the
arbitrarily fine mesh level `s`. The remaining factor is only logarithmic in
the fixed finest cell level. -/
theorem badLong_collision_energy (ν : Measure Coeff) [IsFiniteMeasure ν]
    {E : Set (Coeff × ℝ)} (hE : MeasurableSet E)
    {Nb Kb aL q t₀ Φf φ₀ Rd δ : ℝ}
    (hq : 0 < q) (hδ : 0 < δ) (hφ₀ : 0 < φ₀) (hΦf : 0 ≤ Φf)
    (m : ℤ) (kmax r s R : ℕ)
    (hR : q = (R : ℝ) * δ)
    (hmesh : (q / 2 ^ kmax) / 2 ^ s = (2 : ℝ) ^ r * δ)
    (hK : Kb + 1 ≤ (2 : ℝ) ^ r)
    (hdens : ∀ l₀ : Coeff, ∀ w : ℝ, 0 < w →
      ν {l | bddTraj Nb Kb l ∧ xBin aL t₀ l = m ∧
        l ∈ plank (fun l : Coeff => l.2 0) (fun l => l.2 1) t₀ q l₀ w} ≤
          ENNReal.ofReal (Rd * w ^ 2 / q))
    (hRd : Rd * (q / 2 ^ kmax) ≤ 30 * 2 ^ r * Φf / φ₀) :
    (∑ i ∈ Finset.range R, ∑' i' : ℤ,
      (∫⁻ l, cellTime (fun l : Coeff => l.2 0) (fun l => l.2 1)
        (tCell t₀ δ i) (yCell δ i') l ∂(ν.restrict
          (badLong ((ν.prod volume).restrict E) E Nb Kb aL q t₀ Φf φ₀ m kmax))) ^ 2) ≤
      ENNReal.ofReal δ * (ν.restrict
        (badLong ((ν.prod volume).restrict E) E Nb Kb aL q t₀ Φf φ₀ m kmax)) univ *
        ENNReal.ofReal ((240 * ((2 : ℝ) ^ r) ^ 2 * Φf / φ₀ * ((kmax + r : ℕ) + 3)) * δ) := by
  let BL := badLong ((ν.prod volume).restrict E) E Nb Kb aL q t₀ Φf φ₀ m kmax
  let w₁ := q / (2 : ℝ) ^ kmax
  let ε := w₁ / (2 : ℝ) ^ s
  let A := 30 * (2 : ℝ) ^ r * Φf / (φ₀ * q)
  let τ : ℕ → Set ℝ := fun i => tCell t₀ δ i ∩ Icc t₀ (t₀ + q)
  let F : ℕ → ℝ≥0∞ := fun i => ENNReal.ofReal
    (A * (2 ^ (i + 1) * ε) * min 1 (2 ^ (i + 1) * ε / w₁))
  have hBL : MeasurableSet BL := measurableSet_badLong _ hE _ _ _ _ _ _ _ m kmax
  have hw₁ : 0 < w₁ := by dsimp [w₁]; positivity
  have hε : 0 < ε := by dsimp [ε]; positivity
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hεmesh : ε = (2 : ℝ) ^ r * δ := hmesh
  have hKδ : (Kb + 1) * δ ≤ ε := by rw [hεmesh]; gcongr
  have hεq : ε ≤ q :=
    (div_le_self hw₁.le (one_le_pow₀ (by norm_num))).trans
      (div_le_self hq.le (one_le_pow₀ (by norm_num)))
  have htopEq : (2 : ℝ) ^ (s + (kmax + r) + 1) * ε = 2 * 2 ^ r * q := by
    dsimp [ε, w₁]
    simp only [pow_add, pow_one]
    field_simp
    <;> ring
  have htop : ε + 2 * Kb * q ≤ (2 : ℝ) ^ (s + (kmax + r) + 1) * ε := by
    rw [htopEq]
    nlinarith
  have hslope : ∀ᵐ l ∂(ν.restrict BL), |l.2 1| ≤ Kb := by
    filter_upwards [ae_restrict_mem hBL] with l hl
    exact hl.1.2 1
  have hτm : ∀ i, MeasurableSet (τ i) := fun i => measurableSet_Ico.inter measurableSet_Icc
  have hτvol : ∀ i, volume (τ i) ≤ ENNReal.ofReal δ := fun i =>
    (measure_mono inter_subset_left).trans (volume_tCell hδ i).le
  have hτdiam : ∀ i, ∀ t ∈ τ i, ∀ t' ∈ τ i, |t - t'| < δ :=
    fun i t ht t' ht' => tCell_diam i t ht.1 t' ht'.1
  have hτsub : ∀ i, τ i ⊆ Icc t₀ (t₀ + q) := fun _ => inter_subset_right
  have hτdisj : Pairwise (fun i j => Disjoint (τ i) (τ j)) := fun i j hij =>
    Disjoint.mono inter_subset_left inter_subset_left (tCell_disjoint hδ hij)
  have hplank : ∀ l₀ : Coeff, |l₀.2 1| ≤ Kb → ∀ i ≤ s + (kmax + r),
      (ν.restrict BL) (plank (fun l : Coeff => l.2 0) (fun l => l.2 1) t₀ q l₀ (2 ^ (i + 1) * ε)) ≤ F i := by
    intro l₀ _ i hi
    exact badLong_dyadic_cap ν hE hq hφ₀ hΦf m kmax r s hdens hRd l₀ hi
  have hcoll := collision_energy_bound (ν.restrict BL) (fun l : Coeff => l.2 0)
    (fun l => l.2 1) (by fun_prop) (by fun_prop) hq hδ hε hKδ (s + (kmax + r))
    htop hslope τ R hτm hτvol hτdiam (fun i _ => hτsub i) hτdisj F hplank
  have hτeq : ∀ i ∈ Finset.range R, τ i = tCell t₀ δ i := by
    intro i hi
    apply inter_eq_left.mpr
    rw [hR]
    exact tCell_subset hδ (Finset.mem_range.mp hi)
  have hsum := dyadic_collision_sum_le hq.le hA hw₁ s (kmax + r)
  have hcoeff : 8 * q * A * ε * ((kmax + r : ℕ) + 3) =
      (240 * ((2 : ℝ) ^ r) ^ 2 * Φf / φ₀ * ((kmax + r : ℕ) + 3)) * δ := by
    rw [hεmesh]
    dsimp [A]
    field_simp
    <;> ring
  calc
    _ = ∑ i ∈ Finset.range R, ∑' i' : ℤ,
        (∫⁻ l, cellTime (fun l : Coeff => l.2 0) (fun l => l.2 1)
          (τ i) (yCell δ i') l ∂(ν.restrict BL)) ^ 2 := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [hτeq i hi]
    _ ≤ _ := hcoll
    _ ≤ ENNReal.ofReal δ * (ν.restrict BL) univ *
        ENNReal.ofReal (8 * q * A * ε * ((kmax + r : ℕ) + 3)) :=
      mul_le_mul_of_nonneg_left hsum zero_le
    _ = _ := by rw [hcoeff]

end Submission.Obl.k4_scalar_initial_true_horizon
