import Submission.Obl.br3_rw_two_scale_projection_exclusion.Prepared
import Submission.Obl.br3_rw_two_scale_projection_exclusion.Directions
import Submission.Obl.br3_rw_two_scale_projection_exclusion.Normalization
import Submission.Obl.br3_rw_two_scale_projection_exclusion.RobustCells

namespace Submission.Obl.br3_rw_two_scale_projection_exclusion

open Finset
open scoped Classical

abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- A coordinate cell has sufficiently many anchor-direction fine bins. -/
def GoodCell (r δ L : ℝ) (P : ℕ → Finset Plane) (w : ℕ → ℝ)
    (k l : ℕ) (y : Plane) : Prop :=
  L ≤ ((((P k ∩ P l).filter (fun x =>
    (fun j : Fin 2 => ⌊x j / r⌋) = (fun j : Fin 2 => ⌊y j / r⌋))).image
      (fun x => ⌊(x 1 - w k * x 0) / δ⌋)).card : ℝ)

/-- The original-cell robust hypothesis bounds the mass of bad overlap cells. -/
theorem ProjectionSystem.bad_good_cell_mass {a b g h ζ ε r δ : ℝ}
    (sys : ProjectionSystem a b g h ζ ε r δ) (P : ℕ → Finset Plane)
    (hP : ∀ k, P k ⊆ sys.F k) (hδ : 0 ≤ δ)
    {k l : ℕ} (hk : k ∈ sys.C) (hωk : 0 < sys.ω k) :
    (∑ x ∈ (P k ∩ P l).filter
      (fun x => ¬ GoodCell r δ (r ^ (-a + h)) P sys.w k l x), sys.μ x) ≤ δ ^ ζ := by
  have hh := bad_robust_cell_mass_le sys.X (sys.F k) (P k ∩ P l) sys.μ
    (fun x j => ⌊x j / r⌋) (fun x => ⌊(x 1 - sys.w k * x 0) / δ⌋)
    (Real.rpow_nonneg hδ ζ) (sys.direction_support k hk).2.2
    (inter_subset_left.trans (hP k)) (fun x hx => (sys.point_support x hx).1)
    (sys.cell_robust k hk hωk)
  simpa only [GoodCell, not_le, sys.point_total, mul_one] using hh

/-- Original populations and weights after selecting a full anchor strip
and popular nearby directions. -/
structure SelectedStrip {a b g h ζ ε r δ : ℝ}
    (sys : ProjectionSystem a b g h ζ ε r δ) (T θ : ℝ) where
  P : ℕ → Finset Plane
  P_subset : ∀ k, P k ⊆ sys.F k
  P_fine : ∀ k ∈ sys.C, 0 < sys.ω k → ∀ j : ℤ,
    ((((P k).filter (fun x => ⌊(x 1 - sys.w k * x 0) / r⌋ = j)).image
      (fun x => ⌊(x 1 - sys.w k * x 0) / δ⌋)).card : ℝ) ≤ T
  P_full : ∀ k ∈ sys.C, 0 < sys.ω k → ∀ x ∈ P k, ∀ y ∈ sys.F k,
    ⌊(y 1 - sys.w k * y 0) / r⌋ = ⌊(x 1 - sys.w k * x 0) / r⌋ → y ∈ P k
  base : ℕ
  base_mem : base ∈ sys.C
  base_pos : 0 < sys.ω base
  angularCell : ℤ
  base_cell : ⌊sys.w base / r⌋ = angularCell
  strip : ℤ
  strip_pos : 0 < ∑ x ∈ (P base).filter
    (fun x => ⌊(x 1 - sys.w base * x 0) / r⌋ = strip), sys.μ x
  K : Finset ℕ
  K_support : ∀ l ∈ K, l ∈ sys.C ∧ 0 < sys.ω l ∧
    ⌊sys.w l / r⌋ = angularCell ∧ sys.w l ≤ sys.w base
  angularMass : ℝ
  angular_mass_eq : angularMass = ∑ l ∈ sys.C.filter
    (fun l => ⌊sys.w l / r⌋ = angularCell), sys.ω l
  angular_mass_pos : 0 < angularMass
  K_mass : θ * angularMass ≤ ∑ l ∈ K, sys.ω l
  good : ∀ l ∈ K,
    θ * (∑ y ∈ (P base).filter
      (fun y => ⌊(y 1 - sys.w base * y 0) / r⌋ = strip), sys.μ y) ≤
        ∑ y ∈ ((P base).filter
          (fun y => ⌊(y 1 - sys.w base * y 0) / r⌋ = strip)).filter
          (GoodCell r δ (r ^ (-a + h)) P sys.w base l), sys.μ y

/-- Select a positive full strip and directions with an explicit quadratic
retention budget, before either probability is normalized. -/
theorem ProjectionSystem.select_strip {a b g h ζ ε r δ : ℝ}
    (sys : ProjectionSystem a b g h ζ ε r δ) {T : ℝ}
    (hδ : 0 < δ) (hδr : δ ≤ r) (hT : 0 < T)
    (hbudget : 2 * δ ^ (-a - ε) < r ^ (-a + h) * T)
    (hsmall : δ ^ ζ ≤ δ ^ ε / 2)
    (hsmall₂ : δ ^ ζ ≤ (δ ^ ε) ^ 2 / 64) :
    Nonempty (SelectedStrip sys T ((δ ^ ε) ^ 2 / 512)) := by
  obtain ⟨P, hP, hPfine, hPfull, hret⟩ :=
    sys.exists_pruned_family hδ hδr hT hbudget
  let q := δ ^ ε
  have hq : 0 < q := Real.rpow_pos_of_pos hδ ε
  have hPk (k : ℕ) (hk : k ∈ sys.C) : (∑ x ∈ P k, sys.μ x) ≤ 1 := by
    have hsub := (hP k).trans (sys.direction_support k hk).2.2
    exact (sum_le_sum_of_subset_of_nonneg hsub
      (fun x hx _ => (sys.point_support x hx).1)).trans_eq sys.point_total
  have havg : q / 2 ≤ ∑ k ∈ sys.C, sys.ω k * (∑ x ∈ P k, sys.μ x) := by
    dsimp only [q]
    linarith
  obtain ⟨I, hI⟩ := exists_positive_fiber sys.C sys.ω
    (fun k => ∑ x ∈ P k, sys.μ x) (fun k => ⌊sys.w k / r⌋)
    (fun k hk => (sys.direction_support k hk).1) sys.direction_total hPk
    (by positivity : 0 < q / 2) havg
  let Ω := ∑ k ∈ sys.C.filter (fun k => ⌊sys.w k / r⌋ = I), sys.ω k
  let D := (sys.C.filter (fun k => ⌊sys.w k / r⌋ = I)).filter
    (fun k => 0 < sys.ω k)
  let σ (k : ℕ) := sys.ω k / Ω
  change 0 < Ω ∧ (∀ k ∈ D, k ∈ sys.C ∧ ⌊sys.w k / r⌋ = I ∧ 0 < sys.ω k) ∧
    (∑ k ∈ D, σ k) = 1 ∧
      q / 2 / 2 ≤ ∑ k ∈ D, σ k * (∑ x ∈ P k, sys.μ x) at hI
  obtain ⟨hΩ, hD, hσsum, hσret⟩ := hI
  have hσ (k : ℕ) (hk : k ∈ D) : 0 ≤ σ k :=
    (div_pos (hD k hk).2.2 hΩ).le
  have hPD (k : ℕ) (hk : k ∈ D) : P k ⊆ sys.X :=
    (hP k).trans (sys.direction_support k (hD k hk).1).2.2
  let Good := GoodCell r δ (r ^ (-a + h)) P sys.w
  have hgoodavg := ordered_good_average sys.X D sys.μ σ sys.w P P Good hPD
    (fun _ _ => Subset.rfl) (fun x hx => (sys.point_support x hx).1)
    sys.point_total hσ hσsum (q := q / 4) (τ := δ ^ ζ)
    (by positivity) (Real.rpow_nonneg hδ.le ζ) (by
      convert hσret using 1 <;> ring)
    (fun k hk l hl => sys.bad_good_cell_mass P hP hδ.le (hD k hk).1 (hD k hk).2.2)
  have hgoodavg' : q ^ 2 / 64 ≤ ∑ k ∈ D, σ k *
      (∑ l ∈ D.filter (fun l => sys.w l ≤ sys.w k),
        σ l * (∑ x ∈ (P k).filter (Good k l), sys.μ x)) := by
    dsimp only [q] at hgoodavg ⊢
    nlinarith
  obtain ⟨k, hk, hσk, s, hs, hY, J, hJD, hJ, hgood⟩ := select_good_directions
    sys.X D sys.μ σ sys.w P
    (fun k x => ⌊(x 1 - sys.w k * x 0) / r⌋) Good
    (fun x hx => (sys.point_support x hx).1) sys.point_total hσ hσsum hPD
    (by positivity : 0 < q ^ 2 / 64) hgoodavg'
  have hθ : q ^ 2 / 64 / 8 = q ^ 2 / 512 := by ring
  rw [hθ] at hJ
  have hJraw : q ^ 2 / 512 * Ω ≤ ∑ l ∈ J, sys.ω l := by
    change q ^ 2 / 512 ≤ ∑ l ∈ J, sys.ω l / Ω at hJ
    rw [← sum_div] at hJ
    exact (le_div_iff₀ hΩ).mp hJ
  refine ⟨{
    P := P
    P_subset := hP
    P_fine := hPfine
    P_full := hPfull
    base := k
    base_mem := (hD k hk).1
    base_pos := (hD k hk).2.2
    angularCell := I
    base_cell := (hD k hk).2.1
    strip := s
    strip_pos := hY
    K := J
    K_support := ?_
    angularMass := Ω
    angular_mass_eq := rfl
    angular_mass_pos := hΩ
    K_mass := hJraw
    good := ?_ }⟩
  · intro l hl
    have hlD := hD l (hJD hl)
    exact ⟨hlD.1, hlD.2.2, hlD.2.1, (hgood l hl).1⟩
  · intro l hl
    have hh := (hgood l hl).2
    rw [hθ] at hh
    exact hh

end Submission.Obl.br3_rw_two_scale_projection_exclusion
