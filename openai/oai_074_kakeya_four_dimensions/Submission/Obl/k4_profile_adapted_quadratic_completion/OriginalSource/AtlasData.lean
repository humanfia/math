/- Adapted from this LOT tree, o289, branch x1048, commit d19f4f04.
Source: Submission/Obl/k4_profile_adapted_potential_completion/Quadratic/AtlasData.lean.
Concrete original-law construction; earlier same-tree provenance retained below. -/
/- Adapted from this LOT tree, o283, branch x1017, commit 12abe255e34030f9ba73e13c1fc4628338c19074.
   Source: Submission/Obl/k4_quadratic_original_reference_completion/AtlasData.lean.
   Only the concrete helper construction is reused; the refuted o283 theorem is not imported. -/
import Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource.Interface
import Submission.Obl.k4_finite_affine_parent_sources.Path

/-! Data for the literal potential atlas, without changing original labels. -/

namespace Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource

open MeasureTheory Set
open scoped ENNReal

noncomputable section

abbrev OriginalPath := Submission.Obl.k4_finite_affine_parent_sources.PathData

structure AtlasData {W : ℕ} (p : OriginalPath W) where
  level : ℕ
  gain : ℝ
  n : ℕ
  original : Fin n → Fin p.C
  center : Fin n → Plane
  velocity : Fin n → Plane
  frame : Fin n → Matrix (Fin 2) (Fin 2) ℝ
  assigned : Fin n → Set Trajectory
  counted : Fin n → Set Incidence
  potential : Fin n → MvPolynomial (Fin 3) ℝ
  lists : Fin W → Observation → Finset (Fin n)

def AtlasData.Valid {W : ℕ} {p : OriginalPath W} (a : AtlasData p)
    (Nk L : ℝ) (ω : Fin W → ℝ) (ν : Fin W → Measure Trajectory)
    (E : Fin W → Set Incidence) (B : Fin W → ℝ)
    (m : ℕ) (s : ℕ → ℝ) (Ξ : ℝ) (Mf Df q : ℕ) (α e : ℝ)
    (H : Fin W → Set Incidence) : Prop :=
  a.level < m ∧ 1 / 4 ≤ s a.level ∧ s a.level ≤ 1 / 2 ∧
  0 < a.gain ∧ a.gain ≤ Ξ ∧ (a.n : ℝ) ≤ Nk ^ Mf ∧
  (∀ b b', b ≠ b' → p.world (a.original b) = p.world (a.original b') →
    p.bin (a.original b) = p.bin (a.original b') → Disjoint (a.assigned b) (a.assigned b')) ∧
  (∀ w o, ((a.lists w o).card : ℝ) ≤ Nk ^ α) ∧
  (∀ b, p.lev (a.original b) = a.level ∧
    Chart Nk Mf Df (Nk ^ α) (p.T a.level) (p.bin (a.original b) : ℝ)
      (p.r a.level) (B (p.world (a.original b))) (E (p.world (a.original b)))
      (a.center b) (a.velocity b) (a.frame b) (p.test (a.original b))
      (a.assigned b) (a.counted b)
      (∀ z ∈ a.counted b, b ∈ a.lists (p.world (a.original b))
        (observation (B (p.world (a.original b))) (delta Nk L) z)) ∧
    a.assigned b ⊆ p.assigned (a.original b) ∧ a.counted b ⊆ p.counted (a.original b) ∧
    Nk ^ (-(p.nw a.level + a.gain * L + α)) ≤
      |(a.frame b).det| * (4 : ℝ) ^ p.T a.level ∧
    |(a.frame b).det| * (4 : ℝ) ^ p.T a.level ≤ Nk ^ (-(p.nw a.level + a.gain * L)) ∧
    (a.potential b).totalDegree ≤ q ∧ (∀ d, |(a.potential b).coeff d| ≤ Nk ^ Mf) ∧
    ∀ l ∈ a.assigned b, ∀ t ∈ Icc ((p.bin (a.original b) : ℝ) / (2 : ℝ) ^ p.T a.level)
      (((p.bin (a.original b) : ℝ) + 1) / (2 : ℝ) ^ p.T a.level),
      |(MvPolynomial.eval (point l t) (p.test (a.original b)) -
          MvPolynomial.eval (fun j : Fin 3 => point l t j.castSucc) (a.potential b)) -
        (MvPolynomial.eval (point l ((p.bin (a.original b) : ℝ) / (2 : ℝ) ^ p.T a.level))
            (p.test (a.original b)) -
          MvPolynomial.eval (fun j : Fin 3 =>
            point l ((p.bin (a.original b) : ℝ) / (2 : ℝ) ^ p.T a.level) j.castSucc)
            (a.potential b))| ≤
        Nk ^ α * delta Nk (p.r a.level + e * (Real.log ((2 : ℝ) ^ p.T a.level) / Real.log Nk))) ∧
  (∀ b : Fin p.C, a.level < p.lev b →
    (2 : ℝ) ^ p.T a.level * Nk ^ (a.gain * L + |p.nw a.level| + 4 * α) ≤
      (2 : ℝ) ^ p.T (p.lev b) →
    (({z : Fin a.n | p.world (a.original z) = p.world b ∧
      (a.counted z ∩ p.counted b).Nonempty}).ncard : ℝ) ≤ Nk ^ α) ∧
  ENNReal.ofReal (Nk ^ (-α) * p.κ⁻¹ / 16) ≤
    ∑ b, ENNReal.ofReal (ω (p.world (a.original b))) *
      ((ν (p.world (a.original b))).prod volume) (a.counted b ∩ H (p.world (a.original b)))

/-- This packaging has precisely the frozen atlas type. -/
theorem potentialAtlas_iff {W : ℕ} (p : OriginalPath W)
    (Nk L : ℝ) (ω : Fin W → ℝ) (ν : Fin W → Measure Trajectory)
    (E : Fin W → Set Incidence) (B : Fin W → ℝ)
    (m : ℕ) (s : ℕ → ℝ) (Ξ : ℝ) (Mf Df q : ℕ) (α e : ℝ)
    (H : Fin W → Set Incidence) :
    PotentialAtlas Nk L W ω ν E B m s p.r p.T p.nw Ξ p.κ Mf Df q α e
      p.C p.lev p.world p.bin p.test p.assigned p.counted H ↔
      ∃ a : AtlasData p, a.Valid Nk L ω ν E B m s Ξ Mf Df q α e H := by
  constructor
  · rintro ⟨i, β, hi, hs0, hs1, hβ, hβΞ, n, orig, c, u, Q, A, F, P, lst,
      hn, hd, hlst, hchart, hdeep, hmass⟩
    exact ⟨⟨i, β, n, orig, c, u, Q, A, F, P, lst⟩,
      hi, hs0, hs1, hβ, hβΞ, hn, hd, hlst, hchart, hdeep, hmass⟩
  · rintro ⟨a, hi, hs0, hs1, hβ, hβΞ, hn, hd, hlst, hchart, hdeep, hmass⟩
    exact ⟨a.level, a.gain, hi, hs0, hs1, hβ, hβΞ, a.n, a.original, a.center,
      a.velocity, a.frame, a.assigned, a.counted, a.potential, a.lists,
      hn, hd, hlst, hchart, hdeep, hmass⟩

def AtlasData.deep {W : ℕ} {p : OriginalPath W} (a : AtlasData p)
    (Nk L α : ℝ) (b : Fin p.C) : Prop :=
  a.level < p.lev b ∧
    (2 : ℝ) ^ p.T a.level * Nk ^ (a.gain * L + |p.nw a.level| + 4 * α) ≤
      (2 : ℝ) ^ p.T (p.lev b)

/-- All actual atlas fragments met by a sufficiently deep original packet. -/
def AtlasData.originalMenus {W : ℕ} {p : OriginalPath W} (a : AtlasData p)
    (Nk L α : ℝ) (b : Fin p.C) : Finset (Fin a.n) := by
  classical
  exact Finset.univ.filter (fun z => a.deep Nk L α b ∧
    p.world (a.original z) = p.world b ∧ (a.counted z ∩ p.counted b).Nonempty)

theorem AtlasData.Valid.originalMenus_card
    {W : ℕ} {p : OriginalPath W} {a : AtlasData p}
    {Nk L : ℝ} {ω : Fin W → ℝ} {ν : Fin W → Measure Trajectory}
    {E : Fin W → Set Incidence} {B : Fin W → ℝ}
    {m : ℕ} {s : ℕ → ℝ} {Ξ : ℝ} {Mf Df q : ℕ} {α e : ℝ}
    {H : Fin W → Set Incidence}
    (ha : a.Valid Nk L ω ν E B m s Ξ Mf Df q α e H) (hNk : 0 ≤ Nk) (b : Fin p.C) :
    ((a.originalMenus Nk L α b).card : ℝ) ≤ Nk ^ α := by
  classical
  by_cases hb : a.deep Nk L α b
  · have hh := ha.2.2.2.2.2.2.2.2.2.1 b hb.1 hb.2
    rw [Set.ncard_eq_toFinset_card _ (Set.toFinite _)] at hh
    simpa [AtlasData.originalMenus, hb] using hh
  · simp only [AtlasData.originalMenus, hb, false_and, Finset.filter_false, Finset.card_empty,
      Nat.cast_zero]
    exact Real.rpow_nonneg hNk _

theorem AtlasData.Valid.counted_measurable
    {W : ℕ} {p : OriginalPath W} {a : AtlasData p}
    {Nk L : ℝ} {ω : Fin W → ℝ} {ν : Fin W → Measure Trajectory}
    {E : Fin W → Set Incidence} {B : Fin W → ℝ}
    {m : ℕ} {s : ℕ → ℝ} {Ξ : ℝ} {Mf Df q : ℕ} {α e : ℝ}
    {H : Fin W → Set Incidence}
    (ha : a.Valid Nk L ω ν E B m s Ξ Mf Df q α e H) (b : Fin a.n) :
    MeasurableSet (a.counted b) := by
  have hc := (ha.2.2.2.2.2.2.2.2.1 b).2.1
  exact hc.2.2.2.2.2.2.2.1

end

end Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource
