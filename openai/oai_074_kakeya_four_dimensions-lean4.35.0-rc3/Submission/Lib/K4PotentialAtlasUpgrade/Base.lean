/- Adapted from: here:o289
   Session x1051, checked commits 45170c911 and b7d45ad82.
   Source: Submission/Obl/k4_profile_adapted_potential_completion/.
   Only the geometric atlas upgrade is exported; no completion theorem is assumed. -/
import Submission.Lib.K4PotentialStripAtlas.Narrowing.StripDataBounds
import Submission.Lib.K4PotentialStripAtlas.Narrowing.StripMass
import Submission.Lib.K4PotentialStripAtlas.Narrowing.StripMultiplicity
import Submission.Lib.K4PotentialStripAtlas.NativeChartBounds
import Submission.Lib.K4PotentialStripAtlas.RefinementDeterminantWindow
import Submission.Lib.K4PotentialStripAtlas.Narrowing.StripNearbyMultiplicity
import Submission.Lib.K4PotentialStripAtlas.PacketBaseDiameter
import Submission.Lib.K4NativeNormalProjection

noncomputable section
namespace Submission.Lib.K4PotentialAtlasUpgrade
open Set MeasureTheory
abbrev Ln := ℕ × (Fin 6 → ℝ)
abbrev Ev := Ln × ℝ
abbrev P2 := EuclideanSpace ℝ (Fin 2)
abbrev P3 := EuclideanSpace ℝ (Fin 3)
abbrev Ob := P3 × ℤ
abbrev obs := Submission.Lib.K4XInterface.gobs
abbrev δ := Submission.Lib.K4XInterface.gδ
namespace Quadratic
abbrev Trajectory := Ln
abbrev Incidence := Ev
abbrev Plane := P2
abbrev Base := P3
abbrev Poly := MvPolynomial (Fin 4) ℝ
abbrev Observation := Ob
abbrev point := Submission.Lib.K4XInterface.gx
abbrev observation := obs
abbrev delta := δ
abbrev Chart := Submission.Lib.K4XInterface.gchart

/- The field layout is adapted from this tree's o279 PathData,
   Submission/Obl/k4_finite_affine_parent_sources/Path.lean. That file
   attributes it to o232/x0891,x0807,x0812,x0923 and o234/x0808.
   Geometry deliberately asks only for the original charts used below. -/
structure OriginalPath (W : ℕ) where
  r : ℕ → ℝ
  T : ℕ → ℕ
  nw : ℕ → ℝ
  κ : ℝ
  C : ℕ
  lev : Fin C → ℕ
  par : Fin C → Fin C
  world : Fin C → Fin W
  bin : Fin C → ℕ
  center : Fin C → P2
  velocity : Fin C → P2
  frame : Fin C → Matrix (Fin 2) (Fin 2) ℝ
  test : Fin C → Poly
  assigned : Fin C → Set Trajectory
  counted : Fin C → Set Incidence
  lists : ℕ → Fin W → Observation → Finset (Fin C)

def OriginalPath.Geometry {W : ℕ} (p : OriginalPath W) (N : ℝ) (M D : ℕ)
    (B : Fin W → ℝ) (E : Fin W → Set Incidence) : Prop :=
  1 ≤ p.κ ∧ (∀ b, p.bin b < 2 ^ p.T (p.lev b)) ∧
    ∀ b, Chart N M D p.κ (p.T (p.lev b)) (p.bin b : ℝ) (p.r (p.lev b))
      (B (p.world b)) (E (p.world b)) (p.center b) (p.velocity b) (p.frame b)
      (p.test b) (p.assigned b) (p.counted b) True

section OriginalGeometry
variable {W M D : ℕ} {p : OriginalPath W} {N : ℝ} {B : Fin W → ℝ}
    {E : Fin W → Set Incidence} (hp : p.Geometry N M D B E)
include hp
theorem OriginalPath.Geometry.one_le_slack : 1 ≤ p.κ := hp.1
theorem OriginalPath.Geometry.label_bin (b : Fin p.C) : p.bin b < 2 ^ p.T (p.lev b) := hp.2.1 b
theorem OriginalPath.Geometry.chart (b : Fin p.C) :
    Chart N M D p.κ (p.T (p.lev b)) (p.bin b : ℝ) (p.r (p.lev b))
      (B (p.world b)) (E (p.world b)) (p.center b) (p.velocity b) (p.frame b)
      (p.test b) (p.assigned b) (p.counted b) True := hp.2.2 b
theorem OriginalPath.Geometry.counted_support (b : Fin p.C) (z : Incidence)
    (hz : z ∈ p.counted b) :
    z ∈ E (p.world b) ∧ z.1 ∈ p.assigned b ∧
      z.2 ∈ Icc ((p.bin b : ℝ) / (2 : ℝ) ^ p.T (p.lev b))
        (((p.bin b : ℝ) + 1) / (2 : ℝ) ^ p.T (p.lev b)) ∧
      B (p.world b) / p.κ ≤ |MvPolynomial.eval (point z.1 z.2)
        (MvPolynomial.pderiv (3 : Fin 4) (p.test b))| :=
  (hp.chart b).2.2.2.2.2.2.2.2.2.2.1 z hz
end OriginalGeometry

/- AtlasData and its literal certificate retain the provenance of o283/x1017,
   commit12abe255e34030f9, AtlasData.lean; the refuted completion is not used. -/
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

def AtlasData.ownIntercept {W : ℕ} {p : OriginalPath W} (a : AtlasData p)
    (b : Fin a.n) (l : Trajectory) : ℝ :=
  MvPolynomial.eval (point l ((p.bin (a.original b) : ℝ) / (2 : ℝ) ^ p.T a.level))
    (p.test (a.original b)) -
  MvPolynomial.eval (point l ((p.bin (a.original b) : ℝ) / (2 : ℝ) ^ p.T a.level) ∘ Fin.castSucc)
    (a.potential b)

end Quadratic
end Submission.Lib.K4PotentialAtlasUpgrade
