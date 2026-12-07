module

public import Poincare.Geometrization.Chapter03.HopfRinow
public import Mathlib.Topology.MetricSpace.CoveringNumbers

@[expose] public section

/-!
# GC blueprint, Chapter 3: finite nets and packing

This file formalizes MC02 in source order.  Its finite nets retain an actual
center witnessing every covering inequality; this is stronger than merely
bounding an infimum distance to a possibly nonclosed set.
-/

open Set
open scoped ENNReal NNReal Topology

namespace Poincare.Geometrization.Chapter03

noncomputable section

/-- A finite internal `ε`-net in `A`, with an actual center witnessing the
closed distance bound for every point of `A`. -/
structure WitnessedFiniteNet {X : Type*} [PseudoMetricSpace X]
    (ε : ℝ≥0) (A : Set X) where
  centers : Set X
  centers_subset : centers ⊆ A
  finite_centers : centers.Finite
  isCover : Metric.IsCover ε A centers

/-- The empty set has the empty finite net. -/
def WitnessedFiniteNet.empty {X : Type*} [PseudoMetricSpace X] (ε : ℝ≥0) :
    WitnessedFiniteNet ε (∅ : Set X) where
  centers := ∅
  centers_subset := Set.Subset.rfl
  finite_centers := Set.finite_empty
  isCover := Metric.IsCover.empty

/-- A witnessed net in a nonempty set necessarily has a center. -/
theorem WitnessedFiniteNet.centers_nonempty
    {X : Type*} [PseudoMetricSpace X] {ε : ℝ≥0} {A : Set X}
    (N : WitnessedFiniteNet ε A) (hA : A.Nonempty) : N.centers.Nonempty :=
  N.isCover.nonempty hA

/-- A set is `ρ`-separated in the convention of the GC blueprint when
distinct points have distance *at least* `ρ`.  This deliberately differs
from mathlib's strict `Metric.IsSeparated`. -/
def IsSeparatedAtLeast {X : Type*} [PseudoMetricSpace X]
    (ρ : ℝ) (S : Set X) : Prop :=
  S.Pairwise fun x y ↦ ρ ≤ dist x y

/-- Total boundedness in the witnessed finite-net convention. -/
def HasWitnessedFiniteNets {X : Type*} [PseudoMetricSpace X]
    (A : Set X) : Prop :=
  ∀ ε : ℝ≥0, ε ≠ 0 → Nonempty (WitnessedFiniteNet ε A)

/-- The witnessed finite-net convention is exactly mathlib's total
boundedness predicate. -/
theorem hasWitnessedFiniteNets_iff_totallyBounded
    {X : Type*} [PseudoMetricSpace X] {A : Set X} :
    HasWitnessedFiniteNets A ↔ TotallyBounded A := by
  constructor
  · intro h
    rw [Metric.totallyBounded_iff]
    intro ε hε
    let δ : ℝ≥0 := ⟨ε / 2, by positivity⟩
    obtain ⟨N⟩ := h δ (ne_of_gt (by
      change 0 < ε / 2
      positivity))
    refine ⟨N.centers, N.finite_centers, ?_⟩
    intro x hx
    obtain ⟨c, hc, hxc⟩ := N.isCover hx
    apply Set.mem_iUnion₂.2
    refine ⟨c, hc, ?_⟩
    rw [Metric.mem_ball]
    have hdist : dist x c ≤ ε / 2 := by
      change edist x c ≤ (δ : ℝ≥0∞) at hxc
      rw [edist_dist] at hxc
      exact ENNReal.ofReal_le_coe.mp hxc
    linarith
  · intro h ε hε
    obtain ⟨S, hSA, hSfinite, hScover⟩ :=
      Metric.exists_finite_isCover_of_totallyBounded hε h
    exact ⟨⟨S, hSA, hSfinite, hScover⟩⟩

/-- If `A` has a finite `ε`-net and `ρ > 2ε`, every `ρ`-separated
subset of `A` has cardinality at most that of the net. -/
theorem WitnessedFiniteNet.ncard_le_of_isSeparatedAtLeast
    {X : Type*} [MetricSpace X] {ε : ℝ≥0} {A T : Set X} {ρ : ℝ}
    (N : WitnessedFiniteNet ε A) (hTA : T ⊆ A)
    (hTsep : IsSeparatedAtLeast ρ T)
    (hερ : 2 * (ε : ℝ) < ρ) :
    T.Finite ∧ T.ncard ≤ N.centers.ncard := by
  let f : T → N.centers := fun t ↦
    ⟨(N.isCover (hTA t.2)).choose, (N.isCover (hTA t.2)).choose_spec.1⟩
  have hf_dist (t : T) : dist (t : X) (f t : X) ≤ (ε : ℝ) := by
    have ht := (N.isCover (hTA t.2)).choose_spec.2
    change edist (t : X) (f t : X) ≤ (ε : ℝ≥0∞) at ht
    rw [edist_dist] at ht
    exact ENNReal.ofReal_le_coe.mp ht
  have hf_injective : Function.Injective f := by
    intro p q hpq
    apply Subtype.ext
    by_contra hpq_ne
    have hlower : ρ ≤ dist (p : X) (q : X) := hTsep p.2 q.2 hpq_ne
    have hupper : dist (p : X) (q : X) ≤ 2 * (ε : ℝ) := by
      calc
        dist (p : X) (q : X) ≤ dist (p : X) (f p : X) + dist (f p : X) (q : X) :=
          dist_triangle _ _ _
        _ ≤ (ε : ℝ) + ε := by
          apply add_le_add (hf_dist p)
          rw [hpq, dist_comm]
          exact hf_dist q
        _ = 2 * (ε : ℝ) := by ring
    linarith
  letI : Fintype N.centers := N.finite_centers.fintype
  letI : Finite T := Finite.of_injective f hf_injective
  refine ⟨Set.toFinite T, ?_⟩
  rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
  exact Nat.card_le_card_of_injective f hf_injective

/-- If every finite `ρ`-separated subset of `A` has at most `M` points,
then `A` has an internal finite net of at most `M` centers whose covering
distances are strictly less than `ρ`. -/
theorem exists_strict_finiteNet_of_finite_separated_ncard_le
    {X : Type*} [MetricSpace X] (A : Set X) {ρ : ℝ} (hρ : 0 < ρ) (M : ℕ)
    (hpack : ∀ T : Set X, T ⊆ A → T.Finite → IsSeparatedAtLeast ρ T →
      T.ncard ≤ M) :
    ∃ S : Set X, S ⊆ A ∧ S.Finite ∧ S.ncard ≤ M ∧
      ∀ a ∈ A, ∃ s ∈ S, dist a s < ρ := by
  classical
  by_contra hno
  have hbuild : ∀ n : ℕ, n ≤ M + 1 →
      ∃ S : Set X, S ⊆ A ∧ S.Finite ∧ IsSeparatedAtLeast ρ S ∧
        S.ncard = n := by
    intro n hn
    induction n with
    | zero =>
        refine ⟨∅, Set.empty_subset _, Set.finite_empty, ?_, Set.ncard_empty X⟩
        intro x hx
        simp at hx
    | succ n ih =>
        have hn_bound : n ≤ M + 1 := Nat.le_trans (Nat.le_succ n) hn
        obtain ⟨S, hSA, hSfinite, hSsep, hScard⟩ := ih hn_bound
        have hnM : n ≤ M := Nat.le_of_succ_le_succ hn
        have hnotcover : ¬ ∀ a ∈ A, ∃ s ∈ S, dist a s < ρ := by
          intro hcover
          apply hno
          exact ⟨S, hSA, hSfinite, hScard.le.trans hnM, hcover⟩
        push Not at hnotcover
        obtain ⟨x, hxA, hxfar⟩ := hnotcover
        have hxS : x ∉ S := by
          intro hx
          have hle0 : ρ ≤ 0 := by simpa using hxfar x hx
          exact (not_le_of_gt hρ) hle0
        refine ⟨insert x S, Set.insert_subset hxA hSA, hSfinite.insert x, ?_, ?_⟩
        · rw [IsSeparatedAtLeast, Set.pairwise_insert]
          refine ⟨hSsep, ?_⟩
          intro y hy hxy
          exact ⟨hxfar y hy, by simpa [dist_comm] using hxfar y hy⟩
        · rw [Set.ncard_insert_of_notMem hxS hSfinite, hScard]
  obtain ⟨S, hSA, hSfinite, hSsep, hScard⟩ := hbuild (M + 1) le_rfl
  have hle := hpack S hSA hSfinite hSsep
  omega

/-- Compactness is equivalent to completeness together with witnessed finite
nets at every positive scale. -/
theorem isCompact_iff_isComplete_and_hasWitnessedFiniteNets
    {X : Type*} [PseudoMetricSpace X] {A : Set X} :
    IsCompact A ↔ IsComplete A ∧ HasWitnessedFiniteNets A := by
  rw [isCompact_iff_totallyBounded_isComplete]
  constructor
  · rintro ⟨hbounded, hcomplete⟩
    exact ⟨hcomplete, hasWitnessedFiniteNets_iff_totallyBounded.2 hbounded⟩
  · rintro ⟨hcomplete, hnets⟩
    exact ⟨hasWitnessedFiniteNets_iff_totallyBounded.1 hnets, hcomplete⟩

/-! ## Elementary distance and length estimates -/

/-- The point-to-set distance used in the source.  It is real-valued; for a
nonempty set its value is the greatest lower bound of the actual distances. -/
def distanceToSet {X : Type*} [PseudoMetricSpace X] (A : Set X) (x : X) : ℝ :=
  Metric.infDist x A

/-- For a nonempty set, `distanceToSet A x` is finite and is exactly the
infimum of the distances from `x` to points of `A`.  Real-valuedness records
the finiteness assertion in the printed source. -/
theorem distanceToSet_isGLB
    {X : Type*} [PseudoMetricSpace X] {A : Set X} (hA : A.Nonempty) (x : X) :
    IsGLB ((dist x ·) '' A) (distanceToSet A x) := by
  simpa only [distanceToSet] using Metric.isGLB_infDist (x := x) hA

/-- Distance to a set is `1`-Lipschitz.  Mathlib's convention assigns zero
to the distance from a point to the empty set, so this estimate actually
holds without the source's nonemptiness hypothesis. -/
theorem distanceToSet_lipschitz
    {X : Type*} [PseudoMetricSpace X] (A : Set X) :
    LipschitzWith 1 (distanceToSet A) := by
  change LipschitzWith 1 (fun x ↦ Metric.infDist x A)
  exact Metric.lipschitz_infDist_pt A

/-- A `C`-Lipschitz map multiplies the extended length of every curve by at
most `C`.  This stronger extended-valued statement includes every
rectifiable curve in the source. -/
theorem curveLength_comp_le_of_lipschitz
    {X Y : Type*} [PseudoEMetricSpace X] [PseudoEMetricSpace Y]
    {a b : ℝ} {C : ℝ≥0} (f : X → Y) (hf : LipschitzWith C f)
    (γ : Curve a b X) :
    curveLength (fun t ↦ f (γ t)) ≤ C * curveLength γ := by
  unfold curveLength
  change eVariationOn (f ∘ γ) Set.univ ≤ C * eVariationOn γ Set.univ
  exact hf.lipschitzOnWith.comp_eVariationOn_le
    (s := Set.univ) (t := Set.univ) (g := γ)
    (fun _ _ ↦ Set.mem_univ _)

end

end Poincare.Geometrization.Chapter03
