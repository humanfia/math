import Mathlib

/-!
The length and quantitative estimates supplied to the exponential construction.
The metric below keeps the given topology definitionally, so compactness statements
can be used without transporting topological structures.
-/

namespace Submission.Obl.hs304_exponential_chart

open Set Filter Topology

/-- The explicit hypothesis of the exponential-chart obligation, bundled for use
in the construction. -/
structure Gauge (G : Type*) [Group G] [TopologicalSpace G] where
  length : GroupNorm G
  continuous_length : Continuous length
  small_ball : ∀ U : Set G, U ∈ 𝓝 (1 : G) →
    ∃ ε : ℝ, 0 < ε ∧ {x : G | length x < ε} ⊆ U
  radius : ℝ
  constant : ℝ
  radius_pos : 0 < radius
  one_le_constant : 1 ≤ constant
  escape : ∀ (x : G) (n : ℕ),
    (∀ i : ℕ, i ≤ n → length (x ^ i) < radius) →
    (n : ℝ) * length x ≤ constant * length (x ^ n)
  commutator : ∀ x y : G, length x < radius → length y < radius →
    length (x * y * x⁻¹ * y⁻¹) ≤ constant * length x * length y

namespace Gauge

variable {G : Type*} [Group G] [TopologicalSpace G] (g : Gauge G)

lemma constant_pos : 0 < g.constant := lt_of_lt_of_le zero_lt_one g.one_le_constant

lemma length_nonneg (x : G) : 0 ≤ g.length x := apply_nonneg _ _

lemma length_pos {x : G} (hx : x ≠ 1) : 0 < g.length x :=
  lt_of_le_of_ne (g.length_nonneg x) (Ne.symm ((map_ne_zero_iff_ne_one g.length).2 hx))

lemma length_pow_le (x : G) (n : ℕ) : g.length (x ^ n) ≤ (n : ℝ) * g.length x := by
  induction n with
  | zero => simp
  | succ n ih =>
    calc
      g.length (x ^ (n + 1)) ≤ g.length (x ^ n) + g.length x := by
        simpa only [pow_succ] using map_mul_le_add g.length (x ^ n) x
      _ ≤ (n : ℝ) * g.length x + g.length x := by linarith
      _ = ((n + 1 : ℕ) : ℝ) * g.length x := by push_cast; ring

/-- Conjugation by a small element has a quantitative local Lipschitz bound. -/
lemma length_conj_le (x y : G) (hx : g.length x < g.radius) (hy : g.length y < g.radius) :
    g.length (x * y * x⁻¹) ≤ (1 + g.constant * g.length x) * g.length y := by
  calc
    g.length (x * y * x⁻¹) = g.length ((x * y * x⁻¹ * y⁻¹) * y) := by simp
    _ ≤ g.length (x * y * x⁻¹ * y⁻¹) + g.length y := map_mul_le_add _ _ _
    _ ≤ g.constant * g.length x * g.length y + g.length y := by
      linarith [g.commutator x y hx hy]
    _ = (1 + g.constant * g.length x) * g.length y := by ring

lemma length_mul_displacement_le (x y a : G)
    (ha : g.length a < g.radius) (hxy : g.length (x⁻¹ * y) < g.radius) :
    g.length ((x * a)⁻¹ * (y * a)) ≤
      (1 + g.constant * g.length a) * g.length (x⁻¹ * y) := by
  simpa only [map_inv_eq_map, mul_inv_rev, mul_assoc, inv_inv] using
    g.length_conj_le a⁻¹ (x⁻¹ * y) (by simpa using ha) hxy

lemma length_product_displacement_le (a b c d : G)
    (hb : g.length b < g.radius) (hac : g.length (a⁻¹ * c) < g.radius) :
    g.length ((a * b)⁻¹ * (c * d)) ≤
      (1 + g.constant * g.length b) * g.length (a⁻¹ * c) + g.length (b⁻¹ * d) := by
  calc
    g.length ((a * b)⁻¹ * (c * d)) =
        g.length (((a * b)⁻¹ * (c * b)) * (b⁻¹ * d)) := by
      congr 1
      group
    _ ≤ g.length ((a * b)⁻¹ * (c * b)) + g.length (b⁻¹ * d) := map_mul_le_add _ _ _
    _ ≤ (1 + g.constant * g.length b) * g.length (a⁻¹ * c) + g.length (b⁻¹ * d) := by
      linarith [g.length_mul_displacement_le a c b hb hac]

lemma length_swap_le (x y : G) (hx : g.length x < g.radius) (hy : g.length y < g.radius) :
    g.length ((x * y)⁻¹ * (y * x)) ≤ g.constant * g.length x * g.length y := by
  have h := g.commutator y⁻¹ x⁻¹ (by simpa using hy) (by simpa using hx)
  simpa only [map_inv_eq_map, inv_inv, mul_inv_rev, mul_assoc, mul_left_comm, mul_comm]
    using h

lemma ball_mem_nhds {ε : ℝ} (hε : 0 < ε) : {x : G | g.length x < ε} ∈ 𝓝 (1 : G) :=
  (isOpen_lt g.continuous_length continuous_const).mem_nhds (by simpa using hε)

lemma isClosed_sublevel (ε : ℝ) : IsClosed {x : G | g.length x ≤ ε} :=
  isClosed_le g.continuous_length continuous_const

/-- A whole cyclic semigroup contained in the escape ball is trivial. -/
lemma eq_one_of_powers_small {x : G} (hx : ∀ n : ℕ, g.length (x ^ n) < g.radius) :
    x = 1 := by
  by_contra hne
  have hpos := g.length_pos hne
  obtain ⟨n, hn⟩ := exists_nat_gt (g.constant * g.radius / g.length x)
  have hlarge : g.constant * g.radius < (n : ℝ) * g.length x :=
    (div_lt_iff₀ hpos).mp hn
  have hsmall := g.escape x n (fun i _ => hx i)
  have hbound := mul_le_mul_of_nonneg_left (hx n).le g.constant_pos.le
  linarith

lemma subgroup_eq_bot (H : Subgroup G) (hH : (H : Set G) ⊆ {x | g.length x < g.radius}) :
    H = ⊥ := by
  apply le_antisymm _ bot_le
  intro x hx
  exact (Subgroup.mem_bot).2 (g.eq_one_of_powers_small fun n => hH (H.pow_mem hx n))

include g in
lemma no_small_subgroups : ∃ U ∈ 𝓝 (1 : G),
    ∀ H : Subgroup G, (H : Set G) ⊆ U → H = ⊥ :=
  ⟨_, g.ball_mem_nhds g.radius_pos, g.subgroup_eq_bot⟩

variable [IsTopologicalGroup G]

lemma isOpen_iff_length (s : Set G) : IsOpen s ↔
    ∀ x ∈ s, ∃ ε > 0, ∀ y, g.length (x⁻¹ * y) < ε → y ∈ s := by
  constructor
  · intro hs x hx
    have hpre : {y : G | x * y ∈ s} ∈ 𝓝 (1 : G) :=
      (continuous_const.mul continuous_id).continuousAt.preimage_mem_nhds
        (by simpa using hs.mem_nhds hx)
    obtain ⟨ε, hε, hsub⟩ := g.small_ball _ hpre
    refine ⟨ε, hε, fun y hy => ?_⟩
    simpa using hsub hy
  · intro hs
    apply isOpen_iff_mem_nhds.mpr
    intro x hx
    obtain ⟨ε, hε, hsub⟩ := hs x hx
    have hopen : IsOpen {y : G | g.length (x⁻¹ * y) < ε} :=
      isOpen_lt (g.continuous_length.comp (continuous_const.mul continuous_id)) continuous_const
    exact mem_of_superset (hopen.mem_nhds (by simpa using hε)) hsub

/-- The compatible, left-invariant metric supplied by the gauge. -/
@[instance_reducible]
def metricSpace : MetricSpace G :=
  MetricSpace.ofDistTopology (fun x y => g.length (x⁻¹ * y))
    (fun x => by simp)
    (fun x y => by
      simpa using map_inv_eq_map g.length (y⁻¹ * x))
    (fun x y z => by
      have h := map_mul_le_add g.length (x⁻¹ * y) (y⁻¹ * z)
      simpa only [mul_assoc, mul_inv_cancel_left] using h)
    g.isOpen_iff_length
    (fun x y h => inv_mul_eq_one.mp ((map_eq_zero_iff_eq_one g.length).mp h))

lemma metricSpace_dist (x y : G) :
    @dist G g.metricSpace.toDist x y = g.length (x⁻¹ * y) := rfl

lemma metricSpace_dist_one (x : G) : @dist G g.metricSpace.toDist 1 x = g.length x := by
  simp [metricSpace_dist]

lemma isLeftUniformGroup :
    letI := g.metricSpace
    IsLeftUniformGroup G := by
  letI := g.metricSpace
  refine { ‹IsTopologicalGroup G› with uniformity_eq := ?_ }
  apply Metric.uniformity_basis_dist.eq_of_same_basis
  simpa only [Metric.ball, metricSpace_dist, Set.preimage_ofPred_eq, mul_one,
    map_inv_eq_map] using
    ((Metric.nhds_basis_ball (x := (1 : G))).comap (fun p : G × G => p.1⁻¹ * p.2))

/-- The compatible left-invariant gauge metric is complete in a locally compact
group. -/
lemma completeSpace [LocallyCompactSpace G] :
    letI := g.metricSpace
    CompleteSpace G := by
  letI := g.metricSpace
  letI : IsLeftUniformGroup G := g.isLeftUniformGroup
  exact IsLeftUniformGroup.completeSpace_of_weaklyLocallyCompactSpace G

/-- Small closed gauge balls are compact. Their radius can be required to be
smaller than any prescribed positive constant. -/
lemma exists_compact_sublevel [LocallyCompactSpace G] [T2Space G]
    {a : ℝ} (ha : 0 < a) :
    ∃ ε : ℝ, 0 < ε ∧ ε < a ∧ IsCompact {x : G | g.length x ≤ ε} := by
  obtain ⟨K, hK, hKnhds⟩ := exists_compact_mem_nhds (1 : G)
  obtain ⟨δ, hδ, hsub⟩ := g.small_ball K hKnhds
  refine ⟨min δ a / 2, by positivity, ?_, ?_⟩
  · exact (half_lt_self (lt_min hδ ha)).trans_le (min_le_right _ _)
  · apply hK.of_isClosed_subset (g.isClosed_sublevel _)
    intro x hx
    apply hsub
    exact hx.trans_lt ((half_lt_self (lt_min hδ ha)).trans_le (min_le_left _ _))

end Gauge

end Submission.Obl.hs304_exponential_chart
