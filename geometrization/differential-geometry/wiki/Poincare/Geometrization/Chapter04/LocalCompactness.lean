module

public import Poincare.Geometrization.Chapter04.ComparisonPacking

@[expose] public section

/-!
# GC blueprint, Chapter 4: compact balls in a locally compact region

This file develops the compact-ball half of AC01.  The argument is a local
form of metric Hopf--Rinow: local compactness is assumed only on the open
ambient ball, and compact radii are propagated only while they remain below
its radius.
-/

open Filter Set
open scoped ENNReal NNReal Topology

namespace Poincare.Geometrization.Chapter04

noncomputable section

open Chapter03

/-- Ambient closed-ball form of local compactness on a region. -/
def HasCompactClosedBallNeighborhoodsOn
    {X : Type*} [MetricSpace X] (U : Set X) : Prop :=
  ∀ x ∈ U, ∃ s : ℝ, 0 < s ∧ IsCompact (Metric.closedBall x s)

/-- Local compactness of an open metric ball, expressed by the standard
subspace typeclass, supplies compact ambient closed-ball neighborhoods at
all its points. -/
theorem hasCompactClosedBallNeighborhoodsOn_ball
    {X : Type*} [MetricSpace X] {p : X} {L : ℝ}
    [LocallyCompactSpace (Metric.ball p L)] :
    HasCompactClosedBallNeighborhoodsOn (Metric.ball p L) := by
  intro x hx
  let xU : Metric.ball p L := ⟨x, hx⟩
  obtain ⟨s, hs, hscompact⟩ := Metric.exists_isCompact_closedBall xU
  let δ : ℝ := min s ((L - dist x p) / 2)
  have hmargin : 0 < L - dist x p := by
    rw [Metric.mem_ball] at hx
    linarith
  have hδ : 0 < δ := lt_min hs (by positivity)
  have hδs : δ ≤ s := min_le_left _ _
  have hδmargin : δ ≤ (L - dist x p) / 2 := min_le_right _ _
  have hsubset : Metric.closedBall x δ ⊆ Metric.ball p L := by
    intro y hy
    rw [Metric.mem_ball]
    have hyx : dist y x ≤ δ := Metric.mem_closedBall.mp hy
    calc
      dist y p ≤ dist y x + dist x p := dist_triangle _ _ _
      _ ≤ δ + dist x p := by gcongr
      _ ≤ (L - dist x p) / 2 + dist x p := by gcongr
      _ < L := by linarith
  have hsubcompact : IsCompact (Metric.closedBall xU δ) := by
    apply hscompact.of_isClosed_subset Metric.isClosed_closedBall
    intro y hy
    rw [Metric.mem_closedBall] at hy ⊢
    exact hy.trans hδs
  have himage : IsCompact
      (Subtype.val '' (Metric.closedBall xU δ : Set (Metric.ball p L))) :=
    hsubcompact.image continuous_subtype_val
  refine ⟨δ, hδ, ?_⟩
  rw [← show Subtype.val '' (Metric.closedBall xU δ : Set (Metric.ball p L)) =
      Metric.closedBall x δ by
    apply Set.Subset.antisymm
    · rintro y ⟨z, hz, rfl⟩
      rw [Metric.mem_closedBall] at hz ⊢
      change dist (z : X) x ≤ δ at hz
      exact hz
    · intro y hy
      let yU : Metric.ball p L := ⟨y, hsubset hy⟩
      refine ⟨yU, ?_, rfl⟩
      rw [Metric.mem_closedBall] at hy ⊢
      change dist y x ≤ δ
      exact hy]
  exact himage

/-- Compact radii below the boundary of a locally compact region. -/
def localCompactBallRadii
    {X : Type*} [MetricSpace X] (p : X) (L : ℝ) : Set ℝ :=
  {r : ℝ | 0 ≤ r ∧ r < L ∧ IsCompact (Metric.closedBall p r)}

/-- A compact closed ball can be enlarged while remaining inside the radius
on which compact ambient neighborhoods are available. -/
theorem exists_larger_isCompact_closedBall_within
    {X : Type*} [MetricSpace X]
    (hX : IsMetricLengthSpace X) {p : X} {L R : ℝ}
    (hlocal : HasCompactClosedBallNeighborhoodsOn (Metric.ball p L))
    (hR0 : 0 ≤ R) (hRL : R < L)
    (hRcompact : IsCompact (Metric.closedBall p R)) :
    ∃ R' : ℝ, R < R' ∧ R' < L ∧ IsCompact (Metric.closedBall p R') := by
  classical
  have hball_mem (z : Metric.closedBall p R) : (z : X) ∈ Metric.ball p L := by
    rw [Metric.mem_ball]
    exact (Metric.mem_closedBall.mp z.2).trans_lt hRL
  choose s hs hsc using fun z : Metric.closedBall p R ↦ hlocal z (hball_mem z)
  let U : Metric.closedBall p R → Set X := fun z ↦ Metric.ball z (s z)
  have hUopen (z : Metric.closedBall p R) : IsOpen (U z) := Metric.isOpen_ball
  have hUself (z : Metric.closedBall p R) : (z : X) ∈ U z :=
    Metric.mem_ball_self (hs z)
  obtain ⟨T, hTcover⟩ := hRcompact.elim_finite_subcover U hUopen (by
    intro z hz
    exact Set.mem_iUnion.2 ⟨⟨z, hz⟩, hUself ⟨z, hz⟩⟩)
  let I := {z : Metric.closedBall p R // z ∈ T}
  let V : I → Set X := fun z ↦ U z.1
  have hcover : Metric.closedBall p R ⊆ ⋃ i : I, V i := by
    intro z hz
    rcases Set.mem_iUnion₂.1 (hTcover hz) with ⟨w, hwT, hzw⟩
    exact Set.mem_iUnion.2 ⟨⟨w, hwT⟩, hzw⟩
  obtain ⟨δ, hδ, hLeb⟩ :=
    lebesgue_number_lemma_of_metric hRcompact (c := V)
      (fun _ ↦ Metric.isOpen_ball) hcover
  let K : Set X := ⋃ i : I, Metric.closedBall (i.1 : X) (s i.1)
  have hKcompact : IsCompact K := by
    exact isCompact_iUnion fun i : I ↦ hsc i.1
  let a : ℝ := min (δ / 2) ((L - R) / 2)
  have ha : 0 < a := lt_min (by positivity) (by linarith)
  have haδ : a ≤ δ / 2 := min_le_left _ _
  have haL : a ≤ (L - R) / 2 := min_le_right _ _
  have hsubset : Metric.closedBall p (R + a) ⊆ K := by
    intro y hy
    have hyp : dist p y ≤ R + a := by
      simpa [Metric.mem_closedBall, dist_comm] using hy
    by_cases hyR : dist p y ≤ R
    · obtain ⟨i, hi⟩ := hLeb y (by simpa [Metric.mem_closedBall, dist_comm] using hyR)
      apply Set.mem_iUnion.2
      refine ⟨i, Metric.ball_subset_closedBall (hi (Metric.mem_ball_self hδ))⟩
    · have hRy : R ≤ dist p y := le_of_lt (lt_of_not_ge hyR)
      obtain ⟨z, hpz, hzy⟩ := hX.exists_radial_predecessor p y hR0 hRy
        (show 0 < δ / 4 by positivity)
      have hzR : z ∈ Metric.closedBall p R := by
        simp [Metric.mem_closedBall, dist_comm, hpz]
      obtain ⟨i, hi⟩ := hLeb z hzR
      apply Set.mem_iUnion.2
      refine ⟨i, Metric.ball_subset_closedBall (hi ?_)⟩
      rw [Metric.mem_ball, dist_comm]
      linarith
  refine ⟨R + a, by linarith, ?_, ?_⟩
  · linarith
  · exact hKcompact.of_isClosed_subset Metric.isClosed_closedBall hsubset

/-- Completeness closes the supremum of compact radii below a local
compactness boundary. -/
theorem isCompact_closedBall_sSup_localRadii
    {X : Type*} [MetricSpace X] [CompleteSpace X]
    (hX : IsMetricLengthSpace X) (p : X) (L : ℝ)
    (hne : (localCompactBallRadii p L).Nonempty)
    (hbdd : BddAbove (localCompactBallRadii p L)) :
    IsCompact (Metric.closedBall p (sSup (localCompactBallRadii p L))) := by
  apply TotallyBounded.isCompact_of_isClosed
  · rw [Metric.totallyBounded_iff]
    intro ε hε
    have hbelow : sSup (localCompactBallRadii p L) - ε / 4 <
        sSup (localCompactBallRadii p L) := by linarith
    obtain ⟨r, hr, hrlow⟩ := exists_lt_of_lt_csSup hne hbelow
    have hrle : r ≤ sSup (localCompactBallRadii p L) := le_csSup hbdd hr
    obtain ⟨centers, hcenters_sub, hcenters_finite, hcenters_cover⟩ :=
      hr.2.2.finite_cover_balls (show 0 < ε / 2 by positivity)
    refine ⟨centers, hcenters_finite, ?_⟩
    intro y hy
    have hySup : dist p y ≤ sSup (localCompactBallRadii p L) := by
      simpa [Metric.mem_closedBall, dist_comm] using hy
    by_cases hyr : dist p y ≤ r
    · rcases Set.mem_iUnion₂.1
          (hcenters_cover (by simpa [Metric.mem_closedBall, dist_comm] using hyr)) with
        ⟨c, hc, hyc⟩
      apply Set.mem_iUnion₂.2
      refine ⟨c, hc, Metric.ball_subset_ball (by linarith : ε / 2 ≤ ε) hyc⟩
    · have hry : r ≤ dist p y := le_of_lt (lt_of_not_ge hyr)
      obtain ⟨z, hpz, hzy⟩ := hX.exists_radial_predecessor p y hr.1 hry
        (show 0 < ε / 4 by positivity)
      have hz : z ∈ Metric.closedBall p r := by
        simp [Metric.mem_closedBall, dist_comm, hpz]
      rcases Set.mem_iUnion₂.1 (hcenters_cover hz) with ⟨c, hc, hzc⟩
      apply Set.mem_iUnion₂.2
      refine ⟨c, hc, ?_⟩
      rw [Metric.mem_ball] at hzc ⊢
      calc
        dist y c ≤ dist y z + dist z c := dist_triangle _ _ _
        _ < ε / 2 + ε / 2 := by
          apply add_lt_add
          · rw [dist_comm]
            linarith
          · exact hzc
        _ = ε := by ring
  · exact Metric.isClosed_closedBall

/-- AC01, compactness half: in a complete length space, local compactness
of the open `L`-ball makes every strictly smaller positive closed ball
compact. -/
theorem isCompact_closedBall_of_locallyCompact_ball
    {X : Type*} [MetricSpace X] [CompleteSpace X]
    (hX : IsMetricLengthSpace X) (p : X) {L r : ℝ}
    [LocallyCompactSpace (Metric.ball p L)]
    (hL : 0 < L) (hr : 0 < r) (hrL : r < L) :
    IsCompact (Metric.closedBall p r) := by
  let hlocal : HasCompactClosedBallNeighborhoodsOn (Metric.ball p L) :=
    hasCompactClosedBallNeighborhoodsOn_ball
  obtain ⟨s, hs, hscompact⟩ := hlocal p (Metric.mem_ball_self hL)
  let s0 : ℝ := min s (L / 2)
  have hs0 : 0 < s0 := lt_min hs (by positivity)
  have hs0s : s0 ≤ s := min_le_left _ _
  have hs0L : s0 < L := (min_le_right s (L / 2)).trans_lt (by linarith)
  have hs0compact : IsCompact (Metric.closedBall p s0) :=
    hscompact.of_isClosed_subset Metric.isClosed_closedBall
      (Metric.closedBall_subset_closedBall hs0s)
  have hne : (localCompactBallRadii p L).Nonempty :=
    ⟨s0, hs0.le, hs0L, hs0compact⟩
  have hbdd : BddAbove (localCompactBallRadii p L) := by
    refine ⟨L, ?_⟩
    intro t ht
    exact ht.2.1.le
  let ρ : ℝ := sSup (localCompactBallRadii p L)
  have hρcompact : IsCompact (Metric.closedBall p ρ) := by
    exact isCompact_closedBall_sSup_localRadii hX p L hne hbdd
  have hrρ : r < ρ := by
    by_contra hnot
    have hρr : ρ ≤ r := le_of_not_gt hnot
    have hρL : ρ < L := hρr.trans_lt hrL
    obtain ⟨t, ht⟩ := hne
    have htρ : t ≤ ρ := le_csSup hbdd ht
    have hρ0 : 0 ≤ ρ := ht.1.trans htρ
    obtain ⟨ρ', hρρ', hρ'L, hρ'compact⟩ :=
      exists_larger_isCompact_closedBall_within hX hlocal hρ0 hρL hρcompact
    have hρ'mem : ρ' ∈ localCompactBallRadii p L :=
      ⟨hρ0.trans hρρ'.le, hρ'L, hρ'compact⟩
    exact (not_le_of_gt hρρ') (le_csSup hbdd hρ'mem)
  obtain ⟨t, ht, hrt⟩ := exists_lt_of_lt_csSup hne hrρ
  exact ht.2.2.of_isClosed_subset Metric.isClosed_closedBall
    (Metric.closedBall_subset_closedBall hrt.le)

/-- Near-minimizing curves whose images are trapped in one compact ambient
ball converge to a constant-speed minimizing path.  The endpoint estimate
places the limiting path in the sharper closed `2r`-ball. -/
theorem exists_constantSpeedMinimizing_in_compact_ball
    {X : Type*} [MetricSpace X]
    (hX : IsMetricLengthSpace X) (p : X) {r S : ℝ}
    (hr0 : 0 ≤ r) (h2rS : 2 * r < S)
    (hScompact : IsCompact (Metric.closedBall p S))
    {x y : X} (hx : x ∈ Metric.closedBall p r)
    (hy : y ∈ Metric.closedBall p r) :
    ∃ γ : Curve 0 1 X,
      IsConstantSpeedMinimizing γ x y ∧
        ∀ t, γ t ∈ Metric.closedBall p (2 * r) := by
  let gap : ℝ := S - 2 * r
  have hgap : 0 < gap := by simp only [gap]; linarith
  let ε : ℕ → ℝ := fun n ↦ gap / ((n : ℝ) + 1)
  have hεpos (n : ℕ) : 0 < ε n := by
    simp only [ε]
    positivity
  choose γ hγcont hγjoins hγlength using
    fun n ↦ hX.exists_curve_length_lt x y (hεpos n)
  have hγfinite (n : ℕ) : curveLength (γ n) ≠ ∞ :=
    ne_top_of_lt (hγlength n)
  choose η hηjoins hηlip using
    fun n ↦ (γ n).exists_lipschitz_reparameterization
      (hγcont n) (hγfinite n)
  have hxy : dist x y ≤ 2 * r := by
    have hxp : dist x p ≤ r := Metric.mem_closedBall.mp hx
    have hypy : dist p y ≤ r := by
      rw [dist_comm]
      exact Metric.mem_closedBall.mp hy
    calc
      dist x y ≤ dist x p + dist p y := dist_triangle _ _ _
      _ ≤ r + r := add_le_add hxp hypy
      _ = 2 * r := by ring
  have hεle (n : ℕ) : ε n ≤ gap := by
    simp only [ε]
    exact div_le_self hgap.le (by norm_num)
  have hlength_lt_S (n : ℕ) : (curveLength (γ n)).toReal < S := by
    have hreal : (curveLength (γ n)).toReal < dist x y + ε n :=
      ENNReal.toReal_lt_of_lt_ofReal (hγlength n)
    have hsum : dist x y + ε n ≤ S := by
      have := add_le_add hxy (hεle n)
      dsimp only [gap] at this
      linarith
    exact hreal.trans_le hsum
  let C : ℝ≥0 := ⟨S, by linarith [hr0, h2rS]⟩
  have hlength_le_C (n : ℕ) : (curveLength (γ n)).toNNReal ≤ C := by
    change (curveLength (γ n)).toReal ≤ S
    exact (hlength_lt_S n).le
  have hηlipC (n : ℕ) : LipschitzWith C (η n) :=
    (hηlip n).weaken (hlength_le_C n)
  let a : Set.Icc (0 : ℝ) 1 := ⟨0, by norm_num⟩
  let b : Set.Icc (0 : ℝ) 1 := ⟨1, by norm_num⟩
  let B : Set X := Metric.closedBall p S
  have hηmem (n : ℕ) (t : Set.Icc (0 : ℝ) 1) : η n t ∈ B := by
    have hxa : η n a = x := by
      rw [(hηjoins n).1]
      simpa [a] using (hγjoins n).1
    have hyb : η n b = y := by
      rw [(hηjoins n).2]
      simpa [b] using (hγjoins n).2
    have hdist_at : dist a t = (t : ℝ) := by
      change dist (0 : ℝ) (t : ℝ) = (t : ℝ)
      rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr t.2.1)]
      ring
    have hdist_tb : dist t b = 1 - (t : ℝ) := by
      change dist (t : ℝ) 1 = 1 - (t : ℝ)
      rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr t.2.2)]
      ring
    have hleft : dist p (η n t) ≤
        r + (curveLength (γ n)).toReal * (t : ℝ) := by
      calc
        dist p (η n t) ≤ dist p x + dist x (η n t) := dist_triangle _ _ _
        _ ≤ r + dist x (η n t) := by
          gcongr
          rw [dist_comm]
          exact Metric.mem_closedBall.mp hx
        _ = r + dist (η n a) (η n t) := by rw [hxa]
        _ ≤ r + ((curveLength (γ n)).toNNReal : ℝ) * dist a t := by
          gcongr
          exact (hηlip n).dist_le_mul a t
        _ = r + (curveLength (γ n)).toReal * (t : ℝ) := by
          rw [hdist_at, ENNReal.coe_toNNReal_eq_toReal]
    have hright : dist p (η n t) ≤
        r + (curveLength (γ n)).toReal * (1 - (t : ℝ)) := by
      calc
        dist p (η n t) ≤ dist p y + dist y (η n t) := dist_triangle _ _ _
        _ ≤ r + dist y (η n t) := by
          gcongr
          rw [dist_comm]
          exact Metric.mem_closedBall.mp hy
        _ = r + dist (η n b) (η n t) := by rw [hyb]
        _ = r + dist (η n t) (η n b) := by rw [dist_comm]
        _ ≤ r + ((curveLength (γ n)).toNNReal : ℝ) * dist t b := by
          gcongr
          exact (hηlip n).dist_le_mul t b
        _ = r + (curveLength (γ n)).toReal * (1 - (t : ℝ)) := by
          rw [hdist_tb, ENNReal.coe_toNNReal_eq_toReal]
    change dist (η n t) p ≤ S
    rw [dist_comm]
    nlinarith [hlength_lt_S n]
  letI : CompactSpace B := isCompact_iff_compactSpace.mp hScompact
  let ξ : ℕ → Curve 0 1 B := fun n t ↦ ⟨η n t, hηmem n t⟩
  have hξlip (n : ℕ) : LipschitzWith C (ξ n) :=
    (hηlipC n).subtype_mk (hηmem n)
  obtain ⟨φ, hφ, ξlim, _hξlimlip, hξconv⟩ :=
    exists_uniformly_convergent_subsequence_of_lipschitz C ξ hξlip
  let ηlim : Curve 0 1 X := fun t ↦ (ξlim t : X)
  have hpoint (t : Set.Icc (0 : ℝ) 1) :
      Tendsto (fun n ↦ η (φ n) t) atTop (nhds (ηlim t)) := by
    have ht := hξconv.tendsto_at t
    have ht' := continuous_subtype_val.continuousAt.tendsto.comp ht
    change Tendsto (fun n ↦ ((ξ (φ n) t : B) : X)) atTop
      (nhds ((ξlim t : B) : X))
    exact ht'
  have hηlim_a : ηlim a = x := by
    have hseq : (fun n ↦ η (φ n) a) = (fun _ : ℕ ↦ x) := by
      funext n
      rw [(hηjoins (φ n)).1]
      simpa [a] using (hγjoins (φ n)).1
    have hxlim : Tendsto (fun n ↦ η (φ n) a) atTop (nhds x) := by
      rw [hseq]
      exact tendsto_const_nhds
    exact tendsto_nhds_unique (hpoint a) hxlim
  have hηlim_b : ηlim b = y := by
    have hseq : (fun n ↦ η (φ n) b) = (fun _ : ℕ ↦ y) := by
      funext n
      rw [(hηjoins (φ n)).2]
      simpa [b] using (hγjoins (φ n)).2
    have hylim : Tendsto (fun n ↦ η (φ n) b) atTop (nhds y) := by
      rw [hseq]
      exact tendsto_const_nhds
    exact tendsto_nhds_unique (hpoint b) hylim
  have hεbase : Tendsto ε atTop (nhds 0) := by
    simpa only [ε, div_eq_mul_inv, one_div, mul_zero, one_mul] using
      ((tendsto_const_nhds (x := gap)).mul
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)))
  have hεtend : Tendsto (fun n ↦ ε (φ n)) atTop (nhds 0) :=
    hεbase.comp hφ.tendsto_atTop
  let D : ℝ≥0 := ⟨dist x y, dist_nonneg⟩
  have hηlimlip : LipschitzWith D ηlim := by
    apply LipschitzWith.of_dist_le_mul
    intro s t
    have hdistlim :
        Tendsto (fun n ↦ dist (η (φ n) s) (η (φ n) t)) atTop
          (nhds (dist (ηlim s) (ηlim t))) :=
      (hpoint s).dist (hpoint t)
    have hrhslim :
        Tendsto (fun n ↦ (dist x y + ε (φ n)) * dist s t) atTop
          (nhds (dist x y * dist s t)) := by
      have hsum : Tendsto (fun n ↦ dist x y + ε (φ n)) atTop
          (nhds (dist x y + 0)) :=
        (tendsto_const_nhds (x := dist x y)).add hεtend
      simpa using hsum.mul_const (dist s t)
    change dist (ηlim s) (ηlim t) ≤ dist x y * dist s t
    apply le_of_tendsto_of_tendsto' hdistlim hrhslim
    intro n
    calc
      dist (η (φ n) s) (η (φ n) t) ≤
          ((curveLength (γ (φ n))).toNNReal : ℝ) * dist s t :=
        (hηlip (φ n)).dist_le_mul s t
      _ ≤ (dist x y + ε (φ n)) * dist s t := by
        apply mul_le_mul_of_nonneg_right _ dist_nonneg
        exact (ENNReal.toReal_lt_of_lt_ofReal (hγlength (φ n))).le
  have hjoins : ηlim.Joins x y := by
    constructor
    · simpa [a] using hηlim_a
    · simpa [b] using hηlim_b
  have hconst : ∀ s t,
      dist (ηlim s) (ηlim t) = |(s : ℝ) - (t : ℝ)| * dist x y := by
    intro s t
    wlog hst : s ≤ t generalizing s t
    · rw [dist_comm, abs_sub_comm]
      exact this t s (le_of_not_ge hst)
    have hst_real : (s : ℝ) ≤ (t : ℝ) := hst
    have hdist_st : dist s t = (t : ℝ) - (s : ℝ) := by
      change dist (s : ℝ) (t : ℝ) = (t : ℝ) - (s : ℝ)
      rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hst_real)]
      ring
    have hdist_as : dist a s = (s : ℝ) := by
      change dist (0 : ℝ) (s : ℝ) = (s : ℝ)
      rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr s.2.1)]
      ring
    have hdist_tb : dist t b = 1 - (t : ℝ) := by
      change dist (t : ℝ) 1 = 1 - (t : ℝ)
      rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr t.2.2)]
      ring
    have hxs : dist x (ηlim s) ≤ dist x y * (s : ℝ) := by
      calc
        dist x (ηlim s) = dist (ηlim a) (ηlim s) := by rw [hηlim_a]
        _ ≤ (D : ℝ) * dist a s := hηlimlip.dist_le_mul a s
        _ = dist x y * (s : ℝ) := by rw [hdist_as]; rfl
    have hty : dist (ηlim t) y ≤ dist x y * (1 - (t : ℝ)) := by
      calc
        dist (ηlim t) y = dist (ηlim t) (ηlim b) := by rw [hηlim_b]
        _ ≤ (D : ℝ) * dist t b := hηlimlip.dist_le_mul t b
        _ = dist x y * (1 - (t : ℝ)) := by rw [hdist_tb]; rfl
    have hstUpper :
        dist (ηlim s) (ηlim t) ≤ dist x y * ((t : ℝ) - (s : ℝ)) := by
      calc
        dist (ηlim s) (ηlim t) ≤ (D : ℝ) * dist s t :=
          hηlimlip.dist_le_mul s t
        _ = dist x y * ((t : ℝ) - (s : ℝ)) := by rw [hdist_st]; rfl
    have htriangle :
        dist x y ≤ dist x (ηlim s) + dist (ηlim s) (ηlim t) +
          dist (ηlim t) y := by
      calc
        dist x y ≤ dist x (ηlim s) + dist (ηlim s) y := dist_triangle _ _ _
        _ ≤ dist x (ηlim s) +
            (dist (ηlim s) (ηlim t) + dist (ηlim t) y) := by
          gcongr
          exact dist_triangle _ _ _
        _ = dist x (ηlim s) + dist (ηlim s) (ηlim t) +
            dist (ηlim t) y := by ring
    have heq :
        dist (ηlim s) (ηlim t) = dist x y * ((t : ℝ) - (s : ℝ)) := by
      apply le_antisymm hstUpper
      nlinarith [show 0 ≤ dist x y from dist_nonneg]
    rw [heq, abs_of_nonpos (sub_nonpos.mpr hst_real)]
    ring
  refine ⟨ηlim, ⟨hηlimlip.continuous, hjoins, hconst⟩, ?_⟩
  intro t
  have hdist_at : dist a t = (t : ℝ) := by
    change dist (0 : ℝ) (t : ℝ) = (t : ℝ)
    rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr t.2.1)]
    ring
  have hdist_tb : dist t b = 1 - (t : ℝ) := by
    change dist (t : ℝ) 1 = 1 - (t : ℝ)
    rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr t.2.2)]
    ring
  have hleft : dist p (ηlim t) ≤ r + dist x y * (t : ℝ) := by
    calc
      dist p (ηlim t) ≤ dist p x + dist x (ηlim t) := dist_triangle _ _ _
      _ ≤ r + dist x (ηlim t) := by
        gcongr
        rw [dist_comm]
        exact Metric.mem_closedBall.mp hx
      _ = r + dist (ηlim a) (ηlim t) := by rw [hηlim_a]
      _ = r + dist x y * (t : ℝ) := by
        rw [hconst, abs_of_nonpos (sub_nonpos.mpr t.2.1)]
        ring
  have hright : dist p (ηlim t) ≤ r + dist x y * (1 - (t : ℝ)) := by
    calc
      dist p (ηlim t) ≤ dist p y + dist y (ηlim t) := dist_triangle _ _ _
      _ ≤ r + dist y (ηlim t) := by
        gcongr
        rw [dist_comm]
        exact Metric.mem_closedBall.mp hy
      _ = r + dist (ηlim b) (ηlim t) := by rw [hηlim_b]
      _ = r + dist (ηlim t) (ηlim b) := by rw [dist_comm]
      _ = r + dist x y * (1 - (t : ℝ)) := by
        rw [hconst, abs_of_nonpos (sub_nonpos.mpr t.2.2)]
        ring
  rw [Metric.mem_closedBall, dist_comm]
  nlinarith [hxy]

/-- AC01, minimizing-path half: if `2r < L`, points of the closed `r`-ball
are joined by an ambient constant-speed minimizing path contained in the
closed `2r`-ball. -/
theorem exists_minimizingPath_of_locallyCompact_ball
    {X : Type*} [MetricSpace X] [CompleteSpace X]
    (hX : IsMetricLengthSpace X) (p : X) {L r : ℝ}
    [LocallyCompactSpace (Metric.ball p L)]
    (hr : 0 < r) (h2rL : 2 * r < L)
    {x y : X} (hx : x ∈ Metric.closedBall p r)
    (hy : y ∈ Metric.closedBall p r) :
    ∃ γ : Curve 0 1 X,
      IsConstantSpeedMinimizing γ x y ∧
        ∀ t, γ t ∈ Metric.closedBall p (2 * r) := by
  let S : ℝ := (2 * r + L) / 2
  have h2rS : 2 * r < S := by simp only [S]; linarith
  have hSL : S < L := by simp only [S]; linarith
  have hSpos : 0 < S := (mul_pos (by norm_num) hr).trans h2rS
  have hL : 0 < L := (mul_pos (by norm_num) hr).trans h2rL
  have hScompact : IsCompact (Metric.closedBall p S) :=
    isCompact_closedBall_of_locallyCompact_ball hX p hL hSpos hSL
  exact exists_constantSpeedMinimizing_in_compact_ball
    hX p hr.le h2rS hScompact hx hy

end

end Poincare.Geometrization.Chapter04
