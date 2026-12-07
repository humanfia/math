module

public import Poincare.Geometrization.Chapter04.LocalRoughDimension

@[expose] public section

/-!
# GC blueprint, Chapter 4: local compactness from rough dimension

This file formalizes AC17.  The proof first turns finite rough dimension into
an actual finite packing bound at a smaller positive scale.  The bounded
greedy construction from Chapter 3 then gives finite nets and hence total
boundedness.  AC13 supplies a complete intrinsic closed ball, which is compact
and transfers to the identical ambient closed ball.
-/

open Filter Set
open scoped ENNReal NNReal Topology

namespace Poincare.Geometrization.Chapter04

noncomputable section

open Chapter03

/-- Finite rough dimension supplies a vanishing finite exponent; the dependent
infimum in `roughDimension` makes this extraction explicit. -/
theorem exists_roughVolume_eq_zero_of_roughDimension_lt_top
    {X : Type*} [PseudoMetricSpace X] {W : Set X}
    (hW : roughDimension W < ⊤) :
    ∃ a : ℝ≥0, roughVolume W a = 0 := by
  rw [roughDimension] at hW
  obtain ⟨a, ha⟩ := iInf_lt_top.mp hW
  obtain ⟨hvol, _⟩ := iInf_lt_top.mp ha
  exact ⟨a, hvol⟩

/-- A set of finite rough dimension is totally bounded.  The proof uses a
strictly smaller scale than the requested covering radius, so the non-strict
separation convention in `roughPackingNumber` is compatible with the strict
finite-net construction. -/
theorem totallyBounded_of_roughDimension_lt_top
    {X : Type*} [MetricSpace X] {W : Set X}
    (hW : roughDimension W < ⊤) : TotallyBounded W := by
  rw [Metric.totallyBounded_iff]
  intro η hη
  obtain ⟨a, hvol⟩ :=
    exists_roughVolume_eq_zero_of_roughDimension_lt_top hW
  have hev : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      (ENNReal.ofReal ε).rpow (a : ℝ) * roughPackingNumber W ε < 1 := by
    apply eventually_lt_of_limsup_lt
    · change limsup (fun ε : ℝ ↦
        (ENNReal.ofReal ε).rpow (a : ℝ) * roughPackingNumber W ε)
          (𝓝[>] (0 : ℝ)) = 0 at hvol
      rw [hvol]
      exact zero_lt_one
    · exact ⟨⊤, Filter.Eventually.of_forall fun _ ↦ le_top⟩
  have hηev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε < η :=
    Filter.Eventually.filter_mono inf_le_left (Iio_mem_nhds hη)
  have hposev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < ε := self_mem_nhdsWithin
  obtain ⟨ε, hprod, hε, hεη⟩ :=
    (hev.and (hposev.and hηev)).exists
  have hfactor : (ENNReal.ofReal ε).rpow (a : ℝ) ≠ 0 :=
    ne_of_gt (ENNReal.rpow_pos (ENNReal.ofReal_pos.mpr hε)
      ENNReal.ofReal_ne_top)
  have hP : roughPackingNumber W ε ≠ ⊤ := by
    intro htop
    rw [htop, ENNReal.mul_top hfactor] at hprod
    exact (not_lt_of_ge (show (1 : ℝ≥0∞) ≤ ⊤ from le_top)) hprod
  let M : ℕ := Nat.ceil (roughPackingNumber W ε).toNNReal
  have hpack : ∀ T : Set X, T ⊆ W → T.Finite →
      IsSeparatedAtLeast ε T → T.ncard ≤ M := by
    intro T hTW hT hsep
    let s : Finset X := hT.toFinset
    have hscoe : (s : Set X) = T := by
      dsimp [s]
      exact hT.coe_toFinset
    have hsW : (s : Set X) ⊆ W := by simpa [hscoe] using hTW
    have hssep : (s : Set X).Pairwise fun x y ↦ ε ≤ dist x y := by
      simpa [hscoe, IsSeparatedAtLeast] using hsep
    have hcardENN : (s.card : ℝ≥0∞) ≤ roughPackingNumber W ε := by
      unfold roughPackingNumber
      exact le_iSup_of_le s <|
        le_iSup_of_le hsW <|
          le_iSup_of_le hssep le_rfl
    have hcardNN : (s.card : ℝ≥0) ≤
        (roughPackingNumber W ε).toNNReal := by
      rw [← ENNReal.coe_le_coe, ENNReal.coe_toNNReal hP]
      simpa using hcardENN
    have hceil : (roughPackingNumber W ε).toNNReal ≤ (M : ℝ≥0) := by
      exact Nat.le_ceil _
    have hcardNat : s.card ≤ M := by
      exact_mod_cast hcardNN.trans hceil
    simpa [s, Set.ncard_eq_toFinset_card T hT] using hcardNat
  obtain ⟨S, _, hSfinite, _, hcover⟩ :=
    exists_strict_finiteNet_of_finite_separated_ncard_le W hε M hpack
  refine ⟨S, hSfinite, ?_⟩
  intro x hx
  obtain ⟨s, hs, hxs⟩ := hcover x hx
  apply Set.mem_iUnion₂.2
  exact ⟨s, hs, Metric.mem_ball.mpr (hxs.trans hεη)⟩

/-- **AC17, local compactness from the AC16 producer.**

The local comparison and dimension assumptions are stated on the intrinsic
carrier; AC13's homeomorphism and local equality are the bridge by which the
ambient controlled-region hypotheses supply them.  The conclusion is the
source's ambient compact closed-ball neighborhood contained in `U`. -/
theorem compact_ambient_closedBall_neighborhood_of_local_rough_dimension
    {X : Type*} [MetricSpace X] [CompleteSpace X]
    (hX : IsMetricLengthSpace X) {p : X} {L : ℝ} (hL : 0 < L)
    {U : Set X} (hU : U = Metric.ball p L)
    [MetricSpace (IntrinsicRegion U)]
    (H : IntrinsicLengthMetricInput U) (n : ℕ)
    (hcurv : HasLocalFourPointLowerComparisonAtMinusOne (IntrinsicRegion U))
    (hdim : HasLocalHausdorffDimensionAtMost (IntrinsicRegion U) n)
    (P : LocalRoughDimensionProducer (IntrinsicRegion U) n)
    (x : X) (hx : x ∈ U) :
    ∃ r : ℝ, 0 < r ∧ Metric.closedBall x r ⊆ U ∧
      IsCompact (Metric.closedBall x r) := by
  let xI : IntrinsicRegion U := ⟨x, hx⟩
  have hlocalComplete : IsLocallyCompleteMetricSpace (IntrinsicRegion U) := by
    intro q
    have hqball : dist p (q : X) < L := by
      have hqU : (q : X) ∈ U := q.property
      have hqballmem : (q : X) ∈ Metric.ball p L := by
        simpa only [hU] using hqU
      simpa [Metric.mem_ball, dist_comm] using hqballmem
    let r : ℝ := (L - dist p (q : X)) / 8
    have hr : 0 < r := by dsimp [r]; linarith
    have hbuffer : dist p (q : X) + 4 * r < L := by
      dsimp [r]
      linarith
    refine ⟨r, hr, ?_⟩
    exact (intrinsic_local_completeness_without_compactness
      hX hL hU H q.property hr hbuffer).2.2.2.1
  obtain ⟨W, hWnhds, _, hWdim⟩ :=
    P.exists_bounded_neighborhood hlocalComplete H.lengthSpace hcurv hdim xI
  obtain ⟨δ, hδ, hδW⟩ := Metric.mem_nhds_iff.mp hWnhds
  have hxball : dist p x < L := by
    have hxballmem : x ∈ Metric.ball p L := by simpa only [hU] using hx
    simpa [Metric.mem_ball, dist_comm] using hxballmem
  let r : ℝ := min ((L - dist p x) / 8) (δ / 2)
  have hr : 0 < r := by
    dsimp [r]
    exact lt_min (by linarith) (by linarith)
  have hrδ : r < δ := by
    calc
      r ≤ δ / 2 := min_le_right _ _
      _ < δ := by linarith
  have hbuffer : dist p x + 4 * r < L := by
    have hrmargin : r ≤ (L - dist p x) / 8 := min_le_left _ _
    linarith
  have hclosedComplete : IsComplete (Metric.closedBall xI r) :=
    (intrinsic_local_completeness_without_compactness
      hX hL hU H hx hr hbuffer).2.2.2.1
  have hclosedW : Metric.closedBall xI r ⊆ W := by
    intro y hy
    apply hδW
    rw [Metric.mem_ball]
    exact (Metric.mem_closedBall.mp hy).trans_lt hrδ
  have hWtot : TotallyBounded W :=
    totallyBounded_of_roughDimension_lt_top hWdim
  have hclosedTot : TotallyBounded (Metric.closedBall xI r) := by
    rw [Metric.totallyBounded_iff] at hWtot ⊢
    intro ε hε
    obtain ⟨S, hSfinite, hScover⟩ := hWtot ε hε
    exact ⟨S, hSfinite, fun _ hy ↦ hScover (hclosedW hy)⟩
  have hclosedCompact : IsCompact (Metric.closedBall xI r) :=
    isCompact_iff_totallyBounded_isComplete.mpr
      ⟨hclosedTot, hclosedComplete⟩
  have hambSub : Metric.closedBall x r ⊆ U := by
    intro y hy
    rw [hU, Metric.mem_ball]
    have hyx : dist y x ≤ r := Metric.mem_closedBall.mp hy
    calc
      dist y p ≤ dist y x + dist x p := dist_triangle _ _ _
      _ ≤ r + dist p x := by rw [dist_comm x p]; linarith
      _ < L := by linarith
  have hcoe : Continuous (fun y : IntrinsicRegion U ↦ (y : X)) := by
    exact continuous_subtype_val.comp
      (intrinsicRegionHomeomorphSubtype H.intrinsic).continuous
  have himage :
      (fun y : IntrinsicRegion U ↦ (y : X)) ''
          Metric.closedBall xI r = Metric.closedBall x r := by
    ext y
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact (mem_intrinsic_closedBall_iff_mem_ambient_closedBall
        hX hU H hx hr hbuffer z).mp hz
    · intro hy
      have hyU : y ∈ U := hambSub hy
      refine ⟨⟨y, hyU⟩, ?_, rfl⟩
      exact (mem_intrinsic_closedBall_iff_mem_ambient_closedBall
        hX hU H hx hr hbuffer ⟨y, hyU⟩).mpr hy
  refine ⟨r, hr, hambSub, ?_⟩
  rw [← himage]
  exact hclosedCompact.image hcoe

end

end Poincare.Geometrization.Chapter04
