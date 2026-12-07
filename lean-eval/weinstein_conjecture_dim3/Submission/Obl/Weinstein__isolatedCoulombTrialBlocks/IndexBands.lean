-- Adapted from this LOT tree, o063/1f97b20 at 1f97b20, IndexBands.lean.
-- Adapted from this LOT tree, o060/x0156 at 5f01301, IndexBands.lean.
-- Adapted from this LOT tree, o058/x0147 at fa0fbc4, IndexBands.lean.
-- Adapted from this LOT tree, o019/x0134, BandApproximation.lean.
import Submission.Obl.Weinstein__isolatedCoulombTrialBlocks.IndexCutoff

/-! Absence of spectral pollution and convergence with multiplicities for
bounded bands whose endpoints lie in gaps. -/

noncomputable section
namespace Submission.Obl.Weinstein__isolatedCoulombTrialBlocks.MorseIndex

open Submission.Obl.Weinstein__hessianSpectralWindows.DiscreteSpectral
open Module Set Filter
open scoped Topology RealInnerProductSpace

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] (D : Reference V)

private theorem inside_radius {a z x : ℝ} (hx : x ∈ Ico a z) :
    |x - (a + z)/2| ≤ (z-a)/2 := abs_le.mpr ⟨by linarith only [hx.1], by linarith only [hx.2]⟩

private theorem outside_radius {a z x : ℝ} (hx : x ∉ Ico a z) :
    (z-a)/2 ≤ |x - (a+z)/2| := by
  rcases lt_or_ge x a with h | h
  · linarith only [neg_le_abs (x - (a+z)/2), h]
  · have := not_lt.mp (fun hz => hx ⟨h, hz⟩)
    linarith only [le_abs_self (x - (a+z)/2), this]

theorem finite_interval {A : End ℝ V} (hA : A.IsSymmetric) (b : Resolution A) (a z : ℝ) :
    FiniteDimensional ℝ (band A (Ico a z)) :=
  b.finite_band hA (R := |a|+|z|) (fun e he => abs_le.mpr
    ⟨by linarith only [he.1, neg_abs_le a, abs_nonneg z],
     by linarith only [he.2, le_abs_self z, abs_nonneg a]⟩)

private theorem small_tail {C δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, ∀ v : V, ‖D.op v‖ ≤ C * ‖v‖ →
      ‖v - (space D n).starProjection v‖ ≤ δ * ‖v‖ := by
  obtain ⟨m, hm⟩ := exists_nat_gt (max 0 (C / δ))
  filter_upwards [eventually_ge_atTop m] with n hn v h
  have hn' : max 0 (C/δ) < (n : ℝ) := hm.trans_le (by exact_mod_cast hn)
  have hC := (div_lt_iff₀ hδ).mp ((le_max_right ..).trans_lt hn')
  apply le_of_mul_le_mul_left (a := (n : ℝ)) _ ((le_max_left ..).trans_lt hn')
  nlinarith only [tail_bound D n v, h, mul_le_mul_of_nonneg_right hC.le (norm_nonneg v)]

/-- At a fixed spectral gap, all sufficiently large Galerkin matrices have a
uniform positive lower bound for their shift by the gap parameter. -/
theorem eventually_gap_lower {A : End ℝ V} {M e : ℝ} (hM : 0 ≤ M)
    (bound : ∀ v, ‖A v - D.op v‖ ≤ M * ‖v‖) (hA : A.IsSymmetric)
    (b : Resolution A) (he : Gap A e) :
    ∃ δ > (0 : ℝ), ∀ᶠ n : ℕ in atTop, ∀ v : space D n,
      δ * ‖v‖ ≤ ‖compress D n A v - e • v‖ := by
  obtain ⟨η, hη, lower⟩ := b.gap_lower hA he
  refine ⟨η/3, by positivity, ?_⟩
  filter_upwards [lift_residual D hM bound e (η/3) (show 0 < η/3 by positivity)] with n hn v
  by_contra! bad
  have pos : 0 < ‖v‖ := by
    by_contra! nonpos
    linarith [mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ η/3 by positivity) nonpos, norm_nonneg (compress D n A v - e • v)]
  have h : η * ‖v‖ ≤ ‖A v - e • (v : V)‖ := lower v
  linarith only [h, hn v bad.le, bad, mul_pos hη pos]

/-- Both eigenspace counts agree eventually. No endpoint regularity at
eigenvalues inside the interval is required. -/
theorem eventually_band_rank {A : End ℝ V} {M a z : ℝ} (hM : 0 ≤ M)
    (bound : ∀ v, ‖A v - D.op v‖ ≤ M * ‖v‖) (hA : A.IsSymmetric)
    (b : Resolution A) (haz : a < z) (ha : Gap A a) (hz : Gap A z) :
    ∀ᶠ n : ℕ in atTop, finrank ℝ (band (compress D n A) (Ico a z)) =
      finrank ℝ (band A (Ico a z)) := by
  let c := (a+z)/2
  let w := (z-a)/2
  have hw : 0 < w := by dsimp [w]; linarith
  obtain ⟨η, hη, hηw, inside, outside⟩ := b.band_margin haz ha hz
  let δ := η / (2*(w+M+1))
  have hden : 0 < 2*(w+M+1) := by linarith
  have hδ : 0 < δ := div_pos hη hden
  have hmargin : (w+M)*δ < η := by
    have he : δ * (2*(w+M+1)) = η := div_mul_cancel₀ _ hden.ne'
    nlinarith only [he, hη, hδ]
  let J := Ico a z
  let := finite_interval hA b a z
  filter_upwards [lift_residual D hM bound c w (show 0 < η/2 by positivity),
    small_tail D (C := w + |c| + M) hδ] with n lift tail
  let B := compress D n A
  let hB := symmetric_compress D n hA
  let b' := (finite_resolution hB).some
  apply le_antisymm
  · let L : band B J →ₗ[ℝ] band A J :=
      (band A J).orthogonalProjectionOnto.toLinearMap ∘ₗ (space D n).subtype ∘ₗ (band B J).subtype
    apply LinearMap.finrank_le_finrank_of_injective (f := L)
    apply LinearMap.ker_eq_bot.mp (LinearMap.ker_eq_bot'.mpr ?_)
    intro v hv
    let x : space D n := v.val
    have orth : (x : V) ∈ (band A J)ᗮ := Submodule.orthogonalProjectionOnto_eq_zero_iff.mp hv
    have low : (w+η)*‖x‖ ≤ ‖A x - c • (x : V)‖ :=
      b.band_lower hA orth (add_nonneg hw.le hη.le) outside
    have up : ‖B x - c • x‖ ≤ w*‖x‖ := b'.band_upper hB v.property hw.le
      (fun _ he => inside_radius he)
    have dl := lift x up
    apply Subtype.ext
    by_contra hn
    have hx : 0 < ‖x‖ := norm_pos_iff.mpr hn
    nlinarith only [low, up, dl, mul_pos hη hx]
  · let P := (space D n).orthogonalProjectionOnto
    let L : band A J →ₗ[ℝ] band B J :=
      (band B J).orthogonalProjectionOnto.toLinearMap ∘ₗ P.toLinearMap ∘ₗ (band A J).subtype
    apply LinearMap.finrank_le_finrank_of_injective (f := L)
    apply LinearMap.ker_eq_bot.mp (LinearMap.ker_eq_bot'.mpr ?_)
    intro v hv
    let x : V := v.val
    have orth : P x ∈ (band B J)ᗮ := Submodule.orthogonalProjectionOnto_eq_zero_iff.mp hv
    have low : w*‖P x‖ ≤ ‖B (P x) - c • P x‖ :=
      b'.band_lower hB orth hw.le (fun _ he => outside_radius he)
    have up : ‖A x - c • x‖ ≤ (w-η)*‖x‖ :=
      b.band_upper hA v.property (sub_nonneg.mpr hηw) inside
    have hr : ‖D.op x‖ ≤ (w+|c|+M)*‖x‖ := by
      have h1 := norm_le_norm_sub_add (A x) (c • x)
      have h2 := norm_le_norm_sub_add (D.op x) (A x)
      rw [norm_smul, Real.norm_eq_abs] at h1
      rw [norm_sub_rev] at h2
      nlinarith only [h1, h2, up, bound x, mul_nonneg hη.le (norm_nonneg x)]
    have dt : ‖x - P x‖ ≤ δ * ‖x‖ := tail x hr
    have hp := project_residual D n bound c x
    change ‖B (P x) - c • P x‖ ≤ ‖A x - c • x‖ + M * ‖x - P x‖ at hp
    have hn : ‖x‖ - ‖P x‖ ≤ ‖x - P x‖ := norm_sub_norm_le x (P x : V)
    apply Subtype.ext
    by_contra hx
    have hpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
    nlinarith only [low, hp, up, mul_le_mul_of_nonneg_left hn hw.le,
      mul_le_mul_of_nonneg_left dt (add_nonneg hw.le hM), mul_lt_mul_of_pos_right hmargin hpos]

theorem norm_compress_difference (n : ℕ) (A B : End ℝ V) (v : space D n) :
    ‖compress D n A v - compress D n B v‖ ≤ ‖A v - B v‖ := by
  change ‖(space D n).orthogonalProjectionOnto (A v) - (space D n).orthogonalProjectionOnto (B v)‖ ≤ _
  simpa only [map_sub] using (space D n).norm_orthogonalProjectionOnto_apply_le (A v - B v)

variable {X : Type*} [TopologicalSpace X]

theorem continuous_difference_compress (n : ℕ) {A : X → End ℝ V} (h : ContinuousDifference A) :
    ContinuousDifference (fun x => compress D n (A x)) := by
  intro x ε hε
  filter_upwards [h x ε hε] with y hy v using
    (norm_compress_difference D n (A y) (A x) v).trans (hy v)

/-- A persistent gap over a compact parameter set persists for every
sufficiently large cutoff, with one cutoff for the whole set. -/
theorem eventually_gap_on {A : X → End ℝ V} {K : Set X} (hK : IsCompact K)
    (cont : ContinuousDifference A) (symm : ∀ x ∈ K, (A x).IsSymmetric)
    (res : ∀ x ∈ K, Nonempty (Resolution (A x)))
    (bounded : ∀ x ∈ K, ∃ M ≥ (0 : ℝ), ∀ v, ‖A x v - D.op v‖ ≤ M * ‖v‖)
    {e : ℝ} (gap : ∀ x ∈ K, Gap (A x) e) :
    ∀ᶠ n : ℕ in atTop, ∀ x ∈ K, Gap (compress D n (A x)) e := by
  classical
  have localGap (x : X) (hx : x ∈ K) : ∃ U ∈ 𝓝 x, ∀ᶠ n : ℕ in atTop,
      ∀ y ∈ U, Gap (compress D n (A y)) e := by
    obtain ⟨M, hM, bound⟩ := bounded x hx
    obtain ⟨δ, hδ, cert⟩ := eventually_gap_lower D hM bound (symm x hx) (res x hx).some (gap x hx)
    let U := {y | ∀ v, ‖A y v - A x v‖ ≤ δ / 2 * ‖v‖}
    refine ⟨U, cont x (δ/2) (by positivity), ?_⟩
    filter_upwards [cert] with n hn y hy v eqn
    by_contra hne
    have pos := norm_pos_iff.mpr hne
    have h : ‖compress D n (A x) v - e • v‖ ≤ δ / 2 * ‖v‖ := by
      rw [← eqn, norm_sub_rev]
      exact (norm_compress_difference D n _ _ v).trans (hy v)
    nlinarith only [h, hn v, mul_pos hδ pos]
  choose U hU hg using localGap
  obtain ⟨s, hs⟩ := hK.elim_nhds_subcover' U hU
  filter_upwards [s.eventually_all.mpr (fun (x : K) _ => hg x x.property)] with n hn y hy
  obtain ⟨x, hx, hxy⟩ := mem_iUnion₂.mp (hs hy)
  exact hn x hx y hxy

/-- The reference operator itself is reproduced exactly on a captured band.
In particular this also counts a reference kernel at an interval endpoint. -/
theorem reference_band_rank (n : ℕ) {J : Set ℝ} (captured : ∀ e ∈ J, |e| ≤ n) :
    finrank ℝ (band (compress D n D.op) J) = finrank ℝ (band D.op J) := by
  let W := space D n
  have he : (band (compress D n D.op) J).map W.subtype = band D.op J := by
    rw [band, Submodule.map_span, band]
    apply congrArg (Submodule.span ℝ)
    ext v
    constructor
    · rintro ⟨x, ⟨e, he, hx⟩, rfl⟩
      exact ⟨e, he, (compress_reference D n x).symm.trans (congrArg W.subtype hx)⟩
    · rintro ⟨e, he, hv⟩
      let x : W := ⟨v, Submodule.subset_span ⟨e, captured e he, hv⟩⟩
      refine ⟨x, ⟨e, he, Subtype.ext ?_⟩, rfl⟩
      exact (compress_reference D n x).trans hv
  rw [← he]
  exact (Submodule.equivMapOfInjective W.subtype Subtype.val_injective _).finrank_eq

end Submission.Obl.Weinstein__isolatedCoulombTrialBlocks.MorseIndex
