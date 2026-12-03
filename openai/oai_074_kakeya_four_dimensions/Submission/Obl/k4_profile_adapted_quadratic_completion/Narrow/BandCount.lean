import Submission.Lib.K4ExactProblemOps.FiberSum

/-!
# Saturated bands inside one coarse window are few

This is the counting step behind the uniform thick-plank cap of the narrow side
(`NARROW_PLAN.md`, step (i)). Work on the observation space `X × ℤ` (base point, fine hidden
bin) with the fine observation density `g`. A packet is seen there through its *footprint*
`S k`, the set of (base point, fine bin) at which its events are observed, and it carries mass
`∫ g` over the footprint.

If the footprints lie over a base region of volume at most `V`, if the fine density is at most
`U` on them and at least `λ` on them, if at every base point all their bins lie in one coarse
bin whose fine-fiber sum is at most `Uc`, and if every observation is in at most `κ` footprints,
then the total packet mass is at most `κ U V Uc / λ`.

With saturated packets (mass at least `M` each), this bounds their number `K` by
`κ U V Uc / (λ M)`. With the two-sided profile at the fine and the coarse scale this is
`κ² N^(O(τ + δ₀ L)) N^(f(r_fine) - f(r_coarse))`, i.e. `G^(d₁)` up to small powers when the coarse
bin is `G` fine bins wide.
-/

namespace Submission.Obl.k4_profile_adapted_quadratic_completion.Narrow

open MeasureTheory Set
open Submission.Lib.K4ExactProblemOps
open scoped ENNReal

noncomputable section

variable {X : Type*} [MeasurableSpace X]

/-- The fine bins of a set of observations above one base point. -/
def binsAt (S : Set (X × ℤ)) (x : X) : Set ℤ := {β | (x, β) ∈ S}

omit [MeasurableSpace X] in
/-- Pointwise count: bins with a lower density inside one coarse fiber are at most the coarse
fiber sum divided by that lower density. -/
theorem card_bins_le_of_window (m : ℕ) (g : X × ℤ → ℝ≥0∞) (x : X) (n : ℤ)
    (I : Finset ℤ) (lam Uc : ℝ≥0∞)
    (hwin : ∀ β ∈ I, coarseIdx m β = n) (hlow : ∀ β ∈ I, lam ≤ g (x, β))
    (hcap : fiberSumO m g (x, n) ≤ Uc) :
    (I.card : ℝ≥0∞) * lam ≤ Uc := by
  classical
  -- each bin of the window is one fine index of the coarse fiber
  have hinj : ∀ β ∈ I, ∃ i : Fin (2 ^ m), fineIdx m n i = β := by
    intro β hβ
    have hc := hwin β hβ
    refine ⟨⟨(β - n * ((2 ^ m : ℕ) : ℤ)).toNat, ?_⟩, ?_⟩
    · have hpos : (0 : ℤ) < ((2 ^ m : ℕ) : ℤ) := by positivity
      have h1 : n * ((2 ^ m : ℕ) : ℤ) ≤ β := by
        rw [← hc, coarseIdx]
        exact Int.ediv_mul_le β hpos.ne'
      have h2 : β < (n + 1) * ((2 ^ m : ℕ) : ℤ) := by
        rw [← hc, coarseIdx]
        exact Int.lt_ediv_add_one_mul_self β hpos
      have h3 : (β - n * ((2 ^ m : ℕ) : ℤ)).toNat < 2 ^ m := by
        have : β - n * ((2 ^ m : ℕ) : ℤ) < ((2 ^ m : ℕ) : ℤ) := by linarith
        omega
      exact h3
    · have hpos : (0 : ℤ) < ((2 ^ m : ℕ) : ℤ) := by positivity
      have h1 : n * ((2 ^ m : ℕ) : ℤ) ≤ β := by
        rw [← hc, coarseIdx]
        exact Int.ediv_mul_le β hpos.ne'
      simp only [fineIdx]
      omega
  choose idx hidx using hinj
  let J : Finset (Fin (2 ^ m)) := I.attach.image (fun β => idx β.1 β.2)
  have hJcard : J.card = I.card := by
    rw [Finset.card_image_of_injective _ ?_]
    · exact Finset.card_attach
    · intro a b hab
      apply Subtype.ext
      have := congrArg (fineIdx m n) hab
      simp only [hidx] at this
      exact this
  have hlo : (J.card : ℝ≥0∞) * lam ≤ ∑ i ∈ J, g (x, fineIdx m n i) := by
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    apply Finset.sum_le_sum
    intro i hi
    simp only [J, Finset.mem_image, Finset.mem_attach, true_and] at hi
    obtain ⟨β, rfl⟩ := hi
    rw [hidx]
    exact hlow β.1 β.2
  have hsub : ∑ i ∈ J, g (x, fineIdx m n i) ≤ fiberSumO m g (x, n) := by
    unfold fiberSumO
    exact Finset.sum_le_sum_of_subset (Finset.subset_univ J)
  rw [← hJcard]
  exact hlo.trans (hsub.trans hcap)

omit [MeasurableSpace X] in
/-- The bins above one base point that sit in one coarse fiber are finite. -/
theorem binsAt_finite_of_window (m : ℕ) (T : Set (X × ℤ)) (n : X → ℤ) (x : X)
    (hwin : ∀ z ∈ T, coarseIdx m z.2 = n z.1) : (binsAt T x).Finite := by
  apply (Set.finite_range (fineIdx m (n x))).subset
  intro β hβ
  have hc := hwin (x, β) hβ
  have hpos : (0 : ℤ) < ((2 ^ m : ℕ) : ℤ) := by positivity
  have h1 : n x * ((2 ^ m : ℕ) : ℤ) ≤ β := by
    rw [← hc, coarseIdx]
    exact Int.ediv_mul_le β hpos.ne'
  have h2 : β < (n x + 1) * ((2 ^ m : ℕ) : ℤ) := by
    rw [← hc, coarseIdx]
    exact Int.lt_ediv_add_one_mul_self β hpos
  refine ⟨⟨(β - n x * ((2 ^ m : ℕ) : ℤ)).toNat, ?_⟩, ?_⟩
  · have : β - n x * ((2 ^ m : ℕ) : ℤ) < ((2 ^ m : ℕ) : ℤ) := by linarith
    omega
  · simp only [fineIdx]
    omega

omit [MeasurableSpace X] in
/-- Pointwise count, in counting measure. -/
theorem count_binsAt_mul_le (m : ℕ) (g : X × ℤ → ℝ≥0∞) (T : Set (X × ℤ)) (n : X → ℤ)
    (lam Uc : ℝ≥0∞) (x : X) (hwin : ∀ z ∈ T, coarseIdx m z.2 = n z.1)
    (hlow : ∀ z ∈ T, lam ≤ g z) (hcap : fiberSumO m g (x, n x) ≤ Uc) :
    Measure.count (binsAt T x) * lam ≤ Uc := by
  classical
  have hfin := binsAt_finite_of_window m T n x hwin
  rw [Measure.count_apply_finite _ hfin]
  apply card_bins_le_of_window m g x (n x) hfin.toFinset lam Uc
  · intro β hβ
    rw [Set.Finite.mem_toFinset] at hβ
    exact hwin (x, β) hβ
  · intro β hβ
    rw [Set.Finite.mem_toFinset] at hβ
    exact hlow (x, β) hβ
  · exact hcap

open Classical in
/-- **Saturated bands in one coarse window carry bounded total mass.** -/
theorem footprint_mass_le_of_window (m : ℕ) (vX : Measure X) [SFinite vX]
    (g : X × ℤ → ℝ≥0∞) {K : ℕ} (S : Fin K → Set (X × ℤ)) (hS : ∀ k, MeasurableSet (S k))
    (R : Set X) (hR : MeasurableSet R) (hSR : ∀ k, ∀ z ∈ S k, z.1 ∈ R)
    (U lam Uc : ℝ≥0∞) (κ : ℕ)
    (hU : ∀ k, ∀ z ∈ S k, g z ≤ U) (hlow : ∀ k, ∀ z ∈ S k, lam ≤ g z)
    (n : X → ℤ) (hwin : ∀ k, ∀ z ∈ S k, coarseIdx m z.2 = n z.1)
    (hcap : ∀ x ∈ R, fiberSumO m g (x, n x) ≤ Uc)
    (hmult : ∀ z : X × ℤ, ((Finset.univ.filter (fun k => z ∈ S k)).card : ℝ≥0∞) ≤ κ)
    (hlam : lam ≠ 0) (hlamtop : lam ≠ ⊤) :
    (∑ k, ∫⁻ z in S k, g z ∂(vX.prod Measure.count)) ≤ κ * U * (vX R * (Uc / lam)) := by
  classical
  let T : Set (X × ℤ) := ⋃ k, S k
  have hT : MeasurableSet T := MeasurableSet.iUnion hS
  -- step 1: density upper bound on every footprint
  have h1 : (∑ k, ∫⁻ z in S k, g z ∂(vX.prod Measure.count)) ≤
      ∑ k, U * (vX.prod Measure.count) (S k) := by
    apply Finset.sum_le_sum
    intro k _
    calc ∫⁻ z in S k, g z ∂(vX.prod Measure.count)
        ≤ ∫⁻ _z in S k, U ∂(vX.prod Measure.count) :=
          setLIntegral_mono measurable_const (fun z hz => hU k z hz)
      _ = U * (vX.prod Measure.count) (S k) := by
          rw [setLIntegral_const, mul_comm]
  -- step 2: multiplicity
  have h2 : (∑ k, (vX.prod Measure.count) (S k)) ≤ κ * (vX.prod Measure.count) T := by
    have hsum : (∑ k, (vX.prod Measure.count) (S k)) =
        ∫⁻ z, ∑ k, (S k).indicator 1 z ∂(vX.prod Measure.count) := by
      rw [lintegral_finsetSum _ (fun k _ => measurable_one.indicator (hS k))]
      exact Finset.sum_congr rfl (fun k _ => (lintegral_indicator_one (hS k)).symm)
    have hpt : ∀ z, (∑ k, (S k).indicator (1 : X × ℤ → ℝ≥0∞) z) ≤
        (κ : ℝ≥0∞) * T.indicator 1 z := by
      intro z
      by_cases hz : z ∈ T
      · rw [Set.indicator_of_mem hz, Pi.one_apply, mul_one]
        calc (∑ k, (S k).indicator (1 : X × ℤ → ℝ≥0∞) z)
            = ∑ k ∈ Finset.univ.filter (fun k => z ∈ S k), (1 : ℝ≥0∞) := by
              rw [Finset.sum_filter]
              exact Finset.sum_congr rfl (fun k _ => by
                by_cases hk : z ∈ S k
                · simp [hk]
                · simp [hk])
          _ = ((Finset.univ.filter (fun k => z ∈ S k)).card : ℝ≥0∞) := by
              rw [Finset.sum_const, nsmul_eq_mul, mul_one]
          _ ≤ κ := hmult z
      · have : ∀ k, z ∉ S k := fun k hk => hz (Set.mem_iUnion.mpr ⟨k, hk⟩)
        simp [Set.indicator_of_notMem (this _), Set.indicator_of_notMem hz]
    rw [hsum]
    calc ∫⁻ z, ∑ k, (S k).indicator 1 z ∂(vX.prod Measure.count)
        ≤ ∫⁻ z, (κ : ℝ≥0∞) * T.indicator 1 z ∂(vX.prod Measure.count) := lintegral_mono hpt
      _ = κ * (vX.prod Measure.count) T := by
          rw [lintegral_const_mul _ (measurable_one.indicator hT), lintegral_indicator_one hT]
  -- step 3: Tonelli and the window count above each base point
  have h3 : (vX.prod Measure.count) T ≤ vX R * (Uc / lam) := by
    rw [Measure.prod_apply hT]
    have hTR : ∀ x, x ∉ R → Measure.count (Prod.mk x ⁻¹' T) = 0 := by
      intro x hx
      rw [Measure.count_eq_zero_iff]
      ext β
      simp only [Set.mem_preimage, Set.mem_empty_iff_false, iff_false]
      intro hβ
      obtain ⟨k, hk⟩ := Set.mem_iUnion.mp hβ
      exact hx (hSR k (x, β) hk)
    have hwT : ∀ z ∈ T, coarseIdx m z.2 = n z.1 := by
      intro z hz
      obtain ⟨k, hk⟩ := Set.mem_iUnion.mp hz
      exact hwin k z hk
    have hlT : ∀ z ∈ T, lam ≤ g z := by
      intro z hz
      obtain ⟨k, hk⟩ := Set.mem_iUnion.mp hz
      exact hlow k z hk
    have hxR : ∀ x ∈ R, Measure.count (Prod.mk x ⁻¹' T) ≤ Uc / lam := by
      intro x hx
      rw [ENNReal.le_div_iff_mul_le (Or.inl hlam) (Or.inl hlamtop)]
      exact count_binsAt_mul_le m g T n lam Uc x hwT hlT (hcap x hx)
    calc ∫⁻ x, Measure.count (Prod.mk x ⁻¹' T) ∂vX
        = ∫⁻ x, R.indicator (fun x => Measure.count (Prod.mk x ⁻¹' T)) x ∂vX := by
          apply lintegral_congr
          intro x
          by_cases hx : x ∈ R
          · rw [Set.indicator_of_mem hx]
          · rw [Set.indicator_of_notMem hx, hTR x hx]
      _ ≤ ∫⁻ x, R.indicator (fun _ => Uc / lam) x ∂vX := by
          apply lintegral_mono
          intro x
          by_cases hx : x ∈ R
          · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx]
            exact hxR x hx
          · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx]
      _ = vX R * (Uc / lam) := by
          rw [lintegral_indicator_const hR, mul_comm]
  calc (∑ k, ∫⁻ z in S k, g z ∂(vX.prod Measure.count))
      ≤ ∑ k, U * (vX.prod Measure.count) (S k) := h1
    _ = U * ∑ k, (vX.prod Measure.count) (S k) := by rw [Finset.mul_sum]
    _ ≤ U * (κ * (vX.prod Measure.count) T) := by gcongr
    _ ≤ U * (κ * (vX R * (Uc / lam))) := by gcongr
    _ = κ * U * (vX R * (Uc / lam)) := by ring

end

end Submission.Obl.k4_profile_adapted_quadratic_completion.Narrow
