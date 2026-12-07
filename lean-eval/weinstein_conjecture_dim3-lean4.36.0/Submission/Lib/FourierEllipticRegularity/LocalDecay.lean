-- Adapted from: here:o018
import Submission.Lib.FourierEllipticRegularity.FourierGain

/-! # Fourier decay of cutoff solutions at a point -/

noncomputable section
namespace Submission.Lib.FourierEllipticRegularity

open Set Filter Function MeasureTheory FourierTransform
open scoped Topology ContDiff SchwartzMap

variable {V F : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
  {ι : Type*} [Fintype ι]

/-- Testing the equation on the product of a cutoff and a Fourier character
gives this estimate. The smooth coefficient `a` collects the derivatives of
the cutoff and the zeroth-order terms. -/
def LocalSymbolEstimate (A : ι → V → F →L[ℂ] F) (v : V → F) (U : Set V) (p : V) (C : ℝ) : Prop :=
  ∀ (φ : ContDiffBump p), tsupport φ ⊆ U →
    ∃ a : 𝓢(V, F →L[ℂ] F), tsupport a ⊆ tsupport φ ∧
      ∀ ξ, ‖ξ‖ * ‖𝓕 (fun x ↦ φ x • v x) ξ‖ ≤ C * (‖𝓕 (fun x ↦ a x (v x)) ξ‖ +
        ‖ξ‖ * ∑ j, ‖𝓕 (fun x ↦ (A j x - A j p) (φ x • v x)) ξ‖)

omit [MeasurableSpace V] [BorelSpace V] in
theorem exists_bump_within (p : V) {s : Set V} (hs : s ∈ 𝓝 p) :
    ∃ φ : ContDiffBump p, tsupport φ ⊆ s := by
  obtain ⟨r, hr, hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hs
  let φ : ContDiffBump p := ⟨r/2, r, half_pos hr, half_lt_self hr⟩
  exact ⟨φ, φ.tsupport_eq ▸ hsub⟩

omit [CompleteSpace F] in
theorem integrable_bump_smul {v : V → F} (hv : Integrable v) {p : V} (φ : ContDiffBump p) :
    Integrable (fun x ↦ φ x • v x) := by
  apply hv.bdd_smul (1 : ℝ) (φ.contDiff (n := ⊤)).continuous.aestronglyMeasurable
  exact Eventually.of_forall fun x ↦ by rw [Real.norm_of_nonneg φ.nonneg]; exact φ.le_one

theorem local_fourier_decay {A : ι → V → F →L[ℂ] F} (hA : ∀ j, ContDiff ℝ ∞ (A j))
    {v : V → F} (hv : Integrable v) {U : Set V} {p : V} (hU : U ∈ 𝓝 p) {C : ℝ} (hC : 0 ≤ C)
    (he : LocalSymbolEstimate A v U p C) :
    ∀ n : ℕ, ∃ φ : ContDiffBump p, FourierBound n (fun x ↦ φ x • v x) := by
  intro n
  induction n with
  | zero =>
    exact ⟨⟨1,2,by norm_num, by norm_num⟩, fourierBound_zero _⟩
  | succ n ih =>
    obtain ⟨χ, hχ⟩ := ih
    let N : ℝ := Fintype.card ι
    have hN : 0 ≤ N := by dsimp [N]; positivity
    let ε := 1 / (1 + C * N)
    have hε : 0 < ε := by dsimp [ε]; positivity
    have hpos : ∀ᶠ ρ in 𝓝[>] (0:ℝ), 0 < ρ := self_mem_nhdsWithin
    have hlt : ∀ᶠ ρ in 𝓝[>] (0:ℝ), ρ < 1 := (gt_mem_nhds zero_lt_one).filter_mono nhdsWithin_le_nhds
    obtain ⟨ρ, ⟨b, hb, hsmall⟩, hρ, hρ'⟩ :=
      ((freeze_coefficients A hA p (n+1) hε).and (hpos.and hlt)).exists
    change 0 < ρ at hρ
    have hρ1 : ρ ≤ 1 := le_of_lt hρ'
    obtain ⟨φ, hφ⟩ := exists_bump_within p (inter_mem hU (hb.and χ.eventuallyEq_one))
    have hφU (x) (hx : x ∈ tsupport φ) := (hφ hx).1
    have hφb (x) (hx : x ∈ tsupport φ) := (hφ hx).2.1
    have hφχ (x) (hx : x ∈ tsupport φ) : χ x = 1 := (hφ hx).2.2
    obtain ⟨a, ha, hest⟩ := he φ fun x hx ↦ hφU x hx
    have haχ : (fun x ↦ a x (v x)) = (fun x ↦ a x (χ x • v x)) := by
      funext x
      by_cases hx : x ∈ tsupport a
      · rw [hφχ x (ha hx), one_smul]
      · simp [image_eq_zero_of_notMem_tsupport hx]
    have hfb : ∀ j, (fun x ↦ (A j x - A j p) (φ x • v x)) =
        (fun x ↦ b j x (φ x • v x)) := by
      intro j
      funext x
      by_cases hx : x ∈ tsupport φ
      · rw [hφb x hx j]
      · simp [image_eq_zero_of_notMem_tsupport hx]
    refine ⟨φ, gain_of_frozen_symbol hρ hρ1 hC b (integrable_bump_smul hv φ)
      (f := fun x ↦ a x (v x)) (haχ ▸ hχ.mulOp (integrable_bump_smul hv χ) a) ?_ ?_⟩
    · have hbnd := Finset.sum_le_sum (s := Finset.univ) fun j _ ↦ (hsmall j).le
      apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left hbnd hC)
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      change C * (N * (1 / (1 + C*N))) < 1
      rw [← mul_assoc, mul_one_div, div_lt_one (by positivity)]
      linarith
    · intro ξ
      simpa only [hfb] using hest ξ

end Submission.Lib.FourierEllipticRegularity
