import Submission.Obl.k4_scalar_candidate_original_return.Atlas
import Submission.Obl.k4_scalar_candidate_original_return.LayerSupport
import Submission.Obl.k4_scalar_candidate_original_return.MeshPolicy

set_option autoImplicit false

namespace Submission.Obl.k4_scalar_candidate_original_return

open MeasureTheory Set Filter
attribute [local instance] Classical.propDecidable

noncomputable section

/-- Refined geometric pieces retain their old original incidence witnesses. -/
def refinedSelected {p : Code} {k m : ℕ} (a : Layer (W p k))
    (idx : Fin m → Fin a.n) (A : Fin m → Set Line) (Ω : Fin m → Set (Base × ℤ))
    (b : ℝ) (i : Fin m) : Set Inc :=
  a.selected (idx i) ∩ ((A i ×ˢ I a.T (a.time (idx i))) ∩
    originalObservation (N p k ^ (-b)) ⁻¹' Ω i)

/-- Restricting refined successes to the corresponding old selected witnesses
costs no residual mass, and domination then transfers success to the original law. -/
theorem refined_mass_le_original {p : Code} (hp : Exact p) {k B m : ℕ}
    {r b h ε : ℝ} {flag : Bool} (a : Layer (W p k))
    (ha : ChartData p B r b h ε flag k
      a.T a.n a.world a.time a.prior a.selected a.u a.v a.width a.poly a.lists)
    (ρ : Fin (W p k) → Measure Inc) (hρ : ∀ g, ρ g ≤ mu p k g)
    (hsupport : ∀ g, ρ g {q | ∃ i, a.world i = g ∧ q ∈ a.selected i}ᶜ = 0)
    (idx : Fin m → Fin a.n) (A : Fin m → Set Line)
    (hA : ∀ i, A i ⊆ a.prior (idx i)) (Ω : Fin m → Set (Base × ℤ)) (g : Fin (W p k)) :
    ρ g {q | ∃ i, a.world (idx i) = g ∧
      q ∈ (A i ×ˢ I a.T (a.time (idx i))) ∧ originalObservation (N p k ^ (-b)) q ∈ Ω i} ≤
    mu p k g {q | ∃ i, a.world (idx i) = g ∧ q ∈ refinedSelected a idx A Ω b i} := by
  have hblock (i : Fin m) : ∀ᵐ q ∂ρ (a.world (idx i)),
      q ∈ (a.prior (idx i) ×ˢ I a.T (a.time (idx i))) → q ∈ a.selected (idx i) := by
    apply ae_iff.mpr
    have heq : {q | ¬(q ∈ (a.prior (idx i) ×ˢ I a.T (a.time (idx i))) →
        q ∈ a.selected (idx i))} =
        (a.prior (idx i) ×ˢ I a.T (a.time (idx i))) \ a.selected (idx i) := by
      ext q
      simp [and_assoc]
    rw [heq]
    exact assigned_block_diff_selected_null hp a ha ρ hρ hsupport (idx i)
  have hall (i : Fin m) : ∀ᵐ q ∂ρ g, a.world (idx i) = g →
      q ∈ (a.prior (idx i) ×ˢ I a.T (a.time (idx i))) → q ∈ a.selected (idx i) := by
    by_cases hγ : a.world (idx i) = g
    · simpa only [hγ, true_implies] using hblock i
    · exact Eventually.of_forall (by simp [hγ])
  calc
    _ ≤ ρ g {q | ∃ i, a.world (idx i) = g ∧ q ∈ refinedSelected a idx A Ω b i} := by
      apply measure_mono_ae
      filter_upwards [ae_all_iff.mpr hall] with q hq
      rintro ⟨i, hγ, hfull, hΩ⟩
      exact ⟨i, hγ, hq i hγ ⟨hA i hfull.1, hfull.2⟩, hfull, hΩ⟩
    _ ≤ _ := hρ _ _

/-- A listed geometric refinement gives an actual original chart. All bounds
refer to the original code and sample, including the formatted selected pieces. -/
theorem chart_of_refined_layer_original {p : Code} (hp : Exact p)
    {k B₀ B m : ℕ} {r₀ r b h₀ h ε₀ ε : ℝ} {flag : Bool}
    (a : Layer (W p k))
    (ha : ChartData p B₀ r₀ b h₀ ε₀ flag k
      a.T a.n a.world a.time a.prior a.selected a.u a.v a.width a.poly a.lists)
    (hB : B₀ ≤ B) (hε : ε₀ ≤ ε)
    (idx : Fin m → Fin a.n) (A : Fin m → Set Line) (P : Fin m → Poly)
    (Ω : Fin m → Set (Base × ℤ))
    (hA : ∀ i, A i ⊆ a.prior (idx i))
    (hdisj : ∀ i j, i ≠ j → idx i = idx j → Disjoint (A i) (A j))
    (hAm : ∀ i, MeasurableSet (A i)) (hΩm : ∀ i, MeasurableSet (Ω i))
    (hT : (2 : ℝ) ^ a.T ≤ N p k ^ h) (hcount : (m : ℝ) ≤ N p k ^ (B : ℝ))
    (hP : ∀ i, (P i).totalDegree ≤ 2 ∧ ∀ d, |(P i).coeff d| ≤ N p k ^ (B : ℝ))
    (hAf : ∀ i z, Format 5 (N p k ^ (B : ℝ)) B {v | (z, v) ∈ A i})
    (hCf : ∀ i z, Format 6 (N p k ^ (B : ℝ)) B
      {v | ((z, fun e : Fin 5 => v e.castSucc), v 5) ∈ refinedSelected a idx A Ω b i})
    (hfit : ∀ i l, l ∈ A i → ∀ t ∈ I a.T (a.time (idx i)),
      |x l t - MvPolynomial.eval ![t, y l t] (P i)| ≤ N p k ^ ε * N p k ^ (-r))
    (hlist : ∀ g z, ((Finset.univ.filter (fun i : Fin m =>
      a.world (idx i) = g ∧ idx i ∈ a.lists g z ∧ z ∈ Ω i)).card : ℝ) ≤ N p k ^ ε)
    (hmass : ENNReal.ofReal (N p k ^ (-ε)) ≤
      ∑ g, ENNReal.ofReal (ω p k g) * mu p k g
        {q | ∃ i, a.world (idx i) = g ∧ q ∈ refinedSelected a idx A Ω b i}) :
    Chart p B r b h ε false k := by
  classical
  have hN : 1 ≤ N p k := (by norm_num : (1 : ℝ) ≤ 2).trans (hp.1.1 k)
  have hN0 : 0 < N p k := zero_lt_one.trans_le hN
  have hεpow : N p k ^ ε₀ ≤ N p k ^ ε := Real.rpow_le_rpow_of_exponent_le hN hε
  have hBpow : N p k ^ (B₀ : ℝ) ≤ N p k ^ (B : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hN (by exact_mod_cast hB)
  let Λ : Fin (W p k) → (Base × ℤ) → Finset (Fin m) := fun g z =>
    Finset.univ.filter (fun i => a.world (idx i) = g ∧ idx i ∈ a.lists g z ∧ z ∈ Ω i)
  have hΛ (g : Fin (W p k)) (z : Base × ℤ) (i : Fin m) :
      i ∈ Λ g z ↔ a.world (idx i) = g ∧ idx i ∈ a.lists g z ∧ z ∈ Ω i := by
    constructor
    · intro hi
      exact (Finset.mem_filter.mp hi).2
    · intro hi
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩
  let out : Layer (W p k) := ⟨a.T, m, (fun i => a.world (idx i)),
    (fun i => a.time (idx i)), A, refinedSelected a idx A Ω b,
    (fun i => a.u (idx i)), (fun i => a.v (idx i)), (fun i => a.width (idx i)), P, Λ⟩
  apply AtlasCertificate.chart (p := p) (k := k) (B := B) (r := r) (b := b) (h := h) (ε := ε)
  refine ⟨out, hT, hcount, ?_, ?_, ?_, ?_, hlist, ?_, ?_, ?_⟩
  · intro i
    refine ⟨hAm i, ?_⟩
    exact (ha.2.2.1 (idx i)).2.inter
      (((hAm i).prod measurableSet_Icc).inter
        ((hΩm i).preimage (measurable_originalObservation _)))
  · intro i j hij hγ hj
    by_cases heq : idx i = idx j
    · exact hdisj i j hij heq
    · exact (ha.2.2.2.1 (idx i) (idx j) heq hγ hj).mono (hA i) (hA j)
  · intro i q hq
    exact ⟨(ha.2.2.2.2.1 (idx i) hq.1).1, hq.2.1⟩
  · intro i
    rcases ha.2.2.2.2.2.1 (idx i) with
      ⟨hμ, hJ, hinv, hup, hctr, hdeg, hcoef, hbound, hpriorfmt, hselfmt, holdfit, hfloor⟩
    refine ⟨hJ, hinv.trans hBpow,
      hup.trans (div_le_div_of_nonneg_right hεpow (by positivity)),
      hctr.trans hεpow, (hP i).1, (hP i).2, ?_, hAf i, hCf i, ?_⟩
    · intro l hl
      exact ⟨(hbound l (hA i hl)).1.trans hBpow,
        fun e => ((hbound l (hA i hl)).2 e).trans hεpow⟩
    · intro l hl t ht
      exact ⟨(holdfit l (hA i hl) t ht).1.trans
        (mul_le_mul_of_nonneg_right hεpow hJ.le), hfit i l hl t ht⟩
  · change ∀ (g : Fin (W p k)) (i : Fin m), MeasurableSet {z | i ∈ Λ g z}
    intro g i
    simp_rw [hΛ]
    by_cases hγ : a.world (idx i) = g
    · have heq : {z : Base × ℤ | a.world (idx i) = g ∧ idx i ∈ a.lists g z ∧ z ∈ Ω i} =
          {z : Base × ℤ | idx i ∈ a.lists g z} ∩ Ω i := by
        ext z
        simp only [mem_ofPred_eq, mem_inter_iff, hγ, true_and]
      rw [heq]
      exact (ha.2.2.2.2.2.2.2.1 g (idx i)).inter (hΩm i)
    · simp only [hγ, false_and, ofPred_false]
      exact MeasurableSet.empty
  · intro i
    change mu p k (a.world (idx i))
      {q | q ∈ refinedSelected a idx A Ω b i ∧
        i ∉ Λ (a.world (idx i)) (originalObservation (N p k ^ (-b)) q)} = 0
    apply measure_mono_null ?_ (ha.2.2.2.2.2.2.2.2.1 (idx i))
    rintro q ⟨hq, hfail⟩
    refine ⟨hq.1, ?_⟩
    intro hold
    apply hfail
    exact (hΛ _ _ _).mpr ⟨rfl, hold, hq.2.2⟩
  · exact hmass

/-- The same constructor applied to a dominated residual law supported on the old selected union. -/
theorem chart_of_refined_layer {p : Code} (hp : Exact p)
    {k B₀ B m : ℕ} {r₀ r b h₀ h ε₀ ε : ℝ} {flag : Bool}
    (a : Layer (W p k))
    (ha : ChartData p B₀ r₀ b h₀ ε₀ flag k
      a.T a.n a.world a.time a.prior a.selected a.u a.v a.width a.poly a.lists)
    (hB : B₀ ≤ B) (hε : ε₀ ≤ ε)
    (ρ : Fin (W p k) → Measure Inc) (hρ : ∀ g, ρ g ≤ mu p k g)
    (hsupport : ∀ g, ρ g {q | ∃ i, a.world i = g ∧ q ∈ a.selected i}ᶜ = 0)
    (idx : Fin m → Fin a.n) (A : Fin m → Set Line) (P : Fin m → Poly)
    (Ω : Fin m → Set (Base × ℤ))
    (hA : ∀ i, A i ⊆ a.prior (idx i))
    (hdisj : ∀ i j, i ≠ j → idx i = idx j → Disjoint (A i) (A j))
    (hAm : ∀ i, MeasurableSet (A i)) (hΩm : ∀ i, MeasurableSet (Ω i))
    (hT : (2 : ℝ) ^ a.T ≤ N p k ^ h) (hcount : (m : ℝ) ≤ N p k ^ (B : ℝ))
    (hP : ∀ i, (P i).totalDegree ≤ 2 ∧ ∀ d, |(P i).coeff d| ≤ N p k ^ (B : ℝ))
    (hAf : ∀ i z, Format 5 (N p k ^ (B : ℝ)) B {v | (z, v) ∈ A i})
    (hCf : ∀ i z, Format 6 (N p k ^ (B : ℝ)) B
      {v | ((z, fun e : Fin 5 => v e.castSucc), v 5) ∈ refinedSelected a idx A Ω b i})
    (hfit : ∀ i l, l ∈ A i → ∀ t ∈ I a.T (a.time (idx i)),
      |x l t - MvPolynomial.eval ![t, y l t] (P i)| ≤ N p k ^ ε * N p k ^ (-r))
    (hlist : ∀ g z, ((Finset.univ.filter (fun i : Fin m =>
      a.world (idx i) = g ∧ idx i ∈ a.lists g z ∧ z ∈ Ω i)).card : ℝ) ≤ N p k ^ ε)
    (hmass : ENNReal.ofReal (N p k ^ (-ε)) ≤
      ∑ g, ENNReal.ofReal (ω p k g) * ρ g {q | ∃ i, a.world (idx i) = g ∧
        q ∈ (A i ×ˢ I a.T (a.time (idx i))) ∧ originalObservation (N p k ^ (-b)) q ∈ Ω i}) :
    Chart p B r b h ε false k := by
  apply chart_of_refined_layer_original hp a ha hB hε idx A P Ω hA hdisj hAm hΩm
    hT hcount hP hAf hCf hfit hlist
  apply hmass.trans
  apply Finset.sum_le_sum
  intro g _
  apply mul_le_mul_of_nonneg_left _ zero_le
  exact refined_mass_le_original hp a ha ρ hρ hsupport idx A hA Ω g

end

end Submission.Obl.k4_scalar_candidate_original_return
