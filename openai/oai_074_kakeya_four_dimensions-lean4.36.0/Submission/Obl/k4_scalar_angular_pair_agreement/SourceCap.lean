import Submission.Obl.k4_scalar_angular_pair_agreement.ChartGeometry
import Submission.Obl.k4_scalar_angular_pair_agreement.CapIntegration
import Submission.Obl.k4_scalar_terminal_chart_packet_extraction.MassBounds

set_option maxHeartbeats 400000
set_option maxRecDepth 4096

namespace Submission.Obl.k4_scalar_angular_pair_agreement

open Set MeasureTheory
open Submission.Obl.k4_scalar_linear_critical_extremizers.Split
open Submission.Obl.k4_scalar_terminal_chart_packet_extraction

/-- Bad witnesses for a fixed source, restricted to the old terminal observation list. -/
def sourceBadKnownIncidences (p : Code) (k T n : ℕ)
    (γ : Fin n → Fin (W p k)) (j : Fin n → Fin (2 ^ T))
    (A : Fin n → Set (ℕ × (Fin 5 → ℝ))) (u v : Fin n → ℝ)
    (P : Fin n → MvPolynomial (Fin 2) ℝ)
    (Λ : Fin (W p k) → ((Fin 2 → ℝ) × ℤ) → Finset (Fin n))
    (a e : ℝ) (T₁ : ℕ) (b : Fin (2 ^ T₁)) (i : Fin n) :
    Set ((ℕ × (Fin 5 → ℝ)) × ℝ) :=
  {q | q.1 ∈ A i ∧ q.2 ∈ I T₁ b ∧ ∃ i' : Fin n,
    I T (j i') ⊆ I T₁ b ∧ q.1 ∈ A i' ∧ ¬ Agrees p k T₁ n u v P a e b i i' ∧
    i' ∈ Λ (γ i) (obsL (N p k ^ (-L p)) q)}

section Charts

variable {p : Code} {B k T n : ℕ} {b₀ h θ : ℝ} {flag : Bool}
  {γ : Fin n → Fin (W p k)} {j : Fin n → Fin (2 ^ T)}
  {A : Fin n → Set (ℕ × (Fin 5 → ℝ))}
  {C : Fin n → Set ((ℕ × (Fin 5 → ℝ)) × ℝ)}
  {u v J : Fin n → ℝ} {P : Fin n → MvPolynomial (Fin 2) ℝ}
  {Λ : Fin (W p k) → ((Fin 2 → ℝ) × ℤ) → Finset (Fin n)}

/-- The original joint angular density controls all known bad witnesses of one source.
No chart, trajectory law or time law is conditioned in this estimate. -/
theorem source_bad_known_mass_le
    (hdata : ChartData p B (L p) b₀ h θ flag k T n γ j A C u v J P Λ)
    (hN : 1 ≤ N p k) (hθ : 0 ≤ θ)
    {T₁ : ℕ} (hT : T₁ ≤ T) (b : Fin (2 ^ T₁)) (i : Fin n)
    (hi : I T (j i) ⊆ I T₁ b) {w a e : ℝ} (hw : 0 < w) (hw1 : w ≤ 1)
    (hnumeric :
      2048000 * (96 * ((2 : ℝ) ^ (T - T₁)) ^ 2 * (N p k ^ θ * N p k ^ (-L p))) *
        (4 * (N p k ^ θ) ^ 2) ^ 9 / w ^ 9 ≤ N p k ^ (-L p + a * e))
    (Gρ : (((Fin 2 → ℝ) × ℤ) × ℤ) → ENNReal) (hGρ : Measurable Gρ)
    (hmap : (mu p k (γ i)).map (obsG (N p k ^ (-L p)) w) =
      ((volume.prod Measure.count).prod Measure.count).withDensity Gρ)
    (cap : ENNReal) :
    mu p k (γ i)
      (sourceBadKnownIncidences p k T n γ j A u v P Λ a e T₁ b i \
        {q | cap < Gρ (obsG (N p k ^ (-L p)) w q)}) ≤
      cap * (ENNReal.ofReal (2 * (48 * ((2 : ℝ) ^ (T - T₁)) ^ 2 * N p k ^ θ) + 3) *
        (ENNReal.ofReal (N p k ^ θ) * 6) *
        ENNReal.ofReal (((2 : ℝ) ^ T₁)⁻¹ *
          (2 * ((1 + 2 * (2 : ℝ) ^ (T - T₁)) * (N p k ^ θ * J i))))) := by
  classical
  have hNp : 0 < N p k := lt_of_lt_of_le zero_lt_one hN
  have hδ : 0 < N p k ^ (-L p) := Real.rpow_pos_of_pos hNp _
  have hJ : 0 < J i := (hdata.2.2.2.2.2.1 i).2.1
  have hVex (i' : Fin n) : ∃ F : Finset ℤ, F.card ≤ 6 ∧
      (I T (j i') ⊆ I T₁ b → ¬ Agrees p k T₁ n u v P a e b i i' →
        ∀ l : ℕ × (Fin 5 → ℝ), l ∈ A i → l ∈ A i' → ⌊l.2 1 / w⌋ ∈ F) := by
    by_cases hi' : I T (j i') ⊆ I T₁ b
    · by_cases hbad : ¬ Agrees p k T₁ n u v P a e b i i'
      · obtain ⟨F, hF, hmem⟩ := bad_chart_common_velocity_bins hdata hN hθ hT b i i'
          hi hi' hw hw1 hnumeric hbad
        exact ⟨F, hF, fun _ _ => hmem⟩
      · exact ⟨∅, by simp, fun _ hbad' => (hbad hbad').elim⟩
    · exact ⟨∅, by simp, fun hi'' => (hi' hi'').elim⟩
  choose V hV using hVex
  let R : ℝ := (2 : ℝ) ^ (T - T₁)
  let q₁ : ℝ := ((2 : ℝ) ^ T₁)⁻¹
  let width : ℝ := (1 + 2 * R) * (N p k ^ θ * J i)
  let residual : ℝ := 48 * R ^ 2 * N p k ^ θ
  let baseSet : Set (Fin 2 → ℝ) := {z | (z 0, z 1) ∈
    chartPar (((b : ℕ) : ℝ) / (2 : ℝ) ^ T₁) q₁ (u i) (v i) width}
  let hiddenSet : Set ((Fin 2 → ℝ) × ℤ) :=
    {z | |(z.2 : ℝ) - MvPolynomial.eval z.1 (P i) / (N p k ^ (-L p))| ≤ residual + 1}
  let event : Set (((Fin 2 → ℝ) × ℤ) × ℤ) :=
    {z | z.1.1 ∈ baseSet ∧ z.1 ∈ hiddenSet ∧ ∃ i', i' ∈ Λ (γ i) z.1 ∧ z.2 ∈ V i'}
  have hwidth : 0 ≤ width := by dsimp [width, R]; positivity
  have hresidual : 0 ≤ residual := by dsimp [residual, R]; positivity
  have hbase : MeasurableSet baseSet :=
    (measurableSet_chartPar _ _ _ _ _).preimage (by fun_prop)
  have heval : Measurable (fun z : (Fin 2 → ℝ) × ℤ =>
      MvPolynomial.eval z.1 (P i) / (N p k ^ (-L p))) :=
    (MvPolynomial.continuous_eval (P i)).measurable.comp measurable_fst |>.div_const _
  have hinteger : Measurable (fun z : (Fin 2 → ℝ) × ℤ => (z.2 : ℝ)) :=
    (measurable_from_top (f := fun j : ℤ => (j : ℝ))).comp measurable_snd
  have hhidden : MeasurableSet hiddenSet :=
    measurableSet_le (hinteger.sub heval |>.abs) measurable_const
  have hlists : ∀ i', MeasurableSet {z | i' ∈ Λ (γ i) z} :=
    hdata.2.2.2.2.2.2.2.1 (γ i)
  have hevent : MeasurableSet event := by
    have hang : MeasurableSet {z : (((Fin 2 → ℝ) × ℤ) × ℤ) |
        ∃ i', i' ∈ Λ (γ i) z.1 ∧ z.2 ∈ V i'} := by
      have he : {z : (((Fin 2 → ℝ) × ℤ) × ℤ) | ∃ i', i' ∈ Λ (γ i) z.1 ∧ z.2 ∈ V i'} =
          ⋃ i', {z : (((Fin 2 → ℝ) × ℤ) × ℤ) | i' ∈ Λ (γ i) z.1 ∧ z.2 ∈ V i'} := by ext z; simp
      rw [he]
      exact MeasurableSet.iUnion (fun i' => ((hlists i').preimage measurable_fst).inter
        ((V i').countable_toSet.measurableSet.preimage measurable_snd))
    exact (hbase.preimage (measurable_fst.comp measurable_fst)).inter
      ((hhidden.preimage measurable_fst).inter hang)
  have href : ((volume.prod Measure.count).prod Measure.count) event ≤
      ENNReal.ofReal (2 * residual + 3) * (ENNReal.ofReal (N p k ^ θ) * 6) * volume baseSet := by
    apply listed_angular_reference_bound volume baseSet hbase hiddenSet hhidden
      (Λ (γ i)) hlists V (ENNReal.ofReal (2 * residual + 3)) (ENNReal.ofReal (N p k ^ θ)) 6
    · intro z _
      change Measure.count {j : ℤ | |(j : ℝ) -
        MvPolynomial.eval z (P i) / (N p k ^ (-L p))| ≤ residual + 1} ≤
          ENNReal.ofReal (2 * residual + 3)
      have hc := count_int_near_le (MvPolynomial.eval z (P i) / (N p k ^ (-L p)))
        (residual + 1) (by linarith)
      convert hc using 1; congr 1; ring
    · intro z
      rw [← ENNReal.ofReal_natCast]
      exact ENNReal.ofReal_le_ofReal (hdata.2.2.2.2.2.2.1 (γ i) z)
    · intro i'
      exact_mod_cast (hV i').1
  have hvol : volume baseSet ≤ ENNReal.ofReal (q₁ * (2 * width)) := by
    rw [volume_fin2_eq (measurableSet_chartPar _ _ _ _ _)]
    exact volume_chartPar_le _ _ _ _ _ hwidth
  have hsub : sourceBadKnownIncidences p k T n γ j A u v P Λ a e T₁ b i ⊆
      (obsG (N p k ^ (-L p)) w) ⁻¹' event := by
    intro q hq
    obtain ⟨hl, ht, i', hi', hl', hbad, hknown⟩ := hq
    have hfit := chart_extended_residual hdata hT b i hi q.1 hl q.2 ht
    refine ⟨?_, ?_, i', hknown, ?_⟩
    · change (q.2, y q.1 q.2) ∈ chartPar _ _ _ _ _
      refine ⟨?_, ?_⟩
      · simpa only [I_eq_time_block] using ht
      · change |y q.1 q.2 - (u i + v i * q.2)| ≤ width
        convert hfit.1 using 1; congr 1; ring
    · change |((⌊x q.1 q.2 / (N p k ^ (-L p))⌋ : ℤ) : ℝ) -
        MvPolynomial.eval ![q.2, y q.1 q.2] (P i) / (N p k ^ (-L p))| ≤ residual + 1
      apply floor_near_of_fit hδ
      simpa only [residual, R, mul_assoc] using hfit.2
    · exact (hV i').2 hi' hbad q.1 hl hl'
  have hmass := mass_le_of_density_le (measurable_obsG _ _) hGρ hmap hevent cap hsub
  apply hmass.trans
  change cap * ((volume.prod Measure.count).prod Measure.count) event ≤
    cap * (ENNReal.ofReal (2 * residual + 3) * (ENNReal.ofReal (N p k ^ θ) * 6) *
      ENNReal.ofReal (q₁ * (2 * width)))
  gcongr
  exact href.trans (by gcongr)

end Charts

end Submission.Obl.k4_scalar_angular_pair_agreement
