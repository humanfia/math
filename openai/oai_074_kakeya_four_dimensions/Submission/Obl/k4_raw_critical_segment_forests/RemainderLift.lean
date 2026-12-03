import Submission.Obl.k4_raw_critical_segment_forests.NestedTransfer
import Submission.Obl.k4_scalar_terminal_chart_packet_extraction.Asymptotic

namespace Submission.Obl.k4_raw_critical_segment_forests

open MeasureTheory Filter
open Submission.Obl.k4_finite_width_output_exclusion

/-- The finite lifting part of normalization only needs an actual remainder
and a trace of its parents into the supplied atlas sequence. -/
theorem atlasLift_of_sub_remainder {G : Data} (hG : Valid G) {r h w : ℝ}
    (hr : 0 ≤ r) (hrL : r < G.L) {q' : LData}
    (rem : k4_native_finite_terminal_atlas_lift.Remainder (toL G) q' r h w)
    {φ ψ : ℕ → ℕ} {κ : ℕ → ℝ} {par : (n : ℕ) → Atlas G (φ n)}
    (hsub : ∀ n, ∃ e : Fin (rem.parent n).C → Fin (par (ψ n)).C,
      SubAtlas (rem.parent n) (atlasToL (par (ψ n)) (κ (ψ n))) e) :
    AtlasLift G (ofL q') (φ ∘ ψ) (fun n => par (ψ n)) := by
  let p : LData := toL G
  choose e he using hsub
  have hk : ∀ n, rem.φ n = φ (ψ n) := fun n => (he n).1
  intro M' D'
  refine ⟨rem.liftingExponent M', max rem.D D', fun e₀ he₀ => ?_⟩
  have he4 : 0 < e₀ / 4 := by positivity
  refine ⟨e₀ / 4, he4, ?_⟩
  have hNt : Tendsto (fun k => p.N (rem.φ k)) atTop atTop :=
    hG.2.1.comp rem.increasing.tendsto_atTop
  have hc : ∀ᶠ k in atTop, 2 ≤ p.N (rem.φ k) ^ (e₀ / 4) :=
    Submission.Obl.k4_scalar_terminal_chart_packet_extraction.eventually_const_le_rpow
      hNt 2 he4
  have herr : ∀ᶠ k in atTop, rem.error k < e₀ / 4 :=
    rem.error_limit.eventually (eventually_lt_nhds he4)
  filter_upwards [hc, herr] with n hcn herrn
  intro κ' a hκ1 hK hκe ha
  have hN1 : 1 ≤ p.N (rem.φ n) := hG.scale_ge_one _
  let aL : LAtlas q' n := atlasToL a κ'
  have haL : aL.TrueAt M' D' q'.L := trueAt_atlasToL ha
  have hlift := rem.liftAtlas_trueAt hG hr hrL haL hκ1
  have hslack := rem.liftAtlas_slack_original (a := aL) hκ1
  have hslackε := rem.liftAtlas_slack_bound (a := aL) he₀ hκ1 hN1 herrn.le hcn hκe
  obtain ⟨-, hinj, hTeq, hfield⟩ := he n
  let L1 := rem.liftAtlas n aL
  let idx : Fin L1.C → Fin (rem.parent n).C := fun b => rem.parentIndex n (aL.γ b)
  refine ⟨L1.κ, castIdx (hk n) (atlasOfL L1), fun b => e n (idx b), fun b => b,
    hslack.1, ?_, ?_, ?_, castIdx_trueAt (hk n) (trueAt_atlasOfL hlift), ?_, ?_⟩
  · have heqK : G.K (φ (ψ n)) = p.K (rem.φ n) := by rw [hk n]; rfl
    exact heqK.le.trans hslack.2
  · have heqN : p.N (rem.φ n) ^ e₀ = G.N (φ (ψ n)) ^ e₀ := by rw [hk n]; rfl
    exact hslackε.trans heqN.le
  · change (rem.parent n).T + a.T = (par (ψ n)).T + a.T
    rw [hTeq]
    rfl
  · intro b
    obtain ⟨hγ, hj, -, -, -, -, hA, hF⟩ := hfield (idx b)
    refine ⟨?_, ?_, ?_, ?_⟩
    · apply Fin.ext
      exact hγ
    · change L1.A b ⊆ (par (ψ n)).A (e n (idx b))
      have hA' : (rem.parent n).A (idx b) = (par (ψ n)).A (e n (idx b)) := hA
      rw [← hA']
      exact Remainder'.liftAtlas_A_subset_parent rem aL b
    · change L1.F b ⊆ (par (ψ n)).F (e n (idx b))
      have hF' : (rem.parent n).F (idx b) ⊆ (par (ψ n)).F (e n (idx b)) := hF
      exact (rem.liftAtlas_F_subset_parent haL b).trans hF'
    · have hnest := Remainder'.liftAtlas_block_nested rem aL b
      have hj' : (((rem.parent n).j (idx b) : ℕ) : ℝ) =
          (((par (ψ n)).j (e n (idx b)) : ℕ) : ℝ) := by exact_mod_cast hj
      have hT' : (rem.parent n).T = (par (ψ n)).T := hTeq
      change (((par (ψ n)).j (e n (idx b)) : ℕ) : ℝ) / (2 : ℝ) ^ (par (ψ n)).T ≤
          ((L1.j b : ℕ) : ℝ) / (2 : ℝ) ^ L1.T ∧
        (((L1.j b : ℕ) : ℝ) + 1) / (2 : ℝ) ^ L1.T ≤
          ((((par (ψ n)).j (e n (idx b)) : ℕ) : ℝ) + 1) / (2 : ℝ) ^ (par (ψ n)).T
      rw [← hj', ← hT']
      exact hnest
  · intro b
    obtain ⟨-, -, -, -, hQ, -, -, -⟩ := hfield (idx b)
    have hw := Remainder'.liftAtlas_width rem aL b
    change |Matrix.det (L1.Q b)| * (4 : ℝ) ^ L1.T =
      (|Matrix.det ((par (ψ n)).Q (e n (idx b)))| * (4 : ℝ) ^ (par (ψ n)).T) *
        (|Matrix.det (a.Q b)| * (4 : ℝ) ^ a.T)
    have hQ' : (rem.parent n).Q (idx b) = (par (ψ n)).Q (e n (idx b)) := hQ
    have hT' : (rem.parent n).T = (par (ψ n)).T := hTeq
    rw [← hQ', ← hT']
    exact hw

end Submission.Obl.k4_raw_critical_segment_forests
