import Mathlib
import Submission.Lib.K4ContactTransfer.RowCalibration

/-!
# From the row fit to a row parent

The row-fit theorem (`Row`, frozen) is applied in the zoomed residual chart of a
parent `Q` with the normalized transverse velocity `H = coeff 4`, velocity
`v = b₃`, horizontal point `z = (t', b'₀ + t' v)` and the normalized rows `T` of
deep labels. `rowParent_of_rowFit` turns its conclusion `(B, ℓ)` (zoomed mass at
least `m₀ ≥ M⁻¹`) and the label relation `|T₀ + v T₁ - H| ≤ η₀ E` into a
`RowParent` with row error `(η₀ + ε₀ + K₀ ε₀) E`, ready for
`result_of_rowParents_gap` (small skew) or `result_of_rowParents_affine`.
`rowParents_dichotomy` splits a frequent family of row parents into these two
branches (power-small skew, or subpolynomial inverse skew).
-/

namespace Submission.Lib.K4ContactTransfer

open MeasureTheory Set Filter Topology
open scoped ENNReal
open PreparedModel

noncomputable section

variable {α : Type} [MeasurableSpace α]

/-- **Row fit to row parent.** Suppose that, on the zoomed residual law of a
parent `Q` (pruned set `S`, normalized by `W = q_r ν(A_Q)`), a row `T` predicts the
normalized transverse velocity `H = coeff 4` to `η-accuracy`
(`|T₀ + v T₁ - H| ≤ η₀ E` on `S`, with `v = b₃`, `|v| ≤ K₀`), and the row fit gives
`(B, ℓ)` with `|T₀ - B₀ + ℓ z₁| ≤ ε₀ E`, `|T₁ - B₁ - ℓ z₀| ≤ ε₀ E` on zoomed mass
at least `m₀`, where `z = (t', b'₀ + t' v)`. Then the retained incidences form a
row parent with row error `(η₀ + ε₀ + K₀ ε₀) E`. -/
def rowParent_of_rowFit {p : Parameters} {a : PreparedModel α} {k : ℕ} {r : ℝ}
    (Q : Fin (a.n k r)) (S : Set (α × ℝ)) (hS : MeasurableSet S)
    (hSsub : S ⊆ a.B k r Q ×ˢ a.block k r Q) (hb : Measurable (a.b k))
    (T : α × ℝ → Fin 2 → ℝ) (hT : Measurable T) (B : Fin 2 → ℝ) (ℓ E η₀ ε₀ K₀ m₀ M : ℝ)
    (hE : 0 ≤ E) (hε₀ : 0 ≤ ε₀) (hK₀ : 0 ≤ K₀) (hM : 0 < M)
    (hBM : |B 0| + |B 1| ≤ M) (hℓM : |ℓ| ≤ M)
    (hrel : ∀ w ∈ S, |T (zoomTime (parentZoom p a k r Q).t₀ (parentZoom p a k r Q).q w) 0 +
      a.b k w.1 3 * T (zoomTime (parentZoom p a k r Q).t₀ (parentZoom p a k r Q).q w) 1 -
        (parentZoom p a k r Q).coeff (a.b k w.1) 4| ≤ η₀ * E)
    (hv : ∀ w ∈ S, |a.b k w.1 3| ≤ K₀)
    (hfit : ENNReal.ofReal m₀ ≤ zoomLaw (a.rho k) S (parentZoom p a k r Q).t₀
      (parentZoom p a k r Q).q (ENNReal.ofReal (a.q k r) * a.nu k (a.A k r Q))
        {z | |T z 0 - B 0 + ℓ * ((parentZoom p a k r Q).coeff (a.b k z.1) 0 +
              z.2 * (parentZoom p a k r Q).coeff (a.b k z.1) 3)| ≤ ε₀ * E ∧
          |T z 1 - B 1 - ℓ * z.2| ≤ ε₀ * E})
    (hm₀ : M⁻¹ ≤ m₀) (hν0 : a.nu k (a.A k r Q) ≠ 0) (hνt : a.nu k (a.A k r Q) ≠ ⊤) :
    RowParent p a k r ((η₀ + ε₀ + K₀ * ε₀) * E) M where
  Q := Q
  B := B
  lam := ℓ
  G := S ∩ zoomTime (parentZoom p a k r Q).t₀ (parentZoom p a k r Q).q ⁻¹'
    {z | |T z 0 - B 0 + ℓ * ((parentZoom p a k r Q).coeff (a.b k z.1) 0 +
          z.2 * (parentZoom p a k r Q).coeff (a.b k z.1) 3)| ≤ ε₀ * E ∧
      |T z 1 - B 1 - ℓ * z.2| ≤ ε₀ * E}
  measurable_G := by
    refine hS.inter (measurable_zoomTime _ _ ?_)
    have hc : Measurable (fun z : α × ℝ => (parentZoom p a k r Q).coeff (a.b k z.1)) :=
      Zoom.measurable_coeff.comp (hb.comp measurable_fst)
    have hc0 := (measurable_pi_apply 0).comp hc
    have hc3 := (measurable_pi_apply 3).comp hc
    have hT0 := (measurable_pi_apply 0).comp hT
    have hT1 := (measurable_pi_apply 1).comp hT
    exact (measurableSet_le (((hT0.sub_const _).add ((hc0.add (measurable_snd.mul hc3)).const_mul
      _)).abs) measurable_const).inter (measurableSet_le (((hT1.sub_const _).sub
        (measurable_snd.const_mul _)).abs) measurable_const)
  G_sub := inter_subset_left.trans hSsub
  mass := by
    have hW0 : ENNReal.ofReal (a.q k r) * a.nu k (a.A k r Q) ≠ 0 :=
      mul_ne_zero (by simp [q_pos a k r]) hν0
    have hWt : ENNReal.ofReal (a.q k r) * a.nu k (a.A k r Q) ≠ ⊤ :=
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top hνt
    have hmeasZ : MeasurableSet {z : α × ℝ | |T z 0 - B 0 + ℓ * ((parentZoom p a k r Q).coeff
        (a.b k z.1) 0 + z.2 * (parentZoom p a k r Q).coeff (a.b k z.1) 3)| ≤ ε₀ * E ∧
        |T z 1 - B 1 - ℓ * z.2| ≤ ε₀ * E} := by
      have hc : Measurable (fun z : α × ℝ => (parentZoom p a k r Q).coeff (a.b k z.1)) :=
        Zoom.measurable_coeff.comp (hb.comp measurable_fst)
      have hc0 := (measurable_pi_apply 0).comp hc
      have hc3 := (measurable_pi_apply 3).comp hc
      have hT0 := (measurable_pi_apply 0).comp hT
      have hT1 := (measurable_pi_apply 1).comp hT
      exact (measurableSet_le (((hT0.sub_const _).add ((hc0.add (measurable_snd.mul hc3)).const_mul
        _)).abs) measurable_const).inter (measurableSet_le (((hT1.sub_const _).sub
          (measurable_snd.const_mul _)).abs) measurable_const)
    rw [zoomLaw_apply _ hS _ _ _ hmeasZ] at hfit
    have h2 := mul_le_mul_right hfit (ENNReal.ofReal (a.q k r) * a.nu k (a.A k r Q))
    rw [← mul_assoc, ENNReal.mul_inv_cancel hW0 hWt, one_mul] at h2
    refine le_trans ?_ h2
    have hq := q_pos a k r
    have hM0 : 0 ≤ M⁻¹ := inv_nonneg.mpr hM.le
    calc ENNReal.ofReal (a.q k r / M) * a.nu k (a.A k r Q)
        = ENNReal.ofReal M⁻¹ * (ENNReal.ofReal (a.q k r) * a.nu k (a.A k r Q)) := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul hM0, div_eq_inv_mul]
      _ ≤ ENNReal.ofReal m₀ * (ENNReal.ofReal (a.q k r) * a.nu k (a.A k r Q)) := by
          gcongr
      _ = ENNReal.ofReal (a.q k r) * a.nu k (a.A k r Q) * ENNReal.ofReal m₀ := by ring
  B_le := hBM
  lam_le := hℓM
  row := by
    rintro w ⟨hwS, hw1, hw2⟩
    have hr := hrel w hwS
    have hvw := hv w hwS
    simp only [zoomTime] at hw1 hw2 hr
    have hc3 : (parentZoom p a k r Q).coeff (a.b k w.1) 3 = a.b k w.1 3 := rfl
    rw [hc3] at hw1
    set t' := (w.2 - (parentZoom p a k r Q).t₀) / (parentZoom p a k r Q).q
    set T0 := T (w.1, t') 0
    set T1 := T (w.1, t') 1
    set c0 := (parentZoom p a k r Q).coeff (a.b k w.1) 0
    set c4 := (parentZoom p a k r Q).coeff (a.b k w.1) 4
    set v := a.b k w.1 3
    have e : c4 - B 0 - B 1 * v + ℓ * c0 =
        -(T0 + v * T1 - c4) + (T0 - B 0 + ℓ * (c0 + t' * v)) + v * (T1 - B 1 - ℓ * t') := by ring
    rw [e]
    calc |-(T0 + v * T1 - c4) + (T0 - B 0 + ℓ * (c0 + t' * v)) + v * (T1 - B 1 - ℓ * t')|
        ≤ |-(T0 + v * T1 - c4)| + |T0 - B 0 + ℓ * (c0 + t' * v)| + |v * (T1 - B 1 - ℓ * t')| :=
          abs_add_three _ _ _
      _ ≤ η₀ * E + ε₀ * E + K₀ * (ε₀ * E) := by
          rw [abs_neg, abs_mul]
          gcongr
      _ = (η₀ + ε₀ + K₀ * ε₀) * E := by ring


/-- **Skew dichotomy for row parents.** A frequent family of row parents either has
power-small skew frequently (strip branch), or, after enlarging the constant by the
inverse skew, a subpolynomial constant bounds the inverse skew (contact branch). -/
theorem rowParents_dichotomy {p : Parameters} (hp : p.Valid) {a : PreparedModel α}
    {r e₀ : ℝ} (M : ℕ → ℝ) (hM1 : ∀ k, 1 ≤ M k) (hM : Subpower p.N M)
    (hfreq : ∃ᶠ k in atTop, Nonempty (RowParent p a k r (M k * p.N k ^ (-e₀)) (M k))) :
    (∃ c : ℝ, 0 < c ∧ ∃ᶠ k in atTop, ∃ RP : RowParent p a k r (M k * p.N k ^ (-e₀)) (M k),
        |RP.lam| ≤ M k * p.N k ^ (-c)) ∨
      (∃ M' : ℕ → ℝ, (∀ k, 1 ≤ M' k) ∧ Subpower p.N M' ∧ (∀ k, M k ≤ M' k) ∧
        ∃ᶠ k in atTop, ∃ RP : RowParent p a k r (M' k * p.N k ^ (-e₀)) (M' k),
          RP.lam ≠ 0 ∧ |RP.lam⁻¹| ≤ M' k) := by
  classical
  by_cases hA : ∃ c : ℝ, 0 < c ∧ ∃ᶠ k in atTop,
      ∃ RP : RowParent p a k r (M k * p.N k ^ (-e₀)) (M k), |RP.lam| ≤ M k * p.N k ^ (-c)
  · exact Or.inl hA
  right
  push Not at hA
  have hN : ∀ k, 0 < p.N k := hp.N_pos
  -- a choice of skew per index
  set lamk : ℕ → ℝ := fun k =>
    if h : Nonempty (RowParent p a k r (M k * p.N k ^ (-e₀)) (M k)) then (Classical.choice h).lam
    else 1 with hlamk
  set M' : ℕ → ℝ := fun k => M k + |(lamk k)⁻¹| with hM'
  have hev : ∀ c : ℝ, 0 < c → ∀ᶠ k in atTop, M k * p.N k ^ (-c) < |lamk k| ∨
      ¬ Nonempty (RowParent p a k r (M k * p.N k ^ (-e₀)) (M k)) := by
    intro c hc
    filter_upwards [hA c hc] with k hk
    by_cases hne : Nonempty (RowParent p a k r (M k * p.N k ^ (-e₀)) (M k))
    · left
      have := hk (Classical.choice hne)
      simp only [hlamk, dif_pos hne]
      exact this
    · exact Or.inr hne
  have hinv : Subpower p.N (fun k => |(lamk k)⁻¹|) := by
    intro ε hε
    filter_upwards [hev ε hε, hp.eventually_rpow_ge hε 1] with k hk h1
    rcases hk with hk | hk
    · have hM0 : 0 < M k * p.N k ^ (-ε) := mul_pos (by linarith [hM1 k]) (Real.rpow_pos_of_pos (hN k) _)
      have hlpos : 0 < |lamk k| := lt_trans hM0 hk
      rw [abs_inv]
      calc |lamk k|⁻¹ ≤ (M k * p.N k ^ (-ε))⁻¹ := inv_anti₀ hM0 hk.le
        _ ≤ (p.N k ^ (-ε))⁻¹ := by
            apply inv_anti₀ (Real.rpow_pos_of_pos (hN k) _)
            have := hM1 k
            have : 0 < p.N k ^ (-ε) := Real.rpow_pos_of_pos (hN k) _
            nlinarith
        _ = p.N k ^ ε := by rw [Real.rpow_neg (hN k).le, inv_inv]
    · simp only [hlamk, dif_neg hk, inv_one, abs_one]
      exact h1
  have hM'sub : Subpower p.N M' := Subpower.add hN hp.2.1 hM hinv
  refine ⟨M', fun k => (hM1 k).trans (le_add_of_nonneg_right (abs_nonneg _)),
    hM'sub, fun k => le_add_of_nonneg_right (abs_nonneg _), ?_⟩
  refine (hfreq.and_eventually (hev 1 one_pos)).mono ?_
  rintro k ⟨hne, hk⟩
  rcases hk with hk | hk
  · set RP := Classical.choice hne with hRP
    have hlam : lamk k = RP.lam := by simp only [hlamk, dif_pos hne]; rfl
    have hM0 : 0 < M k := by linarith [hM1 k]
    have hMk : M k ≤ M' k := le_add_of_nonneg_right (abs_nonneg _)
    have hE : M k * p.N k ^ (-e₀) ≤ M' k * p.N k ^ (-e₀) :=
      mul_le_mul_of_nonneg_right hMk (Real.rpow_nonneg (hN k).le _)
    refine ⟨RP.mono hE hM0 hMk, ?_, ?_⟩
    · show RP.lam ≠ 0
      rw [← hlam]
      intro h0
      rw [h0, abs_zero] at hk
      have : 0 < M k * p.N k ^ (-(1 : ℝ)) := mul_pos hM0 (Real.rpow_pos_of_pos (hN k) _)
      linarith
    · show |RP.lam⁻¹| ≤ M' k
      rw [← hlam]
      exact le_add_of_nonneg_left (by linarith [hM1 k])
  · exact absurd hne hk

end

end Submission.Lib.K4ContactTransfer
