import Submission.Obl.br3_directional_bv_transverse_curve_traces.Traces.Field

/-!
# The frozen statement of o126 (directional-BV transverse curve traces)

Written by session x0380 (o104 branch x0380) for o126.
-/

noncomputable section

namespace Submission.Obl.br3_directional_bv_transverse_curve_traces.Traces

open MeasureTheory Filter Set
open scoped Topology ENNReal NNReal

/-- An iterated interval integral of a bounded nonnegative function over a rectangle, as a lower
integral over the product set. -/
private theorem frozen_iter_toReal {g : ℝ × ℝ → ℝ} (hg : Measurable g) (h0 : ∀ z, 0 ≤ g z)
    {M : ℝ} (hM : ∀ z, g z ≤ M) {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d) :
    ∫ x in a..b, ∫ y in c..d, g (x, y)
      = (∫⁻ z in Ioc a b ×ˢ Ioc c d, ENNReal.ofReal (g z)).toReal := by
  rw [Measure.volume_eq_prod, setLIntegral_prod _ hg.ennreal_ofReal.aemeasurable]
  have hinner : ∀ x, ∫ y in c..d, g (x, y)
      = (∫⁻ y in Ioc c d, ENNReal.ofReal (g (x, y))).toReal := by
    intro x
    rw [intervalIntegral.integral_of_le hcd, integral_eq_lintegral_of_nonneg_ae
      (ae_of_all _ fun y => h0 _) (hg.comp measurable_prodMk_left).aestronglyMeasurable]
  simp only [hinner]
  have hmeas : Measurable fun x => ∫⁻ y in Ioc c d, ENNReal.ofReal (g (x, y)) :=
    hg.ennreal_ofReal.lintegral_prod_right'
  rw [intervalIntegral.integral_of_le hab, integral_eq_lintegral_of_nonneg_ae
    (ae_of_all _ fun x => ENNReal.toReal_nonneg) hmeas.ennreal_toReal.aestronglyMeasurable]
  congr 1
  apply lintegral_congr
  intro x
  apply ENNReal.ofReal_toReal
  refine ne_top_of_le_ne_top (b := ENNReal.ofReal M * volume (Ioc c d)) ?_ ?_
  · exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)
  · calc ∫⁻ y in Ioc c d, ENNReal.ofReal (g (x, y)) ≤ ∫⁻ y in Ioc c d, ENNReal.ofReal M :=
          lintegral_mono fun y => ENNReal.ofReal_le_ofReal (hM _)
      _ = ENNReal.ofReal M * volume (Ioc c d) := setLIntegral_const _ _

/-- The half-square integral at scale `h` is controlled by the tangent-parallelogram deviation
at the comparable scale `(1 + |p|) h`. -/
private theorem frozen_halfSquare_bound {f : ℝ × ℝ → ℝ} (hf : Measurable f) {C : ℝ}
    (hC : ∀ q, |f q| ≤ C) {i u p σ y : ℝ} (hσ : |σ| = 1) {h : ℝ} (hh : 0 < h) :
    ∫ q in {q : ℝ × ℝ | ‖q‖ < 1 ∧ 0 < σ * (q.1 + p * q.2)}, |f ((i, u) + h • q) - y|
      ≤ (1 + |p|) ^ 2 * sideDev f i u p σ y ((1 + |p|) * h) := by
  set E : Set (ℝ × ℝ) := {q : ℝ × ℝ | ‖q‖ < 1 ∧ 0 < σ * (q.1 + p * q.2)} with hEdef
  set R : ℝ := (1 + |p|) * h with hRdef
  have hp0 : 0 ≤ |p| := abs_nonneg p
  have hR : 0 < R := by positivity
  have hRh : h ≤ R := by rw [hRdef]; nlinarith
  have hσσ : σ * σ = 1 := by
    have := abs_mul_abs_self σ
    rw [hσ] at this
    linarith
  have hσ0 : σ ≠ 0 := by
    intro h0
    rw [h0, abs_zero] at hσ
    norm_num at hσ
  have hEm : MeasurableSet E := by
    have h1 : MeasurableSet {q : ℝ × ℝ | ‖q‖ < 1} :=
      measurableSet_lt (by fun_prop) measurable_const
    have h2 : MeasurableSet {q : ℝ × ℝ | 0 < σ * (q.1 + p * q.2)} :=
      measurableSet_lt measurable_const (by fun_prop)
    exact h1.inter h2
  have hbound : ∀ z, |f z - y| ≤ C + |y| := fun z =>
    (abs_sub _ _).trans (by linarith [hC z])
  set Φ : ℝ × ℝ → ℝ × ℝ := fun z => (i - p * z.1 + σ * z.2, u + z.1) with hΦdef
  have hΦm : Measurable Φ := by fun_prop
  set G : ℝ × ℝ → ℝ≥0∞ := fun z => ENNReal.ofReal |f (Φ z) - y| with hGdef
  have hGm : Measurable G := by fun_prop
  set S : Set (ℝ × ℝ) := Ioc (-R) R ×ˢ Ioc 0 R with hSdef
  have hSm : MeasurableSet S := measurableSet_Ioc.prod measurableSet_Ioc
  have hdet : 0 * (h * σ * p) - h * (h * σ) ≠ 0 := by
    have e : 0 * (h * σ * p) - h * (h * σ) = -(h * h * σ) := by ring
    rw [e, neg_ne_zero]
    exact mul_ne_zero (mul_ne_zero hh.ne' hh.ne') hσ0
  have hdet' : |(0 * (h * σ * p) - h * (h * σ))⁻¹| = 1 / h ^ 2 := by
    have e : 0 * (h * σ * p) - h * (h * σ) = -(h ^ 2 * σ) := by ring
    rw [e, abs_inv, abs_neg, abs_mul, hσ, abs_of_pos (pow_pos hh 2), mul_one, one_div]
  have hcov := para_lintegral_comp_affine (S.indicator G) (hGm.indicator hSm) 0 0 0 h (h * σ)
    (h * σ * p) hdet
  have hpt : ∀ q : ℝ × ℝ, E.indicator (fun q => ENNReal.ofReal |f ((i, u) + h • q) - y|) q
      ≤ S.indicator G (0 + q.1 * 0 + q.2 * h, 0 + q.1 * (h * σ) + q.2 * (h * σ * p)) := by
    intro q
    by_cases hq : q ∈ E
    · rw [indicator_of_mem hq]
      obtain ⟨hq1, hq2⟩ := hq
      rw [Prod.norm_def, max_lt_iff, Real.norm_eq_abs, Real.norm_eq_abs] at hq1
      obtain ⟨hq11, hq12⟩ := hq1
      have e : q.1 * (h * σ) + q.2 * (h * σ * p) = h * (σ * (q.1 + p * q.2)) := by ring
      have h2 : |q.2 * h| < R := by
        rw [abs_mul, abs_of_pos hh]
        calc |q.2| * h < 1 * h := mul_lt_mul_of_pos_right hq12 hh
          _ ≤ R := by linarith
      have h3 : 0 < q.1 * (h * σ) + q.2 * (h * σ * p) := by
        rw [e]
        exact mul_pos hh hq2
      have h4 : q.1 * (h * σ) + q.2 * (h * σ * p) ≤ R := by
        have hb : |σ * (q.1 + p * q.2)| ≤ 1 + |p| := by
          rw [abs_mul, hσ, one_mul]
          calc |q.1 + p * q.2| ≤ |q.1| + |p * q.2| := abs_add_le _ _
            _ = |q.1| + |p| * |q.2| := by rw [abs_mul]
            _ ≤ 1 + |p| * 1 := by gcongr
            _ = 1 + |p| := by ring
        rw [e, hRdef]
        calc h * (σ * (q.1 + p * q.2)) ≤ h * (1 + |p|) :=
              mul_le_mul_of_nonneg_left ((le_abs_self _).trans hb) hh.le
          _ = (1 + |p|) * h := by ring
      have hmem : (0 + q.1 * 0 + q.2 * h, 0 + q.1 * (h * σ) + q.2 * (h * σ * p)) ∈ S := by
        refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
        · simp only [zero_add, mul_zero]
          linarith [neg_abs_le (q.2 * h)]
        · simp only [zero_add, mul_zero]
          linarith [le_abs_self (q.2 * h)]
        · simpa using h3
        · simpa using h4
      rw [indicator_of_mem hmem]
      apply le_of_eq
      have heq : (i, u) + h • q
          = Φ (0 + q.1 * 0 + q.2 * h, 0 + q.1 * (h * σ) + q.2 * (h * σ * p)) := by
        rw [hΦdef]
        ext
        · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]
          linear_combination (-(q.1 * h + q.2 * h * p)) * hσσ
        · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
          ring
      show ENNReal.ofReal |f ((i, u) + h • q) - y| = G _
      rw [heq]
    · rw [indicator_of_notMem hq]
      exact zero_le
  have hSfin : volume S ≠ ∞ := by
    rw [hSdef, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioc, Real.volume_Ioc]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
  have hGfin : ∫⁻ z in S, G z ≠ ∞ := by
    refine ne_top_of_le_ne_top (b := ENNReal.ofReal (C + |y|) * volume S)
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hSfin) ?_
    calc ∫⁻ z in S, G z ≤ ∫⁻ z in S, ENNReal.ofReal (C + |y|) :=
          lintegral_mono fun z => ENNReal.ofReal_le_ofReal (hbound _)
      _ = ENNReal.ofReal (C + |y|) * volume S := setLIntegral_const _ _
  have hlin : ∫⁻ q in E, ENNReal.ofReal |f ((i, u) + h • q) - y|
      ≤ ENNReal.ofReal (1 / h ^ 2) * ∫⁻ z in S, G z := by
    rw [← lintegral_indicator hEm, ← hdet', ← lintegral_indicator hSm, ← hcov]
    exact lintegral_mono hpt
  have hL : ∫ q in E, |f ((i, u) + h • q) - y|
      = (∫⁻ q in E, ENNReal.ofReal |f ((i, u) + h • q) - y|).toReal :=
    integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun q => abs_nonneg _)
      (by fun_prop : Measurable fun q : ℝ × ℝ => |f ((i, u) + h • q) - y|).aestronglyMeasurable
  have hJ : ∫ η in -R..R, ∫ ξ in (0:ℝ)..R, |f (i - p * η + σ * ξ, u + η) - y|
      = (∫⁻ z in S, G z).toReal :=
    frozen_iter_toReal (g := fun z => |f (Φ z) - y|) (by fun_prop) (fun z => abs_nonneg _)
      (fun z => hbound (Φ z)) (by linarith) hR.le
  rw [hL, sideDev, hJ]
  calc (∫⁻ q in E, ENNReal.ofReal |f ((i, u) + h • q) - y|).toReal
      ≤ (ENNReal.ofReal (1 / h ^ 2) * ∫⁻ z in S, G z).toReal :=
        ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hGfin) hlin
    _ = 1 / h ^ 2 * (∫⁻ z in S, G z).toReal := by
        rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]
    _ = (1 + |p|) ^ 2 * (1 / R ^ 2 * (∫⁻ z in S, G z).toReal) := by
        rw [hRdef]
        field_simp

/-- Tangent-parallelogram traces give the half-square traces of the frozen o126 statement. -/
theorem halfSquare_of_sideTrace {f : ℝ × ℝ → ℝ} (hf : Measurable f) {C : ℝ}
    (hC : ∀ q, |f q| ≤ C) {i u p y : ℝ} (k : Fin 2)
    (htr : HasSideTrace f i u p (if k = 0 then -1 else 1) y) :
    Tendsto (fun h : ℝ => ∫ q in {q : ℝ × ℝ | ‖q‖ < 1 ∧
        (if k = 0 then q.1 + p * q.2 < 0 else 0 < q.1 + p * q.2)}, |f ((i, u) + h • q) - y|)
      (𝓝[>] 0) (𝓝 0) := by
  set σ : ℝ := if k = 0 then -1 else 1 with hσdef
  have hσ : |σ| = 1 := by
    rw [hσdef]
    split_ifs <;> simp
  have hset : {q : ℝ × ℝ | ‖q‖ < 1 ∧
        (if k = 0 then q.1 + p * q.2 < 0 else 0 < q.1 + p * q.2)}
      = {q : ℝ × ℝ | ‖q‖ < 1 ∧ 0 < σ * (q.1 + p * q.2)} := by
    ext q
    simp only [mem_ofPred_eq, hσdef]
    split_ifs
    · constructor
      · rintro ⟨h1, h2⟩
        exact ⟨h1, by linarith⟩
      · rintro ⟨h1, h2⟩
        exact ⟨h1, by linarith⟩
    · simp
  rw [hset]
  have hpos : (0:ℝ) < 1 + |p| := by positivity
  have hRt : Tendsto (fun h : ℝ => (1 + |p|) * h) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, eventually_nhdsWithin_of_forall
      fun h (hh : 0 < h) => mul_pos hpos hh⟩
    have := ((continuous_const_mul (1 + |p|)).tendsto 0).mono_left
      (nhdsWithin_le_nhds (s := Ioi 0))
    simpa using this
  have htr' : Tendsto (sideDev f i u p σ y) (𝓝[>] 0) (𝓝 0) := htr
  have hlim := (htr'.comp hRt).const_mul ((1 + |p|) ^ 2)
  rw [mul_zero] at hlim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim ?_ ?_
  · exact Eventually.of_forall fun h => integral_nonneg fun q => abs_nonneg _
  · filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h)
    exact frozen_halfSquare_bound hf hC hσ hh

theorem directional_bv_transverse_curve_traces : ∀ (c : Fin 4 → ℝ) (W : Set (ℝ × ℝ)) (K : NNReal) (a : Fin 4 → (ℝ × ℝ) → ℝ) (D : (ℝ × ℝ) → ℝ) (b : ℝ → ℝ), W = {q | q.2 ∈ Set.Ioo (0:ℝ) 1} → LipschitzWith K b → (∀ j, Measurable (a j)) → Measurable D → (∃ M : ℝ, ∀ q, (∀ j, 0 ≤ a j q ∧ a j q ≤ 1) ∧ 0 ≤ D q ∧ D q ≤ M) → (∀ Q : Set (ℝ × ℝ), IsCompact Q → Q ⊆ W → ∃ M : ℝ, ∀ φ : (ℝ × ℝ) → ℝ, ContDiff ℝ 1 φ → tsupport φ ⊆ Q → (∀ q, |φ q| ≤ 1) → (∀ j, |(∫ q, a j q*(fderiv ℝ φ q) (-c j,1))| ≤ M) ∧ |(∫ q, D q*(fderiv ℝ φ q) (1,0))| ≤ M) → ∀ᵐ u ∂MeasureTheory.volume.restrict (Set.Ioo (0:ℝ) 1), ∃ (A : Fin 2 → Fin 4 → ℝ) (d : Fin 2 → ℝ), ∀ k : Fin 2, (fun (g : (ℝ × ℝ) → ℝ) (i u p t : ℝ) (k : Fin 2) => Filter.Tendsto (fun h : ℝ => ∫ q in {q : ℝ × ℝ | ‖q‖ < 1 ∧ (if k = 0 then q.1 + p*q.2 < 0 else 0 < q.1 + p*q.2)}, |g ((i,u) + h • q) - t|) (nhdsWithin (0:ℝ) (Set.Ioi 0)) (nhds (0:ℝ))) D (b u) u (-deriv b u) (d k) k ∧ ∀ j : Fin 4, c j ≠ -deriv b u → (fun (g : (ℝ × ℝ) → ℝ) (i u p t : ℝ) (k : Fin 2) => Filter.Tendsto (fun h : ℝ => ∫ q in {q : ℝ × ℝ | ‖q‖ < 1 ∧ (if k = 0 then q.1 + p*q.2 < 0 else 0 < q.1 + p*q.2)}, |g ((i,u) + h • q) - t|) (nhdsWithin (0:ℝ) (Set.Ioi 0)) (nhds (0:ℝ))) (a j) (b u) u (-deriv b u) (A k j) k := by
  intro c W K a D b hW hb ha hD hbd hBV
  subst hW
  obtain ⟨M₀, hM₀⟩ := hbd
  have haC : ∀ j q, |a j q| ≤ 1 := fun j q =>
    abs_le.2 ⟨by linarith [((hM₀ q).1 j).1], ((hM₀ q).1 j).2⟩
  have hDC : ∀ q, |D q| ≤ M₀ := fun q =>
    abs_le.2 ⟨by linarith [(hM₀ q).2.1, (hM₀ q).2.2], (hM₀ q).2.2⟩
  have hBVa : ∀ j, ∀ Q : Set (ℝ × ℝ), IsCompact Q → Q ⊆ {q | q.2 ∈ Ioo (0:ℝ) 1} → ∃ M : ℝ,
      ∀ φ : ℝ × ℝ → ℝ, ContDiff ℝ 1 φ → tsupport φ ⊆ Q → (∀ q, |φ q| ≤ 1) →
        |∫ q, a j q * (fderiv ℝ φ q) (-c j, 1)| ≤ M := by
    intro j Q hQ hQW
    obtain ⟨M, hM⟩ := hBV Q hQ hQW
    exact ⟨M, fun φ h1 h2 h3 => (hM φ h1 h2 h3).1 j⟩
  have hBVD : ∀ Q : Set (ℝ × ℝ), IsCompact Q → Q ⊆ {q | q.2 ∈ Ioo (0:ℝ) 1} → ∃ M : ℝ,
      ∀ φ : ℝ × ℝ → ℝ, ContDiff ℝ 1 φ → tsupport φ ⊆ Q → (∀ q, |φ q| ≤ 1) →
        |∫ q, D q * (fderiv ℝ φ q) (1, 0)| ≤ M := by
    intro Q hQ hQW
    obtain ⟨M, hM⟩ := hBV Q hQ hQW
    exact ⟨M, fun φ h1 h2 h3 => (hM φ h1 h2 h3).2⟩
  have hDtr := ae_sideTraces_horiz hD hDC hBVD hb
  have hatr := fun j => ae_sideTraces_char (ha j) (haC j) (hBVa j) hb
  have hdiff : ∀ᵐ u ∂(volume.restrict (Ioo (0:ℝ) 1)), DifferentiableAt ℝ b u :=
    ae_restrict_of_ae hb.ae_differentiableAt
  filter_upwards [hDtr, ae_all_iff.2 hatr, hdiff] with u hDu hau hbu
  obtain ⟨y₁, y₂, hD1, hD2⟩ := hDu hbu
  have hA : ∀ j, ∃ Y : ℝ × ℝ, c j ≠ -deriv b u →
      HasSideTrace (a j) (b u) u (-deriv b u) (-1) Y.1 ∧
        HasSideTrace (a j) (b u) u (-deriv b u) 1 Y.2 := by
    intro j
    by_cases hcj : c j ≠ -deriv b u
    · obtain ⟨z₁, z₂, h1, h2⟩ := hau j hbu hcj
      exact ⟨(z₁, z₂), fun _ => ⟨h1, h2⟩⟩
    · exact ⟨(0, 0), fun h => absurd h hcj⟩
  choose Y hY using hA
  refine ⟨fun k j => if k = 0 then (Y j).1 else (Y j).2, fun k => if k = 0 then y₁ else y₂,
    fun k => ⟨?_, fun j hj => ?_⟩⟩
  · apply halfSquare_of_sideTrace hD hDC k
    show HasSideTrace D (b u) u (-deriv b u) (if k = 0 then -1 else 1)
      (if k = 0 then y₁ else y₂)
    by_cases hk : k = 0
    · simp only [ite_eq_left hk]
      exact hD1
    · simp only [ite_eq_right hk]
      exact hD2
  · apply halfSquare_of_sideTrace (ha j) (haC j) k
    show HasSideTrace (a j) (b u) u (-deriv b u) (if k = 0 then -1 else 1)
      (if k = 0 then (Y j).1 else (Y j).2)
    obtain ⟨h1, h2⟩ := hY j hj
    by_cases hk : k = 0
    · simp only [ite_eq_left hk]
      exact h1
    · simp only [ite_eq_right hk]
      exact h2

end Submission.Obl.br3_directional_bv_transverse_curve_traces.Traces
