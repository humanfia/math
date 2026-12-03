import Submission.Obl.k4_contact_affine_residual_candidate_transfer.FrameNodeLaw
import Submission.Obl.k4_contact_affine_residual_candidate_transfer.FrameNativeBounds
import Submission.Obl.k4_contact_affine_residual_candidate_transfer.NormalizedPredictorCaps

namespace Submission.Obl.k4_contact_affine_residual_candidate_transfer

open Set MeasureTheory Filter MvPolynomial
open Submission.Lib.K4AffineMeshCaps (baseMesh)
open Submission.Lib.K4ContactNormalization (affineBase)
open Submission.Obl.k4_critical_switching_state_preparation

noncomputable section

variable {α : Type} [MeasurableSpace α] {D : Data α} {k : ℕ} {s₀ U' : ℝ}
variable {f : Frame D k s₀ U'} {Rk θ K₂ e₀' : ℝ}

theorem FrameGood.relative_depth_bounds (hg : FrameGood f Rk θ K₂ e₀')
    {h : ℕ} (hh : h ≤ f.m) :
    0 ≤ (h : ℝ) * (U' / f.m) ∧ (h : ℝ) * (U' / f.m) ≤ U' := by
  have hmNat : 0 < f.m := hg.m_pos
  have hm : 0 < (f.m : ℝ) := by exact_mod_cast hmNat
  have hstep : 0 ≤ U' / f.m := div_nonneg hg.U'_pos.le hm.le
  refine ⟨mul_nonneg (Nat.cast_nonneg _) hstep, ?_⟩
  have hh' : (h : ℝ) ≤ f.m := by exact_mod_cast hh
  have hmul := mul_le_mul_of_nonneg_right hh' hstep
  have he : (f.m : ℝ) * (U' / f.m) = U' := by field_simp [hm.ne']
  simpa only [he] using hmul

/-- Each retained node has its own fine scalar-density base cap, in the
actual residual coordinates and with the original velocity numerator.
The estimate is uniform in all nodes after one original sample tail. -/
theorem eventual_node_base_caps (D : Data α) (p : Parameters D) (h1 : D.Basic) (h2 : D.Caps)
    {R s₀ U' : ℝ} (hR : 1 < R) (hs₀ : 0 ≤ s₀) (hU' : 0 < U') (hUR : U' ≤ R) :
    ∀ᶠ k in atTop, ∀ (f : Frame D k s₀ U') (Rk θ K₂ e₀' : ℝ),
      FrameGood f Rk θ K₂ e₀' → D.N k ^ (-1 : ℝ) ≤ θ → f.H * f.a₀ ≤ 1 / 4 →
      ∀ h ≤ f.m, ∀ i : Fin (f.retained h).card,
      ∀ r v : ℝ, R⁻¹ ≤ r → r ≤ R → R⁻¹ ≤ v → v ≤ R →
      let C := (2 * f.H + 5) * (27 * (6 * D.K k + 5) * D.K k * (D.K k ^ 3 / θ) *
        D.N k ^ (-3 * r - D.d * ((h : ℝ) * (U' / f.m))))
      (∀ q : Fin 3 → ℤ, f.nodeLaw h i {x | baseMesh (D.N k ^ (-r)) (f.resBase x) = q} ≤
        ENNReal.ofReal C) ∧
      (∀ (q : Fin 3 → ℤ) (v₀ : ℤ),
        f.nodeLaw h i {x | baseMesh (D.N k ^ (-r)) (f.resBase x) = q ∧ f.velocityCode v x = v₀} ≤
          ENNReal.ofReal C * D.π k {w : ℝ | ⌊w / D.N k ^ (-v)⌋ = v₀}) := by
  have hB : 0 ≤ 5 * (s₀ + U') + 7 := by linarith
  have hA : 0 ≤ 2 * s₀ + 5 := by linarith
  filter_upwards [normalized_affine_predictor_base_caps D p h1 h2 hB hA hR hs₀,
    p.subpower.2 1 (by norm_num)] with k hk hKN
  rw [Real.rpow_one] at hKN
  intro f Rk θ K₂ e₀' hg hθ hquarter h hh i r v hrl hru hvl hvu
  dsimp only
  letI : IsProbabilityMeasure (D.ν k) := hg.νprob
  let oi := (f.node h i).1
  let ou := (f.node h i).2
  let E := f.event h oi ou ∩ f.core
  let τ := (D.μ k).restrict E
  let L := f.pal h oi (Frame.lastEntry h ou)
  let W := f.q₀ * (D.ν k).real f.parentSet
  have hN : 0 < D.N k := by linarith [hg.N_ge]
  have hH : 0 ≤ f.H := by linarith [hg.H_ge]
  have hrel := hg.relative_depth_bounds hh
  have hdepth : 0 ≤ f.depth h ∧ f.depth h ≤ s₀ + U' := by
    rw [hg.depth_eq hh]
    constructor <;> linarith [hrel.1, hrel.2]
  have hEm : MeasurableSet E :=
    ((hg.measurableSet_hist hh oi ou).prod measurableSet_Icc).inter hg.core_meas
  have hmass : ENNReal.ofReal (D.N k ^ (-(5 * (s₀ + U') + 7))) ≤ τ univ := by
    simpa only [τ, Measure.restrict_apply_univ] using hg.native_node_fixed_power hh oi ou
      (f.node_retained h i) hdepth.1 hdepth.2 p.dimension_lt_one.le p.rate_le_one hKN hθ
  have hfit : ∀ᵐ x ∂τ, |eval (D.x k x.1 x.2) (affineBase L) - (D.x k x.1 x.2) 3| ≤
      f.H * D.N k ^ (-(s₀ + (h : ℝ) * (U' / f.m))) := by
    filter_upwards [ae_restrict_mem hEm] with x hx
    have hentry := f.hist_subset_entry h oi ou hx.1.1
    have hfull := hentry.1.2 x.2 hx.1.2
    simpa only [L, Data.x, Submission.Lib.K4ContactNormalization.point,
      hg.depth_eq hh] using hfull
  have ha : D.N k ^ (-(s₀ + (h : ℝ) * (U' / f.m))) ≤ f.a₀ := by
    rw [Frame.a₀, hg.depth_zero]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith [hg.N_ge]) (by linarith [hrel.1])
  have hsmall := (mul_le_mul_of_nonneg_left ha hH).trans hquarter
  have hW : 0 < W := mul_pos f.q₀_pos (ENNReal.toReal_pos hg.parent_pos.ne' hg.parent_ne_top)
  have hJ : 0 ≤ D.K k ^ 3 / θ := by have := hg.K_ge; have := hg.θ_pos; positivity
  have hscale : f.scale⁻¹ = ENNReal.ofReal W⁻¹ := by
    rw [f.scale_eq_ofReal, ENNReal.ofReal_inv_of_pos hW]
  have hc := hk τ Measure.restrict_le_self hmass L
    (contactFrameMatrix f.t₀ f.q₀ f.Z₀) (contactFrameOffset f.t₀ f.q₀ f.Z₀ f.Y₀)
    (det_contactFrameMatrix_ne_zero _ _ f.q₀_pos.ne') (hg.native_matrix_rows hs₀ p.rate_le_one hKN)
    W (D.K k ^ 3 / θ) hW hJ hg.native_reference_bound
    r ((h : ℝ) * (U' / f.m)) v hrl hru hrel.1 (hrel.2.trans hUR) hvl hvu
    f.H hH hsmall hfit
  dsimp only at hc
  constructor
  · intro q
    have hx := hg.nodeLaw_code_cap hh i false r v q 0 _
      (by simpa only [hscale, Bool.false_eq_true, ite_false, and_true] using hc.1 q)
    simpa using hx
  · intro q v₀
    have hx := hg.nodeLaw_code_cap hh i true r v q v₀ _
      (by simpa only [hscale, ite_true] using hc.2 q v₀)
    simpa using hx

end

end Submission.Obl.k4_contact_affine_residual_candidate_transfer
