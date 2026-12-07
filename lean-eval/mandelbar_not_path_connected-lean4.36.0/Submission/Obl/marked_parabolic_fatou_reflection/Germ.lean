import Submission.Port.RealIrreducible
import Submission.Obl.marked_parabolic_fatou_reflection.Reflection
import Submission.Obl.marked_parabolic_fatou_reflection.Infinity
-- v4.36 port: heartbeats
set_option maxHeartbeats 4000000

open Complex Filter Topology Set Metric
open scoped ComplexConjugate

namespace Submission.Obl.marked_parabolic_fatou_reflection

open normalized_fatou_coordinates_five

/-- The divided difference of an analytic complex germ is analytic across its center. -/
theorem analyticAt_dslope {q : ℂ → ℂ} {z : ℂ} (hq : AnalyticAt ℂ q z) :
    AnalyticAt ℂ (dslope q z) z := by
  obtain ⟨s, hs, hqs⟩ := hq.exists_mem_nhds_analyticOnNhd
  exact ((Complex.differentiableOn_dslope hs).mpr hqs.differentiableOn).analyticAt hs

theorem add_const_cocompact (w : ℂ) :
    Tendsto (fun u : ℂ => u + w) (cocompact ℂ) (cocompact ℂ) := by
  exact (Homeomorph.addRight w).isClosedEmbedding.tendsto_cocompact

theorem conj_cocompact : Tendsto conj (cocompact ℂ) (cocompact ℂ) := by
  apply tendsto_cocompact_of_norm
  simpa only [norm_conj, id_eq] using
    tendsto_norm_of_cocompact (tendsto_id (α := ℂ) (x := cocompact ℂ))

theorem inv_cocompact_nhdsNE : Tendsto (fun u : ℂ => u⁻¹) (cocompact ℂ) (𝓝[≠] 0) := by
  apply tendsto_nhdsWithin_iff.mpr
  refine ⟨?_, ?_⟩
  · rw [← Metric.cobounded_eq_cocompact]
    exact tendsto_inv₀_cobounded
  · filter_upwards [(isCompact_singleton (x := (0 : ℂ))).compl_mem_cocompact] with u hu
    exact inv_ne_zero hu

/-- Inverting a nondegenerate analytic germ gives an affine expansion at infinity. -/
theorem reciprocal_germ_asymptote {q : ℂ → ℂ} (hq : AnalyticAt ℂ q 0)
    (hq0 : q 0 = 0) (hd : deriv q 0 ≠ 0) :
    ∃ A b : ℂ, A ≠ 0 ∧
      Tendsto (fun u : ℂ => (q u⁻¹)⁻¹ - A * u) (cocompact ℂ) (𝓝 b) := by
  let E : ℂ → ℂ := fun v => (dslope q 0 v)⁻¹
  have hE : AnalyticAt ℂ E 0 := (analyticAt_dslope hq).inv (by simpa only [dslope_same] using hd)
  refine ⟨E 0, deriv E 0, by simpa only [E, dslope_same, ne_eq, inv_eq_zero] using hd, ?_⟩
  have ht := hE.differentiableAt.hasDerivAt.tendsto_slope.comp inv_cocompact_nhdsNE
  apply ht.congr
  intro u
  have hfac : q u⁻¹ = u⁻¹ * dslope q 0 u⁻¹ := by
    simpa only [sub_zero, hq0, smul_eq_mul] using (sub_smul_dslope q 0 u⁻¹).symm
  simp only [Function.comp_apply, slope_def_field, sub_zero, hfac, E, mul_inv_rev,
    inv_inv, div_inv_eq_mul]
  ring

/-- The normalized coordinate at the parabolic point. -/
noncomputable def coord (a z s : ℂ) (w : ℂ) : ℂ := kap a z w - s

/-- Its inverse. -/
noncomputable def uncoord (a z s : ℂ) (u : ℂ) : ℂ := kapInv a z (u + s)

theorem uncoord_coord {a z s w : ℂ} (ha : a ≠ 0) (hw : w ≠ z) :
    uncoord a z s (coord a z s w) = w := by
  simp only [uncoord, coord, sub_add_cancel, kapInv_kap ha hw]

theorem coord_uncoord {a z s u : ℂ} (ha : a ≠ 0) (hu : u + s ≠ 0) :
    coord a z s (uncoord a z s u) = u := by
  simp only [coord, uncoord, kap_kapInv ha hu, add_sub_cancel_right]

theorem uncoord_ne {a z s u : ℂ} (ha : a ≠ 0) (hu : u + s ≠ 0) :
    uncoord a z s u ≠ z := kapInv_ne ha hu

theorem uncoord_tendsto {a z s : ℂ} (ha : a ≠ 0) :
    Tendsto (uncoord a z s) (cocompact ℂ) (𝓝 z) :=
  (tendsto_kapInv ha).comp (add_const_cocompact s)

theorem coord_tendsto {a z s : ℂ} (ha : a ≠ 0) :
    Tendsto (coord a z s) (𝓝[≠] z) (cocompact ℂ) := by
  change Tendsto (fun w => kap a z w - s) (𝓝[≠] z) (cocompact ℂ)
  simpa only [Function.comp_def, sub_eq_add_neg] using
    (add_const_cocompact (-s)).comp (tendsto_kap (z := z) ha)

/-- An analytic marked germ becomes asymptotically affine in the infinity coordinate. -/
theorem reflected_germ_asymptote {a z s : ℂ} {h : ℂ → ℂ} (ha : a ≠ 0)
    (hh : AnalyticAt ℂ h z) (hhz : h z = conj z) (hd : deriv h z ≠ 0) :
    ∃ A b : ℂ, A ≠ 0 ∧ Tendsto
      (fun u => coord a z s (conj (h (uncoord a z s u))) - A * conj u)
      (cocompact ℂ) (𝓝 b) := by
  let q : ℂ → ℂ := fun v => -a * (conj (h (z - conj v / a)) - z)
  have hq0 : q 0 = 0 := by simp only [q, map_zero, zero_div, sub_zero, hhz, conj_conj, sub_self, mul_zero]
  have hqA : AnalyticAt ℂ q 0 := by
    have hhbar : AnalyticAt ℂ (fun w => conj (h (conj w))) (conj z) :=
      analyticAt_reflected (by simpa only [conj_conj] using hh)
    have hl : AnalyticAt ℂ (fun v : ℂ => conj z - v / conj a) 0 := by
      have hld : Differentiable ℂ (fun v : ℂ => conj z - v / conj a) := by fun_prop
      exact hld.analyticAt 0
    have hhbar' : AnalyticAt ℂ (fun w => conj (h (conj w))) (conj z - 0 / conj a) := by
      simpa only [zero_div, sub_zero] using hhbar
    have ht := (hhbar'.comp (f := fun v : ℂ => conj z - v / conj a) hl).sub (analyticAt_const (v := z))
    have hmul := (analyticAt_const (v := -a)).mul ht
    convert hmul using 1
    ext v
    simp only [q, Function.comp_apply, Pi.mul_apply, Pi.sub_apply, map_sub, map_div₀, conj_conj]
  have hqd : HasDerivAt q (a * conj (deriv h z) / conj a) 0 := by
    have hhb := hh.differentiableAt.hasDerivAt.conj_conj
    have hl : HasDerivAt (fun v : ℂ => conj z - v / conj a) (-1 / conj a) 0 := by
      convert (hasDerivAt_const (0 : ℂ) (conj z)).sub ((hasDerivAt_id' (0 : ℂ)).div_const (conj a)) using 1
      ring
    have hhb' : HasDerivAt (conj ∘ h ∘ conj) (conj (deriv h z)) (conj z - 0 / conj a) := by
      simpa only [zero_div, sub_zero] using hhb
    have ht := ((hhb'.comp 0 hl).sub_const z).const_mul (-a)
    convert ht using 1
    · ext v
      simp only [q, Function.comp_apply, map_sub, map_div₀, conj_conj]
    · ring
  have hqn : deriv q 0 ≠ 0 := by
    rw [hqd.deriv]
    exact div_ne_zero (mul_ne_zero ha ((_root_.map_ne_zero _).mpr hd)) ((_root_.map_ne_zero _).mpr ha)
  obtain ⟨A, b, hA, hlim⟩ := reciprocal_germ_asymptote hqA hq0 hqn
  refine ⟨A, b + A * conj s - s, hA, ?_⟩
  have htt : Tendsto (fun u : ℂ => conj u + conj s) (cocompact ℂ) (cocompact ℂ) :=
    (add_const_cocompact (conj s)).comp conj_cocompact
  have hlim' := ((hlim.comp htt).add_const (A * conj s)).sub_const s
  convert hlim' using 1
  ext u
  simp only [Function.comp_apply, q, coord, uncoord, kap, kapInv, map_inv₀,
    map_add, conj_conj]
  simp only [div_eq_mul_inv, mul_inv_rev, inv_neg]
  ring_nf

end Submission.Obl.marked_parabolic_fatou_reflection
