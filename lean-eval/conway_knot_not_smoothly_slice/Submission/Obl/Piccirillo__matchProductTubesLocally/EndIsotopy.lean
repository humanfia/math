-- Adapted from this LOT tree, o093/x0334-offer-o063 at 94d8b5d, Submission/Obl/Piccirillo__matchCollaredSolidTori/EndIsotopy.lean.
import Mathlib
import Submission.Obl.Piccirillo__sphereIsotopyOfHomotopy.Levels

/-! Isotopies in the meridional cover of the complement of a fixed core.
The first real coordinate is a reparametrized log-radius. Translating it
toward its negative end keeps the base displacement small during rescaling. -/

noncomputable section

namespace Submission.Obl.Piccirillo__matchProductTubesLocally

open Set Function Filter Metric Topology

abbrev LogSpace (A : Type*) := A × ℝ × ℝ

variable {A : Type*} [PseudoMetricSpace A]

/-- Control of the longitude at the end over the core. -/
def FixesBaseAtEnd (f : LogSpace A → LogSpace A) : Prop :=
  ∀ ε > 0, ∃ s : ℝ, ∀ p, p.2.1 ≤ s → dist (f p).1 p.1 < ε

omit [PseudoMetricSpace A] in
private theorem continuousMajorant (d : LogSpace A → ℝ)
    (bound : ∀ r, ∃ c, ∀ p, |p.2.1| ≤ r → d p ≤ c) :
    ∃ m : C(ℝ, ℝ), (∀ r, 1 ≤ m r) ∧ ∀ r p, |p.2.1| ≤ r → d p ≤ m r := by
  let S (r : ℝ) : Set ℝ := {c | 1 ≤ c ∧ ∀ p, |p.2.1| ≤ r → d p ≤ c}
  have up (r : ℝ) : IsUpperSet (S r) := fun _ _ hab ha =>
    ⟨ha.1.trans hab, fun p hp => (ha.2 p hp).trans hab⟩
  obtain ⟨m, hm⟩ := exists_continuous_forall_mem_convex_of_local_const
    (fun r => (up r).ordConnected.convex (𝕜 := ℝ)) (fun r => by
      obtain ⟨c, hc⟩ := bound (r+1)
      refine ⟨max 1 c, ?_⟩
      filter_upwards [gt_mem_nhds (show r < r+1 by linarith)] with s hs
      exact ⟨le_max_left _ _, fun p hp => (hc p (hp.trans hs.le)).trans (le_max_right _ _)⟩)
  exact ⟨m, fun r => (hm r).1, fun r => (hm r).2⟩

private def weight (m : C(ℝ, ℝ)) (t : ℝ) := t * m 3 / m (3 / t^2)

private def offset (t : ℝ) := 1 - 1 / t^2

/-- Coordinates before applying the map, followed by the inverse coordinate change. -/
private def magnify (m : C(ℝ, ℝ)) (f : LogSpace A → LogSpace A) (t : ℝ)
    (p : LogSpace A) : LogSpace A :=
  if t = 0 then p else
    let v : LogSpace A := (p.1, p.2.1 / t + offset t, p.2.2 / weight m t)
    ((f v).1, t * ((f v).2.1 - offset t), weight m t * (f v).2.2)

private theorem weight_pos {m : C(ℝ, ℝ)} (hm : ∀ r, 1 ≤ m r) {t : ℝ} (ht : 0 < t) :
    0 < weight m t := by
  unfold weight
  exact div_pos (mul_pos ht (zero_lt_one.trans_le (hm _))) (zero_lt_one.trans_le (hm _))

private theorem inverse_magnify {m : C(ℝ, ℝ)} (hm : ∀ r, 1 ≤ m r)
    (f : LogSpace A ≃ₜ LogSpace A) (t : unitInterval) (p : LogSpace A) :
    magnify m f.symm t (magnify m f t p) = p := by
  by_cases ht : (t : ℝ) = 0
  · simp [magnify, ht]
  have hw := (weight_pos hm (lt_of_le_of_ne t.property.1 (Ne.symm ht))).ne'
  let v : LogSpace A := (p.1, p.2.1 / t + offset t, p.2.2 / weight m t)
  have eqv : ((f v).1, (t : ℝ) * ((f v).2.1 - offset t) / t + offset t,
      weight m t * (f v).2.2 / weight m t) = f v := by
    ext <;> simp [mul_div_cancel_left₀, ht, hw]
  simp only [magnify, ht, ↓reduceIte]
  change ((f.symm _).1, (t : ℝ) * ((f.symm _).2.1 - offset t),
      weight m t * (f.symm _).2.2) = p
  rw [eqv, f.symm_apply_apply]
  ext <;> simp [v, mul_div_cancel₀, ht, hw]

/-- The two real displacements tend to zero under the varying change of scale.
The base estimate uses only that the input log-radius goes to minus infinity. -/
private theorem continuous_magnify {m : C(ℝ, ℝ)} (hm : ∀ r, 1 ≤ m r)
    (f : LogSpace A ≃ₜ LogSpace A) (hb : FixesBaseAtEnd f)
    (hr : ∀ p, |(f p).2.1 - p.2.1| ≤ 2)
    (ha : ∀ r p, |p.2.1| ≤ r → |(f p).2.2 - p.2.2| ≤ m r) :
    Continuous (fun q : unitInterval × LogSpace A => magnify m f q.1 q.2) := by
  apply continuous_iff_continuousAt.mpr
  rintro ⟨τ,p⟩
  let T (q : unitInterval × LogSpace A) : ℝ := q.1
  have cT : Continuous T := continuous_subtype_val.comp continuous_fst
  have cs : Continuous (fun q : unitInterval × LogSpace A => q.2.2.1) :=
    continuous_snd.snd.fst
  by_cases hτ : (τ : ℝ) = 0
  · have ht : Tendsto T (𝓝 (τ,p)) (𝓝 0) := hτ ▸ cT.tendsto (τ,p)
    have hsmall : ∀ᶠ q : unitInterval × LogSpace A in 𝓝 (τ,p),
        |T q * q.2.2.1| < 1/2 := by
      have h := (ht.mul (cs.tendsto (τ,p))).abs
      exact h.eventually_lt_const (by norm_num)
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    obtain ⟨s,hs⟩ := hb (ε/2) (half_pos hε)
    have hsml : ∀ᶠ q : unitInterval × LogSpace A in 𝓝 (τ,p),
        T q ^ 2 * (|s| + 1) < 1/2 :=
      ((ht.pow 2).mul_const (|s| + 1)).eventually_lt_const (by norm_num)
    have herr : ∀ᶠ q in 𝓝 (τ,p), T q * (3 + m 3) < ε/2 :=
      (ht.mul_const (3 + m 3)).eventually_lt_const (by simpa using half_pos hε)
    have hnear : ∀ᶠ q : unitInterval × LogSpace A in 𝓝 (τ,p), dist q.2 p < ε/2 :=
      (Metric.tendsto_nhds.mp (continuous_snd.tendsto (τ,p))) _ (half_pos hε)
    filter_upwards [hsmall, hsml, herr, hnear] with q hq hqs he hn
    change dist (magnify m f (T q) q.2) (magnify m f (τ : ℝ) p) < ε
    rw [show magnify m f (τ : ℝ) p = p by simp [magnify, hτ]]
    apply lt_of_le_of_lt (dist_triangle _ q.2 _)
    suffices dist (magnify m f (T q) q.2) q.2 < ε/2 by linarith
    rcases (q.1.property.1 : 0 ≤ T q).eq_or_lt with ht0 | htpos
    · change 0 = T q at ht0
      simp [magnify, ht0.symm, hε]
    change 0 < T q at htpos
    have htsq : 0 < T q ^ 2 := sq_pos_of_pos htpos
    have ht1 : T q ≤ 1 := q.1.property.2
    let v : LogSpace A := (q.2.1, q.2.2.1 / T q + offset (T q), q.2.2.2 / weight m (T q))
    have vheight : v.2.1 * T q ^ 2 = T q * q.2.2.1 + T q ^ 2 - 1 := by
      dsimp [v,offset]
      field_simp [htpos.ne']
      ring
    have hvneg : v.2.1 ≤ s := by
      apply (mul_le_mul_iff_left₀ htsq).mp
      have hlow := neg_abs_le s
      nlinarith only [vheight, (abs_lt.mp hq).2, hqs, mul_le_mul_of_nonneg_right hlow htsq.le]
    have hvabs : |v.2.1| ≤ 3 / T q ^ 2 := by
      rw [le_div_iff₀ htsq, ← abs_of_pos htsq, ← abs_mul, vheight]
      rw [abs_le]
      constructor <;> nlinarith [(abs_lt.mp hq).1, (abs_lt.mp hq).2,
        mul_nonneg htpos.le (sub_nonneg.mpr ht1)]
    have hw : 0 < weight m (T q) := weight_pos hm htpos
    have hS : T q * ((f v).2.1 - offset (T q)) - q.2.2.1 =
        T q * ((f v).2.1 - v.2.1) := by
      dsimp [v]
      field_simp [htpos.ne']
      ring
    have hA : weight m (T q) * (f v).2.2 - q.2.2.2 =
        weight m (T q) * ((f v).2.2 - v.2.2) := by
      rw [mul_sub]
      change _ = _ - weight m (T q) * (q.2.2.2 / weight m (T q))
      field_simp [hw.ne']
    change dist (magnify m f (T q) q.2) q.2 < ε/2
    rw [magnify, ite_eq_right htpos.ne', Prod.dist_eq, max_lt_iff, Prod.dist_eq, max_lt_iff]
    refine ⟨hs v hvneg, ?_, ?_⟩
    · change |T q * ((f v).2.1 - offset (T q)) - q.2.2.1| < _
      rw [hS, abs_mul, abs_of_pos htpos]
      nlinarith [mul_le_mul_of_nonneg_left (hr v) htpos.le,
        mul_le_mul_of_nonneg_left (hm 3) htpos.le]
    · change |weight m (T q) * (f v).2.2 - q.2.2.2| < _
      rw [hA,abs_mul,abs_of_pos hw]
      calc
        _ ≤ weight m (T q) * m (3 / T q ^ 2) :=
          mul_le_mul_of_nonneg_left (ha _ v hvabs) hw.le
        _ = T q * m 3 := div_mul_cancel₀ _ (zero_lt_one.trans_le (hm _)).ne'
        _ < ε/2 := by nlinarith
  · have hT : T (τ,p) ≠ 0 := hτ
    have hpos := lt_of_le_of_ne τ.property.1 (Ne.symm hτ)
    have hwT : weight m (T (τ,p)) ≠ 0 := (weight_pos hm hpos).ne'
    have co : ContinuousAt (fun q => offset (T q)) (τ,p) := by
      unfold offset
      fun_prop (disch := positivity)
    have cw : ContinuousAt (fun q => weight m (T q)) (τ,p) := by
      unfold weight
      fun_prop (disch := first | exact (zero_lt_one.trans_le (hm _)).ne' | positivity)
    let v (q : unitInterval × LogSpace A) : LogSpace A :=
      (q.2.1, q.2.2.1 / T q + offset (T q), q.2.2.2 / weight m (T q))
    have cv : ContinuousAt v (τ,p) :=
      continuous_snd.fst.continuousAt.prodMk (((cs.continuousAt.div cT.continuousAt hT).add co).prodMk
        (continuous_snd.snd.snd.continuousAt.div cw hwT))
    have cf := f.continuous.continuousAt.comp cv
    apply (cf.fst.prodMk ((cT.continuousAt.mul (cf.snd.fst.sub co)).prodMk
      (cw.mul cf.snd.snd))).congr_of_eventuallyEq
    filter_upwards [cT.continuousAt.eventually_ne hT] with q hq
    simp [magnify, T, hq, v] at *

/-- A meridional lift is isotopic to the identity when log-radius displacement
is bounded, angular displacement is bounded on strips, and the negative end
fixes the base. Both directions of the isotopy vary continuously. -/
theorem isotopy_of_end_control (f : LogSpace A ≃ₜ LogSpace A)
    (base : FixesBaseAtEnd f) (baseInv : FixesBaseAtEnd f.symm)
    (radial : ∀ p, |(f p).2.1 - p.2.1| ≤ 2)
    (angular : ∀ r, ∃ c, ∀ p : LogSpace A, |p.2.1| ≤ r →
      max |(f p).2.2 - p.2.2| |(f.symm p).2.2 - p.2.2| ≤ c) :
    ∃ H : unitInterval → LogSpace A ≃ₜ LogSpace A,
      Continuous (fun q : unitInterval × LogSpace A => H q.1 q.2) ∧
      Continuous (fun q : unitInterval × LogSpace A => (H q.1).symm q.2) ∧
      H 0 = Homeomorph.refl _ ∧ H 1 = f := by
  obtain ⟨m,hm,hb⟩ := continuousMajorant _ angular
  have hc := continuous_magnify hm f base radial fun r p hp =>
    (le_max_left _ _).trans (hb r p hp)
  have hi := continuous_magnify hm f.symm baseInv (fun p => by
    simpa only [f.apply_symm_apply, abs_sub_comm] using radial (f.symm p)) fun r p hp =>
      (le_max_right _ _).trans (hb r p hp)
  let H (t : unitInterval) : LogSpace A ≃ₜ LogSpace A := {
    toFun := magnify m f t
    invFun := magnify m f.symm t
    left_inv := inverse_magnify hm f t
    right_inv := inverse_magnify hm f.symm t
    continuous_toFun := hc.comp (continuous_const.prodMk continuous_id)
    continuous_invFun := hi.comp (continuous_const.prodMk continuous_id) }
  refine ⟨H,hc,hi,Homeomorph.ext (fun p => ?_), Homeomorph.ext (fun p => ?_)⟩
  · exact ite_eq_left rfl
  · change magnify m f (1 : ℝ) p = f p
    simp [magnify, weight, offset, (zero_lt_one.trans_le (hm 3)).ne']

end Submission.Obl.Piccirillo__matchProductTubesLocally
