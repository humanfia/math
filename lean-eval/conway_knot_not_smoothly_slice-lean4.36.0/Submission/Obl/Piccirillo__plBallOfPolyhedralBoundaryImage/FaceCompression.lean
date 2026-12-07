-- Adapted from o088, Piccirillo__plApproximationOnOpenSet/FaceCompression.lean.
import Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage.AffineCutoff
import Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage.LocalCovers
import Submission.Obl.Piccirillo__piecewiseAffineCoordinatesForSmoothGerm.Displacement

open LeanEval.KnotTheory Set Filter Topology Metric
open scoped NNReal
open Submission.Obl.Piccirillo__collarTriangulatedRegion (Formulas)

namespace Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage

/-- Compress compact convex fibers into an arbitrary neighborhood of their bottom.
The height may be piecewise affine, so the bottom may consist of several faces.
The ambient change has finite affine formulas and compact support in the prescribed
open neighborhood of the positive-height part. -/
theorem compress_face_neighborhood {C U O : Set R3} (hc : IsCompact C) (hv : Convex ℝ C)
    (ho : IsOpen U) (hO : IsOpen O) (T : R3 → ℝ) {k : ℝ≥0}
    (hLip : LipschitzWith k T) (hPL : Formulas T) (d : R3)
    (hshift : ∀ x r, T (x + r • d) = T x + r)
    (hlevel : ∀ x ∈ C, T x ∈ Icc 0 1) (hfoot : ∀ x ∈ C, x - (T x) • d ∈ C)
    (hbase : ∀ x ∈ C, T x = 0 → x ∈ O) (hpos : ∀ x ∈ C, 0 < T x → x ∈ U) :
    ∃ (u : R3 ≃ₜ R3) (K : Set R3), IsCompact K ∧ K ⊆ U ∧ EqOn u id Kᶜ ∧
      Formulas u ∧ MapsTo u C (C ∩ O) := by
  classical
  by_cases hn : (C \ O).Nonempty
  swap
  · exact ⟨Homeomorph.refl _,∅,isCompact_empty,empty_subset _,fun _ _ => rfl,Formulas.id,
      fun x hx => ⟨hx,by_contra fun hm => hn ⟨x,hx,hm⟩⟩⟩
  obtain ⟨z,hz,hmin⟩ := (hc.diff hO).exists_isMinOn hn hLip.continuous.continuousOn
  have hz0 : 0 < T z := lt_of_le_of_ne (hlevel z hz.1).1 (fun h => hz.2 (hbase z hz.1 h.symm))
  let s := T z / 3
  have hs : 0 < s := by dsimp [s]; positivity
  let cap := C ∩ {x | s ≤ T x}
  have hcap : IsCompact cap := hc.inter_right (isClosed_le continuous_const hLip.continuous)
  obtain ⟨β,l,K,hβLip,hβF,hK,hKU,hβ₀,hβ₁,hβout⟩ :=
    exists_affine_cutoff hcap ho (fun x hx => hpos x hx.1 (hs.trans_le hx.2))
  let a (x : R3) := min (max 0 (T x-s)) (β x)
  have ha : Formulas a := ((Formulas.const 0).max (hPL.sub (Formulas.const s))).min hβF
  have haL := (((hLip.sub (LipschitzWith.const s)).const_max 0).min hβLip)
  let D := (ContinuousLinearMap.id ℝ ℝ).smulRight (-d)
  let w (x : R3) := D (a x)
  have hw : Formulas w := (Formulas.affine D.toLinearMap.toAffineMap).comp ha
  obtain ⟨M,hM⟩ : ∃ M, LipschitzWith M w := ⟨_,D.lipschitzWith.comp haL⟩
  let ε : ℝ≥0 := (2*(M+1))⁻¹
  have hε : 0 < (ε : ℝ) := by dsimp [ε]; positivity
  have hε₁ : (ε : ℝ) < 1 := by
    dsimp [ε]
    rw [inv_lt_one₀ (by positivity)]
    linarith [M.coe_nonneg]
  have hsmall : LipschitzWith (1/2 : ℝ≥0) (fun x => (ε : ℝ) • w x) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [dist_smul₀,Real.norm_of_nonneg hε.le]
    apply (mul_le_mul_of_nonneg_left (hM.dist_le_mul x y) hε.le).trans
    rw [← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ dist_nonneg
    dsimp [ε]
    rw [inv_mul_eq_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  obtain ⟨v,he⟩ := Piccirillo__piecewiseAffineCoordinatesForSmoothGerm.homeomorph_of_displacement _ hsmall
  have vPL : Formulas v := by
    rw [show ⇑v = _ from funext he]
    exact Formulas.id.add (hw.smul (ε : ℝ))
  have vform (x : R3) : v x = x + (-((ε : ℝ)*a x)) • d := by
    rw [he]
    simp [w,D,smul_smul]
  have hfix (x : R3) (hx : x ∉ K) : v x = x := by
    rw [vform]
    have hb : β x = 0 := hβout hx
    simp [a,hb]
  have haval (x : R3) (hx : x ∈ C) : a x = max 0 (T x-s) := by
    apply min_eq_left
    by_cases h : s ≤ T x
    · exact (max_le zero_le_one (by linarith [(hlevel x hx).2])).trans (hβ₁ x ⟨hx,h⟩)
    · rw [max_eq_left (sub_nonpos.mpr (le_of_not_ge h))]
      exact hβ₀ x
  have vmem (x : R3) (hx : x ∈ C) : v x ∈ C := by
    rw [vform,haval x hx]
    by_cases h : s ≤ T x
    swap
    · simpa [max_eq_left (sub_nonpos.mpr (le_of_not_ge h))] using hx
    rw [max_eq_right (sub_nonneg.mpr h)]
    have ht := hs.trans_le h
    let p := (ε : ℝ)*(T x-s) / T x
    have hp : p ∈ Icc (0 : ℝ) 1 := by
      refine ⟨div_nonneg (mul_nonneg hε.le (sub_nonneg.mpr h)) ht.le,(div_le_one ht).mpr ?_⟩
      exact (mul_le_of_le_one_left (sub_nonneg.mpr h) hε₁.le).trans (sub_le_self _ hs.le)
    have hm := hv.add_smul_sub_mem hx (hfoot x hx) hp
    simpa only [sub_sub_cancel_left,smul_neg,smul_smul,p,div_mul_cancel₀ _ ht.ne',neg_smul] using hm
  let q := 1 - (ε : ℝ)
  have hq : 0 < q := sub_pos.mpr hε₁
  have hq₁ : q < 1 := sub_lt_self _ hε
  have decay (x : R3) (hx : x ∈ C) : max 0 (T (v x)-s) = q * max 0 (T x-s) := by
    rw [vform,hshift,haval x hx]
    by_cases hm : s ≤ T x
    · rw [max_eq_right (sub_nonneg.mpr hm)]
      have e : T x + -((ε:ℝ)*(T x-s)) - s = q*(T x-s) := by dsimp [q]; ring
      rw [e,max_eq_right (mul_nonneg hq.le (sub_nonneg.mpr hm))]
    · simp [max_eq_left (sub_nonpos.mpr (le_of_not_ge hm))]
  have hi (n : ℕ) : Formulas (v^n) ∧ EqOn (v^n : R3 ≃ₜ R3) id Kᶜ ∧
      ∀ x ∈ C, (v^n) x ∈ C ∧ max 0 (T ((v^n) x)-s) = q^n * max 0 (T x-s) := by
    induction n with
    | zero => exact ⟨by rw [pow_zero]; exact Formulas.id,by simp [EqOn],by simp⟩
    | succ n ih =>
      rw [pow_succ']
      refine ⟨vPL.comp ih.1,fun x hx => ?_,fun x hx => ?_⟩
      · change v ((v^n) x) = x
        rw [show (v^n) x = x from ih.2.1 hx,hfix x hx]
      · change v ((v^n) x) ∈ C ∧ _
        refine ⟨vmem _ (ih.2.2 x hx).1,?_⟩
        rw [Homeomorph.mul_apply,decay _ (ih.2.2 x hx).1,(ih.2.2 x hx).2,pow_succ',mul_assoc]
  obtain ⟨n,hnpow⟩ := exists_pow_lt_of_lt_one hs hq₁
  refine ⟨v^n,K,hK,hKU,(hi n).2.1,(hi n).1,fun x hx => ⟨(hi n).2.2 x hx |>.1,?_⟩⟩
  by_contra hbad
  have hl := hmin (show (v^n) x ∈ C \ O from ⟨((hi n).2.2 x hx).1,hbad⟩)
  have hupper : max 0 (T ((v^n) x)-s) < s := by
    rw [((hi n).2.2 x hx).2]
    exact (mul_le_of_le_one_right (pow_nonneg hq.le _) (max_le zero_le_one
      ((sub_le_self _ hs.le).trans (hlevel x hx).2))).trans_lt hnpow
  change T z ≤ T ((v^n) x) at hl
  have ht := (le_max_right 0 (T ((v^n) x)-s)).trans_lt hupper
  dsimp [s] at ht
  linarith

end Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage
