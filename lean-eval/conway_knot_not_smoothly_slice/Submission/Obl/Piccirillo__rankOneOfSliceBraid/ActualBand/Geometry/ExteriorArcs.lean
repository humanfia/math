-- Adapted from this LOT tree, o011/x0328 at 573ba9e, Submission/Obl/Piccirillo__commonFusionOfSliceBraid/Geometry/ExteriorArcs.lean.
-- Adapted from o108/x0322 964a44b, Submission/Obl/Piccirillo__bandWordMotionOfSpatialBands/Geometry/ExteriorArcs.lean.
-- Adapted from this LOT tree, o030 at 508f422, Submission/Obl/Piccirillo__bandsOfPlanarRibbon/ExteriorArcs.lean.
import Submission.Obl.Piccirillo__inscribedPolygonRoundings.Sampling
import Submission.Lib.RelativeGraphBraiding.IndexedDisplacement

/-! A smooth exterior arc with its two prescribed endpoints can be replaced
by a polygonal arc in one ambient isotopy fixing the adjacent marked pieces.
The polygonal approximation uses an affine correction to match both endpoints. -/

namespace Submission.Obl.Piccirillo__rankOneOfSliceBraid.ExteriorArcs

open Set Metric Function LeanEval.KnotTheory
open Submission.Lib.KnotMotion Submission.Lib.PolygonMotion
open Submission.Obl.Piccirillo__inscribedPolygonRoundings
open scoped NNReal unitInterval
noncomputable section

/-- Any proper compact subarc of the knot parameter has an inverse chord bound.
The bound also applies arbitrarily close to its two endpoints. -/
theorem inverse_chord (J : Knot) {a b : ℝ} (order : a ≤ b) (proper : b < a+period) :
    ∃ D : ℝ≥0, ∀ s ∈ Icc a b, ∀ t ∈ Icc a b,
      dist s t ≤ D * dist (J.curve s) (J.curve t) := by
  let V (p : ℝ × ℝ) := meanVelocity J p.1 (p.2-p.1)
  have cV : Continuous V := (meanVelocity_continuous J).comp
    (f := fun p : ℝ × ℝ => (p.1,p.2-p.1)) (continuous_fst.prodMk (continuous_snd.sub continuous_fst))
  let A := Icc a b ×ˢ Icc a b
  have compact : IsCompact A := isCompact_Icc.prod isCompact_Icc
  have start : a ∈ Icc a b := ⟨le_rfl,order⟩
  obtain ⟨p,hp,hmin⟩ := compact.exists_isMinOn ⟨(a,a),start,start⟩ cV.norm.continuousOn
  have pos : 0 < ‖V p‖ := by
    apply norm_pos_iff.mpr
    by_cases eq : p.2=p.1
    · simpa [V,eq,meanVelocity_zero] using J.immersion p.1
    · intro zero
      have sec := meanVelocity_secant J p.1 (p.2-p.1)
      rw [show p.1+(p.2-p.1)=p.2 by ring,show meanVelocity J p.1 (p.2-p.1)=0 from zero,smul_zero] at sec
      have hi := injOn_shift period_pos (show Periodic J.curve period from J.periodic) J.injOn a
      exact eq (hi ⟨hp.2.1,hp.2.2.trans_lt proper⟩ ⟨hp.1.1,hp.1.2.trans_lt proper⟩
        (sub_eq_zero.mp sec.symm))
  refine ⟨⟨‖V p‖⁻¹,inv_nonneg.mpr pos.le⟩,?_⟩
  intro s hs t ht
  change dist s t ≤ ‖V p‖⁻¹ * dist (J.curve s) (J.curve t)
  rw [inv_mul_eq_div,le_div_iff₀ pos]
  have hh := congrArg norm (meanVelocity_secant J s (t-s))
  rw [norm_smul,Real.norm_eq_abs,show s+(t-s)=t by ring] at hh
  rw [dist_comm s t,Real.dist_eq,dist_comm (J.curve s),dist_eq_norm,← hh]
  exact mul_le_mul_of_nonneg_left (hmin (a := (s,t)) ⟨hs,ht⟩) (abs_nonneg _)

/-- Quantitative separation from an obstacle which is allowed to meet the arc
at either endpoint. This is linear clearance at the attaching corners. -/
def Clearance (J : Knot) (a b : ℝ) (S : Set R3) : Prop :=
  ∃ C : ℝ≥0, ∀ t ∈ Icc a b, ∀ z ∈ S, min (t-a) (b-t) ≤ C * dist (J.curve t) z

/-- Construct a polygonal correction with prescribed bounds both on the arc
and across each contact with the fixed set. The constants can be chosen before
the polygon. -/
theorem controlled_arc (J : Knot) {a b : ℝ} (hab : a < b) (proper : b < a+period)
    (S : Set R3) (clear : Clearance J a b S) (η c : ℝ≥0) (hη : 0 < η) (hc : 0 < c) :
    ∃ (P : PLKnot) (offset slope : R3),
      let q (t : ℝ) := parameter P t - (offset + (t-a) • slope)
      let w := q-J.curve
      q a = J.curve a ∧ q b = J.curve b ∧ LipschitzWith η w ∧
      (∀ s ∈ Icc a b, ∀ t ∈ Icc a b, dist (w s) (w t) ≤ c*dist (J.curve s) (J.curve t)) ∧
      ∀ t ∈ Icc a b, ∀ z ∈ S, ‖w t‖ ≤ c*dist (J.curve t) z := by
  obtain ⟨C,sep⟩ := clear
  obtain ⟨D,chord⟩ := inverse_chord J hab.le proper
  let m : ℝ := (C:ℝ) + D + 1
  have hm : 0 < m := by dsimp [m]; positivity
  let k : ℝ≥0 := ⟨min (η:ℝ) c / (2*m),div_nonneg (le_min η.2 c.2) (by positivity)⟩
  have hk : 0 < k := div_pos (lt_min (show 0 < (η:ℝ) from hη) (show 0 < (c:ℝ) from hc)) (mul_pos two_pos hm)
  have scale : ((k+k:ℝ≥0):ℝ)*m = min (η:ℝ) c := by
    change (min (η:ℝ) c/(2*m)+min (η:ℝ) c/(2*m))*m = _
    field_simp
    ring
  have budget {R : ℝ} (hR : R ≤ m) : ((k+k:ℝ≥0):ℝ)*R ≤ min (η:ℝ) c :=
    (mul_le_mul_of_nonneg_left hR (k+k).2).trans_eq scale
  have smallη : k+k ≤ η := by
    have h := (budget (R := 1) (by dsimp [m]; linarith [C.2,D.2])).trans (min_le_left ..)
    change ((k+k:ℝ≥0):ℝ) ≤ (η:ℝ)
    simpa only [mul_one] using h
  obtain ⟨P,hP⟩ := inscribed_lipschitz J k hk
  let e := parameter P - J.curve
  let slope := (b-a)⁻¹ • (e b - e a)
  let corr (t : ℝ) := e a+(t-a) • slope
  let w := e-corr
  have gap : 0 < b-a := sub_pos.mpr hab
  have slope_bound : ‖slope‖ ≤ k := by
    rw [show ‖slope‖ = (b-a)⁻¹*dist (e b) (e a) by
      rw [dist_eq_norm,norm_smul,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr gap.le)]]
    rw [inv_mul_eq_div,div_le_iff₀ gap]
    simpa only [Real.dist_eq,abs_of_pos gap] using hP.dist_le_mul b a
  have lipCorr : LipschitzWith k corr := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [show dist (corr x) (corr y) = ‖(x-a) • slope-(y-a) • slope‖ from dist_add_left .. |>.trans (dist_eq_norm ..),
      ← sub_smul,norm_smul,Real.norm_eq_abs,← Real.dist_eq,dist_sub_right,mul_comm]
    exact mul_le_mul_of_nonneg_right slope_bound dist_nonneg
  have lip : LipschitzWith (k+k) w := hP.sub lipCorr
  have wa : w a = 0 := by simp [w,corr]
  have wb : w b = 0 := by simp [w,corr,slope,smul_smul,mul_inv_cancel₀ gap.ne']
  have normw (t : ℝ) (ht : t ∈ Icc a b) : ‖w t‖ ≤ ((k+k:ℝ≥0):ℝ) * min (t-a) (b-t) := by
    rcases le_total (t-a) (b-t) with h | h
    · rw [min_eq_left h]
      simpa only [wa,dist_zero_right,Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr ht.1)] using lip.dist_le_mul t a
    · rw [min_eq_right h]
      simpa only [wb,dist_zero_left,Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr ht.2)] using lip.dist_le_mul b t
  let q (t : ℝ) := parameter P t - corr t
  have diff (t : ℝ) : q t-J.curve t = w t := by change _ = parameter P t-J.curve t-corr t; dsimp [q]; abel
  have ew : q-J.curve = w := funext diff
  refine ⟨P,e a,slope,sub_eq_zero.mp ((diff a).trans wa),sub_eq_zero.mp ((diff b).trans wb),?_,?_,?_⟩
  · exact ew ▸ lip.weaken smallη
  · intro s hs t ht
    change dist ((q-J.curve) s) ((q-J.curve) t) ≤ _
    rw [ew]
    exact (lip.dist_le_mul s t).trans <| calc
      _ ≤ ((k+k:ℝ≥0):ℝ)*(D*dist (J.curve s) (J.curve t)) :=
        mul_le_mul_of_nonneg_left (chord s hs t ht) (k+k).2
      _ ≤ _ := by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right ((budget (by dsimp [m]; linarith [C.2])).trans (min_le_right ..)) dist_nonneg
  · intro t ht z hz
    change ‖(q-J.curve) t‖ ≤ _
    rw [ew]
    calc
      _ ≤ ((k+k:ℝ≥0):ℝ)*min (t-a) (b-t) := normw _ ht
      _ ≤ ((k+k:ℝ≥0):ℝ)*(C*dist (J.curve t) z) :=
        mul_le_mul_of_nonneg_left (sep t ht z hz) (k+k).2
      _ ≤ _ := by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right ((budget (by dsimp [m]; linarith [D.2])).trans (min_le_right ..)) dist_nonneg

/-- The corrected piecewise affine path matches both endpoints exactly and can
be arbitrarily close to the original in Lipschitz norm. All of the prescribed
obstacle stays fixed throughout the ambient isotopy. -/
theorem polygonalize (J : Knot) {a b : ℝ} (hab : a < b) (proper : b < a+period)
    (S : Set R3) (clear : Clearance J a b S) (η : ℝ≥0) (hη : 0 < η) :
    ∃ (P : PLKnot) (offset slope : R3) (H : TopAmbientIsotopy),
      let q (t : ℝ) := parameter P t - (offset + (t-a) • slope)
      q a = J.curve a ∧ q b = J.curve b ∧ LipschitzWith η (q-J.curve) ∧
      (∀ u : unitInterval, EqOn (H.H u) id S) ∧
      ∀ u : unitInterval, ∀ t ∈ Icc a b, H.H u (J.curve t) = J.curve t + (u:ℝ) • (q t-J.curve t) := by
  let L := lipschitzExtensionConstant R3
  let c : ℝ≥0 := (2*(L+1))⁻¹
  have small : L*c ≤ (1/2 : ℝ≥0) := by
    rw [show L*c = L/(2*(L+1)) from (div_eq_mul_inv ..).symm,div_le_iff₀ (by positivity)]
    ring_nf
    simp
  obtain ⟨P,A,v,left,right,lip,within,cross⟩ := controlled_arc J hab proper S clear η c hη
    (inv_pos.mpr (by positivity))
  let w (t : ℝ) := parameter P t - (A+(t-a) • v) - J.curve t
  let f : (↥(Icc a b) ⊕ ↥S) → R3 := Sum.elim (fun t => J.curve t) Subtype.val
  let g : (↥(Icc a b) ⊕ ↥S) → R3 := Sum.elim (fun t => w t) (fun _ => 0)
  have bound : ∀ x y, dist (g x) (g y) ≤ c*dist (f x) (f y) := by
    rintro (s|x) (t|y)
    · exact within s s.2 t t.2
    · change dist (w s) 0 ≤ _; rw [dist_zero_right]; exact cross _ s.2 _ y.2
    · change dist 0 (w t) ≤ c*dist x.val (J.curve t)
      rw [dist_zero_left,dist_comm x.val]; exact cross _ t.2 _ x.2
    · change dist (0:R3) 0 ≤ _; rw [dist_self]; positivity
  obtain ⟨H,hH⟩ := Submission.Lib.RelativeGraphBraiding.motion_of_displacement_bound f g c small bound
  refine ⟨P,A,v,H,left,right,lip,?_,fun u t ht => hH u (.inl ⟨t,ht⟩)⟩
  intro u z hz
  simpa only [f,g,Sum.elim_inr,smul_zero,add_zero,id_eq] using hH u (.inr ⟨z,hz⟩)

end
end Submission.Obl.Piccirillo__rankOneOfSliceBraid.ExteriorArcs
