import Submission.Obl.Piccirillo__crossSaddleWithRibbonImmersion.Feet
import Submission.Obl.Piccirillo__crossSaddleWithRibbonImmersion.ClearCollars

namespace Submission.Obl.Piccirillo__crossSaddleWithRibbonImmersion

open Submission.Lib.RibbonSurface LeanEval.KnotTheory Set Metric Function Filter
open scoped ContDiff Topology

/-- Two neighborhoods of opposite ends of a closed interval contain a
uniform positive length of both ends. -/
theorem end_intervals {O : Set ℝ} (oO : IsOpen O) {a : ℝ} (ha : 0 < a)
    (hp : a ∈ O) (hn : -a ∈ O) :
    ∃ b ∈ Ioo (0:ℝ) a, ∀ v ∈ Icc (-a) a, b ≤ |v| → v ∈ O := by
  obtain ⟨P,pP,hP⟩ := Metric.mem_nhds_iff.mp (oO.mem_nhds hp)
  obtain ⟨N,pN,hN⟩ := Metric.mem_nhds_iff.mp (oO.mem_nhds hn)
  obtain ⟨b,low,top⟩ := exists_between (max_lt (max_lt ha (by linarith : a-P<a)) (by linarith : a-N<a))
  obtain ⟨⟨pos,left⟩,right⟩ := (max_lt_iff.mp low).imp_left max_lt_iff.mp
  refine ⟨b,⟨pos,top⟩,?_⟩
  intro v hv hvb
  rcases le_total 0 v with h|h
  · rw [abs_of_nonneg h] at hvb
    apply hP
    rw [mem_ball,Real.dist_eq,abs_lt]
    constructor <;> linarith [hv.2]
  · rw [abs_of_nonpos h] at hvb
    apply hN
    rw [mem_ball,Real.dist_eq,abs_lt]
    constructor <;> linarith [hv.1]

namespace SaddleBox

variable {D : Set Plane} {F : Plane → R3 × ℝ} {p : Plane} (B : SaddleBox D F p)

def endSegments (a b : ℝ) : Set Plane :=
  (fun v : ℝ => B.bandPoint (v,0)) '' {v ∈ Icc (-a) a | b ≤ |v|}

theorem compact_ends (a b : ℝ) : IsCompact (B.endSegments a b) :=
  (isCompact_Icc.inter_right (isClosed_le continuous_const continuous_abs)).image
    (B.smooth_bandPoint.continuous.comp (continuous_id.prodMk continuous_const))

theorem only_feet_above {a v : ℝ} (ha : 0 < a) (fits : a < B.size) (hv : v ∈ Icc (-a) a)
    (above : B.bandPoint (v,0) ∈ upperRegion D F ((F p).2+a^2)) : |v| = a := by
  have ht := above.2
  rw [B.band_height (ball_subset_closedBall (B.core_mem_ball fits (abs_le.mpr hv)))] at ht
  have sq : v^2 = a^2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hv.2) (show 0 ≤ a+v by linarith [hv.1])]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp sq with e|e <;> simp [e,abs_of_pos ha]

theorem clean_end_segments {a : ℝ} (ha : 0 < a) (cD : IsCompact D)
    (sF : ContDiff ℝ ∞ F) {f : Plane → R3} (old : B.CleanFeet a f) :
    ∃ b ∈ Ioo (0:ℝ) a, ∀ x ∈ upperRegion D F ((F p).2+a^2),
      ∀ y ∈ B.endSegments a b, f x = (F y).1 → x = y := by
  let P (v : ℝ) := B.bandPoint (v,0)
  let E : Set Plane := {P a,P (-a)}
  have plus : |a| = a := abs_of_pos ha
  have minus : |-a| = a := by simp [plus]
  have member {y : Plane} (hy : y ∈ E) : ∃ v, |v|=a ∧ P v = y := by
    rcases hy with hy|hy
    · exact ⟨a,plus,hy.symm⟩
    · exact ⟨-a,minus,(show y = P (-a) from hy).symm⟩
  obtain ⟨U,oU,eu,_,τ,pτ,clears⟩ := clear_attaching_collars (upper_compact cD sF _) ((finite_singleton _).insert _).isCompact
    old.ribbon sF.fst.continuous isOpen_univ (C := E) (by
      intro y hy _
      obtain ⟨v,hv,rfl⟩ := member hy
      exact old.germs v hv) (fun _ _ _ => mem_univ _) (by
        intro x hx y hy he
        obtain ⟨v,hv,rfl⟩ := member hy
        exact (old.single v hv x hx ((old.germs v hv).self_of_nhds.trans he.symm)).symm)
  obtain ⟨_,single⟩ := clears id (fun _ => by simpa using pτ) (fun _ _ => rfl)
  have cont : Continuous P := B.smooth_bandPoint.continuous.comp (continuous_id.prodMk continuous_const)
  obtain ⟨b,hb,ends⟩ := end_intervals (oU.preimage cont) ha (eu (by simp [E])) (eu (by simp [E]))
  refine ⟨b,hb,?_⟩
  rintro x hx _ ⟨v,⟨hv,out⟩,rfl⟩ he
  exact single x hx _ (ends v hv out) he

theorem end_germs {a b : ℝ} (ha : 0 < a) (fits : a < B.size) {f : Plane → R3}
    (old : B.CleanFeet a f) : ∀ y ∈ B.endSegments a b, y ∈ upperRegion D F ((F p).2+a^2) →
      f =ᶠ[𝓝 y] Prod.fst ∘ F := by
  rintro _ ⟨v,⟨hv,_⟩,rfl⟩ hk
  exact old.germs v (B.only_feet_above ha fits hv hk)

theorem central_avoids_level {a b : ℝ} (ha : 0 < a) (hb : b < a) (fits : a < B.size)
    (room : a^2 < B.patch.radius) {f : Plane → R3} (old : B.CleanFeet a f)
    (boundary : frontier (upperRegion D F ((F p).2+a^2)) ⊆ levelMark D F ((F p).2+a^2)) :
    Disjoint ((fun v : ℝ => (F (B.bandPoint (v,0))).1) '' Icc (-b) b)
      (f '' (frontier (upperRegion D F ((F p).2+a^2)) ∪
        upperRegion D F ((F p).2+a^2) ∩ B.endSegments a b)) := by
  apply Set.disjoint_left.mpr
  rintro _ ⟨v,hv,rfl⟩ ⟨x,hx,eq⟩
  have xm : x ∈ levelMark D F ((F p).2+a^2) := by
    rcases hx with front|⟨hk,w,⟨hw,_⟩,rfl⟩
    · exact boundary front
    · exact B.foot_mark fits (B.only_feet_above ha fits hw hk)
  have vb : |v| ≤ b := abs_le.mpr hv
  have va := vb.trans_lt hb
  have q : v^2 < a^2 := by
    rw [← sq_abs v]
    nlinarith [sq_nonneg (a-|v|),mul_pos (sub_pos.mpr va) (show 0 < a+|v| by positivity)]
  have m := ball_subset_closedBall (B.core_mem_ball fits va.le)
  have h := B.band_height m
  simp only [ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,sub_zero] at h
  have near : |(F x).2 - (F (B.bandPoint (v,0))).2| < B.patch.radius := by
    rw [xm.2,h,abs_lt]
    constructor <;> nlinarith [sq_nonneg v,B.patch.pos]
  have e := B.patch.single _ (B.inPatch (B.band_inside m)) x xm.1 near (eq.symm.trans (old.mark xm))
  rw [← e] at xm
  have hh := xm.2
  rw [h] at hh
  linarith

end SaddleBox
end Submission.Obl.Piccirillo__crossSaddleWithRibbonImmersion
