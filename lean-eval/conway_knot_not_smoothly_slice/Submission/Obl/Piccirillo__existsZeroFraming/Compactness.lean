import Submission.Obl.Piccirillo__existsZeroFraming.Interpolation

namespace Submission.Obl.Piccirillo__existsZeroFraming

open LeanEval.KnotTheory Submission.Lib.KnotTrace
open Submission.Obl.Piccirillo__inscribedPolygonRoundings
open Set Filter Function Quaternion
open scoped Topology ContDiff Real

noncomputable section

theorem Strip.slice {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {F : Plane → E}
    (h : Strip F) {s : ℝ} (hs : s ∈ Icc 0 π) : ContDiff ℝ ∞ (fun t => F (s,t)) :=
  contDiff_iff_contDiffAt.mpr fun t => (h.smooth _ hs t).comp t (f := fun u => (s,u)) (by fun_prop)

theorem star_smooth : ContDiff ℝ ∞ (star : ℍ → ℍ) := by
  let f : ℍ →ₗ[ℝ] ℍ := { toFun := star, map_add' := star_add, map_smul' := Quaternion.star_smul }
  exact f.toContinuousLinearMap.contDiff

def box : Set BoxSpace := Icc 0 1 ×ˢ (Icc 0 π ×ˢ Icc 0 period)

theorem box_compact : IsCompact box := isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)

namespace ChordLifts

variable {J : Knot} (L : ChordLifts J)

theorem axis_smooth : ContDiff ℝ ∞ L.axis :=
  (L.upper_strip.slice ⟨le_rfl,Real.pi_pos.le⟩).mul
    (star_smooth.comp (L.lower_strip.slice ⟨le_rfl,Real.pi_pos.le⟩))

theorem normal_smooth : ContDiff ℝ ∞ L.normal :=
  ((secDir_strip J (e := 1) (by norm_num)).slice ⟨le_rfl,Real.pi_pos.le⟩).mul L.axis_smooth

theorem axis_periodic : Periodic L.axis period := fun t => by
  simp only [axis,L.upper_strip.shift,L.lower_strip.shift]

theorem normal_periodic : Periodic L.normal period := fun t => by
  simp only [normal,L.axis_periodic t,(secDir_strip J (e := 1) (by norm_num)).shift]

theorem transverse (t u v w : ℝ)
    (he : u • deriv J.curve t + v • (-vecOf (L.normal t)) + w • vecOf (L.axis t) = 0) :
    u = 0 ∧ v = 0 ∧ w = 0 := by
  have h := congrArg quatOf he
  have ef := L.endFrame t
  have hk : quatOf (vecOf (L.axis t)) = L.axis t := quat_vec ef.axis_pure
  have hN : quatOf (vecOf (L.normal t)) = L.normal t := quat_vec ef.normal_pure
  simp only [map_add, map_smul, map_neg, map_zero, hk,hN] at h
  have hn := norm_ne_zero_iff.mpr (quat_ne_zero (J.immersion t))
  have et : quatOf (deriv J.curve t) = ‖quatOf (deriv J.curve t)‖ • secDir J 1 (0,t) := by
    simp [secDir,unitQ,chord_start,smul_smul,hn]
  rw [et,smul_smul,smul_neg,← neg_smul] at h
  obtain ⟨hu,hv,hw⟩ := ef.independent (u := u * ‖quatOf (deriv J.curve t)‖) (v := -v) (w := w) h
  exact ⟨(mul_eq_zero.mp hu).resolve_right hn,neg_eq_zero.mp hv,hw⟩

theorem field_periodic (B : ℍ) (h s : ℝ) :
    Periodic (fun t => L.field B (h,s,t)) period := by
  intro t
  simp only [field,scaleAt,amplitude,liftAt,mix,bubble,spin,L.upper_strip.shift,L.lower_strip.shift,
    (chord_strip J _).shift,(secDir_strip J (e := 1) (by norm_num)).shift]

theorem field_continuousAt (B : ℍ) (z : BoxSpace) (hs : z.2.1 ∈ Icc 0 π) :
    ContinuousAt (L.field B) z := by
  have hq : ContinuousAt (L.liftAt B) z := (mix_smooth L.upper_strip L.lower_strip z hs).continuousAt.add
    (bubble_smooth.continuous.continuousAt.smul continuousAt_const)
  have hc {f : Plane → ℍ} (hf : Strip f) (e : ℝ) (hn : f z.2 ≠ 0) :
      ContinuousAt (fun x : BoxSpace => amplitude f J e x.2) z := by
    have h₁ := ((chord_strip J e).smooth _ hs z.2.2).continuousAt
    have h₂ := (hf.smooth _ hs z.2.2).continuousAt
    exact (h₁.norm.div (continuous_normSq.continuousAt.comp h₂) (normSq_ne_zero.mpr hn)).comp
      (f := fun x : BoxSpace => x.2) continuousAt_snd
  have hd := (secDir_strip J (e := 1) (by norm_num)).slice (s := π) ⟨Real.pi_pos.le,le_rfl⟩
  have hc' : ContinuousAt L.scaleAt z := (continuousAt_fst.mul (hc L.upper_strip 1 (L.upper _ hs _).1)).add
    ((continuousAt_const.sub continuousAt_fst).mul (hc L.lower_strip (-1) (L.lower _ hs _).1))
  exact hc'.smul ((hq.mul (hd.continuous.continuousAt.comp (f := fun z : BoxSpace => z.2.2)
    (by fun_prop))).mul (star_smooth.continuous.continuousAt.comp hq))

def displaced (B : ℍ) (ε : ℝ) (z : BoxSpace) := z.2.1 • L.field B z + ε • L.normal z.2.2

theorem displaced_continuous (B : ℍ) (ε : ℝ) : ContinuousOn (L.displaced B ε) box := by
  intro z hz
  apply ContinuousAt.continuousWithinAt
  exact ((continuousAt_fst.comp (f := fun x : BoxSpace => x.2) continuousAt_snd).smul
    (L.field_continuousAt B z hz.2.1)).add ((continuousAt_const (y := ε)).smul
    (L.normal_smooth.continuous.continuousAt.comp (f := fun x : BoxSpace => x.2.2) (by fun_prop)))

theorem displaced_pure (B : ℍ) (ε : ℝ) (z : BoxSpace) : (L.displaced B ε z).re = 0 := by
  simp [displaced,L.field_pure,show (L.normal z.2.2).re = 0 from (L.endFrame _).normal_pure]

/-- At zero separation the entire arc of limiting directions avoids the
outward normal ray. Compactness makes the displacement uniform. -/
theorem displacement_radius (B : ℍ)
    (hB : ∀ z : BoxSpace, z.1 ∈ Icc 0 1 → z.2.1 ∈ Icc 0 π → L.liftAt B z ≠ 0) :
    ∃ δ > 0, ∀ ε ∈ Ioo 0 δ, ∀ z ∈ box, L.displaced B ε z ≠ 0 := by
  let K := Icc (0:ℝ) 1 ×ˢ box
  let A (x : ℝ × (ℝ × BoxSpace)) :=
    x.2.1 • L.field B x.2.2 + (1-x.2.1) • L.normal x.2.2.2.2
  let H (x : ℝ × (ℝ × BoxSpace)) := (1-x.2.1)*x.2.2.2.1-x.2.1*x.1
  have good : ∀ᶠ ε : ℝ in 𝓝 0, ∀ p ∈ K, A (ε,p) ≠ 0 ∨ H (ε,p) ≠ 0 := by
    apply (isCompact_Icc.prod box_compact).eventually_forall_of_forall_eventually
    rintro ⟨r,z⟩ ⟨hr,hz⟩
    have hA : ContinuousAt A (0,r,z) := by
      have hF := (L.field_continuousAt B z hz.2.1).comp (x := (0,r,z))
        (f := fun x : ℝ × (ℝ × BoxSpace) => x.2.2) (by fun_prop)
      have hN := L.normal_smooth.continuous.continuousAt.comp (x := (0,r,z))
        (f := fun x : ℝ × (ℝ × BoxSpace) => x.2.2.2.2) (by fun_prop)
      have hr' : ContinuousAt (fun x : ℝ × (ℝ × BoxSpace) => x.2.1) (0,r,z) := by fun_prop
      exact (hr'.smul hF).add ((continuousAt_const.sub hr').smul hN)
    have hH : ContinuousAt H (0,r,z) := by dsimp [H]; fun_prop
    by_cases hh : H (0,r,z) = 0
    · have ha : A (0,r,z) ≠ 0 := by
        change r • L.field B z + (1-r) • L.normal z.2.2 ≠ 0
        have eh : (1-r)*z.2.1 = 0 := by simpa [H] using hh
        rcases mul_eq_zero.mp eh with he | he
        · have hr1 : r = 1 := by linarith
          simpa [hr1] using L.field_ne hz.1 hz.2.1 (hB z hz.1 hz.2.1)
        · obtain ⟨h,s,t⟩ := z
          change s = 0 at he
          subst s
          exact L.field_seam hz.1 hr.1 (sub_nonneg.mpr hr.2) (by linarith) B t
      exact (hA.eventually_ne ha).mono fun _ h => Or.inl h
    · exact (hH.eventually_ne hh).mono fun _ h => Or.inr h
  obtain ⟨δ,hδ,hgood⟩ := Metric.mem_nhds_iff.mp good
  refine ⟨δ,hδ,?_⟩
  intro ε hε z hz e
  have hs := hz.2.1.1
  have hp : 0 < z.2.1 + ε := add_pos_of_nonneg_of_pos hs hε.1
  let r := z.2.1 / (z.2.1 + ε)
  have hr : r ∈ Icc 0 1 := ⟨div_nonneg hs hp.le,(div_le_one hp).mpr (by linarith [hε.1])⟩
  have hr' : 1-r = ε / (z.2.1 + ε) := by dsimp [r]; field_simp; ring
  have h := hgood (show ε ∈ Metric.ball (0:ℝ) δ by simpa [Real.dist_eq,abs_of_pos hε.1] using hε.2)
    (r,z) ⟨hr,hz⟩
  rcases h with ha | hb
  · apply ha
    change r • L.field B z + (1-r) • L.normal z.2.2 = 0
    rw [hr',show r = (z.2.1+ε)⁻¹*z.2.1 by dsimp [r]; ring,
      show ε/(z.2.1+ε) = (z.2.1+ε)⁻¹*ε by ring,← smul_smul,← smul_smul,← smul_add]
    exact (congrArg (fun q : ℍ => (z.2.1+ε)⁻¹ • q) e).trans (smul_zero _)
  · apply hb
    change (1-r)*z.2.1-r*ε = 0
    rw [hr']; dsimp [r]; ring

end ChordLifts
end
end Submission.Obl.Piccirillo__existsZeroFraming
