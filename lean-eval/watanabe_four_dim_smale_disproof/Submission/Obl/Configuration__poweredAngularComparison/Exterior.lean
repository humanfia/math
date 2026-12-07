import Submission.Obl.Configuration__poweredAngularComparison.Reference

namespace Submission.Obl.Configuration__poweredAngularComparison

open Submission.Lib TetrahedronIntegral TetrahedronDegree DiskAngular
open Submission.Obl.Configuration__existsClutchingPropagator
open Set Filter Topology NormedSpace
open scoped ContDiff

noncomputable section

def pairBound (m : Model) := max ‖(modelPair m).2.1‖ ‖(modelPair m).2.2‖

theorem continuous_pairBound {m : Model} (hu : m.1.2.2 ≠ 0) : ContinuousAt pairBound m :=
  ((smooth_modelPair hu).continuousAt.snd.fst.norm).max (smooth_modelPair hu).continuousAt.snd.snd.norm

private theorem direction_agrees_outside (p : SmoothLoop) {m : Model} (hz : valid m.1)
    (hr : 0 < m.1.2.1) (hr' : m.1.2.1 < 7) (hm : 20 < pairBound m) :
    NormedSpace.normalize (localVector p m) = NormedSpace.normalize (exteriorVector p m) ∧
    exteriorVector p m ≠ 0 := by
  let v := NormedSpace.normalize m.1.2.2
  let r := m.1.2.1
  have hv : ‖v‖ = 1 := norm_normalize hz.2.2
  have hd : ‖r • v‖ = r := by rw [norm_smul,Real.norm_eq_abs,abs_of_pos hr,hv,mul_one]
  have hd' : ‖(r/2) • v‖ = r/2 := by rw [norm_smul,Real.norm_eq_abs,abs_of_pos (half_pos hr),hv,mul_one]
  have hmax : 20 < max ‖m.2‖ ‖m.2 + r • v‖ := hm
  have h₁ := norm_add_le m.2 (r • v)
  have h₂ := norm_sub_le (m.2 + r • v) (r • v)
  rw [add_sub_cancel_right] at h₂
  have hx : 12 < ‖m.2‖ := by rcases lt_max_iff.mp hmax with h|h <;> dsimp only [r] at * <;> linarith
  have hy : 1 < ‖m.2 + r • v‖ := by dsimp only [r] at *; linarith
  have hc := norm_sub_le (m.2 + (r/2) • v) ((r/2) • v)
  rw [add_sub_cancel_right,hd'] at hc
  have hloc : localVector p m = v := by
    apply framedSecant_far p hz.1 _ _ hv.le
    change 1 + |r / 2| < ‖m.2 + (r / 2) • v‖
    rw [abs_of_pos (half_pos hr)]
    dsimp only [r] at *
    linarith
  obtain ⟨c,hc',hstd⟩ := p.collar
  have hfar : exteriorVector p m = r • v := by
    change (m.2+r • v + m.1.1.1 • (p.motion (m.1.1.2,m.2+r • v) - (m.2+r • v))) -
      (m.2 + m.1.1.1 • (p.motion (m.1.1.2,m.2) - m.2)) = _
    rw [(hstd _ hz.1 _ (hc'.trans hy)).1, (hstd _ hz.1 _ (by linarith)).1]
    simp
  rw [hloc,hfar,normalize_smul_of_pos hr]
  exact ⟨rfl,smul_ne_zero hr.ne' ((normalize_eq_zero_iff _).not.mpr hz.2.2)⟩

private abbrev squareCylinder : Set Cylinder :=
  ((univ : Set ℝ) ×ˢ (square ×ˢ (univ : Set (ℝ × E)))) ×ˢ univ

private theorem unique_squareCylinder : UniqueDiffOn ℝ squareCylinder :=
  (uniqueDiffOn_univ.prod (((uniqueDiffOn_Icc zero_lt_one).prod (uniqueDiffOn_Icc zero_lt_one)).prod
    uniqueDiffOn_univ)).prod uniqueDiffOn_univ

private theorem directions_agree_near (p : SmoothLoop) {z : Cylinder} (hz : valid z.1.2)
    (hr : 0 < z.1.2.2.1) (hr' : z.1.2.2.1 < 7) (hm : 20 < pairBound (forgetTime z)) :
    (NormedSpace.normalize ∘ localVector p ∘ forgetTime) =ᶠ[𝓝[squareCylinder] z]
      (NormedSpace.normalize ∘ exteriorVector p ∘ forgetTime) := by
  have h : Continuous (fun z : Cylinder ↦ z.1.2.2.1) := by fun_prop
  have h' : Continuous (fun z : Cylinder ↦ z.1.2.2.2) := by fun_prop
  have hc := (continuous_pairBound (m := forgetTime z) hz.2.2).comp smooth_forgetTime.continuous.continuousAt
  filter_upwards [self_mem_nhdsWithin,nhdsWithin_le_nhds (h.continuousAt.eventually_const_lt hr),
    nhdsWithin_le_nhds (h.continuousAt.eventually_lt_const hr'),
    nhdsWithin_le_nhds (h'.continuousAt.eventually_ne hz.2.2),nhdsWithin_le_nhds (hc.eventually_const_lt hm)]
    with y hy hp hl hu hb
  exact (direction_agrees_outside p (m := forgetTime y) ⟨hy.1.2.1,hp.le,hu⟩ hp hl hb).1

theorem changeOfAngle_exterior (p : SmoothLoop) (d : ℕ) {z : Cylinder} (hz : valid z.1.2)
    (hr : 0 < z.1.2.2.1) (hm : 20 < pairBound (forgetTime z)) :
    changeOfAngle d modelClock midTime (localVector p ∘ forgetTime) (exteriorVector p ∘ forgetTime) z =
      timeDifference d modelClock (fun _ ↦ 0) (exteriorVector p ∘ forgetTime) z := by
  by_cases h : 6 < z.1.2.2.1
  · exact changeOfAngle_long _ _ _ (midTime_long h)
  have hl : z.1.2.2.1 < 7 := by linarith
  have hn := (direction_agrees_outside p (m := forgetTime z) hz hr hl hm).2
  obtain ⟨hs,hu⟩ := localVector_valid p (z := forgetTime z) hz
  have hx : z ∈ squareCylinder := ⟨⟨trivial,hz.1,trivial⟩,trivial⟩
  exact changeOfAngle_agree d hx (unique_squareCylinder _ hx) smooth_modelClock.contDiffAt smooth_midTime.contDiffAt
    (hs.comp z smooth_forgetTime.contDiffAt) ((exteriorVector_smooth p hz.2.2).comp z smooth_forgetTime.contDiffAt)
    hu hn (directions_agree_near p hz hr hl hm)

theorem exteriorVector_ne (p : SmoothLoop) {m : Model} (hz : valid m.1) (hr : 0 < m.1.2.1) (hm : 20 < pairBound m) :
    exteriorVector p m ≠ 0 := by
  by_cases h : 4 < m.1.2.1
  · exact exteriorVector_long p hz h
  · exact (direction_agrees_outside p hz hr (by linarith) hm).2

/-- On the unbounded collar the reference form is the full cylinder
direction form of the exterior chord, including time differentials. -/
theorem reference_exterior {p : SmoothLoop} (G : DirectionMap p) :
    ∃ R > (20 : ℝ), ∀ z : Cylinder, valid z.1.2 → 0 < z.1.2.2.1 → R < pairBound (forgetTime z) →
    reference G z = directionForm G.degree modelClock (exteriorVector p ∘ forgetTime) z := by
  obtain ⟨R,hR,hG⟩ := exterior_angularPullback G
  refine ⟨max 21 R,lt_max_of_lt_left (by norm_num),?_⟩
  intro z hz hr hmax
  let m := forgetTime z
  have hR' : R < pairBound m := (le_max_right _ _).trans_lt hmax
  have hm : 20 < pairBound m := (lt_max_of_lt_left (by norm_num : (20:ℝ)<21)).trans hmax
  have hn := modelPair_distinct (z := m) hz.2.2 hr
  have hd := exteriorVector_smooth p (z := m) hz.2.2
  have hs := directionForm_start (v := exteriorVector p ∘ forgetTime) G.degree_even (hd.comp z smooth_forgetTime.contDiffAt) (exteriorVector_ne p hz hr hm)
  have he : modelAngular G m = pull (exteriorVector p) (powerAngular G.degree) m := by
    rw [modelAngular,modelPolar_interior _ hz.2.2 hr]
    change ((interior (angularPullback G)) (modelPair m)).compContinuousLinearMap _ = _
    rw [hG _ hz.1 hn hR']
    exact pull_compose _ ((smooth_modelPair hz.2.2).differentiableAt (by simp))
      ((smooth_exteriorDifference p).differentiable (by simp) _)
  have hf : pull forgetTime (modelAngular G) z = directionForm G.degree (fun _ ↦ 0)
      (exteriorVector p ∘ forgetTime) z := by
    change (modelAngular G m).compContinuousLinearMap _ = _
    rw [he,hs]
    exact pull_compose _ (smooth_forgetTime.differentiable (by simp) _) (hd.differentiableAt (by simp))
  change _ + changeOfAngle _ _ _ _ _ _ = _
  rw [hf,changeOfAngle_exterior p _ hz hr hm]
  simp only [timeDifference,Pi.sub_apply]
  abel

theorem modelPropagator_exterior {p : SmoothLoop} (w : Propagator p) :
    ∃ R > (1 : ℝ), ∀ m : Model, valid m.1 → 0 < m.1.2.1 → R < pairBound m →
      modelPropagator w m = pull (exteriorVector p) normalizedAngular m := by
  obtain ⟨R,hR,hfar⟩ := w.exterior
  refine ⟨R,hR,?_⟩
  intro m hz hr hmax
  rw [modelPropagator,modelPolar_interior _ hz.2.2 hr]
  change (interior w.form (modelPair m)).compContinuousLinearMap _ = _
  rw [hfar _ hz.1 (modelPair_distinct hz.2.2 hr) hmax]
  exact pull_compose _ ((smooth_modelPair hz.2.2).differentiableAt (by simp))
    ((smooth_exteriorDifference p).differentiable (by simp) _)

end
end Submission.Obl.Configuration__poweredAngularComparison
