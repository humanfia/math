import Submission.Obl.SphereFlow__ThreeD__normalized_smooth_convergence.CoordinateJetCalculus

/-! Commuting time differentiation with spatial chart derivatives. -/

open Set Filter
open scoped ContDiff Topology

namespace Submission.Obl.SphereFlow__ThreeD__normalized_smooth_convergence
namespace EndpointJet

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

noncomputable def timePartial (f : ℝ × E → F) (p : ℝ × E) : F :=
  fderiv ℝ f p (1, 0)

noncomputable def spacePartial (f : ℝ × E → F) (p : ℝ × E) : E →L[ℝ] F :=
  (fderiv ℝ f p).comp (ContinuousLinearMap.inr ℝ ℝ E)

lemma timePartial_contDiffAt {f : ℝ × E → F} {p : ℝ × E}
    (hf : ContDiffAt ℝ ∞ f p) : ContDiffAt ℝ ∞ (timePartial f) p :=
  (hf.fderiv_right (by simp)).clm_apply contDiffAt_const

lemma spacePartial_contDiffAt {f : ℝ × E → F} {p : ℝ × E}
    (hf : ContDiffAt ℝ ∞ f p) : ContDiffAt ℝ ∞ (spacePartial f) p := by
  let L : ((ℝ × E) →L[ℝ] F) →L[ℝ] E →L[ℝ] F :=
    (ContinuousLinearMap.compL ℝ E (ℝ × E) F).flip (ContinuousLinearMap.inr ℝ ℝ E)
  exact L.contDiff.contDiffAt.comp p (hf.fderiv_right (by simp))

lemma spacePartial_eq_fderiv_slice {f : ℝ × E → F} {t : ℝ} {x : E}
    (hf : DifferentiableAt ℝ f (t, x)) :
    spacePartial f (t, x) = fderiv ℝ (fun y => f (t, y)) x := by
  have hd : HasFDerivAt (fun y : E => (t, y)) (ContinuousLinearMap.inr ℝ ℝ E) x := by
    convert (hasFDerivAt_const t x).prodMk (hasFDerivAt_id x) using 1 <;> rfl
  exact (hf.hasFDerivAt.comp x hd).fderiv.symm

lemma hasDerivAt_timeSlice {f : ℝ × E → F} {t : ℝ} {x : E}
    (hf : DifferentiableAt ℝ f (t, x)) :
    HasDerivAt (fun s => f (s, x)) (timePartial f (t, x)) t := by
  exact hf.hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_id t).prodMk (hasDerivAt_const t x))

/-- Time and space derivatives of a smooth function commute as linear maps. -/
lemma timePartial_spacePartial {f : ℝ × E → F} {p : ℝ × E}
    (hf : ContDiffAt ℝ ∞ f p) :
    timePartial (spacePartial f) p = spacePartial (timePartial f) p := by
  let L : ((ℝ × E) →L[ℝ] F) →L[ℝ] E →L[ℝ] F :=
    (ContinuousLinearMap.compL ℝ E (ℝ × E) F).flip (ContinuousLinearMap.inr ℝ ℝ E)
  let A : ((ℝ × E) →L[ℝ] F) →L[ℝ] F := ContinuousLinearMap.apply ℝ F (1, 0)
  have hd := (hf.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)
  have hL := (L.hasFDerivAt.comp p hd.hasFDerivAt).fderiv
  have hA := (A.hasFDerivAt.comp p hd.hasFDerivAt).fderiv
  change fderiv ℝ (L ∘ fderiv ℝ f) p (1, 0) =
    (fderiv ℝ (A ∘ fderiv ℝ f) p).comp (ContinuousLinearMap.inr ℝ ℝ E)
  rw [hL, hA]
  ext v
  change fderiv ℝ (fderiv ℝ f) p (1, 0) (0, v) =
    fderiv ℝ (fderiv ℝ f) p (0, v) (1, 0)
  exact (hf.isSymmSndFDerivAt (by simp)).eq _ _

lemma timePartial_congr {f g : ℝ × E → F} {p : ℝ × E}
    (h : f =ᶠ[𝓝 p] g) : timePartial f p = timePartial g p := by
  unfold timePartial
  rw [h.fderiv_eq]

lemma spacePartial_congr {f g : ℝ × E → F} {p : ℝ × E}
    (h : f =ᶠ[𝓝 p] g) : spacePartial f p = spacePartial g p := by
  unfold spacePartial
  rw [h.fderiv_eq]

lemma timePartial_comp_clm {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (L : F →L[ℝ] G) {f : ℝ × E → F} {p : ℝ × E}
    (hf : DifferentiableAt ℝ f p) :
    timePartial (L ∘ f) p = L (timePartial f p) := by
  unfold timePartial
  rw [(L.hasFDerivAt.comp p hf.hasFDerivAt).fderiv]
  rfl

/-- Spatial derivatives viewed as a function of both time and space. -/
noncomputable def spatialJet (k : ℕ) (f : ℝ × E → F) (p : ℝ × E) :
    ContinuousMultilinearMap ℝ (fun _ : Fin k => E) F :=
  iteratedFDeriv ℝ k (fun y => f (p.1, y)) p.2

lemma spatialJet_succ {f : ℝ × E → F} {p : ℝ × E} {k : ℕ}
    (hf : DifferentiableAt ℝ (spatialJet k f) p) :
    spatialJet (k + 1) f p =
      (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (k + 1) => E) F).symm
        (spacePartial (spatialJet k f) p) := by
  rw [spacePartial_eq_fderiv_slice hf]
  rfl

/-- A jointly smooth family has jointly smooth spatial jets on an open domain. -/
theorem spatialJet_contDiffOn {f : ℝ × E → F} {Ω : Set (ℝ × E)}
    (hΩ : IsOpen Ω) (hf : ContDiffOn ℝ ∞ f Ω) (k : ℕ) :
    ContDiffOn ℝ ∞ (spatialJet k f) Ω := by
  induction k with
  | zero =>
    exact (continuousMultilinearCurryFin0 ℝ E F).symm.toContinuousLinearEquiv.contDiff.comp_contDiffOn hf
  | succ k ih =>
    intro p hp
    let L := (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (k + 1) => E) F).symm
    have hc := L.toContinuousLinearEquiv.contDiff.contDiffAt.comp p
      (spacePartial_contDiffAt (ih.contDiffAt (hΩ.mem_nhds hp)))
    have he : spatialJet (k + 1) f =ᶠ[𝓝 p] L ∘ spacePartial (spatialJet k f) := by
      filter_upwards [hΩ.mem_nhds hp] with q hq
      exact spatialJet_succ ((ih.contDiffAt (hΩ.mem_nhds hq)).differentiableAt (by simp))
    exact (hc.congr_of_eventuallyEq he).contDiffWithinAt

set_option maxHeartbeats 20000000 in
/-- Time differentiation commutes with every spatial jet. -/
theorem timePartial_spatialJet {f : ℝ × E → F} {Ω : Set (ℝ × E)}
    (hΩ : IsOpen Ω) (hf : ContDiffOn ℝ ∞ f Ω) (k : ℕ) {p : ℝ × E} (hp : p ∈ Ω) :
    timePartial (spatialJet k f) p = spatialJet k (timePartial f) p := by
  have hft : ContDiffOn ℝ ∞ (timePartial f) Ω := fun q hq =>
    (timePartial_contDiffAt (hf.contDiffAt (hΩ.mem_nhds hq))).contDiffWithinAt
  induction k generalizing p with
  | zero =>
    exact timePartial_comp_clm (continuousMultilinearCurryFin0 ℝ E F).symm.toContinuousLinearEquiv.toContinuousLinearMap
      ((hf.contDiffAt (hΩ.mem_nhds hp)).differentiableAt (by simp))
  | succ k ih =>
    let L := (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (k + 1) => E) F).symm
    have hj := spatialJet_contDiffOn hΩ hf k
    have hjt := spatialJet_contDiffOn hΩ hft k
    have he : spatialJet (k + 1) f =ᶠ[𝓝 p] L ∘ spacePartial (spatialJet k f) := by
      filter_upwards [hΩ.mem_nhds hp] with q hq
      exact spatialJet_succ ((hj.contDiffAt (hΩ.mem_nhds hq)).differentiableAt (by simp))
    have hit : timePartial (spatialJet k f) =ᶠ[𝓝 p] spatialJet k (timePartial f) := by
      filter_upwards [hΩ.mem_nhds hp] with q hq
      exact ih hq
    calc
      _ = timePartial (L ∘ spacePartial (spatialJet k f)) p := timePartial_congr he
      _ = L (timePartial (spacePartial (spatialJet k f)) p) :=
        timePartial_comp_clm L.toContinuousLinearEquiv.toContinuousLinearMap
          ((spacePartial_contDiffAt (hj.contDiffAt (hΩ.mem_nhds hp))).differentiableAt (by simp))
      _ = L (spacePartial (timePartial (spatialJet k f)) p) :=
        congrArg L (timePartial_spacePartial (hj.contDiffAt (hΩ.mem_nhds hp)))
      _ = L (spacePartial (spatialJet k (timePartial f)) p) := congrArg L (spacePartial_congr hit)
      _ = _ := (spatialJet_succ ((hjt.contDiffAt (hΩ.mem_nhds hp)).differentiableAt (by simp))).symm

/-- The mixed derivative identity in the `HasDerivAt` form used by the connection
integration argument. -/
theorem hasDerivAt_spatialJet {f : ℝ × E → F} {Ω : Set (ℝ × E)}
    (hΩ : IsOpen Ω) (hf : ContDiffOn ℝ ∞ f Ω) (k : ℕ) {t : ℝ} {x : E}
    (hp : (t, x) ∈ Ω) :
    HasDerivAt (fun s => iteratedFDeriv ℝ k (fun y => f (s, y)) x)
      (iteratedFDeriv ℝ k (fun y => timePartial f (t, y)) x) t := by
  have h := hasDerivAt_timeSlice
    (((spatialJet_contDiffOn hΩ hf k).contDiffAt (hΩ.mem_nhds hp)).differentiableAt (by simp))
  rw [timePartial_spatialJet hΩ hf k hp] at h
  exact h

/-- A specified time derivative may be differentiated in space to every order. -/
theorem hasDerivAt_spatialJet_of_time_derivative
    {f q : ℝ × E → F} {Ω : Set (ℝ × E)}
    (hΩ : IsOpen Ω) (hf : ContDiffOn ℝ ∞ f Ω)
    (hq : ∀ p ∈ Ω, HasDerivAt (fun s => f (s, p.2)) (q p) p.1)
    (k : ℕ) {t : ℝ} {x : E} (hp : (t, x) ∈ Ω) :
    HasDerivAt (fun s => iteratedFDeriv ℝ k (fun y => f (s, y)) x)
      (iteratedFDeriv ℝ k (fun y => q (t, y)) x) t := by
  have he : (fun y => timePartial f (t, y)) =ᶠ[𝓝 x] (fun y => q (t, y)) := by
    have hc : ContinuousAt (fun y : E => (t, y)) x := continuousAt_const.prodMk continuousAt_id
    filter_upwards [hc.preimage_mem_nhds (hΩ.mem_nhds hp)] with y hy
    exact (hasDerivAt_timeSlice
      ((hf.contDiffAt (hΩ.mem_nhds hy)).differentiableAt (by simp))).unique (hq _ hy)
  have h := hasDerivAt_spatialJet hΩ hf k hp
  rw [(he.iteratedFDeriv ℝ k).self_of_nhds] at h
  exact h

end EndpointJet
end Submission.Obl.SphereFlow__ThreeD__normalized_smooth_convergence
