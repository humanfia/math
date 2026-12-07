import Submission.Obl.Disk__smoothFramedLoopRepresentative

/- Adapted from this LOT tree, o020, x0089 at f23bbde, ClutchingLoop.lean. -/

/-!
# A smooth framed clutching loop from chart data

Joint smoothness of a uniformly supported displacement gives continuity
into the fixed-support smooth topology, including all spatial derivatives.
This permits using an explicit change of charts as the motion of a
`SmoothLoop` without replacing that change by a homotopic approximation.
-/

namespace Submission.Obl.Surgery__cutTorusClutchingPeriod

open Submission.Lib Submission.Lib.TetrahedronIntegral
open Submission.Obl.Disk__smoothFramedLoopRepresentative
open Set Filter Function Topology
open scoped ContDiff Manifold unitInterval

noncomputable section

private theorem continuous_spatial_jet (f : ℝ × E → E) (hf : ContDiff ℝ ∞ f) (i : ℕ) :
    Continuous (fun z : ℝ × E ↦ iteratedFDeriv ℝ i (fun y ↦ f (z.1, y)) z.2) := by
  let L := ContinuousLinearMap.inr ℝ ℝ E
  let C := ContinuousMultilinearMap.compContinuousLinearMapL (F := E) (fun _ : Fin i ↦ L)
  have he (t : ℝ) (x : E) : iteratedFDeriv ℝ i (fun y ↦ f (t,y)) x =
      C (iteratedFDeriv ℝ i f (t,x)) := by
    let g (v : ℝ × E) := f ((t,0) + v)
    have hg : ContDiff ℝ ∞ g := hf.comp (contDiff_const.add contDiff_id)
    have hcomp : (fun y ↦ f (t,y)) = g ∘ L := by funext y; simp [g,L]
    rw [hcomp, L.iteratedFDeriv_comp_right hg x (by simp)]
    have hadd := iteratedFDeriv_comp_add_left (𝕜 := ℝ) (f := f) i (t,0) (L x)
    simpa [C, g, L] using congrArg (fun A ↦ C A) hadd
  simp_rw [he]
  exact C.continuous.comp (hf.continuous_iteratedFDeriv (by simp))

/-- Continuity for the smooth topology on displacements of the fixed disk. -/
theorem continuous_displacement_of_jointly_smooth (d : I → DiskDisplacement)
    (f : ℝ × E → E) (hf : ContDiff ℝ ∞ f) (he : ∀ (t : I) x, d t x = f (t,x)) :
    Continuous d := by
  apply (ContDiffMapSupportedIn.continuous_iff_comp _).2
  intro i
  let jets := ContDiffMapSupportedIn.structureMapCLM (E := E) (F := E)
    (K := FixedDisk.ball 4) ℝ ⊤ i ∘ d
  have hj (t : I) (x : E) : jets t x = iteratedFDeriv ℝ i (fun y ↦ f (t,y)) x := by
    change (ContDiffMapSupportedIn.structureMapCLM ℝ ⊤ i (d t)) x = _
    rw [ContDiffMapSupportedIn.structureMapCLM_top_apply, show ⇑(d t) = _ from funext (he t)]
  have hc : Continuous (fun z : I × E ↦ jets z.1 z.2) := by
    simp_rw [hj]
    exact (continuous_spatial_jet f hf i).comp (continuous_fst.subtype_val.prodMk continuous_snd)
  change Continuous jets
  apply continuous_iff_continuousAt.2
  intro t
  apply Metric.tendsto_nhds.2
  intro ε hε
  have uniform : ∀ᶠ t' in 𝓝 t, ∀ x ∈ FixedDisk.ball 4, dist (jets t' x) (jets t x) < ε/2 := by
    apply (FixedDisk.ball 4).isCompact.eventually_forall_of_forall_eventually
    intro x _
    exact (hc.dist (hc.comp (continuous_const.prodMk continuous_snd))).continuousAt.eventually_lt
      continuousAt_const (by simpa using half_pos hε)
  filter_upwards [uniform] with t' ht'
  refine lt_of_le_of_lt ((BoundedContinuousFunction.dist_le (by positivity : 0 ≤ ε/2)).2 ?_)
    (half_lt_self hε)
  intro x
  by_cases hx : x ∈ FixedDisk.ball 4
  · exact (ht' x hx).le
  · change dist ((ContDiffMapSupportedIn.structureMapCLM ℝ ⊤ i (d t')) x)
        ((ContDiffMapSupportedIn.structureMapCLM ℝ ⊤ i (d t)) x) ≤ _
    rw [ContDiffMapSupportedIn.structureMapCLM_top_apply, ContDiffMapSupportedIn.structureMapCLM_top_apply,
      (d t').iteratedFDeriv_zero_on_compl hx, (d t).iteratedFDeriv_zero_on_compl hx, dist_self]
    positivity

/-- The exact motion and frame specified in a smooth clutching chart. -/
def smoothLoopFromChart (g : ℝ → E ≃ₘ[ℝ] E) (J : Base × E → MatrixSpace)
    (hg : ContDiff ℝ ∞ (fun z : ℝ × E ↦ g z.1 z.2)) (hJ : ContDiff ℝ ∞ J)
    (hGL : ∀ q ∈ square, ∀ x, Bijective (J (q,x)))
    (h0 : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, J ((0,t),x) = ContinuousLinearMap.id ℝ E)
    (h1 : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, J ((1,t),x) = fderiv ℝ (g t) x)
    (hends : ∀ t : ℝ, t = 0 ∨ t = 1 → (∀ x, g t x = x) ∧
      ∀ s ∈ Icc (0 : ℝ) 1, ∀ x, J ((s,t),x) = ContinuousLinearMap.id ℝ E)
    (hcollar : ∃ r < (1 : ℝ), ∀ q ∈ square, ∀ x : E, r < ‖x‖ →
      g q.2 x = x ∧ J (q,x) = ContinuousLinearMap.id ℝ E) : SmoothLoop := by
  choose r hr hc using hcollar
  let d (t : I) : DiskDisplacement := {
    toFun x := g t x - x
    contDiff' := ((g t).contMDiff.contDiff.sub contDiff_id)
    zero_on_compl' := by
      intro x hx
      have hn : 1 < ‖x‖ := lt_of_not_ge (by simpa [FixedDisk.ball] using hx)
      exact sub_eq_zero.2 (hc (0,t) ⟨left_mem_Icc.mpr zero_le_one, t.2⟩ x (hr.trans hn)).1 }
  have hd : Continuous d := continuous_displacement_of_jointly_smooth d
    (fun z ↦ g z.1 z.2 - z.2) (hg.sub contDiff_snd) (fun _ _ ↦ rfl)
  let M : C(I, FramedDisk.Collared 4) := {
    toFun t := ⟨⟨d t, g t, fun x ↦ by change g t x = x + (g t x - x); abel⟩,
      r, hr, fun x hx ↦ sub_eq_zero.2 (hc (0,t) ⟨left_mem_Icc.mpr zero_le_one,t.2⟩ x hx).1⟩
    continuous_toFun := (hd.subtype_mk _).subtype_mk _ }
  let field : C(I × FrameDomain, FramedDisk.Frame 4) := {
    toFun z := ⟨J (chartPoint z), hGL _ ⟨z.2.1.2,z.1.2⟩ z.2.2⟩
    continuous_toFun := (hJ.continuous.comp continuous_chartPoint).subtype_mk _ }
  have heval (t : I) : FixedDisk.eval (M t).val = g t := by
    funext x
    change x + (g t x - x) = _
    abel
  let a : C(I, FramedDisk.Space 4) := {
    toFun t := ⟨(M t, field.curry t), fun x ↦ Subtype.ext (h0 t t.2 x),
      fun x ↦ (h1 t t.2 x).trans (congrArg (fun f : E → E ↦ fderiv ℝ f x) (heval t).symm),
      fun s x hx ↦ Subtype.ext (hc (s,t) ⟨s.2,t.2⟩ x (hx ▸ hr)).2⟩
    continuous_toFun := (M.continuous.prodMk field.curry.continuous).subtype_mk _ }
  have fixed (t : I) (ht : (t : ℝ) = 0 ∨ (t : ℝ) = 1) : a t = FramedDisk.basepoint 4 := by
    obtain ⟨hm, hj⟩ := hends t ht
    refine Subtype.ext (Prod.ext (Subtype.ext (Subtype.ext (ContDiffMapSupportedIn.ext ?_)))
      (ContinuousMap.ext (fun z ↦ Subtype.ext (hj z.1 z.1.2 z.2))))
    intro x
    exact sub_eq_zero.2 (hm x)
  exact {
    path := ⟨a, fixed 0 (Or.inl rfl), fixed 1 (Or.inr rfl)⟩
    motion := fun z ↦ g z.1 z.2
    frame := J
    smooth_motion := hg
    smooth_frame := hJ
    motion_eq := fun t x ↦ congrFun (heval t).symm x
    frame_eq := fun _ _ _ ↦ rfl
    collar := ⟨r,hr,hc⟩ }

end
end Submission.Obl.Surgery__cutTorusClutchingPeriod
