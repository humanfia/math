-- Adapted from this LOT tree, o008/x0023 at cdadef8, ContactFrame.lean.
import Submission.Lib.ContactMonopole

/-! # The horizontal contact plane in a smooth Reeb chart -/

namespace Submission.Obl.Weinstein__hessianSpectralWindows

open Submission.Lib.ContactMonopole Submission.Lib.MonopoleVortices
open LeanEval.Geometry.WeinsteinConjecture3DProblem
open Filter Set Metric Bundle
open scoped Topology Manifold ContDiff

noncomputable section

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M]
  {R : (x : M) → TangentSpace I x} {τ : ℝ}
  {e : OpenPartialHomeomorph BoxSpace M}

omit [IsManifold I ∞ M] in
/-- The normalized time vector in a Reeb chart pushes forward to the Reeb field. -/
theorem mfderiv_reebChart_time (he : ReebChart I R τ e) (hτ : τ ≠ 0)
    {p : BoxSpace} (hp : p ∈ wideBox) :
    mfderiv 𝓘(ℝ, BoxSpace) I e p (τ⁻¹, 0) = R (e p) := by
  obtain ⟨s, z⟩ := p
  have hnorm : max |s| ‖z‖ < 2 := by
    simpa only [wideBox, mem_ball, dist_zero_right, Prod.norm_def, Real.norm_eq_abs] using hp
  obtain ⟨hs, hz⟩ := max_lt_iff.mp hnorm
  have hs' := abs_lt.mp hs
  obtain ⟨γ, hγ, hline⟩ := he.2 z (by simpa only [mem_ball, dist_zero_right] using hz)
  let line (t : ℝ) : BoxSpace := (t, z)
  let time (t : ℝ) := τ * t
  have hdl : HasDerivAt line (1, 0) s := (hasDerivAt_id s).prodMk (hasDerivAt_const s z)
  have hdt : HasDerivAt time τ s := by simpa [time] using (hasDerivAt_id s).const_mul τ
  have eqv : e ∘ line =ᶠ[𝓝 s] γ ∘ time :=
    Filter.mem_of_superset (Ioo_mem_nhds hs'.1 hs'.2) (fun t ht => hline t ht)
  have h₁ := ((he.1 _ (ball_subset_closedBall hp)).2.1.mdifferentiableAt (by simp)).hasMFDerivAt.comp s
    hdl.hasFDerivAt.hasMFDerivAt
  have h₂ := ((hγ (τ * s)).comp s hdt.hasFDerivAt.hasMFDerivAt).congr_of_eventuallyEq_abuse eqv
  have hvec := congrArg (fun D : ℝ →L[ℝ] E => D 1) (h₁.mfderiv.symm.trans h₂.mfderiv)
  let D : BoxSpace →L[ℝ] E := mfderiv 𝓘(ℝ, BoxSpace) I e (s, z)
  let V (x : M) : E := R x
  change D ((1 : ℝ) • ((1, 0) : BoxSpace)) = ((1 : ℝ) • τ) • V (γ (τ * s)) at hvec
  have htime : D (1, 0) = τ • V (e (s, z)) := by
    simpa only [one_smul, hline s hs'] using hvec
  have hscale : (τ⁻¹, (0 : ℂ)) = τ⁻¹ • (1, (0 : ℂ)) := by simp [Prod.smul_mk, smul_eq_mul]
  change D (τ⁻¹, 0) = V (e (s, z))
  rw [hscale, map_smul, htime, inv_smul_smul₀ hτ]

/-- The coordinate pullback of a one-form on a fixed vector is smooth. -/
theorem contDiffAt_chart_oneForm_apply (a : OneForm I (M := M)) (v : BoxSpace)
    {p : BoxSpace} (he : ContMDiffAt 𝓘(ℝ, BoxSpace) I ∞ e p) :
    ContDiffAt ℝ ∞ (fun y => a (e y) (mfderiv 𝓘(ℝ, BoxSpace) I e y v)) p := by
  let sec (y : BoxSpace) : TangentBundle 𝓘(ℝ, BoxSpace) BoxSpace := ⟨y, v⟩
  have hsec : ContMDiffAt 𝓘(ℝ, BoxSpace) (𝓘(ℝ, BoxSpace)).tangent ∞ sec p := by
    apply (Bundle.contMDiffAt_section_iff p).2
    simpa only [trivializationAt_model_space_apply] using
      (contMDiffAt_const (I := 𝓘(ℝ, BoxSpace)) (I' := 𝓘(ℝ, BoxSpace))
        (x := p) (c := v) (n := ∞))
  have hv : ContMDiffAt 𝓘(ℝ, BoxSpace) I.tangent ∞
      (fun y => (⟨e y, mfderiv 𝓘(ℝ, BoxSpace) I e y v⟩ : TangentBundle I M)) p :=
    (he.contMDiffAt_tangentMap (X := sec p) (m := ∞) (by simp)).comp p hsec
  have hval := ((a.contMDiff (e p)).comp p he).clm_bundle_apply (E₂ := Bundle.Trivial M ℝ) hv
  exact (Bundle.contMDiffAt_totalSpace_iff.mp hval).2.contDiffAt

/-- Subtract the Reeb component of each coordinate disk vector. The resulting
horizontal lifts have disk components 1 and i, so their disk orientation is positive. -/
theorem exists_horizontal_frame (a : OneForm I (M := M)) (da : TwoForm I (M := M))
    (hR : IsReebVectorField I a da R) (he : ReebChart I R τ e) (hτ : τ ≠ 0) :
    ∃ q : BoxFrame, ∀ p ∈ wideBox,
      a (e p) (mfderiv 𝓘(ℝ, BoxSpace) I e p (q.X p)) = 0 ∧
      a (e p) (mfderiv 𝓘(ℝ, BoxSpace) I e p (q.Y p)) = 0 ∧
      (q.X p).2 = 1 ∧ (q.Y p).2 = Complex.I := by
  let W : BoxSpace := (τ⁻¹, 0)
  let pull (p : BoxSpace) : BoxSpace →L[ℝ] ℝ := (a (e p)).comp (mfderiv 𝓘(ℝ, BoxSpace) I e p)
  let lift (z : ℂ) (p : BoxSpace) : BoxSpace := (0, z) - (pull p (0, z)) • W
  have hs (z : ℂ) : ContDiffOn ℝ ∞ (lift z) wideBox := by
    intro p hp
    exact (contDiffAt_const.sub ((contDiffAt_chart_oneForm_apply a (0, z)
      (he.1 _ (ball_subset_closedBall hp)).2.1).smul contDiffAt_const)).contDiffWithinAt
  have hsnd (z : ℂ) (p : BoxSpace) : (lift z p).2 = z := by simp [lift, W]
  have hor (z : ℂ) {p : BoxSpace} (hp : p ∈ wideBox) : pull p (lift z p) = 0 := by
    have hW : pull p W = 1 := by
      change a (e p) (mfderiv 𝓘(ℝ, BoxSpace) I e p (τ⁻¹, 0)) = 1
      rw [mfderiv_reebChart_time he hτ hp]
      exact (hR _).1
    simp only [lift, map_sub, map_smul, hW, smul_eq_mul, mul_one, sub_self]
  refine ⟨⟨lift 1, lift Complex.I, hs _, hs _, fun p _ => ?_⟩, fun p hp =>
    ⟨hor 1 hp, hor Complex.I hp, hsnd _ _, hsnd _ _⟩⟩
  simp [hsnd, area]

end

end Submission.Obl.Weinstein__hessianSpectralWindows
