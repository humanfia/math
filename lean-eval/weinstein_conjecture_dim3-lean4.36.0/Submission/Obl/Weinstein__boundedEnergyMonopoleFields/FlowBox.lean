import Submission.Lib.MonopoleVortices
import Submission.Lib.ReebFlow.Contact
import Submission.Lib.SmoothFlow

/-! # Normalized flow boxes on a contact three-manifold -/

noncomputable section

namespace Submission.Obl.Weinstein__boundedEnergyMonopoleFields

open LeanEval.Geometry.WeinsteinConjecture3DProblem
open Submission.Lib.MonopoleVortices Submission.Lib.ReebFlow
open Filter Set
open scoped ContDiff Topology Manifold

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [Fact (Module.finrank ℝ E = 3)] {a : OneForm I (M := M)} {da : TwoForm I (M := M)}
  {R : (x : M) → TangentSpace I x}

/-- The real coordinate is the contact form. The remaining two coordinates pair with a
basis of the contact plane via its area form. -/
private theorem exists_reeb_frame (hc : IsContactForm3 I a da) (hR : IsReebVectorField I a da R)
    (x : M) : ∃ B : BoxSpace ≃L[ℝ] TangentSpace I x, B (1, 0) = R x := by
  obtain ⟨u, v, _, _, huv⟩ := (hc.2 x).2
  let L := (a x).prod ((da x u).prod (da x v))
  have hdim : Module.finrank ℝ (TangentSpace I x) = Module.finrank ℝ (ℝ × ℝ × ℝ) := by
    change Module.finrank ℝ E = _
    simp [Module.finrank_prod, Fact.out (p := Module.finrank ℝ E = 3)]
  have hinj : Function.Injective L := fun p q h ↦ contact_covectors_ext hc.1 hR huv
    (congrArg Prod.fst h) (congrArg (fun r ↦ r.2.1) h) (congrArg (fun r ↦ r.2.2) h)
  have : FiniteDimensional ℝ (TangentSpace I x) := ‹FiniteDimensional ℝ E›
  let D := (LinearEquiv.ofBijective L.toLinearMap
    ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mp hinj⟩).toContinuousLinearEquiv
  let C := (ContinuousLinearEquiv.refl ℝ ℝ).prodCongr Complex.equivRealProdCLM
  refine ⟨C.trans D.symm, D.injective ?_⟩
  change D (D.symm (C (1, 0))) = L (R x)
  rw [D.apply_symm_apply]
  have hz (w : TangentSpace I x) : da x w (R x) = 0 := by
    rw [exteriorDerivative_skew hc.1, (hR x).2, neg_zero]
  exact Prod.ext (hR x).1.symm (Prod.ext (hz u).symm (hz v).symm)

variable [I.Boundaryless] [CompactSpace M]

/-- Flow out a transverse affine plane in an extended chart. At the origin the time
derivative and the two transverse derivatives form an isomorphism. -/
private theorem exists_flowChart_germ (hc : IsContactForm3 I a da) (hR : IsReebVectorField I a da R)
    (φ : Flow ℝ M) (hφ : ∀ y, IsMIntegralCurve (fun t ↦ φ t y) R) (x : M) :
    ∃ (e : OpenPartialHomeomorph BoxSpace M) (σ : ℂ → M), σ 0 = x ∧
      ∀ᶠ p in 𝓝 (0 : BoxSpace), p ∈ e.source ∧ e p = φ p.1 (σ p.2) ∧
        ContMDiffAt 𝓘(ℝ, BoxSpace) I ∞ e p ∧
        ContMDiffAt I 𝓘(ℝ, BoxSpace) ∞ e.symm (e p) := by
  let c : OpenPartialHomeomorph M E := {
    toPartialEquiv := extChartAt I x
    open_source := isOpen_extChartAt_source x
    open_target := isOpen_extChartAt_target x
    continuousOn_toFun := continuousOn_extChartAt x
    continuousOn_invFun := continuousOn_extChartAt_symm x }
  have hx : x ∈ c.source := mem_extChartAt_source x
  have hcx := c.map_source hx
  have hcsm : ContMDiffAt I 𝓘(ℝ, E) ∞ c x := contMDiffAt_extChartAt
  have hism {z : E} (hz : z ∈ c.target) : ContMDiffAt 𝓘(ℝ, E) I ∞ c.symm z :=
    (contMDiffOn_extChartAt_symm x z hz).contMDiffAt (c.open_target.mem_nhds hz)
  obtain ⟨B₀, hB₀⟩ := exists_reeb_frame hc hR x
  obtain ⟨U, hU⟩ := isInvertible_mfderiv_extChartAt (I := I) (mem_extChartAt_source x)
  let B : BoxSpace ≃L[ℝ] E := B₀.trans U
  let V := B.toContinuousLinearMap.comp (ContinuousLinearMap.inr ℝ ℝ ℂ)
  let j (z : ℂ) := c x + V z
  let σ := c.symm ∘ j
  let G (p : BoxSpace) := φ p.1 (σ p.2)
  let F := c ∘ G
  have hj : ContDiff ℝ ∞ j := contDiff_const.add V.contDiff
  have hj₀ : j 0 = c x := by simp [j]
  have hσ₀ : σ 0 = x := by simp [σ, hj₀, c.left_inv hx]
  have hG₀ : G 0 = x := by simpa only [G, Prod.fst_zero, Prod.snd_zero, hσ₀] using φ.map_zero_apply x
  have hflow := Submission.Lib.SmoothFlow.contMDiff_flow (contMDiff_reeb hc hR) φ hφ
  have hG {p : BoxSpace} (hp : j p.2 ∈ c.target) : ContMDiffAt 𝓘(ℝ, BoxSpace) I ∞ G p := by
    have hz : ContMDiffAt 𝓘(ℝ, ℂ) I ∞ σ p.2 := (hism hp).comp p.2 hj.contDiffAt.contMDiffAt
    exact hflow.contMDiffAt.comp p
      (contDiffAt_fst.contMDiffAt.prodMk (hz.comp p contDiffAt_snd.contMDiffAt))
  have hstart : j (0 : BoxSpace).2 ∈ c.target := hj₀ ▸ hcx
  have hF : ContDiffAt ℝ ∞ F 0 :=
    (hcsm.comp_of_eq (hG hstart) hG₀).contDiffAt
  have htime : HasFDerivAt (fun t : ℝ ↦ F (t, 0))
      (B.toContinuousLinearMap.comp (ContinuousLinearMap.inl ℝ ℝ ℂ)) 0 := by
    have he : HasMFDerivAt I 𝓘(ℝ, E) c (φ 0 x) U.toContinuousLinearMap := by
      rw [φ.map_zero_apply, hU]
      exact (hcsm.mdifferentiableAt (by simp)).hasMFDerivAt
    have hd := hasMFDerivAt_iff_hasFDerivAt.mp (he.comp 0 (hφ x 0))
    have heq : (fun t : ℝ ↦ F (t, 0)) = c ∘ (fun t ↦ φ t x) := by simp [F, G, hσ₀, Function.comp_def]
    rw [heq]
    apply hd.congr_fderiv
    apply ContinuousLinearMap.ext
    intro t
    change ℝ at t
    change U (t • (show E from R (φ 0 x))) = U (B₀ (t, 0))
    have ht : (t, (0 : ℂ)) = t • ((1, 0) : BoxSpace) := by simp
    rw [ht, map_smul, hB₀, φ.map_zero_apply]
    rfl
  have hslice : HasFDerivAt (fun z : ℂ ↦ F (0, z)) V 0 := by
    apply (V.hasFDerivAt.const_add (c x)).congr_of_eventuallyEq
    have hm : ∀ᶠ z in 𝓝 0, j z ∈ c.target :=
      hj.continuous.continuousAt (hj₀ ▸ c.open_target.mem_nhds hcx)
    filter_upwards [hm] with z hz
    change c (φ 0 (c.symm (j z))) = j z
    rw [φ.map_zero_apply, c.right_inv hz]
  have hd := (hF.differentiableAt (by simp)).hasFDerivAt
  have hFB : HasFDerivAt F B.toContinuousLinearMap 0 := by
    have ht := (hd.comp (f := fun t : ℝ ↦ ((t, 0) : BoxSpace)) 0 (hasFDerivAt_prodMk_left (0 : ℝ) (0 : ℂ))).unique htime
    have hz := (hd.comp (f := fun z : ℂ ↦ ((0, z) : BoxSpace)) 0 (hasFDerivAt_prodMk_right (0 : ℝ) (0 : ℂ))).unique hslice
    apply hd.congr_fderiv
    apply ContinuousLinearMap.ext
    rintro ⟨s, z⟩
    have ht' := DFunLike.congr_fun ht s
    have hz' := DFunLike.congr_fun hz z
    change (fderiv ℝ F 0) (s, 0) = B (s, 0) at ht'
    change (fderiv ℝ F 0) (0, z) = B (0, z) at hz'
    rw [show (s, z) = (s, 0) + (0, z) by simp, map_add, map_add, ht', hz']
    rfl
  let d := hF.toOpenPartialHomeomorph F hFB (by simp)
  let e := d.trans c.symm
  have hd₀ : 0 ∈ d.source := hF.mem_toOpenPartialHomeomorph_source hFB (by simp)
  have hStay : ∀ᶠ p in 𝓝 0, G p ∈ c.source :=
    (hG hstart).continuousAt (hG₀ ▸ c.open_source.mem_nhds hx)
  have hSlice : ∀ᶠ p : BoxSpace in 𝓝 0, j p.2 ∈ c.target :=
    (hj.continuous.comp continuous_snd).continuousAt (show c.target ∈ 𝓝 (j 0) by rw [hj₀]; exact c.open_target.mem_nhds hcx)
  have hEq {p} (hp : G p ∈ c.source) : e p = G p := c.left_inv hp
  have hInv₀ : (fderiv ℝ F 0).IsInvertible := ⟨B, hFB.fderiv.symm⟩
  have hInv := (hF.continuousAt_fderiv (by simp)) hInv₀.eventually_nhds
  refine ⟨e, σ, hσ₀, ?_⟩
  filter_upwards [d.open_source.mem_nhds hd₀, hSlice, hStay, hStay.eventually_nhds, hInv]
    with p hpd hp hpc hpn hInvp
  refine ⟨⟨hpd, c.map_source hpc⟩, hEq hpc, (hG hp).congr_of_eventuallyEq (hpn.mono fun _ ↦ hEq), ?_⟩
  obtain ⟨Bp, hBp⟩ := hInvp
  have hcsrc : G p ∈ (chartAt H x).source := by simpa only [c, extChartAt_source] using hpc
  have hcp : ContMDiffAt I 𝓘(ℝ, E) ∞ c (G p) :=
    (contMDiffOn_extChartAt _ hcsrc).contMDiffAt ((chartAt H x).open_source.mem_nhds hcsrc)
  have hdp : ContDiffAt ℝ ∞ d p := (hcp.comp p (hG hp)).contDiffAt
  have hi : ContDiffAt ℝ ∞ d.symm (d p) := by
    apply d.contDiffAt_symm (d.map_source hpd) (f₀' := Bp)
    · rw [d.left_inv hpd, hBp]
      exact (hdp.differentiableAt (by simp)).hasFDerivAt
    · rwa [d.left_inv hpd]
  change ContMDiffAt I 𝓘(ℝ, BoxSpace) ∞ (d.symm ∘ c) (e p)
  rw [hEq hpc]
  exact hi.contMDiffAt.comp (G p) hcp


/-- A normalized Reeb flow chart, smooth in both directions on a neighborhood of the
closed coordinate ball. The coordinate time is physical time divided by the positive scale. -/
theorem exists_smooth_reebBox_radius (hc : IsContactForm3 I a da) (hR : IsReebVectorField I a da R)
    (φ : Flow ℝ M) (hφ : ∀ y, IsMIntegralCurve (fun t ↦ φ t y) R) (x : M) (ρ : ℝ) (hρ : 0 < ρ) :
    ∃ τ > (0 : ℝ), ∃ e : OpenPartialHomeomorph BoxSpace M,
      e (0, 0) = x ∧ ∀ p ∈ Metric.closedBall (0 : BoxSpace) ρ,
        p ∈ e.source ∧ e p = φ (τ * p.1) (e (0, p.2)) ∧
        ContMDiffAt 𝓘(ℝ, BoxSpace) I ∞ e p ∧ ContMDiffAt I 𝓘(ℝ, BoxSpace) ∞ e.symm (e p) := by
  obtain ⟨d, σ, hσ, hd⟩ := exists_flowChart_germ hc hR φ hφ x
  obtain ⟨ε, hε, hsub⟩ := Metric.eventually_nhds_iff.mp hd
  let τ := ε / (2 * ρ)
  have hτ : 0 < τ := div_pos hε (by positivity)
  let u := Units.mk0 τ hτ.ne'
  let l : BoxSpace ≃ₜ BoxSpace := Homeomorph.smul u
  let e := l.toOpenPartialHomeomorph.trans d
  have hscale {p : BoxSpace} (hp : ‖p‖ ≤ ρ) : dist (l p) 0 < ε := by
    change dist (τ • p) 0 < ε
    rw [dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos hτ]
    calc
      _ ≤ τ * ρ := mul_le_mul_of_nonneg_left hp hτ.le
      _ = ε / 2 := by dsimp [τ]; field_simp
      _ < ε := half_lt_self hε
  have hzero := hsub (hscale (p := 0) (by simpa using hρ.le))
  have hcenter : e (0, 0) = x := by
    change d (τ • (0 : BoxSpace)) = x
    simpa only [show l 0 = 0 from smul_zero τ, Prod.fst_zero, Prod.snd_zero, hσ,
      φ.map_zero_apply, smul_zero] using hzero.2.1
  refine ⟨τ, hτ, e, hcenter, ?_⟩
  intro p hp
  have hp' : ‖p‖ ≤ ρ := by simpa only [Metric.mem_closedBall, dist_zero_right] using hp
  have hbase : ‖((0, p.2) : BoxSpace)‖ ≤ ρ := by
    rw [Prod.norm_def, norm_zero, max_le_iff]
    exact ⟨hρ.le, (norm_snd_le p).trans hp'⟩
  have h := hsub (hscale hp')
  have h₀ := (hsub (hscale hbase)).2.1
  refine ⟨⟨Set.mem_univ _, h.1⟩, ?_, h.2.2.1.comp p ?_, ?_⟩
  · change d (l p) = φ (τ * p.1) (d (l (0, p.2)))
    change d (l (0, p.2)) = φ (τ * 0) (σ (τ • p.2)) at h₀
    rw [h₀, mul_zero, φ.map_zero_apply]
    exact h.2.1
  · exact (contDiffAt_id.const_smul τ :
      ContDiffAt ℝ ∞ (fun v : BoxSpace ↦ τ • v) p).contMDiffAt
  · have hi : ContDiff ℝ ∞ (fun v : BoxSpace ↦ (↑u⁻¹ : ℝ) • v) := contDiff_id.const_smul (↑u⁻¹ : ℝ)
    exact hi.contDiffAt.contMDiffAt.comp (e p) h.2.2.2

/-- A normalized Reeb flow chart, smooth in both directions on a neighborhood of the
closed unit box. The coordinate time is physical time divided by the positive scale. -/
theorem exists_smooth_reebBox (hc : IsContactForm3 I a da) (hR : IsReebVectorField I a da R)
    (φ : Flow ℝ M) (hφ : ∀ y, IsMIntegralCurve (fun t ↦ φ t y) R) (x : M) :
    ∃ τ > (0 : ℝ), ∃ e : OpenPartialHomeomorph BoxSpace M,
      e (0, 0) = x ∧ ∀ p ∈ Metric.closedBall (0 : BoxSpace) 1,
        p ∈ e.source ∧ e p = φ (τ * p.1) (e (0, p.2)) ∧
        ContMDiffAt 𝓘(ℝ, BoxSpace) I ∞ e p ∧ ContMDiffAt I 𝓘(ℝ, BoxSpace) ∞ e.symm (e p) := by
  exact exists_smooth_reebBox_radius hc hR φ hφ x 1 zero_lt_one

end Submission.Obl.Weinstein__boundedEnergyMonopoleFields
