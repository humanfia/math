import Submission.BorderedDiskUniformization.GreenFunction

/-!
# A removable bounded harmonic singularity

The Green envelope differs from its normalized logarithmic pole by a bounded
harmonic function on a punctured coordinate disk.  This file proves, directly
from the annular maximum principle, that such a function extends harmonically
across the puncture.
-/

open Set Topology Metric Filter InnerProductSpace
open scoped Topology

namespace Submission.BorderedDiskUniformization

open Rado

noncomputable section

/-- The planar annulus with centre `c` and radii `r < R`. -/
def planarAnnulus (c : ℂ) (r R : ℝ) : Set ℂ :=
  {z | r < ‖z - c‖ ∧ ‖z - c‖ < R}

theorem isOpen_planarAnnulus (c : ℂ) (r R : ℝ) :
    IsOpen (planarAnnulus c r R) := by
  exact (isOpen_lt continuous_const
    (continuous_norm.comp (continuous_id.sub continuous_const))).inter
    (isOpen_lt (continuous_norm.comp (continuous_id.sub continuous_const))
      continuous_const)

theorem planarAnnulus_bounded (c : ℂ) (r R : ℝ) :
    Bornology.IsBounded (planarAnnulus c r R) := by
  apply Metric.isBounded_ball.subset
  intro z hz
  rw [Metric.mem_ball, dist_eq_norm]
  exact hz.2

theorem closure_planarAnnulus_subset {c : ℂ} {r R : ℝ} :
    closure (planarAnnulus c r R) ⊆ {z | r ≤ ‖z - c‖ ∧ ‖z - c‖ ≤ R} := by
  apply closure_minimal
  · intro z hz
    exact ⟨hz.1.le, hz.2.le⟩
  · exact (isClosed_le continuous_const
      (continuous_norm.comp (continuous_id.sub continuous_const))).inter
      (isClosed_le (continuous_norm.comp (continuous_id.sub continuous_const))
        continuous_const)

theorem norm_eq_inner_or_outer_of_mem_frontier_planarAnnulus
    {c : ℂ} {r R : ℝ} {z : ℂ}
    (hz : z ∈ frontier (planarAnnulus c r R)) :
    ‖z - c‖ = r ∨ ‖z - c‖ = R := by
  have hzcl := closure_planarAnnulus_subset (frontier_subset_closure hz)
  have hznot : z ∉ planarAnnulus c r R := by
    rw [(isOpen_planarAnnulus c r R).frontier_eq] at hz
    exact hz.2
  by_cases hinner : ‖z - c‖ = r
  · exact Or.inl hinner
  · right
    apply le_antisymm hzcl.2
    exact le_of_not_gt fun hlt ↦
      hznot ⟨lt_of_le_of_ne hzcl.1 (fun h ↦ hinner h.symm), hlt⟩

/-- A bounded harmonic function on a punctured disk extends harmonically over
the puncture.  The proof compares it with its Poisson extension on a smaller
disk, using logarithmic barriers on annuli whose inner radius can be made
arbitrarily small. -/
theorem exists_harmonic_extension_of_bounded_puncture
    {u : ℂ → ℝ} {c : ℂ} {R C : ℝ}
    (hR : 0 < R) (hC : 0 ≤ C)
    (hu : HarmonicOnNhd u (ball c R \ {c}))
    (hub : ∀ z ∈ ball c R \ {c}, u z ∈ Icc 0 C) :
    ∃ U : ℂ → ℝ,
      HarmonicOnNhd U (ball c (R / 2)) ∧
      EqOn U u (ball c (R / 2) \ {c}) := by
  let r : ℝ := R / 2
  have hr : 0 < r := by dsimp [r]; linarith
  have hrR : r < R := by dsimp [r]; linarith
  have hsphereDomain : sphere c r ⊆ ball c R \ {c} := by
    intro z hz
    have hnorm : ‖z - c‖ = r := by
      simpa only [dist_eq_norm] using Metric.mem_sphere.mp hz
    constructor
    · rw [Metric.mem_ball, dist_eq_norm, hnorm]
      exact hrR
    · simpa only [mem_singleton_iff] using
        sub_ne_zero.mp (norm_pos_iff.mp (hnorm.symm ▸ hr))
  have husphere : ContinuousOn u (sphere c r) :=
    hu.continuousOn.mono hsphereDomain
  let P : ℂ → ℝ := poissonExtension u c r
  have hPharm : HarmonicOnNhd P (ball c r) := by
    simpa only [P] using poissonExtension_harmonicOnNhd hr husphere
  have hPcont : ContinuousOn P (closedBall c r) := by
    simpa only [P] using poissonExtension_continuousOn hr husphere
  have hPeq : EqOn P u (sphere c r) := by
    simpa only [P] using poissonExtension_eqOn_sphere hr husphere
  have hPbounds : ∀ z ∈ closedBall c r, P z ∈ Icc 0 C := by
    simpa only [P] using poissonExtension_mem_Icc hr husphere
      (fun z hz ↦ hub z (hsphereDomain hz))
  refine ⟨P, hPharm, ?_⟩
  intro z hz
  have hzball : z ∈ ball c r := hz.1
  have hzne : z ≠ c := by simpa only [mem_singleton_iff] using hz.2
  have hdpos : 0 < ‖z - c‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hzne)
  have hdlt : ‖z - c‖ < r := by
    simpa only [Metric.mem_ball, dist_eq_norm] using hzball
  let w : ℂ → ℝ := fun y ↦ u y - P y
  suffices hwzero : w z = 0 by
    dsimp only [w] at hwzero
    linarith
  by_contra hwne
  have habs : 0 < |w z| := abs_pos.mpr hwne
  let L : ℝ := Real.log r - Real.log ‖z - c‖
  have hL : 0 < L := by
    dsimp only [L]
    exact sub_pos.mpr (Real.log_lt_log hdpos hdlt)
  let N : ℝ := C * L / |w z| + 1
  have hN : 0 < N := by
    dsimp only [N]
    have : 0 ≤ C * L / |w z| := div_nonneg (mul_nonneg hC hL.le) habs.le
    linarith
  let eps : ℝ := ‖z - c‖ / Real.exp N
  have heps : 0 < eps := div_pos hdpos (Real.exp_pos N)
  have hexpOne : 1 < Real.exp N := by
    rw [← Real.exp_zero]
    exact Real.exp_lt_exp.mpr hN
  have hepslt : eps < ‖z - c‖ := by
    dsimp only [eps]
    exact div_lt_self hdpos hexpOne
  have hepsr : eps < r := hepslt.trans hdlt
  let A : Set ℂ := planarAnnulus c eps r
  have hAopen : IsOpen A := isOpen_planarAnnulus c eps r
  have hAbounded : Bornology.IsBounded A := planarAnnulus_bounded c eps r
  have hAcl : closure A ⊆ {y | eps ≤ ‖y - c‖ ∧ ‖y - c‖ ≤ r} :=
    closure_planarAnnulus_subset
  have hAclDomain : closure A ⊆ ball c R \ {c} := by
    intro y hy
    have hb := hAcl hy
    constructor
    · rw [Metric.mem_ball, dist_eq_norm]
      exact hb.2.trans_lt hrR
    · have hynorm : 0 < ‖y - c‖ := heps.trans_le hb.1
      simpa only [mem_singleton_iff, sub_ne_zero] using norm_pos_iff.mp hynorm
  have hAclClosedBall : closure A ⊆ closedBall c r := by
    intro y hy
    rw [Metric.mem_closedBall, dist_eq_norm]
    exact (hAcl hy).2
  have hlog : HarmonicOnNhd (fun y : ℂ ↦ Real.log ‖y - c‖) ({c}ᶜ : Set ℂ) := by
    intro y hy
    have hyne : y - c ≠ 0 := sub_ne_zero.mpr (by simpa using hy)
    exact (analyticAt_id.sub analyticAt_const).harmonicAt_log_norm hyne
  let b : ℂ → ℝ := fun y ↦
    (C / (L + N)) * (Real.log r - Real.log ‖y - c‖)
  have hden : 0 < L + N := add_pos hL hN
  have hbAll : HarmonicOnNhd b ({c}ᶜ : Set ℂ) := by
    intro y hy
    have hbase : HarmonicAt
        (fun q : ℂ ↦ Real.log r - Real.log ‖q - c‖) y :=
      (harmonicAt_const (Real.log r)).sub (hlog y hy)
    have hs := hbase.const_smul (c := C / (L + N))
    exact harmonicAt_congr_nhds
      (Filter.Eventually.of_forall fun q ↦ by
        simp only [Pi.smul_apply, smul_eq_mul, b]) |>.mpr hs
  have hAcomp : A ⊆ ball c R \ {c} :=
    subset_closure.trans hAclDomain
  have hAcompP : A ⊆ ball c r := by
    intro y hy
    rw [Metric.mem_ball, dist_eq_norm]
    exact hy.2
  have hwHarm : HarmonicOnNhd w A := by
    change HarmonicOnNhd (u - P) A
    exact (hu.mono hAcomp).sub (hPharm.mono hAcompP)
  have hbHarm : HarmonicOnNhd b A :=
    hbAll.mono fun y hy ↦ by
      simpa only [mem_compl_iff, mem_singleton_iff] using
        sub_ne_zero.mp (norm_pos_iff.mp (heps.trans hy.1))
  have hupperHarm : HarmonicOnNhd (fun y ↦ w y - b y) A := by
    change HarmonicOnNhd (w - b) A
    exact hwHarm.sub hbHarm
  have hlowerHarm : HarmonicOnNhd (fun y ↦ -w y - b y) A := by
    change HarmonicOnNhd (-w - b) A
    exact hwHarm.neg.sub hbHarm
  have hucl : ContinuousOn u (closure A) := hu.continuousOn.mono hAclDomain
  have hPcl : ContinuousOn P (closure A) := hPcont.mono hAclClosedBall
  have hbcl : ContinuousOn b (closure A) := by
    apply hbAll.continuousOn.mono
    intro y hy
    have hb := hAcl hy
    have hynorm : 0 < ‖y - c‖ := heps.trans_le hb.1
    simpa only [mem_compl_iff, mem_singleton_iff] using
      sub_ne_zero.mp (norm_pos_iff.mp hynorm)
  have hwcl : ContinuousOn w (closure A) := by
    change ContinuousOn (u - P) (closure A)
    exact hucl.sub hPcl
  have hupperCont : ContinuousOn (fun y ↦ w y - b y) (closure A) :=
    hwcl.sub hbcl
  have hlowerCont : ContinuousOn (fun y ↦ -w y - b y) (closure A) :=
    hwcl.neg.sub hbcl
  have hlogeps : Real.log eps = Real.log ‖z - c‖ - N := by
    dsimp only [eps]
    rw [Real.log_div hdpos.ne' (Real.exp_pos N).ne', Real.log_exp]
  have hbInner : ∀ y, ‖y - c‖ = eps → b y = C := by
    intro y hy
    dsimp only [b]
    rw [hy, hlogeps]
    have heq : Real.log r - (Real.log ‖z - c‖ - N) = L + N := by
      dsimp only [L]
      ring
    rw [heq, div_mul_cancel₀ C hden.ne']
  have hbOuter : ∀ y, ‖y - c‖ = r → b y = 0 := by
    intro y hy
    dsimp only [b]
    rw [hy]
    ring
  have hubClosure : ∀ y ∈ closure A, u y ∈ Icc 0 C :=
    fun y hy ↦ hub y (hAclDomain hy)
  have hPboundClosure : ∀ y ∈ closure A, P y ∈ Icc 0 C :=
    fun y hy ↦ hPbounds y (hAclClosedBall hy)
  have hfrontUpper : ∀ y ∈ frontier A, w y - b y ≤ 0 := by
    intro y hy
    rcases norm_eq_inner_or_outer_of_mem_frontier_planarAnnulus
        (c := c) (r := eps) (R := r) (by simpa only [A] using hy) with hi | ho
    · have huw := hubClosure y (frontier_subset_closure hy)
      have hpw := hPboundClosure y (frontier_subset_closure hy)
      rw [hbInner y hi]
      dsimp only [w]
      exact sub_nonpos.mpr (sub_le_iff_le_add.mpr (by linarith [huw.2, hpw.1]))
    · have hysphere : y ∈ sphere c r := by
        rw [Metric.mem_sphere, dist_eq_norm]
        exact ho
      rw [hbOuter y ho]
      dsimp only [w]
      rw [hPeq hysphere]
      simp
  have hfrontLower : ∀ y ∈ frontier A, -w y - b y ≤ 0 := by
    intro y hy
    rcases norm_eq_inner_or_outer_of_mem_frontier_planarAnnulus
        (c := c) (r := eps) (R := r) (by simpa only [A] using hy) with hi | ho
    · have huw := hubClosure y (frontier_subset_closure hy)
      have hpw := hPboundClosure y (frontier_subset_closure hy)
      rw [hbInner y hi]
      dsimp only [w]
      linarith [huw.1, hpw.2]
    · have hysphere : y ∈ sphere c r := by
        rw [Metric.mem_sphere, dist_eq_norm]
        exact ho
      rw [hbOuter y ho]
      dsimp only [w]
      rw [hPeq hysphere]
      simp
  have hzA : z ∈ A := ⟨hepslt, hdlt⟩
  have hzAcl : z ∈ closure A := subset_closure hzA
  have hupper := (Rado.HarmonicOnNhd.meanEqOn hupperHarm).subMeanOn.le_of_frontier_le
    hAopen hAbounded hupperCont hfrontUpper z hzAcl
  have hlower := (Rado.HarmonicOnNhd.meanEqOn hlowerHarm).subMeanOn.le_of_frontier_le
    hAopen hAbounded hlowerCont hfrontLower z hzAcl
  have habsle : |w z| ≤ b z := by
    rw [abs_le]
    constructor <;> linarith
  have hbz : b z = C * L / (L + N) := by
    dsimp only [b, L]
    ring
  have hsmall : C * L / (L + N) < |w z| := by
    rw [div_lt_iff₀ hden]
    have hquot : C * L / |w z| < L + N := by
      dsimp only [N]
      linarith [hL]
    have := (div_lt_iff₀ habs).mp hquot
    nlinarith
  rw [hbz] at habsle
  exact (not_lt_of_ge habsle) hsmall

/-- The bounded regular part of a Green envelope, written in the pole chart. -/
def greenRegularPart
    {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    (D : ComplexCoordinateDisk X) (G : X → ℝ) (z : ℂ) : ℝ :=
  G (D.chart.symm z) - poleLog D 0 (D.chart.symm z)

/-- The logarithmic sandwich around the pole gives a harmonic extension of the
regular part across the coordinate centre. -/
theorem exists_harmonic_greenRegularPart
    {X : Type*} [TopologicalSpace X] [T2Space X]
    [ChartedSpace ℂ X] [IsManifold LeanEval.Geometry.mℂ 1 X]
    (K : Submission.AmbientC1CompactSurface X)
    (D : ComplexCoordinateDisk X) (G : X → ℝ) (C : ℝ) (a : X)
    (hcenter : D.center = a) (hDK : D.carrier ⊆ interior K.carrier)
    (hC : 0 ≤ C)
    (hG : SurfaceHarmonicOn G (interior K.carrier \ {a}))
    (hlocal : ∀ x ∈ (halfCoordinateDisk D).openCarrier, x ≠ a →
      poleLog D 0 x ≤ G x ∧ G x ≤ poleLog D C x) :
    ∃ h : ℂ → ℝ,
      HarmonicOnNhd h
        (ball (D.chart D.center) ((D.radius / 2) / 2)) ∧
      EqOn h (greenRegularPart D G)
        (ball (D.chart D.center) ((D.radius / 2) / 2) \
          {D.chart D.center}) := by
  let c : ℂ := D.chart D.center
  let R : ℝ := D.radius / 2
  let S : Set ℂ := ball c R \ {c}
  have hR : 0 < R := by dsimp only [R]; linarith [D.radius_pos]
  have hRle : R ≤ D.radius := by dsimp only [R]; linarith [D.radius_pos]
  have htarget : ball c R ⊆ D.chart.target := by
    intro z hz
    apply D.openBall_subset_target
    exact Metric.ball_subset_ball hRle (by simpa only [c] using hz)
  have hhalfOpen : ∀ z ∈ ball c R, D.chart.symm z ∈
      (halfCoordinateDisk D).openCarrier := by
    intro z hz
    refine ⟨z, ?_, rfl⟩
    change z ∈ ball c R
    exact hz
  have hsymmNe : ∀ z ∈ S, D.chart.symm z ≠ a := by
    intro z hz heq
    have hright := D.chart.right_inv (htarget hz.1)
    rw [heq, ← hcenter] at hright
    exact hz.2 (by simpa only [mem_singleton_iff, c] using hright.symm)
  have hsymmDomain : ∀ z ∈ S,
      D.chart.symm z ∈ interior K.carrier \ {a} := by
    intro z hz
    constructor
    · apply hDK
      exact (halfCoordinateDisk D).openCarrier_subset_carrier (hhalfOpen z hz.1)
        |> halfCoordinateDisk_carrier_subset_interior D
        |> interior_subset
    · simpa only [mem_singleton_iff] using hsymmNe z hz
  have hsource : ∀ z ∈ ball c R, D.chart.symm z ∈ D.chart.source :=
    fun z hz ↦ D.chart.map_target (htarget hz)
  have he : D.chart ∈ riemannAtlas X := chartAt_mem_riemannAtlas D.center
  have hGrep : HarmonicOnNhd (G ∘ D.chart.symm) S := by
    apply (hG D.chart he).mono
    intro z hz
    refine ⟨D.chart.symm z, ⟨hsymmDomain z hz, hsource z hz.1⟩, ?_⟩
    exact D.chart.right_inv (htarget hz.1)
  have hpoleRep : HarmonicOnNhd (poleLog D 0 ∘ D.chart.symm) S := by
    have hpole := surfaceHarmonicOn_poleLog D 0
    apply (hpole D.chart he).mono
    intro z hz
    refine ⟨D.chart.symm z, ⟨⟨hsource z hz.1, ?_⟩, hsource z hz.1⟩, ?_⟩
    · simpa only [mem_singleton_iff, hcenter] using hsymmNe z hz
    · exact D.chart.right_inv (htarget hz.1)
  have hreg : HarmonicOnNhd (greenRegularPart D G) S := by
    change HarmonicOnNhd
      ((G ∘ D.chart.symm) - (poleLog D 0 ∘ D.chart.symm)) S
    exact hGrep.sub hpoleRep
  have hregBounds : ∀ z ∈ S, greenRegularPart D G z ∈ Icc 0 C := by
    intro z hz
    have hb := hlocal (D.chart.symm z) (hhalfOpen z hz.1) (hsymmNe z hz)
    have htranslate := poleLog_eq_poleLog_zero_add D C (D.chart.symm z)
    change 0 ≤ G (D.chart.symm z) - poleLog D 0 (D.chart.symm z) ∧
      G (D.chart.symm z) - poleLog D 0 (D.chart.symm z) ≤ C
    rw [htranslate] at hb
    constructor <;> linarith
  obtain ⟨h, hharm, heq⟩ :=
    exists_harmonic_extension_of_bounded_puncture hR hC hreg hregBounds
  exact ⟨h, by simpa only [c, R] using hharm,
    by simpa only [c, R] using heq⟩

end

end Submission.BorderedDiskUniformization
