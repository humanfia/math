import Submission.BorderedDiskUniformization.GreenSingularity
import Submission.ThirdParty.LeanPool.Rado.Surface.Germs
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.Trigonometric

/-!
# Local holomorphic branches of the Green radius

The exponential of a local harmonic conjugate has modulus `exp (-G)`.  At the
pole, the removable regular part supplies the missing linear factor, so the
same modulus has a holomorphic branch with one simple zero.
-/

open LeanEval.Geometry Set Topology Metric Filter Complex
open scoped Manifold Topology

namespace Submission.BorderedDiskUniformization

open Submission ComplexCoordinateDisk Rado

noncomputable section

/-- The radius prescribed by a Green function, with its removable value at the
pole filled in. -/
noncomputable def greenRadius {X : Type*} (G : X → ℝ) (a : X) (x : X) : ℝ := by
  classical
  exact if x = a then 0 else Real.exp (-G x)

/-- A local holomorphic branch whose norm is the Green radius. -/
def IsGreenBranch
    {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    (G : X → ℝ) (a : X) (F : X → ℂ) (V : Set X) : Prop :=
  HolomorphicOn F V ∧ ∀ x ∈ V, ‖F x‖ = greenRadius G a x

namespace IsGreenBranch

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
  {G : X → ℝ} {a : X} {F : X → ℂ} {V W : Set X}

theorem holomorphicOn (hF : IsGreenBranch G a F V) : HolomorphicOn F V := hF.1

theorem norm_eq (hF : IsGreenBranch G a F V) {x : X} (hx : x ∈ V) :
    ‖F x‖ = greenRadius G a x := hF.2 x hx

theorem mono (hF : IsGreenBranch G a F V) (hWV : W ⊆ V) :
    IsGreenBranch G a F W :=
  ⟨hF.1.mono hWV, fun x hx ↦ hF.2 x (hWV hx)⟩

theorem const_mul (hF : IsGreenBranch G a F V) {c : ℂ} (hc : ‖c‖ = 1) :
    IsGreenBranch G a (fun x ↦ c * F x) V := by
  constructor
  · intro x hx
    apply (analyticAt_const.mul (hF.1 x hx)).congr
    exact Eventually.of_forall fun _ ↦ rfl
  · intro x hx
    rw [norm_mul, hc, one_mul, hF.2 x hx]

end IsGreenBranch

/-- Exponentiating a local conjugate of `G` gives a Green branch away from the
pole. -/
theorem isGreenBranch_exp_neg_conjugate
    {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    [IsManifold mℂ 1 X]
    {G : X → ℝ} {a : X} {P : X → ℂ} {V : Set X}
    (haV : a ∉ V) (hP : IsConjugate G P V) :
    IsGreenBranch G a (fun x ↦ Complex.exp (-P x)) V := by
  constructor
  · intro x hx
    apply (hP.1 x hx).neg.cexp.congr
    exact Eventually.of_forall fun _ ↦ rfl
  · intro x hx
    rw [Complex.norm_exp, neg_re, hP.2 x hx, greenRadius,
      if_neg (ne_of_mem_of_not_mem hx haV)]

/-- Every non-pole point has a connected Green-branch neighbourhood. -/
theorem exists_greenBranch_away
    {X : Type*} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
    [IsManifold mℂ 1 X]
    {G : X → ℝ} {U : Set X} {a x : X}
    (hU : IsOpen U) (hG : SurfaceHarmonicOn G (U \ {a}))
    (hxU : x ∈ U) (hxa : x ≠ a) :
    ∃ V F, IsOpen V ∧ IsPreconnected V ∧ x ∈ V ∧ V ⊆ U ∧ a ∉ V ∧
      IsGreenBranch G a F V := by
  have hx : x ∈ U \ {a} := ⟨hxU, by simpa only [mem_singleton_iff] using hxa⟩
  obtain ⟨V, P, hVo, hVc, hxV, hVsub, hP⟩ :=
    exists_conjugate hG (hU.sdiff isClosed_singleton) hx
  refine ⟨V, fun y ↦ Complex.exp (-P y), hVo, hVc, hxV,
    hVsub.trans sdiff_subset, ?_, ?_⟩
  · intro ha
    exact (hVsub ha).2 (mem_singleton a)
  · exact isGreenBranch_exp_neg_conjugate (fun ha ↦ (hVsub ha).2 (mem_singleton a)) hP

/-- A planar holomorphic function of constant unit norm on a nonempty
preconnected open set is constant. -/
theorem analyticOnNhd_eq_const_of_norm_eq_one
    {f : ℂ → ℂ} {S : Set ℂ}
    (hSo : IsOpen S) (hSc : IsPreconnected S) (hSne : S.Nonempty)
    (hf : AnalyticOnNhd ℂ f S) (hnorm : ∀ z ∈ S, ‖f z‖ = 1) :
    ∃ c : ℂ, ‖c‖ = 1 ∧ EqOn f (fun _ ↦ c) S := by
  obtain ⟨z, hz⟩ := hSne
  have hmax : IsMaxOn (norm ∘ f) S z := by
    intro w hw
    change ‖f w‖ ≤ ‖f z‖
    rw [hnorm w hw, hnorm z hz]
  refine ⟨f z, hnorm z hz, ?_⟩
  exact Complex.eqOn_of_isPreconnected_of_isMaxOn_norm hSc hSo
    hf.differentiableOn hz hmax

/-- Two local Green branches through the same point differ near that point by
one complex scalar of norm one.  At the pole, the equality on the punctured
chart ball extends across the common zero by continuity of the norm identity. -/
theorem IsGreenBranch.eventuallyEq_const_mul
    {X : Type*} [TopologicalSpace X] [T2Space X]
    [ChartedSpace ℂ X] [IsManifold mℂ 1 X]
    {G : X → ℝ} {a : X} {F₁ F₂ : X → ℂ} {V₁ V₂ : Set X} {y : X}
    (hV₁o : IsOpen V₁) (hV₂o : IsOpen V₂)
    (hF₁ : IsGreenBranch G a F₁ V₁) (hF₂ : IsGreenBranch G a F₂ V₂)
    (hy₁ : y ∈ V₁) (hy₂ : y ∈ V₂) :
    ∃ c : ℂ, ‖c‖ = 1 ∧ F₁ =ᶠ[𝓝 y] fun x ↦ c * F₂ x := by
  let e := chartAt ℂ y
  have he : e ∈ riemannAtlas X := chartAt_mem_riemannAtlas y
  by_cases hya : y = a
  · subst y
    have hOopen : IsOpen ((V₁ ∩ V₂) ∩ e.source) :=
      (hV₁o.inter hV₂o).inter e.open_source
    have haO : a ∈ (V₁ ∩ V₂) ∩ e.source :=
      ⟨⟨hy₁, hy₂⟩, mem_chart_source ℂ a⟩
    have himg : IsOpen (e '' ((V₁ ∩ V₂) ∩ e.source)) :=
      e.isOpen_image_of_subset_source hOopen inter_subset_right
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp himg (e a) ⟨a, haO, rfl⟩
    let B : Set ℂ := ball (e a) r
    let S : Set ℂ := {z | 0 < dist z (e a) ∧ dist z (e a) < r}
    have hSopen : IsOpen S := by
      exact (isOpen_lt continuous_const ((continuous_id (X := ℂ)).dist continuous_const)).and
        (isOpen_lt ((continuous_id (X := ℂ)).dist continuous_const) continuous_const)
    have hSpath : IsPathConnected S := by
      simpa only [S] using
        (isPathConnected_complex_annulus (c := e a) (r := (0 : ℝ)) (R := r)
          (le_refl 0) hr)
    have hSB : S ⊆ B := fun z hz ↦ hz.2
    have hsymm_mem : ∀ z ∈ B, e.symm z ∈ (V₁ ∩ V₂) ∩ e.source := by
      intro z hz
      obtain ⟨x, hx, hxeq⟩ := hball hz
      rw [← hxeq, e.left_inv hx.2]
      exact hx
    have htarget : B ⊆ e.target := fun z hz ↦ by
      obtain ⟨x, hx, rfl⟩ := hball hz
      exact e.map_source hx.2
    have hne : ∀ z ∈ S, e.symm z ≠ a := by
      intro z hz hza
      have := e.right_inv (htarget (hSB hz))
      rw [hza] at this
      exact (ne_of_gt hz.1) (dist_eq_zero.mpr this.symm)
    have hA₁ : AnalyticOnNhd ℂ (F₁ ∘ e.symm) S := by
      intro z hz
      have hm := hsymm_mem z (hSB hz)
      have h := hF₁.1.analyticAt_comp_symm he
        (x := e.symm z) ⟨hm.1.1, hm.2⟩
      rwa [e.right_inv (htarget (hSB hz))] at h
    have hA₂ : AnalyticOnNhd ℂ (F₂ ∘ e.symm) S := by
      intro z hz
      have hm := hsymm_mem z (hSB hz)
      have h := hF₂.1.analyticAt_comp_symm he
        (x := e.symm z) ⟨hm.1.2, hm.2⟩
      rwa [e.right_inv (htarget (hSB hz))] at h
    have hF₂ne : ∀ z ∈ S, (F₂ ∘ e.symm) z ≠ 0 := by
      intro z hz
      apply norm_pos_iff.mp
      rw [Function.comp_apply, hF₂.2 _ (hsymm_mem z (hSB hz)).1.2,
        greenRadius, if_neg (hne z hz)]
      exact Real.exp_pos _
    let q : ℂ → ℂ := fun z ↦ (F₁ ∘ e.symm) z / (F₂ ∘ e.symm) z
    have hqA : AnalyticOnNhd ℂ q S := hA₁.div hA₂ hF₂ne
    have hqnorm : ∀ z ∈ S, ‖q z‖ = 1 := by
      intro z hz
      have hm := hsymm_mem z (hSB hz)
      change ‖F₁ (e.symm z) / F₂ (e.symm z)‖ = 1
      rw [norm_div,
        hF₁.2 _ hm.1.1, hF₂.2 _ hm.1.2]
      exact div_self (ne_of_gt (by
        rw [greenRadius, if_neg (hne z hz)]
        exact Real.exp_pos _))
    obtain ⟨c, hc, hqc⟩ := analyticOnNhd_eq_const_of_norm_eq_one
      hSopen hSpath.isConnected.isPreconnected hSpath.isConnected.nonempty hqA hqnorm
    refine ⟨c, hc, ?_⟩
    have hN : e.source ∩ e ⁻¹' B ∈ 𝓝 a := by
      exact (e.continuousOn.isOpen_inter_preimage e.open_source isOpen_ball).mem_nhds
        ⟨mem_chart_source ℂ a, Set.mem_preimage.mpr (mem_ball_self hr)⟩
    filter_upwards [hN] with x hx
    by_cases hxa : x = a
    · subst x
      have hz₁ : F₁ a = 0 := norm_eq_zero.mp <| by
        rw [hF₁.2 a hy₁, greenRadius, if_pos rfl]
      have hz₂ : F₂ a = 0 := norm_eq_zero.mp <| by
        rw [hF₂.2 a hy₂, greenRadius, if_pos rfl]
      rw [hz₁, hz₂, mul_zero]
    · have hexne : e x ≠ e a := fun h ↦
        hxa (e.injOn hx.1 (mem_chart_source ℂ a) h)
      have hexS : e x ∈ S := ⟨dist_pos.mpr hexne, hx.2⟩
      have hratio := hqc hexS
      change F₁ (e.symm (e x)) / F₂ (e.symm (e x)) = c at hratio
      rw [e.left_inv hx.1] at hratio
      have h₂ne : F₂ x ≠ 0 := by
        apply norm_pos_iff.mp
        have hxm := hsymm_mem (e x) hx.2
        have hxV₂ : x ∈ V₂ := by
          simpa only [e.left_inv hx.1] using hxm.1.2
        rw [hF₂.2 x hxV₂, greenRadius, if_neg hxa]
        exact Real.exp_pos _
      exact (div_eq_iff h₂ne).mp hratio
  · let O : Set X := ((V₁ ∩ V₂) ∩ {a}ᶜ) ∩ e.source
    have hOopen : IsOpen O :=
      ((hV₁o.inter hV₂o).inter isOpen_compl_singleton).inter e.open_source
    have hyO : y ∈ O :=
      ⟨⟨⟨hy₁, hy₂⟩, by simpa only [mem_compl_iff, mem_singleton_iff] using hya⟩,
        mem_chart_source ℂ y⟩
    have himg : IsOpen (e '' O) :=
      e.isOpen_image_of_subset_source hOopen inter_subset_right
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp himg (e y) ⟨y, hyO, rfl⟩
    let B : Set ℂ := ball (e y) r
    have hsymm_mem : ∀ z ∈ B, e.symm z ∈ O := by
      intro z hz
      obtain ⟨x, hx, hxeq⟩ := hball hz
      rw [← hxeq, e.left_inv hx.2]
      exact hx
    have htarget : B ⊆ e.target := fun z hz ↦ by
      obtain ⟨x, hx, rfl⟩ := hball hz
      exact e.map_source hx.2
    have hne : ∀ z ∈ B, e.symm z ≠ a := fun z hz ↦ by
      exact (hsymm_mem z hz).1.2
    have hA₁ : AnalyticOnNhd ℂ (F₁ ∘ e.symm) B := by
      intro z hz
      have hm := hsymm_mem z hz
      have h := hF₁.1.analyticAt_comp_symm he
        (x := e.symm z) ⟨hm.1.1.1, hm.2⟩
      rwa [e.right_inv (htarget hz)] at h
    have hA₂ : AnalyticOnNhd ℂ (F₂ ∘ e.symm) B := by
      intro z hz
      have hm := hsymm_mem z hz
      have h := hF₂.1.analyticAt_comp_symm he
        (x := e.symm z) ⟨hm.1.1.2, hm.2⟩
      rwa [e.right_inv (htarget hz)] at h
    have hF₂ne : ∀ z ∈ B, (F₂ ∘ e.symm) z ≠ 0 := by
      intro z hz
      apply norm_pos_iff.mp
      rw [Function.comp_apply, hF₂.2 _ (hsymm_mem z hz).1.1.2,
        greenRadius, if_neg (hne z hz)]
      exact Real.exp_pos _
    let q : ℂ → ℂ := fun z ↦ (F₁ ∘ e.symm) z / (F₂ ∘ e.symm) z
    have hqA : AnalyticOnNhd ℂ q B := hA₁.div hA₂ hF₂ne
    have hqnorm : ∀ z ∈ B, ‖q z‖ = 1 := by
      intro z hz
      have hm := hsymm_mem z hz
      change ‖F₁ (e.symm z) / F₂ (e.symm z)‖ = 1
      rw [norm_div,
        hF₁.2 _ hm.1.1.1, hF₂.2 _ hm.1.1.2]
      exact div_self (ne_of_gt (by
        rw [greenRadius, if_neg (hne z hz)]
        exact Real.exp_pos _))
    obtain ⟨c, hc, hqc⟩ := analyticOnNhd_eq_const_of_norm_eq_one
      isOpen_ball (convex_ball (e y) r).isPreconnected
      ⟨e y, mem_ball_self hr⟩ hqA hqnorm
    refine ⟨c, hc, ?_⟩
    have hN : e.source ∩ e ⁻¹' B ∈ 𝓝 y := by
      exact (e.continuousOn.isOpen_inter_preimage e.open_source isOpen_ball).mem_nhds
        ⟨mem_chart_source ℂ y, Set.mem_preimage.mpr (mem_ball_self hr)⟩
    filter_upwards [hN] with x hx
    have hratio := hqc hx.2
    change F₁ (e.symm (e x)) / F₂ (e.symm (e x)) = c at hratio
    rw [e.left_inv hx.1] at hratio
    have h₂ne : F₂ x ≠ 0 := by
      apply norm_pos_iff.mp
      have hxm := hsymm_mem (e x) hx.2
      have hxV₂ : x ∈ V₂ := by
        simpa only [e.left_inv hx.1] using hxm.1.1.2
      have hxa' : x ≠ a := by
        simpa only [e.left_inv hx.1, mem_compl_iff, mem_singleton_iff] using hxm.1.2
      rw [hF₂.2 x hxV₂, greenRadius, if_neg hxa']
      exact Real.exp_pos _
    exact (div_eq_iff h₂ne).mp hratio

/-- The explicit holomorphic branch obtained from a holomorphic potential of
the removable regular part in the pole chart. -/
def poleGreenBranch
    {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    (D : ComplexCoordinateDisk X) (H : ℂ → ℂ) (x : X) : ℂ :=
  ((D.chart x - D.chart D.center) / (D.radius / 2 : ℂ)) *
    Complex.exp (-H (D.chart x))

/-- The regular-part extension yields a Green branch on a coordinate
neighbourhood of the pole.  Its chart representative has the expected
nonzero linear coefficient. -/
theorem exists_greenBranch_at_pole
    {X : Type*} [TopologicalSpace X] [T2Space X]
    [ChartedSpace ℂ X] [IsManifold mℂ 1 X]
    (K : AmbientC1CompactSurface X)
    (D : ComplexCoordinateDisk X) (G : X → ℝ) (C : ℝ) (a : X)
    (hcenter : D.center = a) (hDK : D.carrier ⊆ interior K.carrier)
    (hC : 0 ≤ C)
    (hG : SurfaceHarmonicOn G (interior K.carrier \ {a}))
    (hlocal : ∀ x ∈ (halfCoordinateDisk D).openCarrier, x ≠ a →
      poleLog D 0 x ≤ G x ∧ G x ≤ poleLog D C x) :
    ∃ V F, IsOpen V ∧ IsPreconnected V ∧ a ∈ V ∧
      V ⊆ interior K.carrier ∧ IsGreenBranch G a F V ∧
      F a = 0 ∧
      AnalyticAt ℂ (F ∘ D.chart.symm) (D.chart D.center) ∧
      deriv (F ∘ D.chart.symm) (D.chart D.center) ≠ 0 := by
  obtain ⟨h, hharm, hheq⟩ :=
    exists_harmonic_greenRegularPart K D G C a hcenter hDK hC hG hlocal
  let c : ℂ := D.chart D.center
  let R : ℝ := (D.radius / 2) / 2
  have hR : 0 < R := by dsimp only [R]; linarith [D.radius_pos]
  obtain ⟨H, hHan, hHre⟩ := hharm.exists_analyticOnNhd_ball_re_eq
  let V : Set X := D.chart.symm '' ball c R
  let F : X → ℂ := poleGreenBranch D H
  have hRle : R ≤ D.radius := by dsimp only [R]; linarith [D.radius_pos]
  have htarget : ball c R ⊆ D.chart.target := by
    intro z hz
    apply D.openBall_subset_target
    exact ball_subset_ball hRle (by simpa only [c] using hz)
  have hVo : IsOpen V :=
    D.chart.symm.isOpen_image_of_subset_source isOpen_ball
      (by simpa only [OpenPartialHomeomorph.symm_source] using htarget)
  have hVc : IsPreconnected V :=
    (convex_ball c R).isPreconnected.image _
      (D.chart.symm.continuousOn.mono
        (by simpa only [OpenPartialHomeomorph.symm_source] using htarget))
  have haV : a ∈ V := by
    refine ⟨c, mem_ball_self hR, ?_⟩
    dsimp only [c]
    rw [D.chart.left_inv (mem_chart_source ℂ D.center), hcenter]
  have hVsource : V ⊆ D.chart.source := by
    rintro x ⟨z, hz, rfl⟩
    exact D.chart.map_target (htarget hz)
  have hVsub : V ⊆ interior K.carrier := by
    rintro x ⟨z, hz, rfl⟩
    apply hDK
    apply interior_subset
    apply halfCoordinateDisk_carrier_subset_interior D
    apply (halfCoordinateDisk D).openCarrier_subset_carrier
    refine ⟨z, ?_, rfl⟩
    change z ∈ ball (D.chart D.center) (D.radius / 2)
    have hRhalf : R ≤ D.radius / 2 := by
      dsimp only [R]
      linarith [D.radius_pos]
    apply ball_subset_ball hRhalf
    simpa only [c, R] using hz
  have hFchart : ∀ z ∈ ball c R,
      F (D.chart.symm z) =
        ((z - c) / (D.radius / 2 : ℂ)) * Complex.exp (-H z) := by
    intro z hz
    have hzt := htarget hz
    simp only [F, poleGreenBranch, D.chart.right_inv hzt, c]
  have hFhol : HolomorphicOn F V := by
    intro x hx
    have hxsrc := hVsource hx
    obtain ⟨z, hz, hzx⟩ := hx
    have hzt := htarget hz
    have hcoord : D.chart x = z := by
      rw [← hzx, D.chart.right_inv hzt]
    have hlocalAnalytic : AnalyticAt ℂ
        (fun w : ℂ ↦ ((w - c) / (D.radius / 2 : ℂ)) * Complex.exp (-H w))
        (D.chart x) := by
      have hden : (D.radius / 2 : ℂ) ≠ 0 := by
        exact_mod_cast (half_pos D.radius_pos).ne'
      exact ((analyticAt_id.sub analyticAt_const).div analyticAt_const hden).mul
        (by rw [hcoord]; exact (hHan z hz).neg.cexp)
    have htrans : AnalyticAt ℂ
        (D.chart ∘ (chartAt ℂ x).symm)
        (chartAt ℂ x x) :=
      transition_analyticAt (chartAt_mem_riemannAtlas x)
        (chartAt_mem_riemannAtlas D.center)
        ⟨mem_chart_source ℂ x, hxsrc⟩
    have hval : (D.chart ∘ (chartAt ℂ x).symm) (chartAt ℂ x x) = D.chart x := by
      simp only [Function.comp_apply,
        (chartAt ℂ x).left_inv (mem_chart_source ℂ x)]
    rw [← hval] at hlocalAnalytic
    have hcomp := hlocalAnalytic.comp htrans
    simpa only [F, poleGreenBranch, Function.comp_def] using hcomp
  have hFnorm : ∀ x ∈ V, ‖F x‖ = greenRadius G a x := by
    rintro x ⟨z, hz, rfl⟩
    rw [hFchart z hz]
    by_cases hzc : z = c
    · subst z
      have hsymm : D.chart.symm c = a := by
        dsimp only [c]
        rw [D.chart.left_inv (mem_chart_source ℂ D.center), hcenter]
      rw [greenRadius, if_pos hsymm]
      simp
    · have hzne : D.chart.symm z ≠ a := by
        intro heq
        have := D.chart.right_inv (htarget hz)
        rw [heq, ← hcenter] at this
        exact hzc this.symm
      have hzpunct : z ∈ ball c R \ {c} :=
        ⟨hz, by simpa only [mem_singleton_iff] using hzc⟩
      have hreg := hheq hzpunct
      have hre := hHre hz
      have hnormpos : 0 < ‖z - c‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hzc)
      have hscale : 0 < D.radius / 2 := half_pos D.radius_pos
      have hnormscale : ‖(D.radius / 2 : ℂ)‖ = D.radius / 2 := by
        rw [norm_div, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos D.radius_pos, norm_ofNat]
      rw [norm_mul, norm_div, hnormscale, Complex.norm_exp, neg_re,
        show (H z).re = h z from hre]
      simp only [greenRadius, if_neg hzne]
      change ‖z - c‖ / (D.radius / 2) * Real.exp (-h z) = Real.exp (-G (D.chart.symm z))
      have hpole : poleLog D 0 (D.chart.symm z) =
          Real.log (D.radius / 2) - Real.log ‖z - c‖ := by
        rw [poleLog, D.chart.right_inv (htarget hz)]
        ring
      rw [greenRegularPart] at hreg
      have hGexpr : G (D.chart.symm z) = poleLog D 0 (D.chart.symm z) + h z := by
        linarith
      rw [hGexpr]
      rw [show -(poleLog D 0 (D.chart.symm z) + h z) =
          (Real.log ‖z - c‖ - Real.log (D.radius / 2)) - h z by
        rw [hpole]; ring]
      rw [Real.exp_sub, Real.exp_sub, Real.exp_log hnormpos,
        Real.exp_log hscale]
      rw [Real.exp_neg]
      simp only [div_eq_mul_inv]
  have hFa : F a = 0 := by
    rw [← hcenter]
    simp [F, poleGreenBranch]
  have hrepAnalytic : AnalyticAt ℂ (F ∘ D.chart.symm) c := by
    have hden : (D.radius / 2 : ℂ) ≠ 0 := by
      exact_mod_cast (half_pos D.radius_pos).ne'
    have hraw : AnalyticAt ℂ
        (fun w : ℂ ↦ ((w - c) / (D.radius / 2 : ℂ)) * Complex.exp (-H w)) c :=
      ((analyticAt_id.sub analyticAt_const).div analyticAt_const hden).mul
        (hHan c (mem_ball_self hR)).neg.cexp
    apply hraw.congr
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_self hR)] with z hz
    exact (hFchart z hz).symm
  have hderiv : deriv (F ∘ D.chart.symm) c ≠ 0 := by
    have hden : (D.radius / 2 : ℂ) ≠ 0 := by
      exact_mod_cast (half_pos D.radius_pos).ne'
    have heq : (F ∘ D.chart.symm) =ᶠ[𝓝 c]
        fun w : ℂ ↦ ((w - c) / (D.radius / 2 : ℂ)) * Complex.exp (-H w) := by
      filter_upwards [isOpen_ball.mem_nhds (mem_ball_self hR)] with z hz
      exact hFchart z hz
    rw [Filter.EventuallyEq.deriv_eq heq]
    have hHdiff : DifferentiableAt ℂ H c := (hHan c (mem_ball_self hR)).differentiableAt
    have hq : HasDerivAt (fun w : ℂ ↦ (w - c) / (D.radius / 2 : ℂ))
        (1 / (D.radius / 2 : ℂ)) c :=
      (hasDerivAt_id c).sub_const c |>.div_const (D.radius / 2 : ℂ)
    have hE : HasDerivAt (fun w : ℂ ↦ Complex.exp (-H w))
        (Complex.exp (-H c) * (-deriv H c)) c := by
      simpa only [Pi.neg_apply] using hHdiff.hasDerivAt.neg.cexp
    have hprod := hq.mul hE
    have hformula : deriv
        (fun w : ℂ ↦ ((w - c) / (D.radius / 2 : ℂ)) * Complex.exp (-H w)) c =
        (1 / (D.radius / 2 : ℂ)) * Complex.exp (-H c) := by
      change deriv ((fun w : ℂ ↦ (w - c) / (D.radius / 2 : ℂ)) *
        (fun w : ℂ ↦ Complex.exp (-H w))) c = _
      rw [hprod.deriv]
      simp only [sub_self, zero_div, zero_mul, add_zero]
    rw [hformula]
    exact mul_ne_zero (div_ne_zero one_ne_zero hden) (Complex.exp_ne_zero _)
  exact ⟨V, F, hVo, hVc, haV, hVsub, ⟨hFhol, hFnorm⟩, hFa,
    by simpa only [c] using hrepAnalytic, by simpa only [c] using hderiv⟩

end

end Submission.BorderedDiskUniformization
