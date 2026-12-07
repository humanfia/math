import Submission.Port.RealIrreducible
import Mathlib
import Submission.Obl.symmetric_basin_polynomial_correspondence.Continuation.GreenTools

-- v4.36 port: noncomputable section
noncomputable section


/-!
# The Green function of a Riemann surface carrying a bounded holomorphic function

For a pole `p` of a connected Riemann surface `X`, the Green function `green p` is the upper
envelope of the Perron family `greenFamily p` of nonnegative, compactly supported functions,
subharmonic off `p`, with at most a logarithmic pole at `p`.

If `F : X → ℂ` is holomorphic, `‖F‖ ≤ 1`, `F p = 0` and `F ≢ 0`, every member of the family is
`≤ -log ‖F‖` (maximum principle), so the family is locally bounded off `p` and Perron's principle
(Radó's `IsPerronFamily.surfaceHarmonicOn_perronSup`, applied to rescaled families on small
disks) makes `green p` harmonic on `X \ {p}`. The bound `≤ -log ‖ψ‖` holds for every
holomorphic `ψ` with `‖ψ‖ ≤ 1` and `ψ p = 0`: this is the minimality of the Green function.
-/

open Set Filter Topology Metric Rado
open scoped Pointwise

namespace Submission.Obl.symmetric_basin_polynomial_correspondence.Continuation

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
  [IsManifold (modelWithCornersSelf ℂ ℂ) 1 X]

/-- The Perron family defining the Green function with pole `p`: nonnegative compactly supported
functions, subharmonic off `p`, with at most a logarithmic pole at `p`. -/
def greenFamily (p : X) : Set (X → ℝ) :=
  {v | SurfaceSubharmonicOn v {p}ᶜ ∧ (∀ x, 0 ≤ v x) ∧ (∃ K, IsCompact K ∧ ∀ x ∉ K, v x = 0) ∧
    ∃ C, ∀ᶠ x in 𝓝[≠] p, v x ≤ C - Real.log ‖chartAt ℂ p x - chartAt ℂ p p‖}

/-- The Green function with pole `p`. -/
noncomputable def green (p : X) : X → ℝ := perronSup (greenFamily p)

section Family

variable {p : X}

omit [IsManifold (modelWithCornersSelf ℂ ℂ) 1 X] in
theorem zero_mem_greenFamily (p : X) : (fun _ ↦ (0 : ℝ)) ∈ greenFamily p := by
  refine ⟨surfaceSubharmonicOn_const 0, fun _ ↦ le_rfl, ⟨∅, isCompact_empty, fun _ _ ↦ rfl⟩,
    0, ?_⟩
  filter_upwards [(tendsto_log_norm_chart p).eventually_le_atBot 0] with x hx
  linarith

omit [IsManifold (modelWithCornersSelf ℂ ℂ) 1 X] in
theorem max_mem_greenFamily {v₁ v₂ : X → ℝ} (h₁ : v₁ ∈ greenFamily p) (h₂ : v₂ ∈ greenFamily p) :
    (fun x ↦ max (v₁ x) (v₂ x)) ∈ greenFamily p := by
  obtain ⟨hs₁, hn₁, ⟨K₁, hK₁, hz₁⟩, C₁, hC₁⟩ := h₁
  obtain ⟨hs₂, hn₂, ⟨K₂, hK₂, hz₂⟩, C₂, hC₂⟩ := h₂
  refine ⟨hs₁.max hs₂, fun x ↦ (hn₁ x).trans (le_max_left _ _), ⟨K₁ ∪ K₂, hK₁.union hK₂, ?_⟩,
    max C₁ C₂, ?_⟩
  · intro x hx
    simp only [mem_union, not_or] at hx
    show max (v₁ x) (v₂ x) = 0
    rw [hz₁ x hx.1, hz₂ x hx.2, max_self]
  · filter_upwards [hC₁, hC₂] with x hx₁ hx₂
    exact max_le (hx₁.trans (by linarith [le_max_left C₁ C₂]))
      (hx₂.trans (by linarith [le_max_right C₁ C₂]))

omit [IsManifold (modelWithCornersSelf ℂ ℂ) 1 X] in
theorem replace_mem_greenFamily [T2Space X] {v : X → ℝ} (hv : v ∈ greenFamily p)
    {e : OpenPartialHomeomorph X ℂ} {c : ℂ} {r : ℝ} (hd : IsReplaceDisk e c r {p}ᶜ) :
    surfaceReplace v e c r ∈ greenFamily p := by
  obtain ⟨hs, hn, ⟨K, hK, hz⟩, C, hC⟩ := hv
  have hDc : IsCompact (e.symm '' closedBall c r) := hd.compact_preimage
  have hoff : ∀ x ∉ e.symm '' closedBall c r, surfaceReplace v e c r x = v x :=
    fun x hx ↦ surfaceReplace_eqOn_compl hx
  refine ⟨surfaceReplace_surfaceSubharmonicOn isOpen_compl_singleton hs hd, fun x ↦ ?_,
    ⟨K ∪ e.symm '' closedBall c r, hK.union hDc, fun x hx ↦ ?_⟩, C, ?_⟩
  · by_cases hx : x ∈ e.symm '' closedBall c r
    · exact (hn x).trans (le_surfaceReplace hs hd x (hd.preimage_subset hx))
    · rw [hoff x hx]; exact hn x
  · simp only [mem_union, not_or] at hx
    rw [hoff x hx.2, hz x hx.1]
  · have hpD : p ∉ e.symm '' closedBall c r := fun h ↦ hd.preimage_subset h rfl
    have hnhds : (e.symm '' closedBall c r)ᶜ ∈ 𝓝[≠] p :=
      nhdsWithin_le_nhds (hDc.isClosed.isOpen_compl.mem_nhds hpD)
    filter_upwards [hC, hnhds] with x hx hxD
    rw [hoff x hxD]; exact hx

end Family

section APriori

variable [T2Space X] [ConnectedSpace X] {p : X}

/-- **Minimality.** Every member of the Green family with pole `p` is bounded by `-log ‖ψ‖` for
any holomorphic `ψ` with `‖ψ‖ ≤ 1` vanishing at `p`. -/
theorem greenFamily_le_neg_log_norm {ψ : X → ℂ} (hψ : HolomorphicOn ψ univ)
    (hψ1 : ∀ x, ‖ψ x‖ ≤ 1) (hψp : ψ p = 0) {v : X → ℝ} (hv : v ∈ greenFamily p) {x : X}
    (hxp : x ≠ p) (hx0 : ψ x ≠ 0) : v x ≤ -Real.log ‖ψ x‖ := by
  obtain ⟨hsub, hnn, ⟨K, hK, hKv⟩, C, hC⟩ := hv
  have : LocallyCompactSpace X := Rado.locallyCompactSpace
  have hψc : Continuous ψ := continuousOn_univ.mp hψ.continuousOn
  -- a relatively compact open neighbourhood of `K ∪ {x}`
  obtain ⟨K', hK', hKK'⟩ := exists_compact_superset (hK.union isCompact_singleton)
  set V := interior K'
  have hVo : IsOpen V := isOpen_interior
  have hVc : IsCompact (closure V) :=
    hK'.of_isClosed_subset isClosed_closure (closure_minimal interior_subset hK'.isClosed)
  set U : Set X := V ∩ ({p}ᶜ ∩ {y | ψ y ≠ 0}) with hUdef
  have hUo : IsOpen U :=
    hVo.inter (isOpen_compl_singleton.inter (isOpen_ne_fun hψc continuous_const))
  have hUc : IsCompact (closure U) :=
    hVc.of_isClosed_subset isClosed_closure (closure_mono inter_subset_left)
  have hUne : U ≠ univ := fun h ↦ by
    have hp : p ∈ U := h ▸ mem_univ p
    exact hp.2.1 rfl
  have hxU : x ∈ U := ⟨hKK' (Or.inr rfl), hxp, hx0⟩
  obtain ⟨C', hC', hC'b⟩ := exists_norm_le_mul_chart hψ (mem_univ p) hψp
  have hlogU : SurfaceHarmonicOn (fun y ↦ Real.log ‖ψ y‖) U :=
    surfaceHarmonicOn_log_norm (hψ.mono (subset_univ _)) fun y hy ↦ hy.2.2
  set a := -Real.log ‖ψ x‖ with ha_def
  have ha : 0 ≤ a := by
    simp only [a, neg_nonneg]; exact Real.log_nonpos (norm_nonneg _) (hψ1 x)
  suffices key : ∀ δ > 0, v x + (1 + δ) * Real.log ‖ψ x‖ ≤ 0 by
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    have hδ : 0 < ε / (a + 1) := by positivity
    have h0 := key (ε / (a + 1)) hδ
    have h1 : ε / (a + 1) * a ≤ ε := by
      rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith)]; nlinarith
    have h2 : Real.log ‖ψ x‖ = -a := by simp [a]
    rw [h2] at h0
    nlinarith
  intro δ hδ
  have hw : SurfaceSubharmonicOn (fun y ↦ v y + (1 + δ) * Real.log ‖ψ y‖) U :=
    surfaceSubharmonicOn_add_harmonic (hsub.mono fun y hy ↦ hy.2.1)
      (surfaceHarmonicOn_const_mul _ hlogU)
  have hbd : ∀ q ∈ frontier U, ∀ ε > 0,
      ∀ᶠ y in 𝓝[U] q, v y + (1 + δ) * Real.log ‖ψ y‖ ≤ ε := by
    intro q hq ε hε
    by_cases hqK : q ∈ K
    · have hqV : q ∈ V := hKK' (Or.inl hqK)
      have hqU : q ∉ U := fun h ↦ hq.2 (by rwa [hUo.interior_eq])
      by_cases hqp : q = p
      · -- near the pole: the logarithmic poles compensate
        rw [hqp]
        have hNE : 𝓝[U] p ≤ 𝓝[≠] p := nhdsWithin_mono _ fun y hy ↦ hy.2.1
        have hL := ((tendsto_log_norm_chart p).const_mul_atBot hδ).eventually_le_atBot
          (ε - C - (1 + δ) * Real.log C')
        have hne := (tendsto_chart_nhdsNE p).eventually
          (self_mem_nhdsWithin : {chartAt ℂ p p}ᶜ ∈ 𝓝[≠] (chartAt ℂ p p))
        filter_upwards [hNE hC, hNE hL, hNE hne, nhdsWithin_le_nhds hC'b, self_mem_nhdsWithin]
          with y hy1 hy2 hy3 hy4 hy5
        have hψy : 0 < ‖ψ y‖ := norm_pos_iff.mpr hy5.2.2
        have hζy : 0 < ‖chartAt ℂ p y - chartAt ℂ p p‖ :=
          norm_pos_iff.mpr (sub_ne_zero.mpr hy3)
        have hlog : Real.log ‖ψ y‖ ≤
            Real.log C' + Real.log ‖chartAt ℂ p y - chartAt ℂ p p‖ := by
          rw [← Real.log_mul hC'.ne' hζy.ne']
          exact Real.log_le_log hψy hy4
        have := mul_le_mul_of_nonneg_left hlog (by linarith : (0 : ℝ) ≤ 1 + δ)
        linarith
      · -- near another zero of `ψ`: `log ‖ψ‖ → -∞`
        have hq0 : ψ q = 0 := by
          by_contra h
          exact hqU ⟨hqV, hqp, h⟩
        have hvq : ContinuousAt v q :=
          hsub.continuousOn.continuousAt (isOpen_compl_singleton.mem_nhds hqp)
        have hv1 : ∀ᶠ y in 𝓝 q, v y < v q + 1 := hvq.eventually (eventually_lt_nhds (lt_add_one _))
        have hψq : Tendsto (fun y ↦ ‖ψ y‖) (𝓝[U] q) (𝓝[>] 0) := by
          refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
          · have h1 := (hψc.tendsto q).norm
            rw [hq0, norm_zero] at h1
            exact h1.mono_left nhdsWithin_le_nhds
          · filter_upwards [self_mem_nhdsWithin] with y hy
            exact norm_pos_iff.mpr hy.2.2
        have hlog := ((Real.tendsto_log_nhdsGT_zero.comp hψq).const_mul_atBot
          (by linarith : (0 : ℝ) < 1 + δ)).eventually_le_atBot (ε - v q - 1)
        filter_upwards [nhdsWithin_le_nhds hv1, hlog] with y hy1 hy2
        simp only [Function.comp_apply] at hy2
        linarith
    · -- off the support of `v`
      have hev : ∀ᶠ y in 𝓝 q, y ∉ K := hK.isClosed.isOpen_compl.mem_nhds hqK
      filter_upwards [nhdsWithin_le_nhds hev] with y hy
      rw [hKv y hy, zero_add]
      have : Real.log ‖ψ y‖ ≤ 0 := Real.log_nonpos (norm_nonneg _) (hψ1 y)
      nlinarith
  exact surfaceSubharmonicOn_le_zero_of_limsup hUo hUc hUne hw hbd x hxU

variable {F : X → ℂ}

/-- The Green family is locally uniformly bounded off the pole. -/
theorem greenFamily_locally_bounded (hF : HolomorphicOn F univ) (hF1 : ∀ x, ‖F x‖ ≤ 1)
    (hFp : F p = 0) (hFne : ∃ x, F x ≠ 0) {x₀ : X} (hx₀ : x₀ ≠ p) :
    ∃ s : Set X, IsOpen s ∧ x₀ ∈ s ∧ s ⊆ {p}ᶜ ∧
      ∃ B > 0, ∀ v ∈ greenFamily p, ∀ x ∈ s, v x ≤ B := by
  set e := chartAt ℂ x₀ with he_def
  have he : e ∈ riemannAtlas X := chartAt_mem_riemannAtlas x₀
  have hxe : x₀ ∈ e.source := mem_chart_source ℂ x₀
  set c := e x₀ with hc_def
  -- a punctured neighbourhood of `x₀` free of zeros of `F`
  obtain ⟨W, hW, hWo, hx₀W⟩ := mem_nhds_iff.mp
    (eventually_nhdsWithin_iff.mp (eventually_ne_zero_of_holomorphicOn hF hFne x₀))
  have hN : IsOpen (e.target ∩ e.symm ⁻¹' ({p}ᶜ ∩ W)) :=
    e.isOpen_inter_preimage_symm (isOpen_compl_singleton.inter hWo)
  have hcN : c ∈ e.target ∩ e.symm ⁻¹' ({p}ᶜ ∩ W) :=
    ⟨e.map_source hxe, by rw [mem_preimage, e.left_inv hxe]; exact ⟨hx₀, hx₀W⟩⟩
  obtain ⟨r₀, hr₀, hball⟩ := Metric.isOpen_iff.mp hN c hcN
  set r := r₀ / 2 with hr_def
  have hr : 0 < r := by positivity
  have hcb : closedBall c r ⊆ e.target ∩ e.symm ⁻¹' ({p}ᶜ ∩ W) :=
    (closedBall_subset_ball (by linarith)).trans hball
  have hsph : ∀ z ∈ sphere c r, F (e.symm z) ≠ 0 := by
    intro z hz
    have hzN := hcb (sphere_subset_closedBall hz)
    refine hW hzN.2.2 fun h ↦ ?_
    have : z = c := by rw [← e.right_inv hzN.1, h]
    rw [this, mem_sphere, dist_self] at hz
    exact hr.ne' hz.symm
  have hcont : ContinuousOn (fun z ↦ -Real.log ‖F (e.symm z)‖) (sphere c r) := by
    have hFc : Continuous F := continuousOn_univ.mp hF.continuousOn
    refine ContinuousOn.neg (ContinuousOn.log ?_ fun z hz ↦ norm_ne_zero_iff.mpr (hsph z hz))
    exact (hFc.comp_continuousOn (e.continuousOn_symm.mono
      (sphere_subset_closedBall.trans fun z hz ↦ (hcb hz).1))).norm
  obtain ⟨M, hM⟩ := (isCompact_sphere c r).bddAbove_image hcont
  have hsubCI : closedBall c r ⊆ chartImage e {p}ᶜ := fun z hz ↦
    ⟨e.symm z, ⟨(hcb hz).2.1, e.map_target (hcb hz).1⟩, e.right_inv (hcb hz).1⟩
  refine ⟨e.symm '' ball c r, e.symm.isOpen_image_of_subset_source isOpen_ball
    (fun z hz ↦ (hcb (ball_subset_closedBall hz)).1), ⟨c, mem_ball_self hr, e.left_inv hxe⟩,
    ?_, max M 1, by positivity, ?_⟩
  · rintro _ ⟨z, hz, rfl⟩
    exact (hcb (ball_subset_closedBall hz)).2.1
  · rintro v hv _ ⟨z, hz, rfl⟩
    have hsm : SubMeanOn (v ∘ e.symm) (ball c r) :=
      (hv.1.subMeanOn e he).mono (ball_subset_closedBall.trans hsubCI)
    have hvc : ContinuousOn (v ∘ e.symm) (closure (ball c r)) := by
      rw [closure_ball c hr.ne']
      exact (continuousOn_comp_chart_symm e hv.1.continuousOn).mono hsubCI
    have hfr : ∀ w ∈ frontier (ball c r), (v ∘ e.symm) w ≤ M := by
      intro w hw
      rw [frontier_ball c hr.ne'] at hw
      have hwN := hcb (sphere_subset_closedBall hw)
      exact (greenFamily_le_neg_log_norm hF hF1 hFp hv hwN.2.1 (hsph w hw)).trans
        (hM ⟨w, hw, rfl⟩)
    have := hsm.le_of_frontier_le isOpen_ball isBounded_ball hvc hfr z
      (subset_closure hz)
    exact this.trans (le_max_left _ _)

theorem bddAbove_greenFamily (hF : HolomorphicOn F univ) (hF1 : ∀ x, ‖F x‖ ≤ 1)
    (hFp : F p = 0) (hFne : ∃ x, F x ≠ 0) {x : X} (hx : x ≠ p) :
    BddAbove ((fun v ↦ v x) '' greenFamily p) := by
  obtain ⟨s, -, hxs, -, B, -, hB⟩ := greenFamily_locally_bounded hF hF1 hFp hFne hx
  exact ⟨B, by rintro _ ⟨v, hv, rfl⟩; exact hB v hv x hxs⟩

theorem le_green (hF : HolomorphicOn F univ) (hF1 : ∀ x, ‖F x‖ ≤ 1)
    (hFp : F p = 0) (hFne : ∃ x, F x ≠ 0) {v : X → ℝ} (hv : v ∈ greenFamily p) {x : X}
    (hx : x ≠ p) : v x ≤ green p x :=
  le_csSup (bddAbove_greenFamily hF hF1 hFp hFne hx) ⟨v, hv, rfl⟩

omit [T2Space X] [ConnectedSpace X] [IsManifold (modelWithCornersSelf ℂ ℂ) 1 X] in
theorem green_le {x : X} {M : ℝ} (h : ∀ v ∈ greenFamily p, v x ≤ M) : green p x ≤ M :=
  csSup_le ⟨_, ⟨_, zero_mem_greenFamily p, rfl⟩⟩ (by rintro _ ⟨v, hv, rfl⟩; exact h v hv)

theorem green_nonneg (hF : HolomorphicOn F univ) (hF1 : ∀ x, ‖F x‖ ≤ 1)
    (hFp : F p = 0) (hFne : ∃ x, F x ≠ 0) {x : X} (hx : x ≠ p) : 0 ≤ green p x :=
  le_green hF hF1 hFp hFne (zero_mem_greenFamily p) hx

/-- **Minimality of the Green function.** -/
theorem green_le_neg_log_norm {ψ : X → ℂ} (hψ : HolomorphicOn ψ univ)
    (hψ1 : ∀ x, ‖ψ x‖ ≤ 1) (hψp : ψ p = 0) {x : X} (hxp : x ≠ p) (hx0 : ψ x ≠ 0) :
    green p x ≤ -Real.log ‖ψ x‖ :=
  green_le fun _ hv ↦ greenFamily_le_neg_log_norm hψ hψ1 hψp hv hxp hx0

/-- **Perron's principle** for the Green family: `green p` is harmonic off `p`. -/
theorem surfaceHarmonicOn_green (hF : HolomorphicOn F univ) (hF1 : ∀ x, ‖F x‖ ≤ 1)
    (hFp : F p = 0) (hFne : ∃ x, F x ≠ 0) : SurfaceHarmonicOn (green p) {p}ᶜ := by
  refine surfaceHarmonicOn_of_locally fun x₀ hx₀ ↦ ?_
  obtain ⟨s, hso, hx₀s, hsp, B, hB, hBv⟩ := greenFamily_locally_bounded hF hF1 hFp hFne hx₀
  refine ⟨s, hx₀s, ?_⟩
  have hBi : 0 ≤ B⁻¹ := inv_nonneg.mpr hB.le
  set 𝓕 : Set (X → ℝ) := (fun v ↦ fun x ↦ B⁻¹ * v x) '' greenFamily p with h𝓕def
  have h𝓕 : IsPerronFamily 𝓕 s := by
    refine ⟨⟨_, ⟨_, zero_mem_greenFamily p, rfl⟩⟩, ?_, ?_, ?_, ?_⟩
    · rintro _ ⟨v, hv, rfl⟩
      exact surfaceSubharmonicOn_const_mul hBi (hv.1.mono hsp)
    · rintro _ ⟨v, hv, rfl⟩ x hx
      refine ⟨mul_nonneg hBi (hv.2.1 x), ?_⟩
      rw [inv_mul_le_iff₀ hB, mul_one]
      exact hBv v hv x hx
    · rintro _ ⟨v₁, hv₁, rfl⟩ _ ⟨v₂, hv₂, rfl⟩
      refine ⟨_, max_mem_greenFamily hv₁ hv₂, ?_⟩
      funext x
      exact mul_max_of_nonneg _ _ hBi
    · rintro _ ⟨v, hv, rfl⟩ e c r hd
      have hd' : IsReplaceDisk e c r {p}ᶜ :=
        ⟨hd.mem_atlas, hd.r_pos, hd.closedBall_subset, hd.preimage_subset.trans hsp⟩
      exact ⟨_, replace_mem_greenFamily hv hd', (surfaceReplace_const_mul hd' hv.1 B⁻¹).symm⟩
  have hharm := h𝓕.surfaceHarmonicOn_perronSup hso
  have heq : EqOn (green p) (fun x ↦ B * perronSup 𝓕 x) s := by
    intro x hx
    have himg : (fun g ↦ g x) '' 𝓕 = B⁻¹ • ((fun v ↦ v x) '' greenFamily p) := by
      ext y
      constructor
      · rintro ⟨_, ⟨v, hv, rfl⟩, rfl⟩
        exact ⟨v x, ⟨v, hv, rfl⟩, rfl⟩
      · rintro ⟨_, ⟨v, hv, rfl⟩, rfl⟩
        exact ⟨_, ⟨v, hv, rfl⟩, rfl⟩
    simp only [green, perronSup]
    rw [himg, Real.sSup_smul_of_nonneg hBi, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hB.ne',
      one_mul]
  exact surfaceHarmonicOn_congr hso (surfaceHarmonicOn_const_mul B hharm) heq

end APriori

end Submission.Obl.symmetric_basin_polynomial_correspondence.Continuation
