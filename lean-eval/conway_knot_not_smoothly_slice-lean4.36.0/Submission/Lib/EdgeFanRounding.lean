-- Adapted from: here:o107
import Submission.Lib.SmoothFaceSplicing
import Submission.Lib.AffineApproximation.Lipschitz
import Submission.Lib.ProjectedCurveSmoothing
import Submission.Lib.SmoothNormalDisks

/-! Relative rounding of a finite family of sectors along an edge. Taylor replacement along a compact part of the edge has arbitrarily small Lipschitz constant. A normalized transverse fan admits an injective disk cap with smooth regular sector formulas and radial end behavior. -/

namespace Submission.Lib.EdgeFanRounding

open Function Filter Set Metric
open scoped Topology ContDiff NNReal

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Keep the value on a projected affine flat and the linear Taylor term in
its normal directions. Coordinates are translated to make the flat linear. -/
noncomputable def normalTaylor (P : E →L[ℝ] E) (u : E → F) (x : E) : F :=
  u (P x) + fderiv ℝ u (P x) (x-P x)

theorem normalTaylor_smooth (P : E →L[ℝ] E) {u : E → F} {x : E}
    (hu : ContDiffAt ℝ ∞ u (P x)) : ContDiffAt ℝ ∞ (normalTaylor P u) x := by
  have hD : ContDiffAt ℝ ∞ (fderiv ℝ u) (P x) := hu.fderiv_right (by simp)
  exact (hu.comp x P.contDiff.contDiffAt).add (((hD.comp x P.contDiff.contDiffAt).clm_apply
    (contDiffAt_id.sub P.contDiff.contDiffAt)))

/-- At every fixed point of the projection the first jet agrees in all
directions, including those tangent to the flat. -/
theorem normalTaylor_first_jet (P : E →L[ℝ] E) {u : E → F} {x : E} (hx : P x = x)
    (hu : ContDiffAt ℝ ∞ u x) :
    normalTaylor P u x = u x ∧ fderiv ℝ (normalTaylor P u) x = fderiv ℝ u x := by
  refine ⟨by simp [normalTaylor,hx], ?_⟩
  have hP : ContDiffAt ℝ ∞ u (P x) := by rwa [hx]
  have hD : ContDiffAt ℝ ∞ (fderiv ℝ u) (P x) := hP.fderiv_right (by simp)
  have outer := (hP.differentiableAt (by simp)).hasFDerivAt.comp x P.hasFDerivAt
  have coeff := (hD.differentiableAt (by simp)).hasFDerivAt.comp x P.hasFDerivAt
  have displacement := (hasFDerivAt_id (𝕜 := ℝ) x).fun_sub P.hasFDerivAt
  have d := outer.fun_add (coeff.clm_apply displacement)
  rw [show fderiv ℝ (normalTaylor P u) x = _ from d.fderiv]
  ext v
  change fderiv ℝ u (P x) (P v) +
    ((fderiv ℝ u (P x)) (v-P v) + (fderiv ℝ (fderiv ℝ u) (P x) (P v)) (x-P x)) = _
  rw [hx,sub_self,map_zero,add_zero,map_sub]
  abel

/-- On small balls centered in a compact set where both a function and its
derivative vanish, its value is bounded by an arbitrarily small multiple of
the distance to the center. The derivative obeys the same uniform bound. -/
theorem compact_zero_jet_bound {K N : Set E} (hK : IsCompact K) (ho : IsOpen N) (hKN : K ⊆ N)
    {g : E → F} (hg : ContDiffOn ℝ 1 g N) (zero : ∀ y ∈ K, g y = 0 ∧ fderiv ℝ g y = 0)
    {ε : ℝ} (hε : 0 < ε) : ∃ r > 0, ∀ y ∈ K, ∀ x ∈ closedBall y r,
      x ∈ N ∧ ‖fderiv ℝ g x‖ < ε ∧ ‖g x‖ ≤ ε*‖x-y‖ := by
  let A := {x : E | x ∈ N ∧ ‖fderiv ℝ g x‖ < ε}
  have inside : K ⊆ interior A := by
    intro y hy
    have d := (hg.contDiffAt (ho.mem_nhds (hKN hy))).continuousAt_fderiv (by simp)
    have b : ∀ᶠ x in 𝓝 y, ‖fderiv ℝ g x‖ < ε :=
      d.norm.eventually_lt continuousAt_const (by simpa [(zero y hy).2] using hε)
    exact mem_interior_iff_mem_nhds.mpr (Filter.inter_mem (ho.mem_nhds (hKN hy)) b)
  obtain ⟨r, hr, sub⟩ := hK.exists_cthickening_subset_open isOpen_interior inside
  refine ⟨r,hr,?_⟩
  intro y hy x hx
  have covered : closedBall y r ⊆ A :=
    (closedBall_subset_cthickening hy r).trans (sub.trans interior_subset)
  have b := (convex_closedBall y r).norm_image_sub_le_of_norm_hasFDerivWithin_le
    (fun z hz => ((hg.contDiffAt (ho.mem_nhds (covered hz).1)).differentiableAt one_ne_zero).hasFDerivAt.hasFDerivWithinAt)
    (fun z hz => (covered hz).2.le) (mem_closedBall_self hr.le) hx
  rw [(zero y hy).1, sub_zero] at b
  exact ⟨(covered hx).1,(covered hx).2,b⟩

/-- Apply a fixed cutoff to the normal displacement at scale r. -/
noncomputable def tubularCutoff (β : E → ℝ) (P : E →L[ℝ] E) (r : ℝ) (x : E) : ℝ :=
  β (r⁻¹ • (x - P x))

/-- Uniform smallness of a localized zero jet along a compact flat. Only
the projection of the point needs to lie in the compact base. -/
theorem small_tubular_cutoff {K N : Set E} (hK : IsCompact K) (ho : IsOpen N) (hKN : K ⊆ N)
    (P : E →L[ℝ] E) {g : E → F} (hg : ContDiffOn ℝ 1 g N)
    (zero : ∀ y ∈ K, g y = 0 ∧ fderiv ℝ g y = 0)
    {β : E → ℝ} (hβ : ContDiff ℝ 1 β) (rangeβ : ∀ z, ‖β z‖ ≤ 1)
    (supportβ : ∀ z, 1 ≤ ‖z‖ → β z = 0) {C : ℝ} (hC : 0 ≤ C)
    (boundβ : ∀ z, ‖fderiv ℝ β z‖ ≤ C) {ε : ℝ} (hε : 0 < ε) :
    ∃ R > 0, ∀ r : ℝ, 0 < r → r ≤ R → ∀ x, P x ∈ K →
      ‖fderiv ℝ (fun z => tubularCutoff β P r z • g z) x‖ ≤ ε := by
  let Q := ContinuousLinearMap.id ℝ E - P
  let η := ε / (1 + C*‖Q‖)
  have den : 0 < 1 + C*‖Q‖ := by positivity
  have hη : 0 < η := div_pos hε den
  obtain ⟨R, hR, small⟩ := compact_zero_jet_bound hK ho hKN hg zero hη
  refine ⟨R,hR,?_⟩
  intro r hr hrR x hx
  by_cases tube : ‖Q x‖ ≤ r
  · have band : x ∈ closedBall (P x) R := by
      rw [mem_closedBall, dist_eq_norm]
      exact tube.trans hrR
    obtain ⟨xN, deriv, value⟩ := small (P x) hx x band
    let A := r⁻¹ • Q
    have da : HasFDerivAt (tubularCutoff β P r) ((fderiv ℝ β (A x)).comp A) x :=
      (hβ.differentiable one_ne_zero _).hasFDerivAt.comp x A.hasFDerivAt
    have dg := ((hg.contDiffAt (ho.mem_nhds xN)).differentiableAt one_ne_zero).hasFDerivAt
    have val : ‖g x‖ ≤ η*r := value.trans (mul_le_mul_of_nonneg_left tube hη.le)
    have csmall : ‖(fderiv ℝ β (A x)).comp A‖ ≤ C*‖Q‖/r := by
      apply (ContinuousLinearMap.opNorm_comp_le _ _).trans
      rw [show ‖A‖ = r⁻¹ * ‖Q‖ by simp only [A,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hr.le)]]
      calc
        ‖fderiv ℝ β (A x)‖ * (r⁻¹*‖Q‖) ≤ C * (r⁻¹*‖Q‖) := by gcongr; exact boundβ _
        _ = C*‖Q‖/r := by ring
    rw [(da.fun_smul dg).fderiv]
    apply (norm_add_le _ _).trans
    rw [norm_smul, ContinuousLinearMap.norm_smulRight_apply]
    calc
      ‖tubularCutoff β P r x‖ * ‖fderiv ℝ g x‖ + ‖(fderiv ℝ β (A x)).comp A‖ * ‖g x‖ ≤
          1*η + (C*‖Q‖/r)*(η*r) :=
        add_le_add (mul_le_mul (rangeβ _) deriv.le (norm_nonneg _) zero_le_one)
          (mul_le_mul csmall val (norm_nonneg _) (by positivity))
      _ = ε := by dsimp [η]; field_simp
  · have far : ∀ᶠ y in 𝓝 x, r < ‖Q y‖ := continuousAt_const.eventually_lt
      Q.continuous.continuousAt.norm (lt_of_not_ge tube)
    have eq : (fun z => tubularCutoff β P r z • g z) =ᶠ[𝓝 x] fun _ => (0:F) := by
      filter_upwards [far] with z hz
      have out : 1 ≤ ‖r⁻¹ • Q z‖ := by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr.le), ← div_eq_inv_mul]
        exact (one_le_div hr).mpr hz.le
      change β (r⁻¹ • Q z) • g z = 0
      rw [supportβ _ out, zero_smul]
    rw [eq.fderiv_eq (𝕜 := ℝ), (hasFDerivAt_const (𝕜 := ℝ) (0:F) x).fderiv, norm_zero]
    exact hε.le

/-- A single profile is used on all the incident branches, so their
values along a shared face agree throughout interpolation. -/
structure TubeProfile (β : E → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ β
  bounded : ∀ z, ‖β z‖ ≤ 1
  outside : ∀ z, 1 ≤ ‖z‖ → β z = 0
  inside : ∀ z, ‖z‖ ≤ 1/2 → β z = 1
  derivBound : ∃ C ≥ (0:ℝ), ∀ z, ‖fderiv ℝ β z‖ ≤ C

theorem exists_tubeProfile [FiniteDimensional ℝ E] : ∃ β : E → ℝ, TubeProfile β := by
  obtain ⟨β, smooth, bounds, supp, plateau⟩ :=
    exists_contDiff_support_eq_eq_one_iff (n := ⊤) (isOpen_ball (x := (0:E)) (ε := 1))
      (isClosed_closedBall (x := (0:E)) (ε := 1/2)) (closedBall_subset_ball (by norm_num))
  have compact : HasCompactSupport β := by
    change IsCompact (closure (support β))
    rw [supp]
    exact (isCompact_closedBall (0:E) 1).of_isClosed_subset isClosed_closure
      (closure_minimal ball_subset_closedBall isClosed_closedBall)
  obtain ⟨C, c⟩ := ((compact.fderiv ℝ).isCompact_range
    (smooth.continuous_fderiv (by simp))).exists_bound_of_continuousOn (f := id)
      continuous_id.continuousOn
  refine ⟨β,smooth,?_,?_,?_,|C|,abs_nonneg _,fun z => (c _ (mem_range_self z)).trans (le_abs_self C)⟩
  · intro z
    have b := bounds (mem_range_self z)
    simpa [Real.norm_of_nonneg b.1] using b.2
  · intro z hz
    by_contra nz
    have h := (show z ∈ support β from nz)
    rw [supp,mem_ball,dist_zero_right] at h
    exact hz.not_gt h
  · intro z hz
    exact (plateau z).mp (by simpa [mem_closedBall,dist_zero_right] using hz)

noncomputable def normalTaylorCorrection (β χ : E → ℝ) (P : E →L[ℝ] E)
    (r : ℝ) (u : E → F) (x : E) : F :=
  tubularCutoff β P r x • (χ (P x) • (normalTaylor P u x - u x))

noncomputable def roundedNormalTaylor (β χ : E → ℝ) (P : E →L[ℝ] E)
    (r : ℝ) (u : E → F) (x : E) : F := u x + normalTaylorCorrection β χ P r u x

theorem normalTaylorCorrection_outside {β χ : E → ℝ} (hb : TubeProfile β) (P : E →L[ℝ] E)
    {r : ℝ} (hr : 0 < r) (u : E → F) {x : E}
    (out : χ (P x) = 0 ∨ r ≤ ‖x-P x‖) : normalTaylorCorrection β χ P r u x = 0 := by
  rcases out with base | far
  · simp [normalTaylorCorrection,base]
  · have eq : β (r⁻¹ • (x-P x)) = 0 := hb.outside _ (by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr.le), ← div_eq_inv_mul]
      exact (one_le_div hr).mpr far)
    simp [normalTaylorCorrection,tubularCutoff,eq]

theorem roundedNormalTaylor_inside {β χ : E → ℝ} (hb : TubeProfile β) (P : E →L[ℝ] E)
    {r : ℝ} (hr : 0 < r) (u : E → F) {x : E} (base : χ (P x) = 1)
    (close : 2*‖x-P x‖ ≤ r) : roundedNormalTaylor β χ P r u x = normalTaylor P u x := by
  have eq : β (r⁻¹ • (x-P x)) = 1 := hb.inside _ (by
    rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hr.le),← div_eq_inv_mul]
    exact (div_le_iff₀ hr).mpr (by linarith))
  simp [roundedNormalTaylor,normalTaylorCorrection,tubularCutoff,eq,base]

/-- Agreement of two branches on a convex face determines the value of
their normal Taylor models along any segment from the projected point
in that face. This includes faces of positive codimension. -/
theorem normalTaylor_eq_on_segment {D : Set E} {u v : E → F} (P : E →L[ℝ] E)
    (eq : EqOn u v D) {x : E} (base : P x ∈ D) (seg : segment ℝ (P x) x ⊆ D)
    (du : DifferentiableAt ℝ u (P x)) (dv : DifferentiableAt ℝ v (P x)) :
    normalTaylor P u x = normalTaylor P v x := by
  have vdu : HasFDerivWithinAt u (fderiv ℝ v (P x)) D (P x) :=
    dv.hasFDerivAt.hasFDerivWithinAt.congr eq (eq base)
  have d := du.hasFDerivAt.hasFDerivWithinAt.unique_on vdu
    (mem_tangentConeAt_of_segment_subset seg)
  exact congrArg₂ (· + ·) (eq base) d

/-- A normalized Taylor correction is smooth on the whole space with
arbitrarily small global Lipschitz constant for all sufficiently
small radii, even when the original branch is only smooth near the base. -/
theorem small_normalTaylorCorrection [FiniteDimensional ℝ E] {K N : Set E}
    (hK : IsCompact K) (ho : IsOpen N) (hKN : K ⊆ N) (P : E →L[ℝ] E)
    (fixes : ∀ y ∈ K, P y = y) {β χ : E → ℝ} (hb : TubeProfile β)
    (hc : ContDiff ℝ ∞ χ) (base : ∀ x, P x ∉ K → χ (P x) = 0)
    {u : E → F} (hu : ContDiffOn ℝ ∞ u N) {ε : ℝ≥0} (hε : 0 < ε) :
    ∃ R > 0, ∀ r : ℝ, 0 < r → r ≤ R →
      ContDiff ℝ ∞ (normalTaylorCorrection β χ P r u) ∧
      LipschitzWith ε (normalTaylorCorrection β χ P r u) := by
  let H := N ∩ P ⁻¹' N
  have hH : IsOpen H := ho.inter (ho.preimage P.continuous)
  have kH : K ⊆ H := fun y hy => ⟨hKN hy,by change P y ∈ N; rw [fixes y hy]; exact hKN hy⟩
  let g := fun x => χ (P x) • (normalTaylor P u x - u x)
  have cg (x : E) (hx : x ∈ H) : ContDiffAt ℝ ∞ g x :=
    (hc.comp P.contDiff).contDiffAt.smul ((normalTaylor_smooth P (hu.contDiffAt
      (ho.mem_nhds hx.2))).sub (hu.contDiffAt (ho.mem_nhds hx.1)))
  have zerojet (y : E) (hy : y ∈ K) : g y = 0 ∧ fderiv ℝ g y = 0 := by
    have uat := hu.contDiffAt (ho.mem_nhds (hKN hy))
    have tat := normalTaylor_smooth P (hu.contDiffAt (ho.mem_nhds (kH hy).2))
    obtain ⟨val,der⟩ := normalTaylor_first_jet P (fixes y hy) uat
    have du := uat.differentiableAt (by simp)
    have dt := tat.differentiableAt (by simp)
    refine ⟨by simp [g,val],?_⟩
    have dχ := ((hc.comp P.contDiff).differentiable (by simp) y).hasFDerivAt
    rw [show fderiv ℝ g y = _ from (dχ.fun_smul (dt.hasFDerivAt.fun_sub du.hasFDerivAt)).fderiv]
    rw [der,val,sub_self,sub_self,smul_zero,ContinuousLinearMap.smulRight_zero,add_zero]
  obtain ⟨a,ha,nbd⟩ := hK.exists_cthickening_subset_open hH kH
  obtain ⟨C,hC,bound⟩ := hb.derivBound
  obtain ⟨b,hb',small⟩ := small_tubular_cutoff hK hH kH P
    (fun x hx => ((cg x hx).of_le (by simp : (1:WithTop ℕ∞) ≤ ∞)).contDiffWithinAt)
    zerojet (hb.smooth.of_le (by simp)) hb.bounded hb.outside hC bound (show 0 < (ε:ℝ) from hε)
  refine ⟨min a b,lt_min ha hb',?_⟩
  intro r hr hrR
  let F' := normalTaylorCorrection β χ P r u
  let Q := ContinuousLinearMap.id ℝ E - P
  have localData (x : E) : ContDiffAt ℝ ∞ F' x ∧ ‖fderiv ℝ F' x‖ ≤ ε := by
    have zero (eq : F' =ᶠ[𝓝 x] fun _ => (0:F)) :
        ContDiffAt ℝ ∞ F' x ∧ ‖fderiv ℝ F' x‖ ≤ ε := by
      refine ⟨contDiffAt_const.congr_of_eventuallyEq eq,?_⟩
      rw [eq.fderiv_eq (𝕜 := ℝ), (hasFDerivAt_const (𝕜 := ℝ) (0:F) x).fderiv, norm_zero]
      exact ε.coe_nonneg
    by_cases proj : P x ∈ K
    · by_cases close : ‖Q x‖ ≤ r
      · have inside : x ∈ cthickening a K := closedBall_subset_cthickening proj a
            (by rw [mem_closedBall,dist_eq_norm]; exact close.trans (hrR.trans (min_le_left ..)))
        have cut : ContDiffAt ℝ ∞ (tubularCutoff β P r) x :=
          (hb.smooth.comp (r⁻¹ • Q).contDiff).contDiffAt
        exact ⟨cut.smul (cg x (nbd inside)),small r hr (hrR.trans (min_le_right ..)) x proj⟩
      · apply zero
        have far : ∀ᶠ y in 𝓝 x, r < ‖Q y‖ := continuousAt_const.eventually_lt
          Q.continuous.continuousAt.norm (lt_of_not_ge close)
        filter_upwards [far] with y hy using
          normalTaylorCorrection_outside hb P hr u (Or.inr hy.le)
    · apply zero
      filter_upwards [(hK.isClosed.preimage P.continuous).isOpen_compl.mem_nhds proj] with y hy
      exact normalTaylorCorrection_outside hb P hr u (Or.inl (base y hy))
  have sm := contDiff_iff_contDiffAt.mpr (fun x => (localData x).1)
  exact ⟨sm,lipschitzWith_of_nnNorm_fderiv_le (sm.differentiable (by simp)) (fun x => (localData x).2)⟩

/-- For a common profile and any smooth axial cutoff, every sufficiently
thin replacement is regular. Different branches may thus use the same
radius. -/
theorem regular_rounded_normalTaylor [FiniteDimensional ℝ E] {K N : Set E}
    (hK : IsCompact K) (ho : IsOpen N) (hKN : K ⊆ N) (P : E →L[ℝ] E)
    (fixes : ∀ y ∈ K, P y = y) {β χ : E → ℝ} (hb : TubeProfile β)
    (hc : ContDiff ℝ ∞ χ) (base : ∀ x, P x ∉ K → χ (P x) = 0)
    {u : E → E} (hu : ContDiffOn ℝ ∞ u N) (ju : ∀ x ∈ N, Injective (fderiv ℝ u x)) :
    ∃ R > 0, ∀ r : ℝ, 0 < r → r ≤ R →
      ∀ x ∈ N, ContDiffAt ℝ ∞ (roundedNormalTaylor β χ P r u) x ∧
        Injective (fderiv ℝ (roundedNormalTaylor β χ P r u) x) := by
  obtain ⟨a,ha,nbd⟩ := hK.exists_cthickening_subset_open ho hKN
  have ct := hK.cthickening (r := a)
  have cdu := (hu.continuousOn_fderiv_of_isOpen ho (by simp)).mono nbd
  obtain ⟨η,hη,margin⟩ := Submission.Lib.SmoothFaceSplicing.face_operator_margin
    ct (0 : E →L[ℝ] ℝ) cdu cdu (by
      intro x hx _ t ht
      rw [← add_smul,sub_add_cancel,one_smul]
      exact ju x (nbd hx))
  let ε : ℝ≥0 := ⟨η/2,(half_pos hη).le⟩
  obtain ⟨b,hb',small⟩ := small_normalTaylorCorrection hK ho hKN P fixes hb hc base hu
    (show 0 < ε from half_pos hη)
  refine ⟨min a b,lt_min ha hb',?_⟩
  intro r hr hrR x hx
  let F' := normalTaylorCorrection β χ P r u
  obtain ⟨smooth,lip⟩ := small r hr (hrR.trans (min_le_right ..))
  have uat := hu.contDiffAt (ho.mem_nhds hx)
  refine ⟨uat.add smooth.contDiffAt,?_⟩
  by_cases near : x ∈ cthickening a K
  · change Injective (fderiv ℝ (fun z => u z + F' z) x)
    rw [fderiv_fun_add (uat.differentiableAt (by simp)) (smooth.differentiable (by simp) x)]
    have bound := norm_fderiv_le_of_lipschitz ℝ (x₀ := x) lip
    have m := margin x near (by simpa using hη) 0 (by simp)
      _ (bound.trans_lt (show (ε:ℝ) < η from half_lt_self hη))
    simpa using m
  · have eq : roundedNormalTaylor β χ P r u =ᶠ[𝓝 x] u := by
      filter_upwards [(isClosed_cthickening (E := K) (δ := a)).isOpen_compl.mem_nhds near] with y hy
      have out : χ (P y) = 0 ∨ r ≤ ‖y-P y‖ := by
        by_cases h : P y ∈ K
        · apply Or.inr
          by_contra! inside
          exact hy (closedBall_subset_cthickening h a (by
            rw [mem_closedBall,dist_eq_norm]; exact inside.le.trans (hrR.trans (min_le_left ..))))
        · exact Or.inl (base y h)
      simp [roundedNormalTaylor,normalTaylorCorrection_outside hb P hr u out]
    exact eq.fderiv_eq (𝕜 := ℝ) ▸ ju x hx

omit [NormedSpace ℝ F] in
/-- Compatible Lipschitz formulas on a finite closed cover of a normed
space glue with the same Lipschitz constant. -/
theorem glue_lipschitz_formulas {ι : Type*} [Finite ι] (D : ι → Set E)
    (closed : ∀ i, IsClosed (D i)) (cover : ∀ x, ∃ i, x ∈ D i) (v : ι → E → F)
    (overlap : ∀ i j x, x ∈ D i → x ∈ D j → v i x = v j x)
    {ε : ℝ≥0} (lip : ∀ i, LipschitzWith ε (v i)) :
    ∃ e : E → F, LipschitzWith ε e ∧ ∀ i, EqOn e (v i) (D i) := by
  classical
  choose pick mem using cover
  let e := fun x => v (pick x) x
  have eq (i : ι) : EqOn e (v i) (D i) := fun x hx => overlap (pick x) i x (mem x) hx
  have localBound (x : E) : ∀ᶠ y in 𝓝 x, dist (e y) (e x) ≤ ε * dist y x := by
    have inc : ∀ᶠ y in 𝓝 x, ∀ i, y ∈ D i → x ∈ D i := by
      apply eventually_all.mpr
      intro i
      by_cases h : x ∈ D i
      · exact Eventually.of_forall (fun _ _ => h)
      · filter_upwards [(closed i).isOpen_compl.mem_nhds h] with y hy using fun a => (hy a).elim
    filter_upwards [inc] with y hy
    rw [eq (pick y) (mem y), eq (pick y) (hy _ (mem y))]
    exact (lip _).dist_le_mul _ _
  have cont : Continuous e := continuous_iff_continuousAt.mpr fun x => by
    apply tendsto_iff_dist_tendsto_zero.mpr
    apply squeeze_zero' (Eventually.of_forall (fun _ => dist_nonneg)) (localBound x)
    simpa using tendsto_const_nhds.mul (tendsto_iff_dist_tendsto_zero.mp (tendsto_id (x := 𝓝 x)))
  refine ⟨e,lipschitzOnWith_univ.mp ?_,eq⟩
  apply Submission.Lib.AffineApproximation.lipschitzOn_of_eventually_dist_le convex_univ cont
  exact fun x _ => (localBound x).filter_mono nhdsWithin_le_nhds

/-- Simultaneously straighten all cells incident to a compact part K of
a flat stratum. The global correction has arbitrarily small Lipschitz
constant and vanishes outside any prescribed neighborhood W of K. Each
incident formula stays regular and becomes exactly its normal Taylor
model in the inner tube where the axial cutoff is one. -/
theorem straighten_incident_cells [FiniteDimensional ℝ E] {ι : Type*} [Finite ι]
    (S N : ι → Set E) (cl : ∀ i, IsClosed (S i)) (cv : ∀ i, Convex ℝ (S i))
    (op : ∀ i, IsOpen (N i)) (sub : ∀ i, S i ⊆ N i) {K W : Set E} (kcp : IsCompact K)
    (inc : ∀ i, K ⊆ S i) (wOpen : IsOpen W) (kw : K ⊆ W ∩ interior (⋃ i, S i))
    (P : E →L[ℝ] E) (fixes : ∀ y ∈ K, P y = y)
    {χ : E → ℝ} (hc : ContDiff ℝ ∞ χ) (base : ∀ x, P x ∉ K → χ (P x) = 0)
    (f : E → E) (u : ι → E → E) (ag : ∀ i, EqOn f (u i) (S i))
    (sm : ∀ i, ContDiffOn ℝ ∞ (u i) (N i)) (reg : ∀ i, ∀ x ∈ N i, Injective (fderiv ℝ (u i) x))
    {ε : ℝ≥0} (hε : 0 < ε) :
    ∃ β : E → ℝ, TubeProfile β ∧ ∃ R > 0, ∀ r : ℝ, 0 < r → r ≤ R → ∃ e : E → E,
      LipschitzWith ε e ∧ (∀ x, x ∉ W ∨ χ (P x) = 0 ∨ r ≤ ‖x-P x‖ → e x = 0) ∧
      (∀ i, EqOn (fun x => f x + e x) (roundedNormalTaylor β χ P r (u i)) (S i)) ∧
      (∀ i, ∀ x ∈ N i, ContDiffAt ℝ ∞ (roundedNormalTaylor β χ P r (u i)) x ∧
        Injective (fderiv ℝ (roundedNormalTaylor β χ P r (u i)) x)) ∧
      ∀ i, ∀ x ∈ S i, χ (P x) = 1 → 2*‖x-P x‖ ≤ r → f x + e x = normalTaylor P (u i) x := by
  classical
  obtain ⟨β,hβ⟩ := exists_tubeProfile (E := E)
  have ksub (i : ι) : K ⊆ N i := (inc i).trans (sub i)
  choose R hR good using fun i => regular_rounded_normalTaylor kcp (op i) (ksub i) P fixes
    hβ hc base (sm i) (reg i)
  choose B hB small using fun i => small_normalTaylorCorrection kcp (op i) (ksub i) P fixes
    hβ hc base (sm i) hε
  obtain ⟨d,hd,allR⟩ := Submission.Lib.ProjectedCurveSmoothing.common_positive_radius
    (fun i => min (R i) (B i)) (fun i => lt_min (hR i) (hB i))
  obtain ⟨a,ha,near⟩ := kcp.exists_cthickening_subset_open (wOpen.inter isOpen_interior) kw
  refine ⟨β,hβ,min a d,lt_min ha hd,?_⟩
  intro r hr hrR
  have bound (i : ι) := (hrR.trans (min_le_right ..)).trans (allR i)
  let v (i : ι) := normalTaylorCorrection β χ P r (u i)
  have vanish (i : ι) {x : E} (out : x ∉ W ∩ interior (⋃ j, S j)) : v i x = 0 := by
    apply normalTaylorCorrection_outside hβ P hr
    by_cases proj : P x ∈ K
    · apply Or.inr
      by_contra! h
      exact out (near (closedBall_subset_cthickening proj a (by
        rw [mem_closedBall,dist_eq_norm]; exact h.le.trans (hrR.trans (min_le_left ..)))))
    · exact Or.inl (base x proj)
  let D : Option ι → Set E := Option.elim' (interior (⋃ i, S i))ᶜ S
  let V : Option ι → E → E := Option.elim' (fun _ => 0) v
  have closedD : ∀ i, IsClosed (D i)
    | none => isOpen_interior.isClosed_compl
    | some i => cl i
  have cover (x : E) : ∃ i, x ∈ D i := by
    by_cases inside : x ∈ interior (⋃ i, S i)
    · obtain ⟨i,hi⟩ := mem_iUnion.mp (interior_subset inside)
      exact ⟨some i,hi⟩
    · exact ⟨none,inside⟩
  have agree (i j : ι) {x : E} (hi : x ∈ S i) (hj : x ∈ S j) : v i x = v j x := by
    by_cases proj : P x ∈ K
    · have eq : EqOn (u i) (u j) (S i ∩ S j) := fun _ h => (ag i h.1).symm.trans (ag j h.2)
      have pin : P x ∈ S i ∩ S j := ⟨inc i proj,inc j proj⟩
      have d := normalTaylor_eq_on_segment P eq pin (((cv i).inter (cv j)).segment_subset pin ⟨hi,hj⟩)
        (((sm i).contDiffAt ((op i).mem_nhds (ksub i proj))).differentiableAt (by simp))
        (((sm j).contDiffAt ((op j).mem_nhds (ksub j proj))).differentiableAt (by simp))
      simp only [v,normalTaylorCorrection,d,eq ⟨hi,hj⟩]
    · simp [v,normalTaylorCorrection,base x proj]
  have compat : ∀ i j x, x ∈ D i → x ∈ D j → V i x = V j x
    | none, none, _, _, _ => rfl
    | none, some j, _, hx, _ => (vanish j (fun h => hx h.2)).symm
    | some i, none, _, _, hx => vanish i (fun h => hx h.2)
    | some i, some j, _, hi, hj => agree i j hi hj
  have lips : ∀ i, LipschitzWith ε (V i)
    | none => (LipschitzWith.const (0:E)).weaken (show (0 : ℝ≥0) ≤ ε from bot_le)
    | some i => (small i r hr ((bound i).trans (min_le_right ..))).2
  obtain ⟨e,le,ee⟩ := glue_lipschitz_formulas D closedD cover V compat lips
  have patch (i : ι) : EqOn (fun x => f x + e x) (roundedNormalTaylor β χ P r (u i)) (S i) :=
    fun _ h => congrArg₂ (·+·) (ag i h) (ee (some i) h)
  refine ⟨e,le,?_,patch,fun i => good i r hr ((bound i).trans (min_le_left ..)),?_⟩
  · intro x out
    obtain ⟨i,hi⟩ := cover x
    rw [ee i hi]
    cases i with
    | none => rfl
    | some j =>
      rcases out with outside | other
      · exact vanish j (fun h => outside h.1)
      · exact normalTaylorCorrection_outside hβ P hr (u j) other
  · intro i x hx hxχ hxsmall
    exact (patch i hx).trans (roundedNormalTaylor_inside hβ P hr (u i) hxχ hxsmall)

end Submission.Lib.EdgeFanRounding

namespace Submission.Lib.EdgeFanRounding

open Set Filter Complex Function Submission.Lib.SmoothNormalDisks
open scoped Topology ContDiff

variable {E S : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup S] [NormedSpace ℝ S]

/-- On either side of a fixed argument cut the derivative is the imaginary
part of the logarithmic differential. -/
theorem argument_derivative {f : E → ℂ} {p : E} (d : DifferentiableAt ℝ f p)
    (h : f p ∈ slitPlane) (v : E) :
    fderiv ℝ (fun x => arg (f x)) p v = (fderiv ℝ f p v / f p).im := by
  have L := (hasDerivAt_log h).hasFDerivAt.restrictScalars ℝ
  have der := imCLM.hasFDerivAt.comp p (L.comp p d.hasFDerivAt)
  have e : (fun x => arg (f x)) = imCLM ∘ (log ∘ f) :=
    funext fun x => (log_im (f x)).symm
  rw [e,der.fderiv]
  rfl

theorem argument_smooth {f : E → ℂ} {p : E} (d : ContDiffAt ℝ ∞ f p)
    (h : f p ∈ slitPlane) : ContDiffAt ℝ ∞ (fun x => arg (f x)) p := by
  have eq : (fun x => arg (f x)) = imCLM ∘ (log ∘ f) :=
    funext fun x => (log_im (f x)).symm
  rw [eq]
  exact imCLM.contDiff.contDiffAt.comp p
    (((contDiffAt_log (n := ∞) h).restrict_scalars ℝ).comp p d)

/-- Relative angle for one sector. The common fan can use the same cut
in the interior of a sector on which its normalized map is the identity. -/
noncomputable def sectorPhase (G : S × ℂ → ℂ) (p : S × ℂ) : ℝ := arg (G p) - arg p.2

theorem sectorPhase_regular {G : S × ℂ → ℂ} {p : S × ℂ} (sg : ContDiffAt ℝ ∞ G p)
    (src : p.2 ∈ slitPlane) (dst : G p ∈ slitPlane) :
    ContDiffAt ℝ ∞ (sectorPhase G) p ∧
    1 + fderiv ℝ (sectorPhase G) p (orbitTangent p) =
      (fderiv ℝ G p (orbitTangent p) / G p).im := by
  have a := argument_smooth sg dst
  have b := argument_smooth (f := Prod.snd) (p := p) contDiffAt_snd src
  refine ⟨a.sub b,?_⟩
  change 1 + fderiv ℝ (fun q : S × ℂ => arg (G q) - arg q.2) p (orbitTangent p) = _
  rw [fderiv_fun_sub (a.differentiableAt (by simp)) (b.differentiableAt (by simp)),
    sub_apply, argument_derivative (sg.differentiableAt (by simp)) dst,
    argument_derivative (f := Prod.snd) differentiableAt_snd src]
  have snd : fderiv ℝ Prod.snd p (orbitTangent p) = I*p.2 := by
    rw [hasFDerivAt_snd.fderiv]
    rfl
  rw [snd,mul_div_cancel_right₀ _ (slitPlane_ne_zero src), I_im]
  ring

/-- Signed angular velocity of an invertible real-linear planar branch. -/
theorem linear_angular_velocity (A : ℂ →L[ℝ] ℂ) (z : ℂ) :
    (A (I*z) / A z).im =
      LinearMap.det A.toLinearMap * normSq z / normSq (A z) := by
  have coords (B : ℂ →ₗ[ℝ] ℂ) : LinearMap.det B = (B 1).re*(B I).im - (B I).re*(B 1).im := by
    rw [← LinearMap.det_toMatrix basisOneI, Matrix.det_fin_two]
    simp only [LinearMap.toMatrix_apply, coe_basisOneI, coe_basisOneI_repr, Matrix.cons_val_zero, Matrix.cons_val_one]
  let M := (z • ContinuousLinearMap.id ℝ ℂ).toLinearMap
  have eq := LinearMap.det_comp A.toLinearMap M
  rw [coords (A.toLinearMap.comp M),coords M] at eq
  change (A (z*1)).re * (A (z*I)).im - (A (z*I)).re * (A (z*1)).im =
    _ * ((z*1).re*(z*I).im-(z*I).re*(z*1).im) at eq
  simp only [mul_one, mul_I_re, mul_I_im, sub_neg_eq_add, neg_mul] at eq
  rw [div_im,← sub_div, mul_comm I z, normSq_apply z, mul_comm (A (z*I)).im (A z).re, eq]

noncomputable def sectorDisk (m : ℝ) (w : S → ℝ) (G : S × ℂ → ℂ) : S × ℂ → S × ℂ :=
  capDiskRotation (sectorPhase G) (fun s => m*w s) ∘ dilateFibers (capDiskGain m w (normalGain G))

omit [NormedAddCommGroup S] [NormedSpace ℝ S] in
theorem sectorPhase_scale (G : S × ℂ → ℂ) (s : S) {r : ℝ} (hr : 0 < r) (z : ℂ)
    (hom : G (s,r • z) = r • G (s,z)) : sectorPhase G (s,r • z) = sectorPhase G (s,z) := by
  change arg (G (s,r • z)) - arg (r • z) = _
  rw [hom,Complex.real_smul,Complex.real_smul,arg_real_mul _ hr,arg_real_mul _ hr]
  rfl

omit [NormedAddCommGroup S] [NormedSpace ℝ S] in
theorem sectorDisk_inner {m : ℝ} (hm : 0 < m) {w : S → ℝ} (G : S × ℂ → ℂ)
    {p : S × ℂ} (hw : 0 < w p.1) (h : 2*‖p.2‖ ≤ w p.1) : sectorDisk m w G p = (p.1,m • p.2) := by
  have kr := capDiskGain_inner m (normalGain G) hw h
  have eq : dilateFibers (capDiskGain m w (normalGain G)) p = (p.1,m • p.2) :=
    Prod.ext rfl (congrArg (fun t : ℝ => t • p.2) kr)
  rw [sectorDisk,comp_apply,eq,capDiskRotation_inner]
  · exact mul_pos hm hw
  · change 2*‖m • p.2‖ ≤ m*w p.1
    rw [norm_smul, Real.norm_of_nonneg hm.le, mul_left_comm]
    exact mul_le_mul_of_nonneg_left h hm.le

omit [NormedAddCommGroup S] [NormedSpace ℝ S] in
theorem sectorDisk_outer {m : ℝ} (hm : 0 < m) {w : S → ℝ} {G : S × ℂ → ℂ}
    {p : S × ℂ} (hw : 0 < w p.1) (h : w p.1 ≤ ‖p.2‖)
    (low : m*‖p.2‖ ≤ ‖G p‖)
    (hom : ∀ r : ℝ, 0 < r → G (p.1,r • p.2) = r • G p) : sectorDisk m w G p = (p.1,G p) := by
  let a := normalGain G p
  have n := hw.trans_le h
  have ma : m ≤ a := (le_div_iff₀ n).mpr low
  have ha := hm.trans_le ma
  have eq : dilateFibers (capDiskGain m w (normalGain G)) p = (p.1,a • p.2) :=
    Prod.ext rfl (congrArg (fun t : ℝ => t • p.2) (capDiskGain_outer m _ hw h))
  have outer : m*w p.1 ≤ ‖a • p.2‖ := by
    rw [norm_smul,Real.norm_of_nonneg ha.le]
    exact mul_le_mul ma h hw.le ha.le
  rw [sectorDisk,comp_apply,eq,capDiskRotation_outer (w := fun s => m*w s) (p := (p.1,a • p.2)) _ (mul_pos hm hw) outer]
  refine Prod.ext ?_ ?_
  · rfl
  change circleRotation (sectorPhase G (p.1,a • p.2)) * (a • p.2) = G p
  rw [sectorPhase_scale G _ ha _ (hom a ha)]
  have phase : circleRotation (sectorPhase G p) * circleRotation (arg p.2) = circleRotation (arg (G p)) := by
    change exp (↑(arg (G p) - arg p.2)*I) * exp (↑(arg p.2)*I) = exp (↑(arg (G p))*I)
    rw [← exp_add, ofReal_sub, sub_mul, sub_add_cancel]
  have polar (z : ℂ) : ‖z‖ • circleRotation (arg z) = z := norm_mul_exp_arg_mul_I z
  have size : a*‖p.2‖ = ‖G p‖ := div_mul_cancel₀ _ n.ne'
  calc
    _ = a • (‖p.2‖ • (circleRotation (sectorPhase G p) * circleRotation (arg p.2))) := by
      rw [← mul_smul_comm, ← mul_smul_comm, polar]
    _ = G p := by rw [phase,smul_smul,size,polar]

omit [NormedAddCommGroup S] [NormedSpace ℝ S] in
theorem sectorDisk_agree {m : ℝ} (hm : 0 < m) (w : S → ℝ) (G H : S × ℂ → ℂ)
    {p : S × ℂ} (eq : G p = H p) (low : m ≤ normalGain G p)
    (homG : ∀ r : ℝ, 0 < r → G (p.1,r • p.2) = r • G p)
    (homH : ∀ r : ℝ, 0 < r → H (p.1,r • p.2) = r • H p) :
    sectorDisk m w G p = sectorDisk m w H p := by
  let k := capDiskGain m w (normalGain G) p
  have gainEq : normalGain H p = normalGain G p :=
    congrArg (fun z : ℂ => ‖z‖/‖p.2‖) eq.symm
  have kk : capDiskGain m w (normalGain H) p = k :=
    congrArg (fun a : ℝ => m + diskCutoff w p * (a-m)) gainEq
  have pos : 0 < k := add_pos_of_pos_of_nonneg hm
    (mul_nonneg (Real.smoothTransition.nonneg _) (sub_nonneg.mpr low))
  have ph : sectorPhase G (p.1,k • p.2) = sectorPhase H (p.1,k • p.2) := by
    rw [sectorPhase_scale G _ pos _ (homG k pos),sectorPhase_scale H _ pos _ (homH k pos)]
    exact congrArg (fun z : ℂ => arg z - arg p.2) eq
  have eR : dilateFibers (capDiskGain m w (normalGain H)) p = (p.1,k • p.2) :=
    Prod.ext rfl (congrArg (fun t : ℝ => t • p.2) kk)
  change capDiskRotation (sectorPhase G) _ (p.1,k • p.2) =
    capDiskRotation (sectorPhase H) _ (dilateFibers _ p)
  rw [eR]
  exact Prod.ext rfl (congrArg (fun a : ℝ => circleRotation
    (diskCutoff (fun s => m*w s) (p.1,k • p.2)*a) * (k • p.2)) ph)

omit [NormedAddCommGroup S] [NormedSpace ℝ S] in
theorem sectorDisk_rescale {m : ℝ} {w : S → ℝ} (G : S × ℂ → ℂ) (s s' : S)
    {r : ℝ} (hr : 0 < r) (hw : w s' = r*w s)
    (hom : ∀ z, G (s',r • z) = r • G (s,z)) (z : ℂ) :
    sectorDisk m w G (s',r • z) = (s',r • (sectorDisk m w G (s,z)).2) := by
  let k := capDiskGain m w (normalGain G)
  have gain : normalGain G (s',r • z) = normalGain G (s,z) := by
    change ‖G (s',r • z)‖/‖r • z‖ = _
    rw [hom, norm_smul, norm_smul,mul_div_mul_left _ _ (norm_ne_zero_iff.mpr hr.ne')]
    rfl
  have same : k (s',r • z) = k (s,z) := by
    simp only [k,capDiskGain,diskCutoff_rescale s s' hr hw z,gain]
  let y := k (s,z) • z
  have dy : dilateFibers k (s',r • z) = (s',r • y) := by
    refine Prod.ext ?_ ?_
    · rfl
    change k (s',r • z) • (r • z) = r • (k (s,z) • z)
    rw [same,smul_comm]
  change capDiskRotation (sectorPhase G) _ (dilateFibers k _) = _
  rw [dy]
  apply capDiskRotation_rescale s s' hr (by rw [hw,mul_left_comm]) y
  change arg (G (s',r • y)) - arg (r • y) = _
  rw [hom, Complex.real_smul,Complex.real_smul,arg_real_mul _ hr,arg_real_mul _ hr]
  rfl

theorem slit_of_pos_smul {z : ℂ} (hz : z ∈ slitPlane) {r : ℝ} (hr : 0 < r) : r • z ∈ slitPlane := by
  rw [mem_slitPlane_iff] at *
  rcases hz with h | h
  · exact Or.inl (by simpa using mul_pos hr h)
  · exact Or.inr (by simpa using mul_ne_zero hr.ne' h)

noncomputable def fiberMap (A : S → ℂ →L[ℝ] ℂ) (p : S × ℂ) : ℂ := A p.1 p.2

/-- The normalized planar map of one tetrahedron contributes a genuinely
smooth regular formula wherever its source and image avoid the cut. An
identity sector can cover the entire cut. -/
theorem sectorDisk_regular {A : S → ℂ →L[ℝ] ℂ} {w : S → ℝ} {m : ℝ} (hm : 0 < m)
    (p : S × ℂ) (sA : ContDiffAt ℝ ∞ A p.1) (hw : 0 < w p.1) (sw : ContDiffAt ℝ ∞ w p.1)
    (detPos : 0 < LinearMap.det (A p.1).toLinearMap) (lower : m*‖p.2‖ ≤ ‖A p.1 p.2‖)
    (cut : p.2 ≠ 0 → (p.2 ∈ slitPlane ∧ A p.1 p.2 ∈ slitPlane) ∨
      A =ᶠ[𝓝 p.1] fun _ => ContinuousLinearMap.id ℝ ℂ) :
    ContDiffAt ℝ ∞ (sectorDisk m w (fiberMap A)) p ∧
      Injective (fderiv ℝ (sectorDisk m w (fiberMap A)) p) := by
  let G := fiberMap A
  let k := capDiskGain m w (normalGain G)
  let R := dilateFibers k
  have sm (z : ℂ) : ContDiffAt ℝ ∞ G (p.1,z) :=
    (sA.comp (p.1,z) contDiffAt_fst).clm_apply contDiffAt_snd
  have low (n : p.2 ≠ 0) : m ≤ normalGain G p := (le_div_iff₀ (norm_pos_iff.mpr n)).mpr lower
  have nz (n : p.2 ≠ 0) : G p ≠ 0 := norm_ne_zero_iff.mp (ne_of_gt ((mul_pos hm (norm_pos_iff.mpr n)).trans_le lower))
  obtain ⟨sR,iR⟩ := capDiskGain_regular hm p hw sw (fun n => ⟨
    ((sm p.2).norm ℝ (nz n)).div (contDiffAt_snd.norm ℝ n) (norm_ne_zero_iff.mpr n), low n⟩) (by
      intro t ht
      change ‖A p.1 (t • p.2)‖/‖t • p.2‖ = _
      rw [map_smul,norm_smul,norm_smul,mul_div_mul_left _ _ (norm_ne_zero_iff.mpr ht.ne')]
      rfl)
  have rot := capDiskRotation_regular (w := fun s => m*w s) (δ := sectorPhase G)
    (R p) (mul_pos hm hw) (contDiffAt_const.mul sw) (by
      intro n
      have pn : p.2 ≠ 0 := fun h => n (by change k p • p.2 = 0; rw [h,smul_zero])
      have kp : 0 < k p := add_pos_of_pos_of_nonneg hm (mul_nonneg (Real.smoothTransition.nonneg _) (sub_nonneg.mpr (low pn)))
      rcases cut pn with ⟨src,dst⟩ | fixed
      · have src' : (R p).2 ∈ slitPlane := slit_of_pos_smul src kp
        have dst' : G (R p) ∈ slitPlane := by
          change A p.1 (k p • p.2) ∈ slitPlane
          rw [map_smul]
          exact slit_of_pos_smul dst kp
        obtain ⟨sφ,e⟩ := sectorPhase_regular (p := R p) (sm (R p).2) src' dst'
        refine ⟨sφ,?_⟩
        rw [e]
        let q := R p
        have dA : fderiv ℝ G q (orbitTangent q) = A q.1 (I*q.2) := by
          have df' := ((sA.differentiableAt (by simp)).hasFDerivAt.comp q hasFDerivAt_fst).clm_apply
            (hasFDerivAt_snd (𝕜 := ℝ) (p := q))
          rw [show fderiv ℝ G q = _ from df'.fderiv]
          simp [orbitTangent]
        rw [dA]
        change 0 < (A q.1 (I*q.2) / A q.1 q.2).im
        rw [linear_angular_velocity]
        exact div_pos (mul_pos detPos (normSq_pos.mpr n)) (normSq_pos.mpr (slitPlane_ne_zero dst'))
      · have eq : sectorPhase G =ᶠ[𝓝 (R p)] fun _ => (0:ℝ) := by
          filter_upwards [continuous_fst.continuousAt.tendsto.eventually fixed] with x hx
          simp [sectorPhase,G,fiberMap,hx]
        refine ⟨contDiffAt_const.congr_of_eventuallyEq eq,?_⟩
        rw [eq.fderiv_eq (𝕜 := ℝ), (hasFDerivAt_const (𝕜 := ℝ) (0:ℝ) (R p)).fderiv]
        simp)
  refine ⟨rot.1.comp p sR,?_⟩
  change Injective (fderiv ℝ (capDiskRotation (sectorPhase G) (fun s => m*w s) ∘ R) p)
  rw [fderiv_comp p (rot.1.differentiableAt (by simp)) (sR.differentiableAt (by simp))]
  exact rot.2.comp iR

end Submission.Lib.EdgeFanRounding

namespace Submission.Lib.EdgeFanRounding

open Set Filter Function Complex Submission.Lib.SmoothNormalDisks
open scoped Topology ContDiff

theorem argument_circleRotation {t : ℝ} (ht : t ∈ Ioc (-Real.pi) Real.pi) :
    arg (circleRotation t) = t := by
  rw [circleRotation,arg_exp_mul_I,toIocMod_eq_self]
  simpa only [show -Real.pi+2*Real.pi = Real.pi by ring] using ht

/-- An injective homogeneous planar map fixing a neighborhood of the cut
ray induces a strictly increasing map of the principal argument interval.
Its nonsmooth sector interfaces are allowed. -/
theorem strictly_increasing_fan_angles {G : ℂ → ℂ} (cont : Continuous G)
    (inj : Injective G) (hom : ∀ r : ℝ, 0 < r → ∀ z, G (r • z) = r • G z)
    (fixed : G =ᶠ[𝓝 (-1 : ℂ)] id) :
    StrictMonoOn (fun t => arg (G (circleRotation t))) (Ioc (-Real.pi) Real.pi) := by
  let f (t : ℝ) := arg (G (circleRotation t))
  let I := Ioc (-Real.pi) Real.pi
  let J := Ioo (-Real.pi) Real.pi
  have zero : G 0 = 0 := by
    have h := hom 2 (by norm_num) 0
    rw [smul_zero, two_smul] at h
    exact add_left_cancel (show G 0 + G 0 = G 0 + 0 by rw [← h,add_zero])
  have nz (t : ℝ) : G (circleRotation t) ≠ 0 := by
    rw [← zero]
    exact inj.ne (exp_ne_zero _)
  have iF : InjOn f I := by
    intro a ha b hb eq
    let c := ‖G (circleRotation b)‖ / ‖G (circleRotation a)‖
    have hc : 0 < c := div_pos (norm_pos_iff.mpr (nz b)) (norm_pos_iff.mpr (nz a))
    have e : c • G (circleRotation a) = G (circleRotation b) := by
      simpa only [Complex.real_smul,c,ofReal_div] using (arg_eq_arg_iff (nz a) (nz b)).mp eq
    have ec := inj ((hom c hc _).trans e)
    have sc := congrArg norm ec
    simp only [norm_smul,Real.norm_of_nonneg hc.le,circleRotation_norm,mul_one] at sc
    rw [sc,one_smul] at ec
    exact (argument_circleRotation ha).symm.trans ((congrArg arg ec).trans (argument_circleRotation hb))
  have top : f Real.pi = Real.pi := by
    change arg (G (exp (↑Real.pi*Complex.I))) = Real.pi
    rw [exp_pi_mul_I, fixed.self_of_nhds]
    exact arg_neg_one
  have piW : -Real.pi < Real.pi := by linarith [Real.pi_pos]
  have memTop : Real.pi ∈ I := ⟨piW,le_rfl⟩
  have inside (t : ℝ) (ht : t ∈ J) : G (circleRotation t) ∈ slitPlane := by
    apply mem_slitPlane_iff_arg.mpr
    exact ⟨fun he => ht.2.ne (iF (Ioo_subset_Ioc_self ht) memTop (he.trans top.symm)),nz t⟩
  have cF : ContinuousOn f J := fun t ht => ((continuousAt_arg (inside t ht)).comp (f := G ∘ circleRotation)
    (cont.comp circleRotation_smooth.continuous).continuousAt).continuousWithinAt
  have inc : StrictMonoOn f J := by
    rcases ContinuousOn.strictMonoOn_of_injOn_Ioo piW cF (iF.mono Ioo_subset_Ioc_self) with m | anti
    · exact m
    have lim : Tendsto circleRotation (𝓝 Real.pi) (𝓝 (-1:ℂ)) :=
      (show circleRotation Real.pi = (-1:ℂ) from exp_pi_mul_I) ▸ circleRotation_smooth.continuous.continuousAt
    have near : ∀ᶠ t in 𝓝[<] Real.pi, t ∈ J ∧ f t = t := by
      filter_upwards [(lim.eventually fixed).filter_mono nhdsWithin_le_nhds,
        (lt_mem_nhds piW).filter_mono nhdsWithin_le_nhds,
        (self_mem_nhdsWithin : ∀ᶠ t : ℝ in 𝓝[<] Real.pi, t < Real.pi)] with t he hlo hhi
      exact ⟨⟨hlo,hhi⟩, (congrArg arg he).trans (argument_circleRotation ⟨hlo,hhi.le⟩)⟩
    obtain ⟨a,ha,ea⟩ := near.exists
    obtain ⟨b,⟨hb,eb⟩,ab⟩ := (near.and ((lt_mem_nhds ha.2).filter_mono nhdsWithin_le_nhds)).exists
    exact False.elim (ab.not_gt (ea ▸ eb ▸ anti ha hb ab))
  intro a ha b hb ab
  by_cases endpt : b = Real.pi
  · rw [endpt]
    change f a < f Real.pi
    rw [top]
    have hJ : a ∈ J := ⟨ha.1,ab.trans_eq endpt⟩
    exact lt_of_le_of_ne (arg_le_pi _) (slitPlane_arg_ne_pi (inside a hJ))
  · exact inc ⟨ha.1,ab.trans_le hb.2⟩ ⟨hb.1,hb.2.lt_of_ne endpt⟩ ab

theorem interpolated_argument {z v : ℂ} {a : ℝ} (hz : z ≠ 0) (ha : a ∈ Icc (0:ℝ) 1) :
    arg (circleRotation (a*(arg v-arg z)) * z) = (1-a)*arg z+a*arg v := by
  let t := (1-a)*arg z + a*arg v
  have ht : t ∈ Ioc (-Real.pi) Real.pi := (convex_Ioc (-Real.pi) Real.pi)
    (arg_mem_Ioc z) (arg_mem_Ioc v) (sub_nonneg.mpr ha.2) ha.1 (sub_add_cancel ..)
  have hrot : circleRotation (a*(arg v-arg z)) * circleRotation (arg z) = circleRotation t := by
    change exp _ * exp _ = exp _
    rw [← exp_add]
    congr 1
    push_cast [t]
    ring
  have e : circleRotation (a*(arg v-arg z)) * z = ‖z‖ • circleRotation t := by
    rw [← hrot, ← mul_smul_comm]
    exact congrArg _ (norm_mul_exp_arg_mul_I z).symm
  rw [e,Complex.real_smul,arg_real_mul _ (norm_pos_iff.mpr hz),argument_circleRotation ht]

variable {S : Type*}

theorem sector_rotation_injective (G : S × ℂ → ℂ) (w : S → ℝ) (s : S)
    (hom : ∀ r : ℝ, 0 < r → ∀ z, G (s,r • z) = r • G (s,z))
    (mono : StrictMonoOn (fun t => arg (G (s,circleRotation t))) (Ioc (-Real.pi) Real.pi)) :
    Injective (fun z => (capDiskRotation (sectorPhase G) w (s,z)).2) := by
  let rot (z : ℂ) := (capDiskRotation (sectorPhase G) w (s,z)).2
  have norms (z : ℂ) : ‖rot z‖ = ‖z‖ := by
    change ‖circleRotation _ * z‖ = _
    rw [Complex.norm_mul,circleRotation_norm,one_mul]
  have phase (z : ℂ) (hz : z ≠ 0) : arg (G (s,z)) = arg (G (s,circleRotation (arg z))) := by
    have n := norm_pos_iff.mpr hz
    have polar : ‖z‖ • circleRotation (arg z) = z := norm_mul_exp_arg_mul_I z
    have eq := hom ‖z‖ n (circleRotation (arg z))
    rw [polar] at eq
    rw [eq,Complex.real_smul,arg_real_mul _ n]
  intro z y eq
  change rot z = rot y at eq
  have nr : ‖z‖ = ‖y‖ := (norms z).symm.trans ((congrArg norm eq).trans (norms y))
  by_cases nz : z = 0
  · exact nz.trans (norm_eq_zero.mp (nr.symm.trans (by rw [nz,norm_zero]))).symm
  have ny : y ≠ 0 := norm_ne_zero_iff.mp (nr ▸ norm_ne_zero_iff.mpr nz)
  let a := diskCutoff w (s,z)
  have ca : a ∈ Icc (0:ℝ) 1 := ⟨Real.smoothTransition.nonneg _,Real.smoothTransition.le_one _⟩
  have ca' : diskCutoff w (s,y) = a := by change Real.smoothTransition (2*‖y‖/w s-1) = _; rw [← nr]; rfl
  let f (t : ℝ) := (1-a)*t+a*arg (G (s,circleRotation t))
  have angle (b : ℂ) (hb : b ≠ 0) (same : diskCutoff w (s,b) = a) : arg (rot b) = f (arg b) := by
    change arg (circleRotation (diskCutoff w (s,b) * (arg (G (s,b))-arg b)) * b) = _
    rw [same,interpolated_argument hb ca,phase b hb]
  have strict : StrictMonoOn f (Ioc (-Real.pi) Real.pi) := by
    intro t ht u hu tu
    have m := mono ht hu tu
    change (1-a)*t + a*arg (G (s,circleRotation t)) <
      (1-a)*u + a*arg (G (s,circleRotation u))
    rcases eq_or_lt_of_le ca.1 with zero | pos
    · simpa [← zero] using tu
    exact add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left tu.le (sub_nonneg.mpr ca.2))
      (mul_lt_mul_of_pos_left m pos)
  exact ext_norm_arg nr (strict.injOn (arg_mem_Ioc _) (arg_mem_Ioc _)
    ((angle z nz rfl).symm.trans ((congrArg arg eq).trans (angle y ny ca'))))

/-- For a homogeneous radial gain bounded below by m, the cutoff dilation
is injective along every ray and keeps its direction. -/
theorem sector_gain_injective {m : ℝ} (hm : 0 < m) (w : S → ℝ) (s : S) (hw : 0 < w s)
    (a : S × ℂ → ℝ) (lower : ∀ z ≠ 0, m ≤ a (s,z))
    (hom : ∀ r : ℝ, 0 < r → ∀ z, a (s,r • z) = a (s,z)) :
    Injective (fun z => (dilateFibers (capDiskGain m w a) (s,z)).2) := by
  let k (z : ℂ) := capDiskGain m w a (s,z)
  have kp {z : ℂ} (hz : z ≠ 0) : 0 < k z := add_pos_of_pos_of_nonneg hm
    (mul_nonneg (Real.smoothTransition.nonneg _) (sub_nonneg.mpr (lower z hz)))
  have knz (z : ℂ) : k z • z = 0 ↔ z = 0 := by
    constructor
    · intro h
      by_contra n
      exact (smul_ne_zero (kp n).ne' n) h
    · intro h
      rw [h,smul_zero]
  intro z y eq
  change k z • z = k y • y at eq
  by_cases zy : z = 0
  · exact zy.trans ((knz y).mp (eq.symm.trans ((knz z).mpr zy))).symm
  have yn : y ≠ 0 := fun h => zy ((knz z).mp (eq.trans ((knz y).mpr h)))
  have zpos := kp zy
  have ypos := kp yn
  have ang : arg z = arg y := by
    have e := congrArg arg eq
    simpa only [Complex.real_smul,arg_real_mul _ zpos,arg_real_mul _ ypos] using e
  let d := circleRotation (arg z)
  have zp : ‖z‖ • d = z := norm_mul_exp_arg_mul_I z
  have yp : ‖y‖ • d = y := by change ‖y‖ • circleRotation (arg z) = y; rw [ang]; exact norm_mul_exp_arg_mul_I y
  have sameA : a (s,z) = a (s,y) := by
    have b := hom ‖z‖ (norm_pos_iff.mpr zy) d
    have c := hom ‖y‖ (norm_pos_iff.mpr yn) d
    rwa [zp,← c,yp] at b
  have ordered {v v' : ℂ} (hv : v ≠ 0) (hv' : v' ≠ 0) (same : a (s,v) = a (s,v'))
      (lt : ‖v‖ < ‖v'‖) : ‖k v • v‖ < ‖k v' • v'‖ := by
    have mon : k v ≤ k v' := by
      change m + Real.smoothTransition (2*‖v‖/w s-1)*(a (s,v)-m) ≤
        m + Real.smoothTransition (2*‖v'‖/w s-1)*(a (s,v')-m)
      rw [same]
      gcongr
      · exact sub_nonneg.mpr (lower _ hv')
      · apply Real.smoothTransition.monotone; gcongr
    rw [norm_smul,norm_smul,Real.norm_of_nonneg (kp hv).le, Real.norm_of_nonneg (kp hv').le]
    exact (mul_lt_mul_of_pos_left lt (kp hv)).trans_le (mul_le_mul_of_nonneg_right mon (norm_nonneg _))
  apply ext_norm_arg _ ang
  rcases lt_trichotomy ‖z‖ ‖y‖ with h | h | h
  · exact False.elim ((ordered zy yn sameA h).ne (congrArg norm eq))
  · exact h
  · exact False.elim ((ordered yn zy sameA.symm h).ne (congrArg norm eq.symm))

/-- At each parameter, the piecewise transverse cap is injective even
across seams where the homogeneous normal map has only one-sided derivatives. -/
theorem sectorDisk_injective {G : S × ℂ → ℂ} {m : ℝ} (hm : 0 < m) (w : S → ℝ) (s : S)
    (hw : 0 < w s) (cont : Continuous (fun z => G (s,z))) (inj : Injective (fun z => G (s,z)))
    (hom : ∀ r : ℝ, 0 < r → ∀ z, G (s,r • z) = r • G (s,z))
    (lower : ∀ z, m*‖z‖ ≤ ‖G (s,z)‖) (fixed : (fun z => G (s,z)) =ᶠ[𝓝 (-1:ℂ)] id) :
    Injective (fun z => (sectorDisk m w G (s,z)).2) := by
  apply (sector_rotation_injective G (fun b => m*w b) s hom
    (strictly_increasing_fan_angles cont inj hom fixed)).comp
  apply sector_gain_injective hm w s hw (normalGain G)
  · exact fun z hz => (le_div_iff₀ (norm_pos_iff.mpr hz)).mpr (lower z)
  · intro r hr z
    change ‖G (s,r • z)‖ / ‖r • z‖ = _
    rw [hom r hr z,norm_smul,norm_smul,mul_div_mul_left _ _ (norm_ne_zero_iff.mpr hr.ne')]
    rfl

/-- Fixing the cut ray forces the image of every other direction to
avoid it. This turns single-sector regularity into a finite fan result. -/
theorem normalized_fan_preserves_slit {G : ℂ → ℂ} (inj : Injective G)
    (hom : ∀ r : ℝ, 0 < r → ∀ z, G (r • z) = r • G z) (fix : G (-1) = -1) :
    MapsTo G slitPlane slitPlane := by
  have outside (z : ℂ) (nz : z ∉ slitPlane) : G z = z := by
    rw [mem_slitPlane_iff] at nz
    push Not at nz
    by_cases iszero : z = 0
    · rw [iszero]
      have e := hom 2 (by norm_num) 0
      rw [smul_zero,two_smul] at e
      exact add_left_cancel (show G 0 + G 0 = G 0 + 0 by rw [← e,add_zero])
    · have neg : z.re < 0 := lt_of_le_of_ne nz.1 (fun h => iszero (Complex.ext h nz.2))
      let r := -z.re
      have e : r • (-1:ℂ) = z := by apply Complex.ext <;> simp [r,nz.2]
      rw [← e,hom r (neg_pos.mpr neg),fix]
  intro z hz
  by_contra h
  have e : G z = z := inj (outside _ h)
  exact h (e.symm ▸ hz)

variable [NormedAddCommGroup S] [NormedSpace ℝ S]

/-- Simultaneous sectorwise disk cap. It is jointly continuous and
injective on the whole cylinder and each closed sector carries a smooth
regular ambient formula. The inner open tube has a single linear formula. -/
theorem fill_piecewise_linear_normal_fan {ι : Type*} [Finite ι]
    {U : Set S} (op : IsOpen U) (D : ι → Set ℂ) (cl : ∀ i, IsClosed (D i))
    (cover : ∀ z, ∃ i, z ∈ D i)
    (G : S × ℂ → ℂ) (A : ι → S → ℂ →L[ℝ] ℂ)
    (branch : ∀ i s, s ∈ U → ∀ z ∈ D i, G (s,z) = A i s z)
    (sm : ∀ i s, s ∈ U → ContDiffAt ℝ ∞ (A i) s)
    (orient : ∀ i s, s ∈ U → 0 < LinearMap.det (A i s).toLinearMap)
    (refSector : ∀ i, ∀ z ∈ D i, z ≠ 0 → z ∉ slitPlane →
      ∀ s ∈ U, A i =ᶠ[𝓝 s] fun _ => ContinuousLinearMap.id ℝ ℂ)
    (cont : ∀ s ∈ U, Continuous (fun z => G (s,z)))
    (inj : ∀ s ∈ U, Injective (fun z => G (s,z)))
    (hom : ∀ s ∈ U, ∀ r : ℝ, 0 < r → ∀ z, G (s,r • z) = r • G (s,z))
    (fix : ∀ s ∈ U, (fun z => G (s,z)) =ᶠ[𝓝 (-1:ℂ)] id)
    {m : ℝ} (hm : 0 < m) (lower : ∀ s ∈ U, ∀ z, m*‖z‖ ≤ ‖G (s,z)‖)
    (w : S → ℝ) (hw : ∀ s ∈ U, 0 < w s ∧ ContDiffAt ℝ ∞ w s) :
    ∃ F : S × ℂ → S × ℂ, (∀ p, p.1 ∈ U → ContinuousAt F p) ∧
      InjOn F (U ×ˢ univ) ∧
      (∀ p, p.1 ∈ U → 2*‖p.2‖ ≤ w p.1 → F p = (p.1,m • p.2)) ∧
      (∀ p, p.1 ∈ U → w p.1 ≤ ‖p.2‖ → F p = (p.1,G p)) ∧
      (∀ i, ∃ v : S × ℂ → S × ℂ, ∀ p, p.1 ∈ U → p.2 ∈ D i →
        F p = v p ∧ ContDiffAt ℝ ∞ v p ∧ Injective (fderiv ℝ v p)) ∧
      RespectsDiskRescaling U G w F := by
  let F := sectorDisk m w G
  let v (i : ι) := sectorDisk m w (fiberMap (A i))
  have inner (p : S × ℂ) (hs : p.1 ∈ U) := sectorDisk_inner hm G (hw p.1 hs).1 (p := p)
  have data (i : ι) (p : S × ℂ) (hs : p.1 ∈ U) (hd : p.2 ∈ D i) :
      F p = v i p ∧ ContDiffAt ℝ ∞ (v i) p ∧ Injective (fderiv ℝ (v i) p) := by
    have eq := branch i p.1 hs p.2 hd
    have low := lower p.1 hs p.2
    refine ⟨?_,sectorDisk_regular hm p (sm i _ hs) (hw _ hs).1 (hw _ hs).2 (orient i _ hs)
      (eq ▸ low) (fun nz => ?_)⟩
    · by_cases n : p.2 = 0
      · have le : 2*‖p.2‖ ≤ w p.1 := by simpa [n] using (hw _ hs).1.le
        exact (inner p hs le).trans (sectorDisk_inner hm (fiberMap (A i)) (hw _ hs).1 le).symm
      · exact sectorDisk_agree hm w G _ eq ((le_div_iff₀ (norm_pos_iff.mpr n)).mpr low)
          (fun t ht => hom p.1 hs t ht p.2) (fun t _ => (A i p.1).map_smul t p.2)
    · by_cases cut : p.2 ∈ slitPlane
      · have dst := normalized_fan_preserves_slit (inj p.1 hs) (hom p.1 hs) (fix p.1 hs).self_of_nhds cut
        exact Or.inl ⟨cut,eq ▸ dst⟩
      · exact Or.inr (refSector i _ hd nz cut _ hs)
  refine ⟨F,?_,?_,inner,fun p hs h => sectorDisk_outer hm (hw _ hs).1 h (lower _ hs _)
      (fun r hr => hom _ hs r hr _),fun i => ⟨v i,data i⟩,?_⟩
  · intro p hs
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    have each (i : ι) : ∀ᶠ q in 𝓝 p, q.2 ∈ D i → dist (F q) (F p) < ε := by
      by_cases inside : p.2 ∈ D i
      · obtain ⟨e,smooth,_⟩ := data i p hs inside
        have close := Metric.tendsto_nhds.mp smooth.continuousAt.tendsto _ hε
        filter_upwards [close,continuous_fst.continuousAt.tendsto.eventually (op.mem_nhds hs)] with q hq hU hD
        simpa only [(data i q hU hD).1,e] using hq
      · filter_upwards [continuous_snd.continuousAt.tendsto.eventually ((cl i).isOpen_compl.mem_nhds inside)]
          with q hq using fun hD => (hq hD).elim
    filter_upwards [eventually_all.mpr each] with q hq
    obtain ⟨i,hi⟩ := cover q.2
    exact hq i hi
  · rintro ⟨s,z⟩ hs ⟨t,y⟩ ht eq
    have base : s = t := congrArg Prod.fst eq
    subst t
    exact Prod.ext rfl (sectorDisk_injective hm w s (hw _ hs.1).1 (cont _ hs.1) (inj _ hs.1)
      (hom _ hs.1) (lower _ hs.1) (fix _ hs.1) (congrArg Prod.snd eq))
  · intro V _ sub same s h s' h' r hr eq z
    exact sectorDisk_rescale G s s' hr eq (fun y => (hom s' (sub h') r hr y).trans
      (congrArg (fun q : ℂ => r • q) (same s' h' s h y))) z

end Submission.Lib.EdgeFanRounding
