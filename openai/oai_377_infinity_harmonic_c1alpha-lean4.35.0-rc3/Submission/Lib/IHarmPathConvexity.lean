import Mathlib
import Submission.Lib.IHarmCalculus

/-!
# Moving-center path convexity and its midpoint drift estimate

Adapted from: here:o003
Original proofs written here by session x0003 from Lemma 4.3 of the supplied paper.
The propagation team requested the moving-center statement. Continuity,
attainment and the viscosity subsolution property are explicit inputs.
-/

/-! The one-dimensional viscosity criterion for convexity used in Lemma 4.3. -/

open Filter Topology

namespace Submission.Lib.IHarmPathConvexity

/-- A continuous function whose quadratic upper tests have nonnegative
quadratic coefficient lies below each chord. -/
theorem chord_le_of_quadratic_tests_interior {D : Set ℝ} {g : ℝ → ℝ}
    (hD : Convex ℝ D) (hc : ContinuousOn g D)
    (hvisc : ∀ z ∈ interior D, ∀ α β γ : ℝ,
      IsLocalMax (fun w : ℝ => g w - (α * w ^ 2 + β * w + γ)) z → 0 ≤ α)
    {a b c : ℝ} (ha : a ∈ D) (hb : b ∈ D) (hac : a < c) (hcb : c < b) :
    g c ≤ g a + (g b - g a) / (b - a) * (c - a) := by
  by_contra! hgap
  have hab : a < b := hac.trans hcb
  have hba : b - a ≠ 0 := ne_of_gt (sub_pos.mpr hab)
  let line : ℝ → ℝ := fun w => g a + (g b - g a) / (b - a) * (w - a)
  let ε := (g c - line c) / (2 * ((c - a) * (b - c)))
  have hε : 0 < ε := by
    dsimp [ε, line]
    exact div_pos (sub_pos.mpr hgap) (by positivity)
  let q : ℝ → ℝ := fun w => line w + ε * (w - a) * (b - w)
  let d : ℝ → ℝ := fun w => g w - q w
  have hda : d a = 0 := by simp [d, q, line]
  have hdb : d b = 0 := by dsimp [d, q, line]; field_simp; ring
  have hdc : 0 < d c := by
    have hca : c - a ≠ 0 := ne_of_gt (sub_pos.mpr hac)
    have hbc : b - c ≠ 0 := ne_of_gt (sub_pos.mpr hcb)
    have hdeq : d c = (g c - line c) / 2 := by
      dsimp [d, q, ε]
      field_simp [hca, hbc]
      ring
    rw [hdeq]
    dsimp [line]
    linarith only [hgap]
  have hsubset : Set.Icc a b ⊆ D := hD.ordConnected.out ha hb
  have hcont : ContinuousOn d (Set.Icc a b) := by
    apply (hc.mono hsubset).sub
    dsimp [q, line]
    fun_prop
  obtain ⟨z, hz, hmax⟩ := isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.2 hab.le) hcont
  have hdz : 0 < d z := hdc.trans_le (hmax ⟨hac.le, hcb.le⟩)
  have hza : z ≠ a := by intro he; rw [he, hda] at hdz; linarith
  have hzb : z ≠ b := by intro he; rw [he, hdb] at hdz; linarith
  have hzopen : z ∈ Set.Ioo a b := ⟨lt_of_le_of_ne hz.1 hza.symm, lt_of_le_of_ne hz.2 hzb⟩
  have hlocal : IsLocalMax d z := by
    change ∀ᶠ w in nhds z, d w ≤ d z
    filter_upwards [Icc_mem_nhds hzopen.1 hzopen.2] with w hw
    exact hmax hw
  have hpoly : q = fun w : ℝ => (-ε) * w ^ 2 +
      ((g b - g a) / (b - a) + ε * (a + b)) * w +
      (g a - (g b - g a) / (b - a) * a - ε * a * b) := by
    funext w
    dsimp [q, line]
    ring
  have hzint : z ∈ interior D := by
    apply mem_interior_iff_mem_nhds.2
    filter_upwards [Ioo_mem_nhds hzopen.1 hzopen.2] with w hw
    exact hsubset ⟨hw.1.le, hw.2.le⟩
  have hα := hvisc z hzint (-ε)
    ((g b - g a) / (b - a) + ε * (a + b))
    (g a - (g b - g a) / (b - a) * a - ε * a * b) (by
      simpa only [d, hpoly] using hlocal)
  linarith only [hα, hε]

/-- The one-dimensional viscosity convexity criterion, with polynomial tests. -/
theorem convexOn_of_quadratic_tests_interior {D : Set ℝ} {g : ℝ → ℝ}
    (hD : Convex ℝ D) (hc : ContinuousOn g D)
    (hvisc : ∀ z ∈ interior D, ∀ α β γ : ℝ,
      IsLocalMax (fun w : ℝ => g w - (α * w ^ 2 + β * w + γ)) z → 0 ≤ α) :
    ConvexOn ℝ D g := by
  apply convexOn_iff_slope_mono_adjacent.2
  refine ⟨hD, ?_⟩
  intro a c b ha hb hac hcb
  have hchord := chord_le_of_quadratic_tests_interior hD hc hvisc ha hb hac hcb
  apply (div_le_div_iff₀ (sub_pos.mpr hac) (sub_pos.mpr hcb)).2
  have hab : 0 < b - a := sub_pos.mpr (hac.trans hcb)
  have he : (g c - g a) * (b - a) ≤ (g b - g a) * (c - a) := by
    have hd : g c - g a ≤ ((g b - g a) * (c - a)) / (b - a) := by
      simpa [div_mul_eq_mul_div] using sub_le_iff_le_add'.2 hchord
    exact (le_div_iff₀ hab).1 hd
  nlinarith only [he]

/-- A version with upper-test information supplied at every point of the set. -/
theorem chord_le_of_quadratic_tests {D : Set ℝ} {g : ℝ → ℝ}
    (hD : Convex ℝ D) (hc : ContinuousOn g D)
    (hvisc : ∀ z ∈ D, ∀ α β γ : ℝ,
      IsLocalMax (fun w : ℝ => g w - (α * w ^ 2 + β * w + γ)) z → 0 ≤ α)
    {a b c : ℝ} (ha : a ∈ D) (hb : b ∈ D) (hac : a < c) (hcb : c < b) :
    g c ≤ g a + (g b - g a) / (b - a) * (c - a) :=
  chord_le_of_quadratic_tests_interior hD hc (fun z hz => hvisc z (interior_subset hz)) ha hb hac hcb

/-- Convexity from upper tests supplied at every point of the set. -/
theorem convexOn_of_quadratic_tests {D : Set ℝ} {g : ℝ → ℝ}
    (hD : Convex ℝ D) (hc : ContinuousOn g D)
    (hvisc : ∀ z ∈ D, ∀ α β γ : ℝ,
      IsLocalMax (fun w : ℝ => g w - (α * w ^ 2 + β * w + γ)) z → 0 ≤ α) :
    ConvexOn ℝ D g :=
  convexOn_of_quadratic_tests_interior hD hc (fun z hz => hvisc z (interior_subset hz))

end Submission.Lib.IHarmPathConvexity


/-! Moving-center quadratic tests for the path convexity in Lemma 4.3. -/

open Filter Topology

namespace Submission.Lib.IHarmPathConvexity

/-- The second derivative of a scalar quadratic. -/
theorem iteratedDeriv2_quadratic (a b c r : ℝ) :
    iteratedDeriv 2 (fun u : ℝ => a + b * u + c * u ^ 2) r = 2 * c := by
  have hd (u : ℝ) : HasDerivAt (fun u : ℝ => a + b * u + c * u ^ 2)
      (b + 2 * c * u) u := by
    convert (((hasDerivAt_id u).const_mul b).const_add a).add
      (((hasDerivAt_id u).pow 2).const_mul c) using 1
    · rfl
    · simp only [id_eq]
      ring
  simp only [iteratedDeriv_succ, iteratedDeriv_zero]
  rw [show deriv (fun u : ℝ => a + b * u + c * u ^ 2) =
      (fun u => b + 2 * c * u) from funext fun u => (hd u).deriv]
  simpa only [id_eq, mul_one] using (((hasDerivAt_id r).const_mul (2 * c)).const_add b).deriv

/-- The logarithmic correction cancels the rational cost's second derivative. -/
theorem iteratedDeriv2_corrected_cost (a b c Q I D r : ℝ) (hr : r ≠ 0) :
    iteratedDeriv 2 (fun u : ℝ =>
      (a + I * r - D * r) + (b + Q / 2 - I + D / 2) * u + c * u ^ 2 +
        (D * r ^ 2 / 2) * u⁻¹ - D * (u * Real.log u)) r = 2 * c := by
  let A := a + I * r - D * r
  let B := b + Q / 2 - I + D / 2
  have hp : ContDiffAt ℝ 2 (fun u : ℝ => A + B * u + c * u ^ 2) r := by fun_prop
  have hi : ContDiffAt ℝ 2 (fun u : ℝ => (D * r ^ 2 / 2) * u⁻¹) r := by
    fun_prop (disch := exact hr)
  have hl : ContDiffAt ℝ 2 (fun u : ℝ => D * (u * Real.log u)) r := by
    fun_prop (disch := exact hr)
  have hi2 : iteratedDeriv 2 (fun u : ℝ => u⁻¹) r = 2 / r ^ 3 := by
    rw [iteratedDeriv_eq_iterate, iter_deriv_inv]
    norm_num [zpow_neg, div_eq_mul_inv]
  have hl2 : iteratedDeriv 2 (fun u : ℝ => u * Real.log u) r = r⁻¹ := by
    rw [iteratedDeriv_eq_iterate]
    exact Real.deriv2_mul_log r
  change iteratedDeriv 2
    (fun u : ℝ => (A + B * u + c * u ^ 2) + (D * r ^ 2 / 2) * u⁻¹ - D * (u * Real.log u)) r = _
  rw [iteratedDeriv_fun_sub (hp.add hi) hl, iteratedDeriv_fun_add hp hi,
    iteratedDeriv_const_mul_field, iteratedDeriv_const_mul_field,
    iteratedDeriv2_quadratic, hi2, hl2]
  field_simp
  ring

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

noncomputable def movingQuadratic (a b c : ℝ) (x d : E) (t : ℝ) (z : E × ℝ) : ℝ :=
  a + b * (z.2 - t) + c * (z.2 - t) ^ 2 - ‖d‖ ^ 2 * ((z.2 - t) * Real.log (z.2 - t)) +
    ‖z.1 - x - (z.2 - t) • d‖ ^ 2 / (2 * (z.2 - t))

/-- The moving quadratic test is smooth away from length zero. -/
theorem movingQuadratic_contDiffAt (a b c : ℝ) (x d : E) (t : ℝ) (z : E × ℝ)
    (hz : z.2 - t ≠ 0) : ContDiffAt ℝ 2 (movingQuadratic a b c x d t) z := by
  have hn : ContDiff ℝ 2 (fun w : E × ℝ => ‖w.1 - x - (w.2 - t) • d‖ ^ 2) :=
    (by fun_prop : ContDiff ℝ 2 (fun w : E × ℝ => w.1 - x - (w.2 - t) • d)).norm_sq ℝ
  unfold movingQuadratic
  apply ContDiffAt.add
  · fun_prop (disch := exact hz)
  · exact hn.contDiffAt.div (by fun_prop) (mul_ne_zero (by norm_num) hz)

variable [CompleteSpace E]

noncomputable def testDirection (L : (E × ℝ) →L[ℝ] ℝ) : E × ℝ :=
  ((InnerProductSpace.toDual ℝ E).symm
    (L.comp (ContinuousLinearMap.inl ℝ E ℝ)), 1)

/-- The spatial gradient of a moving quadratic test. -/
theorem movingQuadratic_direction (a b c : ℝ) (x d : E) (t : ℝ) (z : E × ℝ)
    (hz : z.2 - t ≠ 0) :
    testDirection (fderiv ℝ (movingQuadratic a b c x d t) z) =
      ((z.2 - t)⁻¹ • (z.1 - x - (z.2 - t) • d), 1) := by
  have hcd := movingQuadratic_contDiffAt a b c x d t z hz
  have hpull : fderiv ℝ (fun y : E => movingQuadratic a b c x d t (y, z.2)) z.1 =
      (fderiv ℝ (movingQuadratic a b c x d t) z).comp
        (ContinuousLinearMap.inl ℝ E ℝ) := by
    simpa only [ContinuousLinearMap.inl_apply, Prod.mk_add_mk, add_zero, zero_add,
      Prod.eta] using Submission.Lib.IHarmCalculus.fderiv_affine_comp
      (φ := movingQuadratic a b c x d t) (ContinuousLinearMap.inl ℝ E ℝ) (0, z.2) z.1
      (by simpa using hcd.differentiableAt (by norm_num))
  have hf := (((((hasFDerivAt_id (𝕜 := ℝ) z.1).sub_const x).sub_const ((z.2 - t) • d)).norm_sq.mul_const (2 * (z.2 - t))⁻¹).const_add
      (a + b * (z.2 - t) + c * (z.2 - t) ^ 2 - ‖d‖ ^ 2 * ((z.2 - t) * Real.log (z.2 - t))))
  simp only [id_eq, ContinuousLinearMap.comp_id] at hf
  have hrestrict : (fderiv ℝ (movingQuadratic a b c x d t) z).comp
      (ContinuousLinearMap.inl ℝ E ℝ) =
        (z.2 - t)⁻¹ • innerSL ℝ (z.1 - x - (z.2 - t) • d) := by
    rw [← hpull]
    unfold movingQuadratic
    simp only [div_eq_mul_inv]
    rw [hf.fderiv]
    ext h
    simp only [smul_apply, smul_eq_mul]
    field_simp
    ring
  have hdual : (InnerProductSpace.toDual ℝ E).symm
      (innerSL ℝ (z.1 - x - (z.2 - t) • d)) = z.1 - x - (z.2 - t) • d :=
    (InnerProductSpace.toDual ℝ E).symm_apply_apply _
  simp only [testDirection, hrestrict, map_smul, hdual]

omit [CompleteSpace E] in
/-- Along the viscosity direction the moving quadratic cost has an explicit
rational expression. The logarithmic correction cancels its curvature. -/
theorem movingQuadratic_line (a b c : ℝ) (x d : E) (t : ℝ) (z : E × ℝ)
    (q : E) (hq : (z.2 - t) • q = z.1 - x - (z.2 - t) • d)
    (hz : z.2 - t ≠ 0) :
    (fun s : ℝ => movingQuadratic a b c x d t (z + s • (q, 1))) =ᶠ[nhds 0]
      (fun s : ℝ =>
        (a + inner ℝ q d * (z.2 - t) - ‖d‖ ^ 2 * (z.2 - t)) +
          (b + ‖q‖ ^ 2 / 2 - inner ℝ q d + ‖d‖ ^ 2 / 2) * (z.2 - t + s) +
          c * (z.2 - t + s) ^ 2 +
          (‖d‖ ^ 2 * (z.2 - t) ^ 2 / 2) * (z.2 - t + s)⁻¹ -
          ‖d‖ ^ 2 * ((z.2 - t + s) * Real.log (z.2 - t + s))) := by
  have ht : Tendsto (fun s : ℝ => z.2 - t + s) (nhds 0) (nhds (z.2 - t)) := by
    have hc : Continuous (fun s : ℝ => z.2 - t + s) := by fun_prop
    simpa using hc.tendsto 0
  filter_upwards [ht.eventually (eventually_ne_nhds hz)] with s hs
  have htime : (z + s • (q, (1 : ℝ))).2 - t = z.2 - t + s := by
    simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
    ring
  have hspace : (z + s • (q, (1 : ℝ))).1 - x -
      ((z + s • (q, (1 : ℝ))).2 - t) • d = (z.2 - t + s) • q - s • d := by
    rw [htime]
    simp only [Prod.fst_add, Prod.smul_fst]
    rw [add_smul, add_smul, hq]
    abel
  unfold movingQuadratic
  rw [hspace, htime, norm_sub_sq_real, norm_smul, norm_smul,
    real_inner_smul_left, real_inner_smul_right, Real.norm_eq_abs, Real.norm_eq_abs,
    mul_pow, mul_pow, sq_abs, sq_abs]
  field_simp
  ring

/-- The corrected moving test has Hessian `2c` in its viscosity direction. -/
theorem movingQuadratic_hessian (a b c : ℝ) (x d : E) (t : ℝ) (z : E × ℝ)
    (hz : z.2 - t ≠ 0) :
    fderiv ℝ (fderiv ℝ (movingQuadratic a b c x d t)) z
      (testDirection (fderiv ℝ (movingQuadratic a b c x d t) z))
      (testDirection (fderiv ℝ (movingQuadratic a b c x d t) z)) = 2 * c := by
  let r := z.2 - t
  let q := r⁻¹ • (z.1 - x - r • d)
  have hr : r ≠ 0 := hz
  have hq : r • q = z.1 - x - r • d := by simp [q, smul_smul, hr]
  rw [movingQuadratic_direction a b c x d t z hz]
  rw [← Submission.Lib.IHarmCalculus.deriv2_affine_line z _
    (movingQuadratic_contDiffAt a b c x d t z hz)]
  let F : ℝ → ℝ := fun u =>
    (a + inner ℝ q d * r - ‖d‖ ^ 2 * r) +
      (b + ‖q‖ ^ 2 / 2 - inner ℝ q d + ‖d‖ ^ 2 / 2) * u + c * u ^ 2 +
      (‖d‖ ^ 2 * r ^ 2 / 2) * u⁻¹ - ‖d‖ ^ 2 * (u * Real.log u)
  have heq : (fun s : ℝ => movingQuadratic a b c x d t (z + s • (q, 1))) =ᶠ[nhds 0]
      (fun s : ℝ => F (r + s)) := movingQuadratic_line a b c x d t z q hq hz
  have hiter : iteratedDeriv 2 (fun s : ℝ => movingQuadratic a b c x d t (z + s • (q, 1))) 0 =
      2 * c := by
    rw [(heq.iteratedDeriv 2).eq_of_nhds, iteratedDeriv_comp_const_add]
    simpa only [add_zero, F] using
      iteratedDeriv2_corrected_cost a b c (‖q‖ ^ 2) (inner ℝ q d) (‖d‖ ^ 2) r hr
  simpa only [iteratedDeriv_succ, iteratedDeriv_zero, r, q] using hiter

end Submission.Lib.IHarmPathConvexity


/-! Moving-center path convexity of the forward quadratic envelope (Lemma 4.3).
Continuity and attainment are separate inputs, so this applies on time intervals. -/

open Filter Topology

namespace Submission.Lib.IHarmPathConvexity

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- The corrected forward envelope along an affine spatial path is convex,
including length zero. -/
theorem moving_path_convex
    (U : Set (E × ℝ)) (f : E × ℝ → ℝ) (P : ℝ → E × ℝ → ℝ)
    (hsub : ∀ z ∈ U, ∀ φ : E × ℝ → ℝ, ContDiffAt ℝ 2 φ z → φ z = f z →
      (∀ᶠ w in nhds z, f w ≤ φ w) →
        0 ≤ fderiv ℝ (fderiv ℝ φ) z (testDirection (fderiv ℝ φ z))
          (testDirection (fderiv ℝ φ z)))
    (x d : E) (t : ℝ)
    (hdom : ∀ (y : E) (r : ℝ), 0 < r → (y, t + r) ∈ U)
    (hcont : ContinuousOn
      (fun r : ℝ => if r = 0 then f (x, t) else P r (x + r • d, t)) (Set.Ici 0))
    (hatt : ∀ (x' : E) (r : ℝ), 0 < r → ∃ y : E,
      P r (x', t) = f (y, t + r) - ‖y - x'‖ ^ 2 / (2 * r) ∧
      ∀ z : E, f (z, t + r) - ‖z - x'‖ ^ 2 / (2 * r) ≤ P r (x', t)) :
    ConvexOn ℝ (Set.Ici 0) (fun r : ℝ =>
      (if r = 0 then f (x, t) else P r (x + r • d, t)) + ‖d‖ ^ 2 * (r * Real.log r)) := by
  let g : ℝ → ℝ := fun r =>
    (if r = 0 then f (x, t) else P r (x + r • d, t)) + ‖d‖ ^ 2 * (r * Real.log r)
  have hgcont : ContinuousOn g (Set.Ici 0) :=
    hcont.add ((Real.continuous_mul_log.const_mul (‖d‖ ^ 2)).continuousOn)
  apply convexOn_of_quadratic_tests_interior (convex_Ici 0) hgcont
  intro r hr α β γ hmax
  have hrpos : 0 < r := by simpa only [interior_Ici, Set.mem_Ioi] using hr
  let a := γ + (g r - (α * r ^ 2 + β * r + γ))
  have hpoly : a + β * r + α * r ^ 2 = g r := by dsimp [a]; ring
  have hupperg : ∀ᶠ s : ℝ in nhds r, g s ≤ a + β * s + α * s ^ 2 := by
    filter_upwards [hmax] with s hs
    dsimp [a]
    change g s - (α * s ^ 2 + β * s + γ) ≤ g r - (α * r ^ 2 + β * r + γ) at hs
    linarith only [hs]
  obtain ⟨y, hy, hcomp⟩ := hatt (x + r • d) r hrpos
  have hφ := movingQuadratic_contDiffAt a β α x d t (y, t + r) (by simpa using hrpos.ne')
  have htouch : movingQuadratic a β α x d t (y, t + r) = f (y, t + r) := by
    have hnorm : y - x - r • d = y - (x + r • d) := by abel
    dsimp [movingQuadratic]
    rw [add_sub_cancel_left, hnorm]
    simp only [g, ite_eq_right hrpos.ne'] at hpoly
    linarith only [hy, hpoly]
  have hlen : Tendsto (fun w : E × ℝ => w.2 - t) (nhds (y, t + r)) (nhds r) := by
    have hc : Continuous (fun w : E × ℝ => w.2 - t) := by fun_prop
    simpa only [add_sub_cancel_left] using hc.tendsto (y, t + r)
  have hupper : ∀ᶠ w : E × ℝ in nhds (y, t + r), f w ≤ movingQuadratic a β α x d t w := by
    filter_upwards [hlen.eventually hupperg, hlen.eventually (Ioi_mem_nhds hrpos)] with w hw hpos
    have hi := (hatt (x + (w.2 - t) • d) (w.2 - t) hpos).choose_spec.2 w.1
    rw [show t + (w.2 - t) = w.2 by ring] at hi
    have hnorm : w.1 - x - (w.2 - t) • d = w.1 - (x + (w.2 - t) • d) := by abel
    simp only [g, ite_eq_right hpos.ne'] at hw
    unfold movingQuadratic
    rw [hnorm]
    change f (w.1, w.2) ≤ _
    linarith only [hi, hw]
  have hh := hsub (y, t + r) (hdom y r hrpos) (movingQuadratic a β α x d t) hφ htouch hupper
  rw [movingQuadratic_hessian a β α x d t (y, t + r) (by simpa using hrpos.ne')] at hh
  linarith only [hh]

/-- The midpoint inequality used in the drift estimate of Lemma 6.2. -/
theorem moving_path_midpoint
    (U : Set (E × ℝ)) (f : E × ℝ → ℝ) (P : ℝ → E × ℝ → ℝ)
    (hsub : ∀ z ∈ U, ∀ φ : E × ℝ → ℝ, ContDiffAt ℝ 2 φ z → φ z = f z →
      (∀ᶠ w in nhds z, f w ≤ φ w) →
        0 ≤ fderiv ℝ (fderiv ℝ φ) z (testDirection (fderiv ℝ φ z))
          (testDirection (fderiv ℝ φ z)))
    (x b d : E) (t ε : ℝ) (hε : 0 < ε)
    (hdom : ∀ (y : E) (r : ℝ), 0 < r → (y, t + r) ∈ U)
    (hcont : ContinuousOn (fun r : ℝ => if r = 0 then f (x + d, t) else
      P r (x + d + r • ((2 * ε)⁻¹ • (b - d)), t)) (Set.Ici 0))
    (hatt : ∀ (x' : E) (r : ℝ), 0 < r → ∃ y : E,
      P r (x', t) = f (y, t + r) - ‖y - x'‖ ^ 2 / (2 * r) ∧
      ∀ z : E, f (z, t + r) - ‖z - x'‖ ^ 2 / (2 * r) ≤ P r (x', t)) :
    -Real.log 2 * ‖b - d‖ ^ 2 / (2 * ε) ≤
      f (x + d, t) + P (2 * ε) (x + b, t) -
        2 * P ε (x + (1 / 2 : ℝ) • (b + d), t) := by
  let v := (2 * ε)⁻¹ • (b - d)
  have h2ne : 2 * ε ≠ 0 := mul_ne_zero two_ne_zero hε.ne'
  have hcv := moving_path_convex U f P hsub (x + d) v t hdom hcont hatt
  have hh := hcv.2 (show (0 : ℝ) ∈ Set.Ici 0 from by simp)
    (show 2 * ε ∈ Set.Ici 0 from (by change (0 : ℝ) ≤ 2 * ε; positivity))
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)
  simp only [smul_eq_mul, mul_zero, zero_add] at hh
  rw [show (1 / 2 : ℝ) * (2 * ε) = ε by ring] at hh
  simp only [ite_eq_right hε.ne', ite_eq_right h2ne,
    ite_true, zero_mul, mul_zero, add_zero] at hh
  have h2 : x + d + (2 * ε) • v = x + b := by
    dsimp [v]
    simp only [smul_smul, mul_inv_cancel₀ h2ne, one_smul]
    abel
  have h1 : x + d + ε • v = x + (1 / 2 : ℝ) • (b + d) := by
    have he : ε * (2 * ε)⁻¹ = (1 / 2 : ℝ) := by field_simp
    dsimp [v]
    rw [smul_smul, he]
    module
  rw [h1, h2] at hh
  have hcost : ‖v‖ ^ 2 * ((2 * ε) * Real.log (2 * ε)) -
      2 * ‖v‖ ^ 2 * (ε * Real.log ε) = Real.log 2 * ‖b - d‖ ^ 2 / (2 * ε) := by
    dsimp [v]
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos (by positivity : 0 < 2 * ε),
      Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) hε.ne']
    field_simp
    ring
  rw [neg_mul, neg_div, ← hcost]
  linarith only [hh]

end Submission.Lib.IHarmPathConvexity
