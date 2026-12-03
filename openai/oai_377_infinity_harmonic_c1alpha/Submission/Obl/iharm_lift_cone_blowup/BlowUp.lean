import Mathlib
import ChallengeDeps
import Submission.Obl.iharm_lift_cone_blowup.Cone
import Submission.Obl.iharm_lift_cone_blowup.Rigidity
import Submission.Lib.IHarmAscoli

/-! Adapted from this LOT tree, obligation o004, session x0012,
branch x0012, commit b4ab018, Submission/Obl/iharm_c1alpha_of_liouville/BlowUp.lean. -/

/-!
# Affine blow-ups at a fixed center (paper, Prop 2.3)

`IsIH.blowup_linear`: for `w` infinity-harmonic on an open `Ω ∋ z` and scales `R i → 0⁺`, a
subsequence of the blow-ups `(w (z + R i • X) - w z) / R i` converges uniformly on the unit ball to
a linear function `X ↦ ⟪P, X⟫`.

Proof: the slopes `incSup w z r / r` decrease to limits `Lp`, `Lm` (cone comparison); the
blow-ups are uniformly Lipschitz on growing balls, their McShane extensions have a locally
uniformly convergent subsequence (lib `IHarmAscoli`); the limit has the cone property at every
center and radius (`cone_of_limit`) and maximum `Lp * T`, minimum `-(Lm * T)` on `B̄_T(0)`
(`growth_of_limit`), so it is linear (`linear_of_cone_growth`).
-/

namespace Submission.Obl.iharm_lift_cone_blowup

open Filter Topology Set Metric InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The largest increment `sup_{Y ∈ B̄_r(c)} (w Y - w c)`. -/
noncomputable def incSup (w : E → ℝ) (c : E) (r : ℝ) : ℝ :=
  sSup ((fun Y => w Y - w c) '' closedBall c r)

theorem incSup_spec {w : E → ℝ} {c : E} {r : ℝ} (hr : 0 ≤ r)
    (hw : ContinuousOn w (closedBall c r)) :
    (∀ Y ∈ closedBall c r, w Y - w c ≤ incSup w c r) ∧
      ∃ Y ∈ closedBall c r, w Y - w c = incSup w c r := by
  have hK : IsCompact ((fun Y => w Y - w c) '' closedBall c r) :=
    (isCompact_closedBall c r).image_of_continuousOn (hw.sub continuousOn_const)
  have hne : ((fun Y => w Y - w c) '' closedBall c r).Nonempty :=
    ⟨_, mem_image_of_mem _ (mem_closedBall_self hr)⟩
  refine ⟨fun Y hY => le_csSup hK.bddAbove (mem_image_of_mem _ hY), ?_⟩
  obtain ⟨Y, hY, hYeq⟩ := hK.sSup_mem hne
  exact ⟨Y, hY, hYeq⟩

/-- The slopes `incSup w z r / r` of a subsolution decrease to a limit `L ≥ 0` as `r ↓ 0`. -/
theorem slope_limit {Ω : Set E} {w : E → ℝ} (hc : ContinuousOn w Ω) (hsub : IsIHSub Ω w)
    {z : E} {ρ : ℝ} (hρ : 0 < ρ) (hB : closedBall z ρ ⊆ Ω) :
    ∃ L : ℝ, 0 ≤ L ∧ (∀ r, 0 < r → r ≤ ρ → L * r ≤ incSup w z r) ∧
      ∀ ε > 0, ∃ δ > 0, ∀ r, 0 < r → r ≤ δ → incSup w z r ≤ (L + ε) * r := by
  have hspec : ∀ r, 0 < r → r ≤ ρ → (∀ Y ∈ closedBall z r, w Y - w z ≤ incSup w z r) ∧
      ∃ Y ∈ closedBall z r, w Y - w z = incSup w z r := fun r hr hrρ =>
    incSup_spec hr.le (hc.mono ((closedBall_subset_closedBall hrρ).trans hB))
  have hnonneg : ∀ r, 0 < r → r ≤ ρ → 0 ≤ incSup w z r := by
    intro r hr hrρ
    have := (hspec r hr hrρ).1 z (mem_closedBall_self hr.le)
    simpa using this
  have hmono : ∀ r r', 0 < r → r ≤ r' → r' ≤ ρ → incSup w z r / r ≤ incSup w z r' / r' := by
    intro r r' hr hrr' hr'ρ
    have hr' : 0 < r' := lt_of_lt_of_le hr hrr'
    have hcone := cone_upper hc hsub hr' ((closedBall_subset_closedBall hr'ρ).trans hB)
      (hspec r' hr' hr'ρ).1
    obtain ⟨Y, hY, hYeq⟩ := (hspec r hr (hrr'.trans hr'ρ)).2
    have h1 := hcone Y (closedBall_subset_closedBall hrr' hY)
    rw [hYeq] at h1
    have hYn : ‖Y - z‖ ≤ r := by rw [← dist_eq_norm]; exact mem_closedBall.mp hY
    have h2 : incSup w z r' / r' * ‖Y - z‖ ≤ incSup w z r' / r' * r :=
      mul_le_mul_of_nonneg_left hYn (div_nonneg (hnonneg r' hr' hr'ρ) hr'.le)
    rw [div_le_iff₀ hr]
    linarith
  have hbdd : BddBelow ((fun r => incSup w z r / r) '' Ioc 0 ρ) :=
    ⟨0, by rintro _ ⟨r, hr, rfl⟩; exact div_nonneg (hnonneg r hr.1 hr.2) hr.1.le⟩
  have hne : ((fun r => incSup w z r / r) '' Ioc 0 ρ).Nonempty :=
    ⟨_, mem_image_of_mem _ (⟨hρ, le_rfl⟩ : ρ ∈ Ioc 0 ρ)⟩
  refine ⟨sInf ((fun r => incSup w z r / r) '' Ioc 0 ρ), ?_, fun r hr hrρ => ?_, fun ε hε => ?_⟩
  · exact le_csInf hne (by rintro _ ⟨r, hr, rfl⟩; exact div_nonneg (hnonneg r hr.1 hr.2) hr.1.le)
  · have := csInf_le hbdd (mem_image_of_mem (fun r => incSup w z r / r) (⟨hr, hrρ⟩ : r ∈ Ioc 0 ρ))
    rwa [le_div_iff₀ hr] at this
  · obtain ⟨_, ⟨r₀, hr₀, rfl⟩, hlt⟩ := exists_lt_of_csInf_lt hne
      (lt_add_of_pos_right (sInf ((fun r => incSup w z r / r) '' Ioc 0 ρ)) hε)
    refine ⟨r₀, hr₀.1, fun r hr hrr₀ => ?_⟩
    have := hmono r r₀ hr hrr₀ hr₀.2
    have h2 : incSup w z r / r ≤ sInf ((fun r => incSup w z r / r) '' Ioc 0 ρ) + ε := by
      simp only at hlt
      linarith
    rwa [div_le_iff₀ hr] at h2

/-- The cone property passes to uniform limits of subsolutions. -/
theorem cone_of_limit {Ω' : ℕ → Set E} {g : ℕ → E → ℝ} {V : E → ℝ}
    (hg : ∀ n, ContinuousOn (g n) (Ω' n)) (hsub : ∀ n, IsIHSub (Ω' n) (g n))
    {q : E} {T : ℝ} (hT : 0 < T) (hev : ∀ᶠ n in atTop, closedBall q T ⊆ Ω' n)
    (hconv : TendstoUniformlyOn g V atTop (closedBall q T)) {M : ℝ}
    (hM : ∀ Y ∈ closedBall q T, V Y - V q ≤ M) :
    ∀ Y ∈ closedBall q T, V Y - V q ≤ M / T * ‖Y - q‖ := by
  intro Y hY
  have hq : q ∈ closedBall q T := mem_closedBall_self hT.le
  have key : ∀ ε > 0, V Y - V q ≤ M / T * ‖Y - q‖ + ε * (2 / T * ‖Y - q‖ + 2) := by
    intro ε hε
    obtain ⟨n, hn1, hn2⟩ := ((Metric.tendstoUniformlyOn_iff.mp hconv ε hε).and hev).exists
    have hgM : ∀ X ∈ closedBall q T, g n X - g n q ≤ M + 2 * ε := by
      intro X hX
      have h1 := hn1 X hX
      have h2 := hn1 q hq
      rw [Real.dist_eq] at h1 h2
      have := hM X hX
      linarith [(abs_lt.mp h1).1, (abs_lt.mp h1).2, (abs_lt.mp h2).1, (abs_lt.mp h2).2]
    have hc := cone_upper (hg n) (hsub n) hT hn2 hgM Y hY
    have h1 := hn1 Y hY
    have h2 := hn1 q hq
    rw [Real.dist_eq] at h1 h2
    have e : (M + 2 * ε) / T * ‖Y - q‖ = M / T * ‖Y - q‖ + ε * (2 / T * ‖Y - q‖) := by ring
    linarith [(abs_lt.mp h1).1, (abs_lt.mp h1).2, (abs_lt.mp h2).1, (abs_lt.mp h2).2]
  refine le_of_forall_pos_le_add fun δ hδ => ?_
  have hpos : 0 < 2 / T * ‖Y - q‖ + 2 := by positivity
  have := key (δ / (2 / T * ‖Y - q‖ + 2)) (by positivity)
  rwa [div_mul_cancel₀ _ hpos.ne'] at this

/-- The blow-up `(w (r • X + z) - w z) / r` of `w` at `z` at scale `r`. -/
noncomputable def blowup (w : E → ℝ) (z : E) (r : ℝ) (X : E) : ℝ := (w (r • X + z) - w z) / r

theorem blowup_neg (w : E → ℝ) (z : E) (r : ℝ) (X : E) :
    blowup (fun y => -w y) z r X = -blowup w z r X := by
  simp only [blowup]; ring

theorem isIH_blowup {Ω : Set E} {w : E → ℝ} (hw : IsIH Ω w) (z : E) {r : ℝ} (hr : 0 < r) :
    IsIH {X | r • X + z ∈ Ω} (blowup w z r) := by
  have h := hw.comp_similarity (LinearIsometryEquiv.refl ℝ E) hr (inv_pos.mpr hr) z (-(w z / r))
  have e1 : {X | r • X + z ∈ Ω} = {y | r • (LinearIsometryEquiv.refl ℝ E) y + z ∈ Ω} := by
    ext; simp
  have e2 : blowup w z r =
      fun y => r⁻¹ * w (r • (LinearIsometryEquiv.refl ℝ E) y + z) + -(w z / r) := by
    funext y; simp only [blowup, LinearIsometryEquiv.coe_refl, id]; field_simp; ring
  rw [e1, e2]; exact h

/-- Maximal growth of a blow-up limit: if the slopes of `w` at `z` tend to `L`, the limit of
blow-ups has maximum exactly `L * T` on `B̄_T(0)`. -/
theorem growth_of_limit {w : E → ℝ} {z : E} {L ρ : ℝ} (hρ : 0 < ρ)
    (hwc : ContinuousOn w (closedBall z ρ))
    (hlow : ∀ r, 0 < r → r ≤ ρ → L * r ≤ incSup w z r)
    (hupp : ∀ ε > 0, ∃ δ > 0, ∀ r, 0 < r → r ≤ δ → incSup w z r ≤ (L + ε) * r)
    {R : ℕ → ℝ} (hR : ∀ n, 0 < R n) (hR0 : Tendsto R atTop (𝓝 0))
    {V : E → ℝ} (hVc : Continuous V)
    (hconv : ∀ T : ℝ, 0 < T →
      TendstoUniformlyOn (fun n => blowup w z (R n)) V atTop (closedBall 0 T)) :
    ∀ T : ℝ, 0 < T → (∀ X ∈ closedBall (0:E) T, V X ≤ L * T) ∧
      ∃ X ∈ closedBall (0:E) T, V X = L * T := by
  intro T hT
  have hevle : ∀ c : ℝ, 0 < c → ∀ᶠ n in atTop, R n * T ≤ c := by
    intro c hc
    have : Tendsto (fun n => R n * T) atTop (𝓝 0) := by simpa using hR0.mul_const T
    exact this.eventually (Iic_mem_nhds hc)
  have hmem : ∀ n, ∀ X ∈ closedBall (0:E) T, R n • X + z ∈ closedBall z (R n * T) := by
    intro n X hX
    rw [mem_closedBall, dist_eq_norm, add_sub_cancel_right, norm_smul, Real.norm_eq_abs,
      abs_of_pos (hR n)]
    rw [mem_closedBall, dist_zero_right] at hX
    exact mul_le_mul_of_nonneg_left hX (hR n).le
  have hspec : ∀ n, R n * T ≤ ρ →
      (∀ Y ∈ closedBall z (R n * T), w Y - w z ≤ incSup w z (R n * T)) ∧
        ∃ Y ∈ closedBall z (R n * T), w Y - w z = incSup w z (R n * T) := fun n h =>
    incSup_spec (mul_nonneg (hR n).le hT.le) (hwc.mono (closedBall_subset_closedBall h))
  have hupper : ∀ X ∈ closedBall (0:E) T, V X ≤ L * T := by
    intro X hX
    refine le_of_forall_pos_le_add fun ε hε => ?_
    obtain ⟨δ, hδ, hδP⟩ := hupp (ε / (2 * T)) (by positivity)
    have hconvX := Metric.tendstoUniformlyOn_iff.mp (hconv T hT) (ε / 2) (by positivity)
    obtain ⟨n, hn1, hn2, hn3⟩ := ((hevle ρ hρ).and ((hevle δ hδ).and hconvX)).exists
    have h1 := (hspec n hn1).1 _ (hmem n X hX)
    have h2 := hδP (R n * T) (mul_pos (hR n) hT) hn2
    have h3 := hn3 X hX
    rw [Real.dist_eq] at h3
    have h4 : blowup w z (R n) X ≤ (L + ε / (2 * T)) * T := by
      simp only [blowup]
      rw [div_le_iff₀ (hR n)]
      nlinarith
    have e : (L + ε / (2 * T)) * T = L * T + ε / 2 := by field_simp
    linarith [(abs_lt.mp h3).1, (abs_lt.mp h3).2]
  obtain ⟨X₀, hX₀, hmax⟩ := (isCompact_closedBall (0:E) T).exists_isMaxOn
    ⟨0, mem_closedBall_self hT.le⟩ hVc.continuousOn
  refine ⟨hupper, X₀, hX₀, le_antisymm (hupper X₀ hX₀) ?_⟩
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨n, hn1, hn3⟩ :=
    ((hevle ρ hρ).and (Metric.tendstoUniformlyOn_iff.mp (hconv T hT) ε hε)).exists
  obtain ⟨Y, hY, hYeq⟩ := (hspec n hn1).2
  have hXY : R n • ((R n)⁻¹ • (Y - z)) + z = Y := by
    rw [smul_smul, mul_inv_cancel₀ (hR n).ne', one_smul, sub_add_cancel]
  have hX : (R n)⁻¹ • (Y - z) ∈ closedBall (0:E) T := by
    rw [mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_inv,
      abs_of_pos (hR n), inv_mul_le_iff₀ (hR n), ← dist_eq_norm]
    exact mem_closedBall.mp hY
  have h1 : L * T ≤ blowup w z (R n) ((R n)⁻¹ • (Y - z)) := by
    simp only [blowup]
    rw [hXY, hYeq, le_div_iff₀ (hR n)]
    have := hlow (R n * T) (mul_pos (hR n) hT) hn1
    linarith
  have h2 := hn3 _ hX
  rw [Real.dist_eq] at h2
  have h3 : V ((R n)⁻¹ • (Y - z)) ≤ V X₀ := hmax hX
  linarith [(abs_lt.mp h2).1, (abs_lt.mp h2).2]


/-- **Prop 2.3 (affine blow-ups at a fixed center).** Along every sequence of scales `R i ↓ 0`, a
subsequence of the blow-ups of an infinity-harmonic function converges uniformly on the unit ball
to a linear function. -/
theorem IsIH.blowup_linear {Ω : Set E} (hΩ : IsOpen Ω) {w : E → ℝ} (hw : IsIH Ω w)
    {z : E} (hz : z ∈ Ω) {R : ℕ → ℝ} (hR : ∀ i, 0 < R i) (hR0 : Tendsto R atTop (𝓝 0)) :
    ∃ (φ : ℕ → ℕ) (P : E), StrictMono φ ∧ ∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop,
      ∀ X ∈ ball (0:E) 1, |w (z + R (φ i) • X) - w z - R (φ i) * inner ℝ P X| ≤ ε * R (φ i) := by
  obtain ⟨ε₀, hε₀, hball⟩ := Metric.isOpen_iff.mp hΩ z hz
  obtain ⟨ρ, hρdef⟩ : ∃ ρ : ℝ, ρ = ε₀ / 4 := ⟨_, rfl⟩
  have hρ : 0 < ρ := by rw [hρdef]; positivity
  have hB3 : closedBall z (3 * ρ) ⊆ Ω :=
    (closedBall_subset_ball (by rw [hρdef]; linarith)).trans hball
  have hB2 : closedBall z (2 * ρ) ⊆ Ω :=
    (closedBall_subset_closedBall (by linarith)).trans hB3
  -- a bound and a Lipschitz constant near `z`
  obtain ⟨M₀, hM₀⟩ :=
    (isCompact_closedBall z (3 * ρ)).exists_bound_of_continuousOn (hw.1.mono hB3)
  have hM₀0 : 0 ≤ M₀ := le_trans (norm_nonneg _) (hM₀ z (mem_closedBall_self (by linarith)))
  obtain ⟨Lip, hLipdef⟩ : ∃ Lip : ℝ, Lip = 2 * M₀ / ρ := ⟨_, rfl⟩
  have hLip0 : 0 ≤ Lip := by rw [hLipdef]; positivity
  have hLip : ∀ Y ∈ closedBall z (2 * ρ), ∀ Y' ∈ closedBall z (2 * ρ),
      |w Y' - w Y| ≤ Lip * ‖Y' - Y‖ := by
    refine lipschitz_of_local_on_convex (convex_closedBall z (2 * ρ)) hρ ?_
    intro Y hY Y' hY' hYY'
    have hsub : closedBall Y ρ ⊆ closedBall z (3 * ρ) := by
      intro X hX
      rw [mem_closedBall] at hX hY ⊢
      linarith [dist_triangle X Y z]
    have hosc : ∀ X ∈ closedBall Y ρ, |w X - w Y| ≤ 2 * M₀ := by
      intro X hX
      have h1 := hM₀ X (hsub hX)
      have h2 := hM₀ Y (hsub (mem_closedBall_self hρ.le))
      rw [Real.norm_eq_abs] at h1 h2
      calc |w X - w Y| ≤ |w X| + |w Y| := abs_sub _ _
        _ ≤ 2 * M₀ := by linarith
    have := hw.abs_sub_le_of_osc hρ (hsub.trans hB3) hosc Y'
      (by rw [mem_closedBall, dist_eq_norm]; exact hYY')
    rw [hLipdef]; exact this
  -- slopes at `z`
  have hwneg : IsIH Ω (fun y => -w y) := ⟨hw.1.neg, hw.2.2, by simpa using hw.2.1⟩
  have h2ρ : (0:ℝ) < 2 * ρ := by linarith
  obtain ⟨Lp, -, hLplow, hLpupp⟩ := slope_limit hw.1 hw.2.1 h2ρ hB2
  obtain ⟨Lm, -, hLmlow, hLmupp⟩ := slope_limit hwneg.1 hwneg.2.1 h2ρ hB2
  -- Lipschitz bound for the blow-ups, and global extensions
  have hBlip : ∀ n, ∀ X ∈ closedBall (0:E) (2 * ρ / R n), ∀ X' ∈ closedBall (0:E) (2 * ρ / R n),
      dist (blowup w z (R n) X) (blowup w z (R n) X') ≤ Lip * dist X X' := by
    intro n X hX X' hX'
    have hmem : ∀ X ∈ closedBall (0:E) (2 * ρ / R n), R n • X + z ∈ closedBall z (2 * ρ) := by
      intro X hX
      rw [mem_closedBall, dist_eq_norm, add_sub_cancel_right, norm_smul, Real.norm_eq_abs,
        abs_of_pos (hR n)]
      rw [mem_closedBall, dist_zero_right, le_div_iff₀ (hR n)] at hX
      linarith
    have h := hLip _ (hmem X' hX') _ (hmem X hX)
    rw [Real.dist_eq, dist_eq_norm]
    simp only [blowup]
    rw [div_sub_div_same, abs_div, abs_of_pos (hR n), div_le_iff₀ (hR n)]
    have e1 : w (R n • X + z) - w z - (w (R n • X' + z) - w z) =
        w (R n • X + z) - w (R n • X' + z) := by ring
    have e2 : R n • X + z - (R n • X' + z) = R n • (X - X') := by
      rw [smul_sub]; abel
    rw [e1]
    rw [e2, norm_smul, Real.norm_eq_abs, abs_of_pos (hR n)] at h
    linarith
  have hext : ∀ n, ∃ g : E → ℝ, LipschitzWith (Real.toNNReal Lip) g ∧
      EqOn (blowup w z (R n)) g (closedBall 0 (2 * ρ / R n)) := by
    intro n
    apply LipschitzOnWith.extend_real
    refine LipschitzOnWith.of_dist_le_mul fun X hX X' hX' => ?_
    rw [Real.coe_toNNReal _ hLip0]
    exact hBlip n X hX X' hX'
  choose G hGlip hGeq using hext
  have hG0 : ∀ n, G n 0 = 0 := by
    intro n
    rw [← hGeq n (mem_closedBall_self (by have := hR n; positivity))]
    simp [blowup]
  -- Arzelà–Ascoli
  obtain ⟨V, hVc, φ, hφ, hlim⟩ := Submission.Lib.IHarmAscoli.exists_locally_uniform_subsequence G
    (fun n => (hGlip n).continuous)
    ((LipschitzWith.uniformEquicontinuous G _ hGlip).equicontinuous)
    (fun X => ⟨Lip * ‖X‖, fun n => by
      have := (hGlip n).dist_le_mul X 0
      rw [hG0, Real.dist_eq, sub_zero, dist_zero_right, Real.coe_toNNReal _ hLip0] at this
      exact this⟩)
  have hRφ : Tendsto (fun n => R (φ n)) atTop (𝓝 0) := hR0.comp hφ.tendsto_atTop
  have hsmall : ∀ C : ℝ, ∀ᶠ n in atTop, R (φ n) * C ≤ 2 * ρ := by
    intro C
    have : Tendsto (fun n => R (φ n) * C) atTop (𝓝 0) := by simpa using hRφ.mul_const C
    exact this.eventually (Iic_mem_nhds h2ρ)
  have hnorm_le : ∀ q : E, ∀ T : ℝ, ∀ X ∈ closedBall q T, ‖X‖ ≤ ‖q‖ + T := by
    intro q T X hX
    rw [mem_closedBall, dist_eq_norm] at hX
    calc ‖X‖ = ‖(X - q) + q‖ := by rw [sub_add_cancel]
      _ ≤ ‖X - q‖ + ‖q‖ := norm_add_le _ _
      _ ≤ ‖q‖ + T := by linarith
  have hconvK : ∀ q : E, ∀ T : ℝ, 0 < T →
      TendstoUniformlyOn (fun n => blowup w z (R (φ n))) V atTop (closedBall q T) := by
    intro q T hT
    have h1 : TendstoUniformlyOn (fun n => G (φ n)) V atTop (closedBall q T) :=
      (tendstoLocallyUniformly_iff_forall_isCompact.mp hlim) _ (isCompact_closedBall q T)
    refine h1.congr ?_
    filter_upwards [hsmall (‖q‖ + T)] with n hn
    intro X hX
    symm
    apply hGeq
    rw [mem_closedBall, dist_zero_right, le_div_iff₀ (hR (φ n))]
    have := hnorm_le q T X hX
    nlinarith [hR (φ n)]
  have hdom : ∀ q : E, ∀ T : ℝ, ∀ᶠ n in atTop,
      closedBall q T ⊆ {X | R (φ n) • X + z ∈ Ω} := by
    intro q T
    filter_upwards [hsmall (‖q‖ + T)] with n hn
    intro X hX
    apply hB2
    rw [mem_closedBall, dist_eq_norm, add_sub_cancel_right, norm_smul, Real.norm_eq_abs,
      abs_of_pos (hR (φ n))]
    have := hnorm_le q T X hX
    nlinarith [hR (φ n)]
  -- the cone properties of the limit
  have hcone : ∀ q : E, ∀ T : ℝ, 0 < T → ∀ M : ℝ, (∀ Y ∈ closedBall q T, V Y - V q ≤ M) →
      ∀ Y ∈ closedBall q T, V Y - V q ≤ M / T * ‖Y - q‖ :=
    fun q T hT M hM => cone_of_limit (fun n => (isIH_blowup hw z (hR (φ n))).1)
      (fun n => (isIH_blowup hw z (hR (φ n))).2.1) hT (hdom q T) (hconvK q T hT) hM
  have hcone' : ∀ q : E, ∀ T : ℝ, 0 < T → ∀ M : ℝ, (∀ Y ∈ closedBall q T, V q - V Y ≤ M) →
      ∀ Y ∈ closedBall q T, V q - V Y ≤ M / T * ‖Y - q‖ := by
    intro q T hT M hM
    have := cone_of_limit (g := fun n X => -blowup w z (R (φ n)) X) (V := fun X => -V X)
      (fun n => (isIH_blowup hw z (hR (φ n))).1.neg)
      (fun n => (isIH_blowup hw z (hR (φ n))).2.2) hT (hdom q T) ((hconvK q T hT).neg)
      (M := M) (fun Y hY => by have := hM Y hY; linarith)
    intro Y hY
    have := this Y hY
    linarith
  -- the growth of the limit
  have hgrowp := growth_of_limit (w := w) (z := z) h2ρ (hw.1.mono hB2) hLplow hLpupp
    (R := fun n => R (φ n)) (fun n => hR _) hRφ hVc (fun T hT => hconvK 0 T hT)
  have hgrowm := growth_of_limit (w := fun y => -w y) (z := z) h2ρ (hwneg.1.mono hB2)
    hLmlow hLmupp (R := fun n => R (φ n)) (fun n => hR _) hRφ hVc.neg (fun T hT => by
      have := (hconvK 0 T hT).neg
      have e : (fun n => blowup (fun y => -w y) z (R (φ n))) =
          fun n X => -blowup w z (R (φ n)) X := by
        funext n X; exact blowup_neg w z _ X
      rw [e]; exact this)
  have hmin : ∀ T : ℝ, 0 < T → (∀ X ∈ closedBall (0:E) T, -(Lm * T) ≤ V X) ∧
      ∃ X ∈ closedBall (0:E) T, V X = -(Lm * T) := by
    intro T hT
    obtain ⟨h1, X, hX, hXeq⟩ := hgrowm T hT
    refine ⟨fun Y hY => ?_, X, hX, ?_⟩
    · have h2 : -V Y ≤ Lm * T := h1 Y hY
      linarith
    · have h2 : -V X = Lm * T := hXeq
      linarith
  obtain ⟨P, hP⟩ := linear_of_cone_growth hcone hcone' hgrowp hmin
  refine ⟨φ, P, hφ, fun ε hε => ?_⟩
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp (hconvK 0 1 one_pos) ε hε] with n hn
  intro X hX
  have h2 := hn X (ball_subset_closedBall hX)
  rw [Real.dist_eq, hP] at h2
  have hRn := hR (φ n)
  have e : w (z + R (φ n) • X) - w z - R (φ n) * inner ℝ P X =
      -(R (φ n) * (inner ℝ P X - blowup w z (R (φ n)) X)) := by
    simp only [blowup]
    rw [add_comm z]
    field_simp
    ring
  rw [e, abs_neg, abs_mul, abs_of_pos hRn]
  calc R (φ n) * |inner ℝ P X - blowup w z (R (φ n)) X| ≤ R (φ n) * ε :=
        mul_le_mul_of_nonneg_left h2.le hRn.le
    _ = ε * R (φ n) := mul_comm _ _

end Submission.Obl.iharm_lift_cone_blowup
