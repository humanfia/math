import Submission.Obl.br3_projective_slice_estimate.Phase
import Submission.Obl.br3_projective_slice_estimate.AmplitudeBounds

noncomputable section

open MeasureTheory Set Metric Filter
open scoped ContDiff Topology

namespace Submission.Obl.br3_projective_slice_estimate

/-- Embed the input plane as the zero-height plane. -/
def planeEmb (v : E2) : E3 := WithLp.toLp 2 ![v 0, v 1, 0]

/-- Join transverse coordinates to a height. -/
def join (t : ℝ) (x : E2) : E3 := WithLp.toLp 2 ![x 0, x 1, t]

/-- Forget the height coordinate. -/
def transverse (z : E3) : E2 := WithLp.toLp 2 ![z 0, z 1]

lemma contDiff_planeEmb : ContDiff ℝ ∞ planeEmb := by
  apply (contDiff_piLp 2).mpr
  intro i
  fin_cases i
  · change ContDiff ℝ ∞ (fun x : E2 => x 0)
    exact contDiff_piLp_apply 2
  · change ContDiff ℝ ∞ (fun x : E2 => x 1)
    exact contDiff_piLp_apply 2
  · change ContDiff ℝ ∞ (fun _ : E2 => (0 : ℝ))
    exact contDiff_const

lemma contDiff_join : ContDiff ℝ ∞ (fun q : Output => join q.1 q.2) := by
  apply (contDiff_piLp 2).mpr
  intro i
  fin_cases i
  · change ContDiff ℝ ∞ (fun q : Output => q.2 0)
    exact (contDiff_piLp_apply 2).comp contDiff_snd
  · change ContDiff ℝ ∞ (fun q : Output => q.2 1)
    exact (contDiff_piLp_apply 2).comp contDiff_snd
  · change ContDiff ℝ ∞ (fun q : Output => q.1)
    exact contDiff_fst

lemma norm_join_sq (t : ℝ) (x : E2) : ‖join t x‖ ^ 2 = ‖x‖ ^ 2 + t ^ 2 := by
  simp [join, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three, Fin.sum_univ_two]

lemma join_transverse (z : E3) : join (z 2) (transverse z) = z := by
  ext i
  fin_cases i <;> simp [join, transverse]

lemma norm_transverse_le (z : E3) : ‖transverse z‖ ≤ ‖z‖ := by
  have h := norm_join_sq (z 2) (transverse z)
  rw [join_transverse] at h
  nlinarith [norm_nonneg z, norm_nonneg (transverse z), sq_nonneg (z 2)]

/-- A broad cutoff used only to smooth the reciprocal away from the chart. -/
def broadHeightBump : ContDiffBump (1 / 2 : ℝ) := ⟨1 / 2, 33 / 64, by norm_num, by norm_num⟩

def safeHeight (c : ℝ) : ℝ :=
  broadHeightBump c * reciprocalHeight c + (1 - broadHeightBump c) * (1 / 4)

lemma contDiff_safeHeight : ContDiff ℝ ∞ safeHeight := by
  unfold safeHeight reciprocalHeight
  exact (broadHeightBump.contDiff.mul
    (contDiff_const.add (contDiff_const.mul contDiff_id))).add
      ((contDiff_const.sub broadHeightBump.contDiff).mul contDiff_const)

lemma safeHeight_pos (c : ℝ) : 0 < safeHeight c := by
  by_cases h : broadHeightBump c = 0
  · simp [safeHeight, h]
  · have hm : dist c (1 / 2 : ℝ) < 33 / 64 := by
      change c ∈ ball (1 / 2 : ℝ) broadHeightBump.rOut
      rw [← broadHeightBump.support_eq]
      exact h
    have hc : 0 < reciprocalHeight c := by
      rw [Real.dist_eq] at hm
      have := (abs_lt.mp hm).1
      dsimp [reciprocalHeight]
      linarith
    have hb : 0 < broadHeightBump c := lt_of_le_of_ne broadHeightBump.nonneg (Ne.symm h)
    have hcomp : 0 ≤ (1 - broadHeightBump c) * (1 / 4 : ℝ) := by
      exact mul_nonneg (sub_nonneg.mpr broadHeightBump.le_one) (by norm_num)
    exact add_pos_of_pos_of_nonneg (mul_pos hb hc) hcomp

lemma safeHeight_eq {c : ℝ} (hc : c ∈ Icc (0 : ℝ) 1) :
    safeHeight c = reciprocalHeight c := by
  have hb : broadHeightBump c = 1 := broadHeightBump.one_of_mem_closedBall (by
    change dist c (1 / 2 : ℝ) ≤ 1 / 2
    rw [Real.dist_eq, abs_le]
    constructor <;> linarith [hc.1, hc.2])
  simp [safeHeight, hb]

/-- A globally smooth inverse agreeing with the reciprocal-height chart on [0,1]. -/
def safeInverseHeight (c : ℝ) : ℝ := (safeHeight c)⁻¹

lemma contDiff_safeInverseHeight : ContDiff ℝ ∞ safeInverseHeight :=
  contDiff_safeHeight.inv (fun c => (safeHeight_pos c).ne')

lemma safeInverseHeight_eq {c : ℝ} (hc : c ∈ Icc (0 : ℝ) 1) :
    safeInverseHeight c = (reciprocalHeight c)⁻¹ := by
  rw [safeInverseHeight, safeHeight_eq hc]

/-- The smooth inverse projective map. -/
def physicalPoint (q : Output) : E3 :=
  join (safeInverseHeight q.1) ((8 * safeInverseHeight q.1) • q.2)

lemma contDiff_physicalPoint : ContDiff ℝ ∞ physicalPoint :=
  contDiff_join.comp ((contDiff_safeInverseHeight.comp contDiff_fst).prodMk
    ((contDiff_const.mul (contDiff_safeInverseHeight.comp contDiff_fst)).smul contDiff_snd))

/-- The physical displacement appearing in the pulled-back amplitude. -/
def amplitudeArgument (q : Parameters) : E3 :=
  physicalPoint (q.1, q.2.1) - planeEmb q.2.2

lemma contDiff_amplitudeArgument : ContDiff ℝ ∞ amplitudeArgument :=
  (contDiff_physicalPoint.comp (contDiff_fst.prodMk contDiff_snd.fst)).sub
    (contDiff_planeEmb.comp contDiff_snd.snd)

/-- The interval cutoff equals one on the chart of heights [1/8,2]. -/
def heightBump : ContDiffBump (1 / 2 : ℝ) := ⟨15 / 32, 1 / 2, by norm_num, by norm_num⟩

def outputBump : ContDiffBump (0 : E2) := ⟨5, 6, by norm_num, by norm_num⟩

def inputBump : ContDiffBump (0 : E2) := ⟨3, 4, by norm_num, by norm_num⟩

def amplitudeCutoff (q : Parameters) : ℂ :=
  ((heightBump q.1 * outputBump q.2.1 * inputBump q.2.2 : ℝ) : ℂ)

lemma contDiff_amplitudeCutoff : ContDiff ℝ ∞ amplitudeCutoff :=
  Complex.ofRealCLM.contDiff.comp
    (((heightBump.contDiff.comp contDiff_fst).mul
      (outputBump.contDiff.comp contDiff_snd.fst)).mul
        (inputBump.contDiff.comp contDiff_snd.snd))

lemma amplitudeCutoff_support {q : Parameters} (hq : amplitudeCutoff q ≠ 0) :
    q.1 ∈ Icc (0 : ℝ) 1 ∧ q.2.1 ∈ closedBall (0 : E2) 6 ∧
      q.2.2 ∈ closedBall (0 : E2) 4 := by
  have h : heightBump q.1 ≠ 0 ∧ outputBump q.2.1 ≠ 0 ∧ inputBump q.2.2 ≠ 0 := by
    simpa [amplitudeCutoff, mul_ne_zero_iff, and_assoc] using hq
  have hc : dist q.1 (1 / 2 : ℝ) < 1 / 2 := by
    change q.1 ∈ ball (1 / 2 : ℝ) heightBump.rOut
    rw [← heightBump.support_eq]
    exact h.1
  have hx : dist q.2.1 (0 : E2) < 6 := by
    change q.2.1 ∈ ball (0 : E2) outputBump.rOut
    rw [← outputBump.support_eq]
    exact h.2.1
  have hv : dist q.2.2 (0 : E2) < 4 := by
    change q.2.2 ∈ ball (0 : E2) inputBump.rOut
    rw [← inputBump.support_eq]
    exact h.2.2
  rw [Real.dist_eq, abs_lt] at hc
  exact ⟨⟨by linarith [hc.1], by linarith [hc.2]⟩, hx.le, hv.le⟩

lemma hasCompactSupport_amplitudeCutoff : HasCompactSupport amplitudeCutoff := by
  apply (isCompact_Icc.prod ((isCompact_closedBall (0 : E2) 6).prod
    (isCompact_closedBall (0 : E2) 4))).of_isClosed_subset (isClosed_tsupport _)
  exact closure_minimal (fun q hq => amplitudeCutoff_support hq)
    (isClosed_Icc.prod (isClosed_closedBall.prod isClosed_closedBall))

/-- The admissible transformed amplitude. -/
def pulledAmplitude (a : E3 → ℂ) (q : Parameters) : ℂ :=
  amplitudeCutoff q * a (amplitudeArgument q)

lemma contDiff_pulledAmplitude {a : E3 → ℂ} (ha : ContDiff ℝ ∞ a) :
    ContDiff ℝ ∞ (pulledAmplitude a) :=
  contDiff_amplitudeCutoff.mul (ha.comp contDiff_amplitudeArgument)

lemma support_pulledAmplitude (a : E3 → ℂ) {q : Parameters}
    (hq : pulledAmplitude a q ≠ 0) :
    q.1 ∈ Icc (0 : ℝ) 1 ∧ q.2.1 ∈ closedBall (0 : E2) 6 ∧
      q.2.2 ∈ closedBall (0 : E2) 4 :=
  amplitudeCutoff_support (mul_ne_zero_iff.mp hq).1

lemma bounds_pulledAmplitude (M : ℕ → ℝ) :
    ∃ Mb : ℕ → ℝ, ∀ a : E3 → ℂ, ContDiff ℝ ∞ a →
      (∀ k z, ‖iteratedFDeriv ℝ k a z‖ ≤ M k) →
      ∀ k q, ‖iteratedFDeriv ℝ k (pulledAmplitude a) q‖ ≤ Mb k :=
  uniform_compact_pullback contDiff_amplitudeCutoff hasCompactSupport_amplitudeCutoff
    contDiff_amplitudeArgument M

/-- The reciprocal chart maps the useful height range to this interior interval. -/
def chartInterval : Set ℝ := Icc (1 / 32 : ℝ) (31 / 32)

def chartCore : Set Output := chartInterval ×ˢ closedBall (0 : E2) 5

lemma chartInterval_subset : chartInterval ⊆ Icc (0 : ℝ) 1 := by
  intro c hc
  exact ⟨by linarith [hc.1], by linarith [hc.2]⟩

lemma amplitudeCutoff_eq_one {q : Parameters} (hc : q.1 ∈ chartInterval)
    (hx : ‖q.2.1‖ ≤ 5) (hv : ‖q.2.2‖ ≤ 3) : amplitudeCutoff q = 1 := by
  have hh : heightBump q.1 = 1 := heightBump.one_of_mem_closedBall (by
    change dist q.1 (1 / 2 : ℝ) ≤ 15 / 32
    rw [Real.dist_eq, abs_le]
    constructor <;> linarith [hc.1, hc.2])
  have hxx : outputBump q.2.1 = 1 := outputBump.one_of_mem_closedBall (by
    simpa [mem_closedBall, dist_zero_right, outputBump] using hx)
  have hvv : inputBump q.2.2 = 1 := inputBump.one_of_mem_closedBall (by
    simpa [mem_closedBall, dist_zero_right, inputBump] using hv)
  simp [amplitudeCutoff, hh, hxx, hvv]

lemma scaled_displacement {c : ℝ} (hc : c ∈ Icc (0 : ℝ) 1) (x v : E2) :
    reciprocalHeight c • (physicalPoint (c, x) - planeEmb v) =
      join 1 ((8 : ℝ) • x - reciprocalHeight c • v) := by
  have hs : reciprocalHeight c ≠ 0 := (reciprocalHeight_pos hc).ne'
  ext i
  fin_cases i <;>
    simp [physicalPoint, safeInverseHeight_eq hc, planeEmb, join, smul_sub, hs,
      mul_assoc, mul_left_comm, mul_comm, PiLp.smul_apply]

lemma transverse_join (t : ℝ) (x : E2) : transverse (join t x) = x := by
  ext i
  fin_cases i <;> simp [transverse, join]

lemma transverse_smul (r : ℝ) (z : E3) : transverse (r • z) = r • transverse z := by
  ext i
  fin_cases i <;> simp [transverse]

lemma projective_phase_eq_distance {h : E2 → ℝ}
    (hh : ∀ q : E2, ‖q‖ ≤ (200 : ℝ) → h q = Real.sqrt (1 + ‖q‖ ^ 2))
    {c : ℝ} (hc : c ∈ Icc (0 : ℝ) 1) (x v : E2)
    (hw : ‖physicalPoint (c, x) - planeEmb v‖ ≤ 2) :
    projectivePhase h c x v = 2 * Real.pi * ‖physicalPoint (c, x) - planeEmb v‖ := by
  let w := physicalPoint (c, x) - planeEmb v
  let r := (8 : ℝ) • x - reciprocalHeight c • v
  have hs := reciprocalHeight_pos hc
  have hsbound : reciprocalHeight c ≤ 33 / 4 := by
    dsimp [reciprocalHeight]
    linarith [hc.2]
  have he : reciprocalHeight c • w = join 1 r := scaled_displacement hc x v
  have hr : ‖r‖ ≤ 200 := by
    have ht := congrArg transverse he
    rw [transverse_smul, transverse_join] at ht
    rw [← ht, norm_smul, Real.norm_of_nonneg hs.le]
    have htbound : ‖transverse w‖ ≤ 2 := (norm_transverse_le w).trans hw
    nlinarith [norm_nonneg (transverse w)]
  have hn : Real.sqrt (1 + ‖r‖ ^ 2) = reciprocalHeight c * ‖w‖ := by
    have hz := norm_join_sq (1 : ℝ) r
    rw [← he, norm_smul, Real.norm_of_nonneg hs.le] at hz
    have hnonneg : 0 ≤ reciprocalHeight c * ‖w‖ := mul_nonneg hs.le (norm_nonneg _)
    rw [← Real.sqrt_sq hnonneg]
    congr 1
    nlinarith
  dsimp [projectivePhase]
  rw [hh _ hr, hn]
  change 2 * Real.pi / reciprocalHeight c * (reciprocalHeight c * ‖w‖) = _
  field_simp
  rfl

/-- The original planar-input integral. -/
def sliceOperator (lam : ℝ) (a : E3 → ℂ) (g : E2 → ℂ) (z : E3) : ℂ :=
  ∫ v, Complex.exp (2 * Real.pi * Complex.I * ((lam * ‖z - planeEmb v‖ : ℝ) : ℂ)) *
    a (z - planeEmb v) * g v

/-- The integral to which the oscillatory estimate applies. -/
def chartOperator (h : E2 → ℝ) (lam : ℝ) (a : E3 → ℂ) (g : E2 → ℂ)
    (q : Output) : ℂ :=
  ∫ v, Complex.exp (Complex.I * ((lam * projectivePhase h q.1 q.2 v : ℝ) : ℂ)) *
    pulledAmplitude a (q.1, q.2, v) * g v

lemma chartOperator_eq_slice {h : E2 → ℝ}
    (hh : ∀ q : E2, ‖q‖ ≤ (200 : ℝ) → h q = Real.sqrt (1 + ‖q‖ ^ 2))
    {a : E3 → ℂ}
    (ha : tsupport a ⊆ {z : E3 | 1 / 2 ≤ ‖z‖ ∧ ‖z‖ ≤ 2 ∧ (1 / 8 : ℝ) ≤ z 2})
    {g : E2 → ℂ} (hg : ∀ v : E2, (3 : ℝ) < ‖v‖ → g v = 0)
    (lam : ℝ) {q : Output} (hq : q ∈ chartCore) :
    chartOperator h lam a g q = sliceOperator lam a g (physicalPoint q) := by
  apply integral_congr_ae
  filter_upwards [] with v
  by_cases hgv : g v = 0
  · simp only [hgv, mul_zero]
  have hv : ‖v‖ ≤ 3 := le_of_not_gt fun h => hgv (hg v h)
  have hc := chartInterval_subset hq.1
  have hx : ‖q.2‖ ≤ 5 := by simpa [mem_closedBall, dist_zero_right] using hq.2
  have hcut : amplitudeCutoff (q.1, q.2, v) = 1 := amplitudeCutoff_eq_one hq.1 hx hv
  dsimp only [pulledAmplitude, amplitudeArgument]
  rw [hcut, one_mul]
  by_cases hav : a (physicalPoint q - planeEmb v) = 0
  · simp only [hav, mul_zero, zero_mul]
  have hw := (ha (subset_tsupport a hav)).2.1
  rw [projective_phase_eq_distance hh hc q.2 v hw]
  congr 2
  push_cast
  ring

/-- The unmodified reciprocal chart, used in the measure substitution. -/
def rawPhysicalPoint (c : ℝ) (x : E2) : E3 :=
  join ((reciprocalHeight c)⁻¹) ((8 * (reciprocalHeight c)⁻¹) • x)

lemma physicalPoint_eq_raw {c : ℝ} (hc : c ∈ Icc (0 : ℝ) 1) (x : E2) :
    physicalPoint (c, x) = rawPhysicalPoint c x := by
  simp only [physicalPoint, rawPhysicalPoint, safeInverseHeight_eq hc]

lemma rawPhysicalPoint_height (c : ℝ) (x : E2) :
    rawPhysicalPoint c x 2 = (reciprocalHeight c)⁻¹ := by
  simp [rawPhysicalPoint, join]

/-- Kernel support and input support force the chart coordinates into the unit cutoffs. -/
lemma shell_support_chart {a : E3 → ℂ}
    (ha : tsupport a ⊆ {z : E3 | 1 / 2 ≤ ‖z‖ ∧ ‖z‖ ≤ 2 ∧ (1 / 8 : ℝ) ≤ z 2})
    {c : ℝ} (hs : 0 < reciprocalHeight c) {x v : E2} (hv : ‖v‖ ≤ 3)
    (hav : a (rawPhysicalPoint c x - planeEmb v) ≠ 0) :
    c ∈ chartInterval ∧ ‖x‖ ≤ 5 := by
  let w := rawPhysicalPoint c x - planeEmb v
  have hw := ha (subset_tsupport a hav)
  have hw2 : w 2 = (reciprocalHeight c)⁻¹ := by
    simp [w, rawPhysicalPoint, join, planeEmb]
  have htlo : (1 / 8 : ℝ) ≤ (reciprocalHeight c)⁻¹ := by
    rw [← hw2]
    exact hw.2.2
  have hthi : (reciprocalHeight c)⁻¹ ≤ 2 := by
    calc
      (reciprocalHeight c)⁻¹ = |w 2| := by
        rw [hw2, abs_of_pos (inv_pos.mpr hs)]
      _ ≤ ‖w‖ := by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le w 2
      _ ≤ 2 := hw.2.1
  have hid : reciprocalHeight c * (reciprocalHeight c)⁻¹ = 1 := mul_inv_cancel₀ hs.ne'
  have hsc_lo : (1 / 2 : ℝ) ≤ reciprocalHeight c := by
    nlinarith [mul_le_mul_of_nonneg_left hthi hs.le]
  have hsc_hi : reciprocalHeight c ≤ 8 := by
    nlinarith [mul_le_mul_of_nonneg_left htlo hs.le]
  have hc : c ∈ chartInterval := by
    dsimp [chartInterval, reciprocalHeight] at *
    constructor <;> linarith
  refine ⟨hc, ?_⟩
  have he : (8 * (reciprocalHeight c)⁻¹) • x = transverse w + v := by
    ext i
    fin_cases i <;> simp [transverse, w, rawPhysicalPoint, planeEmb, join]
  have hn : (8 * (reciprocalHeight c)⁻¹) * ‖x‖ ≤ 5 := by
    rw [← Real.norm_of_nonneg (show 0 ≤ 8 * (reciprocalHeight c)⁻¹ by positivity), ← norm_smul,
      he]
    calc
      ‖transverse w + v‖ ≤ ‖transverse w‖ + ‖v‖ := norm_add_le _ _
      _ ≤ ‖w‖ + ‖v‖ := add_le_add (norm_transverse_le w) le_rfl
      _ ≤ 5 := by linarith [hw.2.1]
  nlinarith [norm_nonneg x]

/-- The compact cutoffs leave every contributing input unchanged. -/
lemma pulledAmplitude_eq_raw {a : E3 → ℂ}
    (ha : tsupport a ⊆ {z : E3 | 1 / 2 ≤ ‖z‖ ∧ ‖z‖ ≤ 2 ∧ (1 / 8 : ℝ) ≤ z 2})
    {c : ℝ} (hs : 0 < reciprocalHeight c) {x v : E2} (hv : ‖v‖ ≤ 3) :
    pulledAmplitude a (c, x, v) = a (rawPhysicalPoint c x - planeEmb v) := by
  by_cases hc : c ∈ Icc (0 : ℝ) 1
  · unfold pulledAmplitude amplitudeArgument
    dsimp only
    rw [physicalPoint_eq_raw hc]
    by_cases hav : a (rawPhysicalPoint c x - planeEmb v) = 0
    · simp only [hav, mul_zero]
    · obtain ⟨hcc, hxx⟩ := shell_support_chart ha hs hv hav
      rw [amplitudeCutoff_eq_one (q := (c, x, v)) hcc hxx hv, one_mul]
  · have hcut : heightBump c = 0 := by
      by_contra hb
      have hb' : c ∈ ball (1 / 2 : ℝ) heightBump.rOut := by
        rw [← heightBump.support_eq]
        exact hb
      change dist c (1 / 2 : ℝ) < 1 / 2 at hb'
      rw [Real.dist_eq, abs_lt] at hb'
      exact hc ⟨by linarith [hb'.1], by linarith [hb'.2]⟩
    have hav : a (rawPhysicalPoint c x - planeEmb v) = 0 := by
      by_contra h
      exact hc (chartInterval_subset (shell_support_chart ha hs hv h).1)
    simp [pulledAmplitude, amplitudeCutoff, hcut, hav]

lemma chartOperator_eq_slice_positive {h : E2 → ℝ}
    (hh : ∀ q : E2, ‖q‖ ≤ (200 : ℝ) → h q = Real.sqrt (1 + ‖q‖ ^ 2))
    {a : E3 → ℂ}
    (ha : tsupport a ⊆ {z : E3 | 1 / 2 ≤ ‖z‖ ∧ ‖z‖ ≤ 2 ∧ (1 / 8 : ℝ) ≤ z 2})
    {g : E2 → ℂ} (hg : ∀ v : E2, (3 : ℝ) < ‖v‖ → g v = 0)
    (lam : ℝ) {c : ℝ} (hs : 0 < reciprocalHeight c) (x : E2) :
    chartOperator h lam a g (c, x) = sliceOperator lam a g (rawPhysicalPoint c x) := by
  apply integral_congr_ae
  filter_upwards [] with v
  by_cases hgv : g v = 0
  · simp only [hgv, mul_zero]
  have hv : ‖v‖ ≤ 3 := le_of_not_gt fun h => hgv (hg v h)
  rw [pulledAmplitude_eq_raw ha hs hv]
  by_cases hav : a (rawPhysicalPoint c x - planeEmb v) = 0
  · simp only [hav, mul_zero, zero_mul]
  have hc := chartInterval_subset (shell_support_chart ha hs hv hav).1
  have hw : ‖physicalPoint (c, x) - planeEmb v‖ ≤ 2 := by
    rw [physicalPoint_eq_raw hc]
    exact (ha (subset_tsupport a hav)).2.1
  rw [projective_phase_eq_distance hh hc x v hw, physicalPoint_eq_raw hc]
  congr 2
  push_cast
  ring

end Submission.Obl.br3_projective_slice_estimate
