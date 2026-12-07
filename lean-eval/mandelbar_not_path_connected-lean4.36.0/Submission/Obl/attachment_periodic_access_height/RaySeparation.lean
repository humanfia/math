import Submission.Port.RealIrreducible
import Submission.Obl.attachment_periodic_access_height.ArgIncrement
import Submission.Obl.attachment_periodic_access_height.BottcherRays

-- v4.36 port: noncomputable section
noncomputable section


/-!
# Two rays landing together separate the filled Julia set

Let `c` be a Mandelbar parameter and let the rays of angles `θ₁ < θ₂ < θ₁ + 1` (in turns) land at
the same point `p`. Close them by an equipotential arc of a large potential `S`: the chain
`ray θ₁ · arc · (ray θ₂)⁻¹` is a closed loop through `p`, and its argument increment `W x`
(`ArgIncrement.lean`) is locally constant off the loop. Points of the sector between `θ₂` and
`θ₁ + 1` escape to infinity along their own rays without meeting the loop, so `W = 0` there.
Points of the sector between `θ₁` and `θ₂` escape without meeting the complementary loop; since
the two loops add up to the whole equipotential, whose increment is `2πi` near the filled Julia
set, `W = 2πi` there. Hence points of the filled Julia set in the closures of the two sectors lie
in different pieces of `K_c \ {p}` (`not_isPreconnected_of_sectors`).
-/

open Complex Set Filter Topology Metric
open scoped Real ComplexConjugate
open LeanEval.ComplexAnalysis

namespace Submission.Obl.attachment_periodic_access_height

/-- The filled Julia set of `f_c`. -/
def filled (c : ℂ) : Set ℂ := {w : ℂ | ∃ M : ℝ, ∀ n : ℕ, ‖(Tantibar c)^[n] w‖ ≤ M}

/-- The point of potential `S` and angle `φ` turns in the Böttcher plane. -/
noncomputable def rpt (S φ : ℝ) : ℂ := exp ((S : ℂ) + 2 * π * φ * I)

/-- The point of potential `u` and angle `φ` turns in the dynamical plane. -/
noncomputable def bpt (c : ℂ) (u φ : ℝ) : ℂ := (bchart c).symm (rpt u φ)

lemma norm_rpt (S φ : ℝ) : ‖rpt S φ‖ = Real.exp S := by
  rw [rpt, Complex.norm_exp]
  simp

lemma rpt_ne_zero (S φ : ℝ) : rpt S φ ≠ 0 := Complex.exp_ne_zero _

lemma rpt_add_int (S φ : ℝ) (n : ℤ) : rpt S (φ + n) = rpt S φ := by
  unfold rpt
  rw [show ((S : ℂ) + 2 * π * ((φ + n : ℝ) : ℂ) * I) = ((S : ℂ) + 2 * π * φ * I) + n * (2 * π * I)
    by push_cast; ring, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

lemma rpt_add_one (S φ : ℝ) : rpt S (φ + 1) = rpt S φ := by
  simpa using rpt_add_int S φ 1

lemma continuous_rpt : Continuous fun q : ℝ × ℝ => rpt q.1 q.2 := by
  unfold rpt
  fun_prop

section bpt

variable {c : ℂ}

lemma green_zero_of_mem (hc : c ∈ Mandelbar) : green c 0 = 0 :=
  (mem_mandelbar_iff_green c).mp hc

lemma rpt_mem_target (hc : c ∈ Mandelbar) {u : ℝ} (hu : 0 < u) (φ : ℝ) :
    rpt u φ ∈ (bchart c).target := by
  rw [bchart_target]
  show Real.exp (green c 0) < ‖rpt u φ‖
  rw [norm_rpt, green_zero_of_mem hc]
  exact Real.exp_lt_exp.mpr hu

lemma bpt_mem_source (hc : c ∈ Mandelbar) {u : ℝ} (hu : 0 < u) (φ : ℝ) :
    bpt c u φ ∈ (bchart c).source :=
  (bchart c).map_target (rpt_mem_target hc hu φ)

lemma bchart_bpt (hc : c ∈ Mandelbar) {u : ℝ} (hu : 0 < u) (φ : ℝ) :
    bchart c (bpt c u φ) = rpt u φ :=
  (bchart c).right_inv (rpt_mem_target hc hu φ)

lemma green_bpt (hc : c ∈ Mandelbar) {u : ℝ} (hu : 0 < u) (φ : ℝ) :
    green c (bpt c u φ) = u := by
  rw [green_eq_log_bchart c _ (bpt_mem_source hc hu φ), bchart_bpt hc hu, norm_rpt,
    Real.log_exp]

lemma mem_filled_iff_green (c w : ℂ) : w ∈ filled c ↔ green c w = 0 :=
  (green_eq_zero_iff c w).symm

lemma bpt_not_mem_filled (hc : c ∈ Mandelbar) {u : ℝ} (hu : 0 < u) (φ : ℝ) :
    bpt c u φ ∉ filled c := by
  rw [mem_filled_iff_green, green_bpt hc hu]
  exact hu.ne'

lemma bpt_add_int (c : ℂ) (u φ : ℝ) (n : ℤ) : bpt c u (φ + n) = bpt c u φ := by
  rw [bpt, rpt_add_int, bpt]

lemma bpt_add_one (c : ℂ) (u φ : ℝ) : bpt c u (φ + 1) = bpt c u φ := by
  rw [bpt, rpt_add_one, bpt]

lemma bpt_inj (hc : c ∈ Mandelbar) {u u' φ φ' : ℝ} (hu : 0 < u) (hu' : 0 < u')
    (h : bpt c u φ = bpt c u' φ') : u = u' ∧ ∃ n : ℤ, φ = φ' + n := by
  have h2 := congrArg (bchart c) h
  rw [bchart_bpt hc hu, bchart_bpt hc hu', rpt, rpt] at h2
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.mp h2
  have hre := congrArg Complex.re hn
  have him := congrArg Complex.im hn
  simp at hre him
  refine ⟨hre, n, ?_⟩
  have hpi : (2 * π : ℝ) ≠ 0 := by positivity
  have : (2 * π) * (φ - (φ' + n)) = 0 := by linarith
  rcases mul_eq_zero.mp this with h0 | h0
  · exact absurd h0 hpi
  · linarith

/-- Distinct angles modulo one give distinct points. -/
lemma bpt_ne_of_frac (hc : c ∈ Mandelbar) {u u' φ φ' : ℝ} (hu : 0 < u) (hu' : 0 < u')
    (h0 : 0 < φ - φ') (h1 : φ - φ' < 1) : bpt c u φ ≠ bpt c u' φ' := by
  intro h
  obtain ⟨-, n, hn⟩ := bpt_inj hc hu hu' h
  have hn0 : (0 : ℝ) < n := by linarith
  have hn1 : (n : ℝ) < 1 := by linarith
  have : (0 : ℤ) < n := by exact_mod_cast hn0
  have : n < (1 : ℤ) := by exact_mod_cast hn1
  omega

lemma continuousOn_bpt (hc : c ∈ Mandelbar) :
    ContinuousOn (fun q : ℝ × ℝ => bpt c q.1 q.2) {q | 0 < q.1} :=
  (bchart c).continuousOn_symm.comp continuous_rpt.continuousOn
    (fun q hq => rpt_mem_target hc hq q.2)

lemma continuous_bpt_angle (hc : c ∈ Mandelbar) {u : ℝ} (hu : 0 < u) :
    Continuous fun φ => bpt c u φ := by
  rw [← continuousOn_univ]
  have h1 : Continuous (fun φ : ℝ => ((u, φ) : ℝ × ℝ)) := continuous_const.prodMk continuous_id
  have h2 : ∀ φ ∈ (univ : Set ℝ), ((u, φ) : ℝ × ℝ) ∈ {q : ℝ × ℝ | 0 < q.1} := fun _ _ => hu
  have h3 := (continuousOn_bpt hc).comp h1.continuousOn h2
  exact h3

lemma continuousOn_bpt_pot (hc : c ∈ Mandelbar) (φ : ℝ) :
    ContinuousOn (fun u => bpt c u φ) (Ioi 0) := by
  have h1 : Continuous (fun u : ℝ => ((u, φ) : ℝ × ℝ)) := continuous_id.prodMk continuous_const
  have h2 : ∀ u ∈ Ioi (0 : ℝ), ((u, φ) : ℝ × ℝ) ∈ {q : ℝ × ℝ | 0 < q.1} := fun _ hu => hu
  have h3 := (continuousOn_bpt hc).comp h1.continuousOn h2
  exact h3

end bpt

/-- Green's function is bounded on bounded sets. -/
lemma exists_green_bound (c : ℂ) (R : ℝ) : ∃ M : ℝ, ∀ z : ℂ, ‖z‖ ≤ R → green c z ≤ M := by
  have hcont : Continuous fun z => green c z := continuous_green_left c
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : ℂ) R).bddAbove_image hcont.continuousOn
  exact ⟨M, fun z hz => hM ⟨z, by rwa [mem_closedBall_zero_iff], rfl⟩⟩

lemma norm_lt_escR_of_mem_filled {c w : ℂ} (hw : w ∈ filled c) : ‖w‖ < escR c := by
  by_contra h
  push Not at h
  have := green_pos_of_escR_le h
  rw [(mem_filled_iff_green c w).mp hw] at this
  exact lt_irrefl _ this

/-- The inverse Böttcher coordinate is close to the identity near infinity. -/
lemma exists_bchart_symm_close {c : ℂ} (hc : c ∈ Mandelbar) {ε : ℝ} (hε : 0 < ε)
    (hε1 : ε ≤ 1) :
    ∃ R : ℝ, ∀ w ∈ (bchart c).target, R ≤ ‖w‖ → ‖(bchart c).symm w - w‖ ≤ ε * ‖w‖ := by
  have hn := (bchart_bottcher hc).2.2.2.2.2
  have hev : ∀ᶠ z in cocompact ℂ, ‖bchart c z / z - 1‖ < ε / 2 := by
    have := hn (Metric.ball_mem_nhds (1 : ℂ) (by linarith : 0 < ε / 2))
    filter_upwards [this] with z hz
    rw [Set.mem_preimage, Metric.mem_ball, dist_eq_norm] at hz
    exact hz
  obtain ⟨K, hK, hKsub⟩ := Filter.mem_cocompact.mp hev
  obtain ⟨R1, hR1⟩ := hK.isBounded.subset_closedBall 0
  obtain ⟨M, hM⟩ := exists_green_bound c R1
  refine ⟨Real.exp M + 1, fun w hw hwR => ?_⟩
  set z := (bchart c).symm w with hzdef
  have hz : z ∈ (bchart c).source := (bchart c).map_target hw
  have hbz : bchart c z = w := (bchart c).right_inv hw
  have hw0 : 0 < ‖w‖ := lt_of_lt_of_le (by positivity) hwR
  have hgz : green c z = Real.log ‖w‖ := by rw [green_eq_log_bchart c z hz, hbz]
  have hzR : R1 < ‖z‖ := by
    by_contra hcon
    push Not at hcon
    have h1 := hM z hcon
    rw [hgz] at h1
    have h2 := Real.exp_le_exp.mpr h1
    rw [Real.exp_log hw0] at h2
    linarith
  have hzK : z ∉ K := by
    intro h
    have := hR1 h
    rw [mem_closedBall_zero_iff] at this
    linarith
  have hclose : ‖bchart c z / z - 1‖ < ε / 2 := hKsub hzK
  rw [hbz] at hclose
  have hz0 : z ≠ 0 := by
    intro h0
    have : green c z = 0 := by rw [h0]; exact green_zero_of_mem hc
    rw [bchart_source] at hz
    have hz' : green c 0 < green c z := hz
    rw [green_zero_of_mem hc, this] at hz'
    exact lt_irrefl _ hz'
  have hzpos : 0 < ‖z‖ := norm_pos_iff.mpr hz0
  have h1 : ‖w - z‖ < ε / 2 * ‖z‖ := by
    have : w - z = z * (w / z - 1) := by field_simp
    rw [this, norm_mul]
    nlinarith
  have h2 : ‖z‖ ≤ 2 * ‖w‖ := by
    have := norm_sub_norm_le z w
    rw [norm_sub_rev] at this
    nlinarith
  rw [norm_sub_rev]
  nlinarith

/-! ### Paths -/

/-- Clamping to `[0, 1]`. -/
noncomputable def clamp01 (t : ℝ) : ℝ := max 0 (min t 1)

lemma continuous_clamp01 : Continuous clamp01 :=
  continuous_const.max (continuous_id.min continuous_const)

lemma clamp01_zero : clamp01 0 = 0 := by simp [clamp01]

lemma clamp01_one : clamp01 1 = 1 := by simp [clamp01]

lemma clamp01_nonneg (t : ℝ) : 0 ≤ clamp01 t := le_max_left _ _

lemma clamp01_le_one (t : ℝ) : clamp01 t ≤ 1 := max_le zero_le_one (min_le_right _ _)

lemma clamp01_mem (t : ℝ) : clamp01 t ∈ Icc (0 : ℝ) 1 := ⟨clamp01_nonneg t, clamp01_le_one t⟩

lemma clamp01_clamp01 (t : ℝ) : clamp01 (clamp01 t) = clamp01 t := by
  unfold clamp01
  rcases le_total t 0 with h | h
  · simp [h]
  · rcases le_total t 1 with h' | h'
    · simp [h, h']
    · simp [h']

lemma clamp01_pos {t : ℝ} (ht : 0 < t) : 0 < clamp01 t :=
  lt_max_of_lt_right (lt_min ht one_pos)

lemma clamp01_eq_zero {t : ℝ} (ht : t ≤ 0) : clamp01 t = 0 := by
  unfold clamp01
  simp [min_eq_left (ht.trans zero_le_one), ht]

/-- The closed ray of angle `θ`: the landing point `p` at nonpositive potentials. -/
noncomputable def cray (c p : ℂ) (θ u : ℝ) : ℂ := if u ≤ 0 then p else bpt c u θ

lemma continuous_cray {c p : ℂ} {θ : ℝ} (hc : c ∈ Mandelbar)
    (hl : Tendsto (fun u => bpt c u θ) (𝓝[>] 0) (𝓝 p)) : Continuous (cray c p θ) := by
  rw [continuous_iff_continuousAt]
  intro u
  rcases lt_trichotomy u 0 with hu | rfl | hu
  · have : cray c p θ =ᶠ[𝓝 u] fun _ => p := by
      filter_upwards [Iio_mem_nhds hu] with v hv
      simp [cray, le_of_lt (show v < 0 from hv)]
    exact continuousAt_const.congr this.symm
  · rw [continuousAt_iff_continuous_left'_right']
    constructor
    · apply (continuousWithinAt_const (b := p)).congr
      · intro v hv
        simp [cray, le_of_lt (show v < 0 from hv)]
      · simp [cray]
    · have h0 : cray c p θ 0 = p := by simp [cray]
      rw [ContinuousWithinAt, h0]
      apply hl.congr'
      filter_upwards [self_mem_nhdsWithin] with v hv
      simp [cray, not_le.mpr (show 0 < v from hv)]
  · have : cray c p θ =ᶠ[𝓝 u] fun v => bpt c v θ := by
      filter_upwards [Ioi_mem_nhds hu] with v hv
      simp [cray, not_le.mpr (show 0 < v from hv)]
    exact (((continuousOn_bpt_pot hc θ).continuousAt (Ioi_mem_nhds hu))).congr this.symm

/-- The ray of angle `θ` from its landing point `p` (time `0`) up to potential `S` (time `1`). -/
noncomputable def rpath (c p : ℂ) (S θ t : ℝ) : ℂ := cray c p θ (S * clamp01 t)

/-- The equipotential arc of potential `S` from angle `φ₀` (time `0`) to `φ₁` (time `1`). -/
noncomputable def apath (c : ℂ) (S φ₀ φ₁ t : ℝ) : ℂ := bpt c S (φ₀ + clamp01 t * (φ₁ - φ₀))

/-- The round arc of potential `S` from angle `φ₀` to `φ₁` in the Böttcher plane. -/
noncomputable def ropath (S φ₀ φ₁ t : ℝ) : ℂ := rpt S (φ₀ + clamp01 t * (φ₁ - φ₀))

section paths

variable {c p : ℂ} {S θ φ₀ φ₁ : ℝ}

lemma rpath_zero : rpath c p S θ 0 = p := by simp [rpath, cray, clamp01_zero]

lemma rpath_one (hS : 0 < S) : rpath c p S θ 1 = bpt c S θ := by
  simp [rpath, cray, clamp01_one, not_le.mpr hS]

lemma apath_zero : apath c S φ₀ φ₁ 0 = bpt c S φ₀ := by simp [apath, clamp01_zero]

lemma apath_one : apath c S φ₀ φ₁ 1 = bpt c S φ₁ := by simp [apath, clamp01_one]

lemma ropath_zero : ropath S φ₀ φ₁ 0 = rpt S φ₀ := by simp [ropath, clamp01_zero]

lemma ropath_one : ropath S φ₀ φ₁ 1 = rpt S φ₁ := by simp [ropath, clamp01_one]

lemma rpath_clamp (t : ℝ) : rpath c p S θ (clamp01 t) = rpath c p S θ t := by
  simp [rpath, clamp01_clamp01]

lemma apath_clamp (t : ℝ) : apath c S φ₀ φ₁ (clamp01 t) = apath c S φ₀ φ₁ t := by
  simp [apath, clamp01_clamp01]

lemma rpath_add_one : rpath c p S (θ + 1) = rpath c p S θ := by
  funext t
  simp only [rpath, cray, bpt_add_one]

lemma continuous_rpath (hc : c ∈ Mandelbar)
    (hl : Tendsto (fun u => bpt c u θ) (𝓝[>] 0) (𝓝 p)) : Continuous (rpath c p S θ) :=
  (continuous_cray hc hl).comp (continuous_const.mul continuous_clamp01)

lemma continuous_apath (hc : c ∈ Mandelbar) (hS : 0 < S) : Continuous (apath c S φ₀ φ₁) :=
  (continuous_bpt_angle hc hS).comp
    (continuous_const.add (continuous_clamp01.mul continuous_const))

lemma continuous_ropath : Continuous (ropath S φ₀ φ₁) := by
  unfold ropath rpt
  have := continuous_clamp01
  fun_prop

lemma apath_eq_symm_ropath (t : ℝ) : apath c S φ₀ φ₁ t = (bchart c).symm (ropath S φ₀ φ₁ t) :=
  rfl

/-- Values of the closed ray: the landing point or ray points of potential in `(0, S]`. -/
lemma rpath_cases (hS : 0 < S) (t : ℝ) :
    rpath c p S θ t = p ∨ ∃ u, 0 < u ∧ u ≤ S ∧ rpath c p S θ t = bpt c u θ := by
  unfold rpath cray
  split_ifs with h
  · exact Or.inl rfl
  · right
    refine ⟨S * clamp01 t, lt_of_not_ge h, ?_, rfl⟩
    calc S * clamp01 t ≤ S * 1 := mul_le_mul_of_nonneg_left (clamp01_le_one t) hS.le
      _ = S := mul_one S

lemma apath_mem (hφ : φ₀ ≤ φ₁) (t : ℝ) :
    ∃ ψ, φ₀ ≤ ψ ∧ ψ ≤ φ₁ ∧ apath c S φ₀ φ₁ t = bpt c S ψ := by
  refine ⟨φ₀ + clamp01 t * (φ₁ - φ₀), ?_, ?_, rfl⟩
  · nlinarith [clamp01_nonneg t]
  · nlinarith [clamp01_le_one t]

end paths

/-! ### The increment of the closing equipotential -/

/-- The argument increment of a round arc around a point well inside it. -/
lemma pincr_ropath {S φ₀ φ₁ : ℝ} {x : ℂ} (hx : ‖x‖ < Real.exp S) :
    pincr (ropath S φ₀ φ₁) x = 2 * π * (φ₁ - φ₀) * I + log (1 - x / rpt S φ₁) -
      log (1 - x / rpt S φ₀) := by
  have hq : ∀ t, 1 - x / ropath S φ₀ φ₁ t ∈ slitPlane := by
    intro t
    apply mem_slitPlane_of_norm_sub_one_lt
    rw [show 1 - x / ropath S φ₀ φ₁ t - 1 = -(x / ropath S φ₀ φ₁ t) by ring, norm_neg, norm_div,
      ropath, norm_rpt, div_lt_one (Real.exp_pos S)]
    exact hx
  have hcont : Continuous fun t => ((S : ℂ) + 2 * π * ((φ₀ + clamp01 t * (φ₁ - φ₀) : ℝ) : ℂ) * I) +
      log (1 - x / ropath S φ₀ φ₁ t) := by
    have h1 : Continuous fun t => ((S : ℂ) + 2 * π * ((φ₀ + clamp01 t * (φ₁ - φ₀) : ℝ) : ℂ) * I) :=
      by have := continuous_clamp01; fun_prop
    refine h1.add (Continuous.clog ?_ hq)
    exact continuous_const.sub (continuous_const.div continuous_ropath
      (fun t => rpt_ne_zero _ _))
  have hne : ∀ t, ropath S φ₀ φ₁ t ≠ x := by
    intro t h
    have := norm_rpt S (φ₀ + clamp01 t * (φ₁ - φ₀))
    rw [← ropath, h] at this
    linarith
  rw [pincr_eq continuous_ropath hne hcont]
  · rw [ropath_one, ropath_zero, clamp01_one, clamp01_zero]
    push_cast
    ring
  · intro t
    rw [Complex.exp_add, Complex.exp_log (slitPlane_ne_zero (hq t))]
    have h0 : ropath S φ₀ φ₁ t ≠ 0 := rpt_ne_zero _ _
    rw [show Complex.exp ((S : ℂ) + 2 * π * ((φ₀ + clamp01 t * (φ₁ - φ₀) : ℝ) : ℂ) * I) =
      ropath S φ₀ φ₁ t from rfl, mul_sub, mul_one, mul_div_cancel₀ _ h0]

/-- The equipotential arc has the increment of the round arc, up to endpoint corrections. -/
lemma pincr_apath {c : ℂ} (hc : c ∈ Mandelbar) {S φ₀ φ₁ : ℝ} (hS : 0 < S) {x : ℂ}
    (hx : 4 * ‖x‖ ≤ Real.exp S)
    (hclose : ∀ w ∈ (bchart c).target, Real.exp S ≤ ‖w‖ →
      ‖(bchart c).symm w - w‖ ≤ 1 / 4 * ‖w‖) :
    pincr (apath c S φ₀ φ₁) x = 2 * π * (φ₁ - φ₀) * I + log (1 - x / rpt S φ₁) -
      log (1 - x / rpt S φ₀) + log ((bpt c S φ₁ - x) / (rpt S φ₁ - x)) -
      log ((bpt c S φ₀ - x) / (rpt S φ₀ - x)) := by
  have heS := Real.exp_pos S
  have hxS : ‖x‖ < Real.exp S := by linarith [norm_nonneg x]
  have hne : ∀ t, ropath S φ₀ φ₁ t ≠ x := by
    intro t h
    have := norm_rpt S (φ₀ + clamp01 t * (φ₁ - φ₀))
    rw [← ropath, h] at this
    linarith
  have hcl : ∀ t, ‖(apath c S φ₀ φ₁ t - x) - (ropath S φ₀ φ₁ t - x)‖ < ‖ropath S φ₀ φ₁ t - x‖ := by
    intro t
    rw [sub_sub_sub_cancel_right, apath_eq_symm_ropath]
    have hnorm : ‖ropath S φ₀ φ₁ t‖ = Real.exp S := norm_rpt _ _
    have h1 := hclose _ (rpt_mem_target hc hS _) (le_of_eq hnorm.symm)
    rw [← ropath] at h1
    have h2 : ‖ropath S φ₀ φ₁ t‖ - ‖x‖ ≤ ‖ropath S φ₀ φ₁ t - x‖ := norm_sub_norm_le _ _
    rw [hnorm] at h1 h2
    linarith
  rw [pincr_eq_of_close continuous_ropath (continuous_apath hc hS) hne hcl, pincr_ropath hxS,
    apath_zero, apath_one, ropath_zero, ropath_one]

/-- The whole equipotential of a large potential winds once around every point well inside. -/
lemma pincr_circle {c : ℂ} (hc : c ∈ Mandelbar) {S θ₁ θ₂ : ℝ} (hS : 0 < S) {x : ℂ}
    (hx : 4 * ‖x‖ ≤ Real.exp S)
    (hclose : ∀ w ∈ (bchart c).target, Real.exp S ≤ ‖w‖ →
      ‖(bchart c).symm w - w‖ ≤ 1 / 4 * ‖w‖) :
    pincr (apath c S θ₁ θ₂) x + pincr (apath c S θ₂ (θ₁ + 1)) x = 2 * π * I := by
  rw [pincr_apath hc hS hx hclose, pincr_apath hc hS hx hclose, rpt_add_one, bpt_add_one]
  push_cast
  ring

/-! ### The separation -/

section separation

variable {c p : ℂ} {S α β : ℝ}

lemma green_eq_zero_of_landing (hc : c ∈ Mandelbar) {θ : ℝ}
    (hl : Tendsto (fun u => bpt c u θ) (𝓝[>] 0) (𝓝 p)) : green c p = 0 := by
  have hcont : Continuous fun z => green c z := continuous_green_left c
  have h1 : Tendsto (fun u => green c (bpt c u θ)) (𝓝[>] 0) (𝓝 (green c p)) :=
    (hcont.tendsto p).comp hl
  have h2 : Tendsto (fun u => green c (bpt c u θ)) (𝓝[>] 0) (𝓝 0) := by
    apply tendsto_nhdsWithin_of_tendsto_nhds (f := id) tendsto_id |>.congr'
    filter_upwards [self_mem_nhdsWithin] with u hu
    exact (green_bpt hc hu θ).symm
  exact tendsto_nhds_unique h1 h2

/-- The compact set carrying the loop `ray α · arc · (ray β)⁻¹`. -/
def loopSet (c p : ℂ) (S α β : ℝ) : Set ℂ :=
  rpath c p S α '' Icc 0 1 ∪ apath c S α β '' Icc 0 1 ∪ rpath c p S β '' Icc 0 1

lemma isCompact_loopSet (hc : c ∈ Mandelbar) (hS : 0 < S)
    (hlα : Tendsto (fun u => bpt c u α) (𝓝[>] 0) (𝓝 p))
    (hlβ : Tendsto (fun u => bpt c u β) (𝓝[>] 0) (𝓝 p)) : IsCompact (loopSet c p S α β) :=
  ((isCompact_Icc.image (continuous_rpath hc hlα)).union
    (isCompact_Icc.image (continuous_apath hc hS))).union
    (isCompact_Icc.image (continuous_rpath hc hlβ))

lemma rpath_mem_loopSet₁ (t : ℝ) : rpath c p S α t ∈ loopSet c p S α β :=
  Or.inl (Or.inl ⟨clamp01 t, clamp01_mem t, rpath_clamp t⟩)

lemma apath_mem_loopSet (t : ℝ) : apath c S α β t ∈ loopSet c p S α β :=
  Or.inl (Or.inr ⟨clamp01 t, clamp01_mem t, apath_clamp t⟩)

lemma rpath_mem_loopSet₂ (t : ℝ) : rpath c p S β t ∈ loopSet c p S α β :=
  Or.inr ⟨clamp01 t, clamp01_mem t, rpath_clamp t⟩

/-- Points of the loop are the landing point or escaping points. -/
lemma mem_loopSet (hS : 0 < S) (hαβ : α ≤ β) {z : ℂ} (hz : z ∈ loopSet c p S α β) :
    z = p ∨ (∃ u, 0 < u ∧ z = bpt c u α) ∨ (∃ ψ, α ≤ ψ ∧ ψ ≤ β ∧ z = bpt c S ψ) ∨
      (∃ u, 0 < u ∧ z = bpt c u β) := by
  rcases hz with (⟨t, -, rfl⟩ | ⟨t, -, rfl⟩) | ⟨t, -, rfl⟩
  · rcases rpath_cases hS t with h | ⟨u, hu, -, h⟩
    · exact Or.inl h
    · exact Or.inr (Or.inl ⟨u, hu, h⟩)
  · obtain ⟨ψ, h1, h2, h⟩ := apath_mem (c := c) (S := S) hαβ t
    exact Or.inr (Or.inr (Or.inl ⟨ψ, h1, h2, h⟩))
  · rcases rpath_cases hS t with h | ⟨u, hu, -, h⟩
    · exact Or.inl h
    · exact Or.inr (Or.inr (Or.inr ⟨u, hu, h⟩))

lemma not_mem_loopSet_of_filled (hS : 0 < S) (hαβ : α ≤ β) (hc : c ∈ Mandelbar) {x : ℂ}
    (hx : x ∈ filled c) (hxp : x ≠ p) : x ∉ loopSet c p S α β := by
  intro hmem
  rcases mem_loopSet hS hαβ hmem with h | ⟨u, hu, h⟩ | ⟨ψ, -, -, h⟩ | ⟨u, hu, h⟩
  · exact hxp h
  · exact bpt_not_mem_filled hc hu α (h ▸ hx)
  · exact bpt_not_mem_filled hc hS ψ (h ▸ hx)
  · exact bpt_not_mem_filled hc hu β (h ▸ hx)

/-- Points of the sector beyond the loop have zero increment: they escape along their rays. -/
theorem chain_eq_zero_beyond (hc : c ∈ Mandelbar) (hS : 0 < S) (hαβ : α < β)
    (hlα : Tendsto (fun u => bpt c u α) (𝓝[>] 0) (𝓝 p))
    (hlβ : Tendsto (fun u => bpt c u β) (𝓝[>] 0) (𝓝 p)) {u φ : ℝ} (hu : 0 < u)
    (hφ₁ : β < φ) (hφ₂ : φ < α + 1) :
    chain (rpath c p S α) (apath c S α β) (rpath c p S β) (bpt c u φ) = 0 := by
  have hK := isCompact_loopSet hc hS hlα hlβ
  obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall 0
  obtain ⟨M, hM⟩ := exists_green_bound c R
  have hp : green c p = 0 := green_eq_zero_of_landing hc hlα
  obtain ⟨v, hv1, hv2⟩ : ∃ v, u ≤ v ∧ M + 1 ≤ v := ⟨max u (M + 1), le_max_left _ _, le_max_right _ _⟩
  have hvpos : 0 < v := lt_of_lt_of_le hu hv1
  refine chain_eq_zero_of_isPreconnected (continuous_rpath hc hlα) (continuous_apath hc hS)
    (continuous_rpath hc hlβ) (by rw [rpath_one hS, apath_zero])
    (by rw [rpath_one hS, apath_one]) (by rw [rpath_zero, rpath_zero]) hK.isClosed
    rpath_mem_loopSet₁ apath_mem_loopSet rpath_mem_loopSet₂
    (fun y hy => by have := hR hy; rwa [mem_closedBall_zero_iff] at this)
    (Z := (fun v => bpt c v φ) '' Ici u)
    (isPreconnected_Ici.image _ ((continuousOn_bpt_pot hc φ).mono
      (fun v hv => lt_of_lt_of_le hu hv)))
    ?_ ⟨u, Set.mem_Ici.mpr le_rfl, rfl⟩ ⟨v, Set.mem_Ici.mpr hv1, rfl⟩ ?_
  · rw [Set.disjoint_left]
    rintro z ⟨w, hw, hwz⟩ hmem
    have hwz' : bpt c w φ = z := hwz
    have hw0 : 0 < w := lt_of_lt_of_le hu hw
    rcases mem_loopSet hS hαβ.le hmem with h | ⟨u', hu', h⟩ | ⟨ψ, hψ₁, hψ₂, h⟩ | ⟨u', hu', h⟩
    · have := green_bpt hc hw0 φ
      rw [hwz', h, hp] at this
      linarith
    · exact bpt_ne_of_frac hc hw0 hu' (by linarith) (by linarith) (hwz'.trans h)
    · exact bpt_ne_of_frac hc hw0 hS (by linarith) (by linarith) (hwz'.trans h)
    · exact bpt_ne_of_frac hc hw0 hu' (by linarith) (by linarith) (hwz'.trans h)
  · by_contra hcon
    push Not at hcon
    have h1 := hM _ hcon
    rw [green_bpt hc hvpos] at h1
    linarith

/-- **Two rays landing together separate.** If the rays of angles `θ₁ < θ₂ < θ₁ + 1` land at
the same point `p`, and both closed sectors between them contain points of the filled Julia set
other than `p`, then the filled Julia set minus `p` is not preconnected. -/
theorem not_isPreconnected_of_sectors (hc : c ∈ Mandelbar) {θ₁ θ₂ : ℝ} (h12 : θ₁ < θ₂)
    (h21 : θ₂ < θ₁ + 1) (hl₁ : Tendsto (fun u => bpt c u θ₁) (𝓝[>] 0) (𝓝 p))
    (hl₂ : Tendsto (fun u => bpt c u θ₂) (𝓝[>] 0) (𝓝 p)) {x₁ x₂ : ℂ}
    (hx₁ : x₁ ∈ closure {z | ∃ u, 0 < u ∧ ∃ φ, θ₁ < φ ∧ φ < θ₂ ∧ z = bpt c u φ})
    (hx₂ : x₂ ∈ closure {z | ∃ u, 0 < u ∧ ∃ φ, θ₂ < φ ∧ φ < θ₁ + 1 ∧ z = bpt c u φ})
    (hK₁ : x₁ ∈ filled c) (hK₂ : x₂ ∈ filled c) (hp₁ : x₁ ≠ p) (hp₂ : x₂ ≠ p) :
    ¬ IsPreconnected (filled c \ {p}) := by
  -- choice of the closing potential
  set ρ₀ := escR c + 1 with hρ₀
  obtain ⟨M₀, hM₀⟩ := exists_green_bound c ρ₀
  obtain ⟨R₁, hR₁⟩ := exists_bchart_symm_close hc (by norm_num : (0 : ℝ) < 1 / 4)
    (by norm_num)
  have hρ₀pos : 0 < ρ₀ := by linarith [escR_pos c]
  have hM₀nn : 0 ≤ M₀ := by
    have := hM₀ 0 (by rw [norm_zero]; exact hρ₀pos.le)
    rwa [green_zero_of_mem hc] at this
  set S := max (M₀ + 1) (Real.log (4 * ρ₀ + |R₁| + 1)) with hSdef
  have hS : 0 < S := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  have hSM : M₀ < S := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  have heS : 4 * ρ₀ + |R₁| + 1 ≤ Real.exp S := by
    calc 4 * ρ₀ + |R₁| + 1 = Real.exp (Real.log (4 * ρ₀ + |R₁| + 1)) :=
          (Real.exp_log (by positivity)).symm
      _ ≤ Real.exp S := Real.exp_le_exp.mpr (le_max_right _ _)
  have hclose : ∀ w ∈ (bchart c).target, Real.exp S ≤ ‖w‖ →
      ‖(bchart c).symm w - w‖ ≤ 1 / 4 * ‖w‖ := by
    intro w hw hwS
    exact hR₁ w hw (le_trans (le_trans (le_abs_self R₁) (by linarith)) hwS)
  have hlt : ∀ x : ℂ, ‖x‖ ≤ ρ₀ → 4 * ‖x‖ ≤ Real.exp S := by
    intro x hx
    linarith [abs_nonneg R₁]
  -- the two loops and their increments
  set W := chain (rpath c p S θ₁) (apath c S θ₁ θ₂) (rpath c p S θ₂) with hW
  have hl₁' : Tendsto (fun u => bpt c u (θ₁ + 1)) (𝓝[>] 0) (𝓝 p) := by
    simpa only [bpt_add_one] using hl₁
  have hin : ∀ u, 0 < u → ∀ φ, θ₁ < φ → φ < θ₂ → ‖bpt c u φ‖ ≤ ρ₀ →
      W (bpt c u φ) = 2 * π * I := by
    intro u hu φ hφ₁ hφ₂ hnorm
    have h0 := chain_eq_zero_beyond hc hS h21 hl₂ hl₁' hu
      (show θ₁ + 1 < φ + 1 by linarith) (show φ + 1 < θ₂ + 1 by linarith)
    rw [bpt_add_one, rpath_add_one] at h0
    have hcirc := pincr_circle hc hS (θ₁ := θ₁) (θ₂ := θ₂) (hlt _ hnorm) hclose
    unfold chain at h0
    rw [hW]
    unfold chain
    linear_combination hcirc - h0
  have hout : ∀ u, 0 < u → ∀ φ, θ₂ < φ → φ < θ₁ + 1 → W (bpt c u φ) = 0 :=
    fun u hu φ hφ₁ hφ₂ => chain_eq_zero_beyond hc hS h12 hl₁ hl₂ hu hφ₁ hφ₂
  -- local constancy off the loop
  have hK := isCompact_loopSet hc hS hl₁ hl₂
  have hloc : ∀ x ∈ filled c \ {p}, ∀ᶠ y in 𝓝 x, W y = W x := by
    rintro x ⟨hx, hxp⟩
    exact chain_eventually_eq (continuous_rpath hc hl₁) (continuous_apath hc hS)
      (continuous_rpath hc hl₂) (by rw [rpath_one hS, apath_zero])
      (by rw [rpath_one hS, apath_one]) (by rw [rpath_zero, rpath_zero]) hK.isClosed
      rpath_mem_loopSet₁ apath_mem_loopSet rpath_mem_loopSet₂
      (not_mem_loopSet_of_filled hS h12.le hc hx hxp)
  have hnear : ∀ x ∈ filled c, ∀ᶠ y in 𝓝 x, ‖y‖ ≤ ρ₀ := by
    intro x hx
    have := norm_lt_escR_of_mem_filled hx
    filter_upwards [(continuous_norm.tendsto x).eventually
      (Iio_mem_nhds (show ‖x‖ < ρ₀ by linarith))] with y hy
    exact le_of_lt hy
  have hW₁ : W x₁ = 2 * π * I := by
    obtain ⟨y, ⟨u, hu, φ, hφ₁, hφ₂, rfl⟩, hy, hyn⟩ :=
      ((mem_closure_iff_frequently.mp hx₁).and_eventually
        ((hloc x₁ ⟨hK₁, hp₁⟩).and (hnear x₁ hK₁))).exists
    rw [← hy]
    exact hin u hu φ hφ₁ hφ₂ hyn
  have hW₂ : W x₂ = 0 := by
    obtain ⟨y, ⟨u, hu, φ, hφ₁, hφ₂, rfl⟩, hy⟩ :=
      ((mem_closure_iff_frequently.mp hx₂).and_eventually (hloc x₂ ⟨hK₂, hp₂⟩)).exists
    rw [← hy]
    exact hout u hu φ hφ₁ hφ₂
  intro hpre
  have heq := eq_of_isPreconnected_of_eventually_eq hpre hloc ⟨hK₁, hp₁⟩ ⟨hK₂, hp₂⟩
  rw [hW₁, hW₂] at heq
  have : (2 * π * I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, I_ne_zero]
  exact this heq

end separation

end Submission.Obl.attachment_periodic_access_height
