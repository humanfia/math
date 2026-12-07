-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Analysis/Parabolic/QuasiLinear/TensorMaximalRegularity/Nemytskii/TimeInterval.lean, DifferentialGeometry/Analysis/Parabolic/QuasiLinear/TensorMaximalRegularity/Nemytskii/RecenteredTame.lean, DifferentialGeometry/Analysis/Parabolic/QuasiLinear/TensorMaximalRegularity/Nemytskii/ShiftedTame.lean, DifferentialGeometry/Analysis/Parabolic/QuasiLinear/TensorMaximalRegularity/Nemytskii/ShiftedTimeDependent.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Mathlib.Topology.Order.ProjIcc
import Submission.DG.Analysis.Parabolic.QuasiLinear.TensorMaximalRegularity.Nemytskii.TimeDependent
import Mathlib.Analysis.Normed.Operator.Bilinear
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Module
import Mathlib.Analysis.Normed.Group.Real
import Mathlib.Topology.MetricSpace.Lipschitz

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Analysis/Parabolic/QuasiLinear/TensorMaximalRegularity/Nemytskii/TimeInterval.lean ======
section


open MeasureTheory Set Filter

namespace DifferentialGeometry.Analysis.Parabolic.QuasiLinear

variable {X Y : Type*} [NormedAddCommGroup X] [NormedAddCommGroup Y]

theorem timeNemy_of_contOn_Icc
    {S : Set X} {τ : ℝ} (hzero : (0 : X) ∈ S)
    {N : ℝ → S → Y}
    (hN : Continuous (fun p : Set.Icc (0 : ℝ) τ × S => N p.1 p.2)) :
    TimeNemyMeas hzero N τ := by
  intro T hT f hf
  by_cases hτ : 0 ≤ τ
  · let Nc : ℝ → S → Y := fun t u => N (Set.projIcc 0 τ hτ t) u
    have hc : Continuous (Set.projIcc 0 τ hτ) := continuous_projIcc
    have hp : Continuous (fun p : ℝ × S => (Set.projIcc 0 τ hτ p.1, p.2)) :=
      (hc.comp continuous_fst).prodMk continuous_snd
    have hNc : Continuous (fun p : ℝ × S => Nc p.1 p.2) := hN.comp hp
    have hmeas : TimeNemyMeas hzero Nc τ := timeNemy_of_cont hzero hNc
    apply (hmeas hT f hf).congr
    have ht : ∀ᵐ t ∂(TimeSobolev.timeMeasure T), t ∈ Set.Icc (0 : ℝ) T :=
      ae_restrict_mem measurableSet_Icc
    filter_upwards [ht] with t ht
    change N (Set.projIcc 0 τ hτ t) _ = N t _
    rw [Set.projIcc_of_mem hτ ⟨ht.1, ht.2.trans hT⟩]
  · rw [TimeSobolev.timeMeasure_eq_zero_of_nonpos (hT.trans (le_of_not_ge hτ))]
    exact aestronglyMeasurable_zero_measure _

end DifferentialGeometry.Analysis.Parabolic.QuasiLinear
end
-- ====== end DifferentialGeometry/Analysis/Parabolic/QuasiLinear/TensorMaximalRegularity/Nemytskii/TimeInterval.lean ======

-- ====== begin DifferentialGeometry/Analysis/Parabolic/QuasiLinear/TensorMaximalRegularity/Nemytskii/RecenteredTame.lean ======
section


noncomputable section

namespace DifferentialGeometry.Analysis.Parabolic

def recenteredRemainder
    {𝕜 T A X Y Z : Type*} [NontriviallyNormedField 𝕜]
    [SeminormedAddCommGroup A] [NormedSpace 𝕜 A]
    [SeminormedAddCommGroup X] [NormedSpace 𝕜 X]
    [SeminormedAddCommGroup Y] [NormedSpace 𝕜 Y]
    [SeminormedAddCommGroup Z] [NormedSpace 𝕜 Z]
    (m : A →L[𝕜] Y →L[𝕜] Y)
    (Q : X →L[𝕜] Y) (J : X →L[𝕜] Z) (D : Z →L[𝕜] Y)
    (d : Y →L[𝕜] Y) (q : A)
    (alpha : T → Z → A) (reaction : T → Z → Y)
    (h : X) (t : T) (v : X) : Y :=
  m (alpha t (J h + J v) - q) (Q v) +
    m (alpha t (J h + J v) - q) (Q h) +
    reaction t (J h + J v) - d (D (J h + J v))

theorem recentered_tame_estimate
    {𝕜 T A X Y Z : Type*} [NontriviallyNormedField 𝕜]
    [SeminormedAddCommGroup A] [NormedSpace 𝕜 A]
    [SeminormedAddCommGroup X] [NormedSpace 𝕜 X]
    [SeminormedAddCommGroup Y] [NormedSpace 𝕜 Y]
    [SeminormedAddCommGroup Z] [NormedSpace 𝕜 Z]
    (m : A →L[𝕜] Y →L[𝕜] Y)
    (Q : X →L[𝕜] Y) (J : X →L[𝕜] Z) (D : Z →L[𝕜] Y)
    (d : Y →L[𝕜] Y) (q : A)
    (alpha : T → Z → A) (reaction : T → Z → Y)
    {R K L M : ℝ} (h : X) (t : T)
    (ha_lip : ∀ z, ‖z‖ ≤ R → ∀ w, ‖w‖ ≤ R →
      ‖alpha t (J h + z) - alpha t (J h + w)‖ ≤ L * ‖z - w‖)
    (ha_close : ∀ z, ‖z‖ ≤ R →
      ‖alpha t (J h + z) - q‖ ≤ K * R)
    (hreaction_lip : ∀ z, ‖z‖ ≤ R → ∀ w, ‖w‖ ≤ R →
      ‖reaction t (J h + z) - reaction t (J h + w)‖ ≤ M * ‖z - w‖)
    {u v : X} (hu : ‖J u‖ ≤ R) (hv : ‖J v‖ ≤ R) :
    ‖recenteredRemainder m Q J D d q alpha reaction h t u -
        recenteredRemainder m Q J D d q alpha reaction h t v‖ ≤
      (‖m‖ * K * ‖Q‖) * R * ‖u - v‖ +
      (‖m‖ * L * ‖Q h‖ + M + ‖d‖ * ‖D‖) * ‖J (u - v)‖ +
      (‖m‖ * L * ‖Q‖) * (‖u‖ + ‖v‖) * ‖J (u - v)‖ := by
  dsimp only [recenteredRemainder]
  have hcoef_u := ha_close (J u) hu
  have hcoef_lip : ‖alpha t (J h + J u) - alpha t (J h + J v)‖ ≤
      L * ‖J (u - v)‖ := by
    simpa only [map_sub] using ha_lip (J u) hu (J v) hv
  have hreaction : ‖reaction t (J h + J u) - reaction t (J h + J v)‖ ≤
      M * ‖J (u - v)‖ := by
    simpa only [map_sub] using hreaction_lip (J u) hu (J v) hv
  have hprincipal :
      ‖m (alpha t (J h + J u) - q) (Q u) -
          m (alpha t (J h + J v) - q) (Q v)‖ ≤
        (‖m‖ * K * ‖Q‖) * R * ‖u - v‖ +
          (‖m‖ * L * ‖Q‖) * (‖u‖ + ‖v‖) * ‖J (u - v)‖ := by
    have heq : m (alpha t (J h + J u) - q) (Q u) -
          m (alpha t (J h + J v) - q) (Q v) =
        m (alpha t (J h + J u) - q) (Q (u - v)) +
          m (alpha t (J h + J u) - alpha t (J h + J v)) (Q v) := by
      simp only [map_sub, sub_apply]
      module
    rw [heq]
    calc
      ‖m (alpha t (J h + J u) - q) (Q (u - v)) +
          m (alpha t (J h + J u) - alpha t (J h + J v)) (Q v)‖ ≤
          ‖m (alpha t (J h + J u) - q) (Q (u - v))‖ +
            ‖m (alpha t (J h + J u) - alpha t (J h + J v)) (Q v)‖ := norm_add_le _ _
      _ ≤ ‖m‖ * (K * R) * (‖Q‖ * ‖u - v‖) +
            ‖m‖ * (L * ‖J (u - v)‖) * (‖Q‖ * (‖u‖ + ‖v‖)) := by
        apply add_le_add
        · exact m.le_of_opNorm₂_le_of_le le_rfl hcoef_u (Q.le_opNorm _)
        · exact m.le_of_opNorm₂_le_of_le le_rfl hcoef_lip
            ((Q.le_opNorm v).trans
              (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (norm_nonneg u)) (norm_nonneg Q)))
      _ = _ := by ring
  have hshift :
      ‖m (alpha t (J h + J u) - q) (Q h) -
          m (alpha t (J h + J v) - q) (Q h)‖ ≤
        (‖m‖ * L * ‖Q h‖) * ‖J (u - v)‖ := by
    have heq : m (alpha t (J h + J u) - q) (Q h) -
          m (alpha t (J h + J v) - q) (Q h) =
        m (alpha t (J h + J u) - alpha t (J h + J v)) (Q h) := by
      simp only [map_sub, sub_apply]
      module
    rw [heq]
    calc
      ‖m (alpha t (J h + J u) - alpha t (J h + J v)) (Q h)‖ ≤
          ‖m‖ * ‖alpha t (J h + J u) - alpha t (J h + J v)‖ * ‖Q h‖ :=
            m.le_opNorm₂ _ _
      _ ≤ ‖m‖ * (L * ‖J (u - v)‖) * ‖Q h‖ :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hcoef_lip (norm_nonneg m)) (norm_nonneg (Q h))
      _ = _ := by ring
  have hcorrection :
      ‖d (D (J h + J u)) - d (D (J h + J v))‖ ≤
        (‖d‖ * ‖D‖) * ‖J (u - v)‖ := by
    rw [← d.map_sub, ← D.map_sub, add_sub_add_left_eq_sub, ← J.map_sub]
    calc
      ‖d (D (J (u - v)))‖ ≤ ‖d‖ * ‖D (J (u - v))‖ := d.le_opNorm _
      _ ≤ ‖d‖ * (‖D‖ * ‖J (u - v)‖) :=
        mul_le_mul_of_nonneg_left (D.le_opNorm _) (norm_nonneg d)
      _ = _ := by ring
  calc
    ‖(m (alpha t (J h + J u) - q) (Q u) +
          m (alpha t (J h + J u) - q) (Q h) + reaction t (J h + J u) -
            d (D (J h + J u))) -
        (m (alpha t (J h + J v) - q) (Q v) +
          m (alpha t (J h + J v) - q) (Q h) + reaction t (J h + J v) -
            d (D (J h + J v)))‖ =
      ‖(m (alpha t (J h + J u) - q) (Q u) -
          m (alpha t (J h + J v) - q) (Q v)) +
        (m (alpha t (J h + J u) - q) (Q h) -
          m (alpha t (J h + J v) - q) (Q h)) +
        (reaction t (J h + J u) - reaction t (J h + J v)) +
        -(d (D (J h + J u)) - d (D (J h + J v)))‖ := by congr 1; module
    _ ≤ ‖m (alpha t (J h + J u) - q) (Q u) -
          m (alpha t (J h + J v) - q) (Q v)‖ +
        ‖m (alpha t (J h + J u) - q) (Q h) -
          m (alpha t (J h + J v) - q) (Q h)‖ +
        ‖reaction t (J h + J u) - reaction t (J h + J v)‖ +
        ‖d (D (J h + J u)) - d (D (J h + J v))‖ := by
      simpa only [norm_neg] using (norm_add₄_le :
        ‖(m (alpha t (J h + J u) - q) (Q u) -
            m (alpha t (J h + J v) - q) (Q v)) +
            (m (alpha t (J h + J u) - q) (Q h) -
              m (alpha t (J h + J v) - q) (Q h)) +
            (reaction t (J h + J u) - reaction t (J h + J v)) +
            (-(d (D (J h + J u)) - d (D (J h + J v))))‖ ≤ _)
    _ ≤ _ := by linarith only [hprincipal, hshift, hreaction, hcorrection]


variable {𝕜 T A X Y Z : Type*} [NontriviallyNormedField 𝕜]
  [SeminormedAddCommGroup A] [NormedSpace 𝕜 A]
  [SeminormedAddCommGroup X] [NormedSpace 𝕜 X]
  [SeminormedAddCommGroup Y] [NormedSpace 𝕜 Y]
  [SeminormedAddCommGroup Z] [NormedSpace 𝕜 Z]

theorem recentered_remainder_zero_norm_le
    (m : A →L[𝕜] Y →L[𝕜] Y)
    (Q : X →L[𝕜] Y) (J : X →L[𝕜] Z) (D : Z →L[𝕜] Y)
    (d : Y →L[𝕜] Y) (q : A)
    (alpha : T → Z → A) (reaction : T → Z → Y)
    {R K : ℝ} (h : X) (t : T)
    (ha_close : ‖alpha t (J h) - q‖ ≤ K * R) :
    ‖recenteredRemainder m Q J D d q alpha reaction h t 0‖ ≤
      ‖m‖ * (K * R) * ‖Q h‖ + ‖reaction t (J h)‖ +
        ‖d‖ * ‖D‖ * ‖J h‖ := by
  simp only [recenteredRemainder, map_zero, add_zero, zero_add]
  calc
    ‖m (alpha t (J h) - q) (Q h) + reaction t (J h) - d (D (J h))‖ ≤
        ‖m (alpha t (J h) - q) (Q h) + reaction t (J h)‖ + ‖d (D (J h))‖ :=
      norm_sub_le _ _
    _ ≤ (‖m (alpha t (J h) - q) (Q h)‖ + ‖reaction t (J h)‖) +
        ‖d (D (J h))‖ := add_le_add (norm_add_le _ _) le_rfl
    _ ≤ (‖m‖ * (K * R) * ‖Q h‖ + ‖reaction t (J h)‖) +
        ‖d‖ * (‖D‖ * ‖J h‖) := by
      apply add_le_add
      · exact add_le_add
          (m.le_of_opNorm₂_le_of_le le_rfl ha_close le_rfl) le_rfl
      · exact (d.le_opNorm _).trans
          (mul_le_mul_of_nonneg_left (D.le_opNorm _) (norm_nonneg d))
    _ = _ := by ring

theorem recentered_remainder_operator_identity
    (m : A →L[𝕜] Y →L[𝕜] Y)
    (Q : X →L[𝕜] Y) (J : X →L[𝕜] Z) (D : Z →L[𝕜] Y)
    (d : Y →L[𝕜] Y) (q : A)
    (alpha : T → Z → A) (reaction : T → Z → Y)
    (h : X) (t : T) (v : X) :
    ((m q).comp Q + d.comp (D.comp J)) (h + v) +
        recenteredRemainder m Q J D d q alpha reaction h t v =
      m (alpha t (J h + J v)) (Q (h + v)) + reaction t (J h + J v) := by
  simp only [recenteredRemainder, add_apply,
    ContinuousLinearMap.comp_apply, map_add, map_sub, sub_apply]
  module

end DifferentialGeometry.Analysis.Parabolic
end
end
-- ====== end DifferentialGeometry/Analysis/Parabolic/QuasiLinear/TensorMaximalRegularity/Nemytskii/RecenteredTame.lean ======

-- ====== begin DifferentialGeometry/Analysis/Parabolic/QuasiLinear/TensorMaximalRegularity/Nemytskii/ShiftedTame.lean ======
section


open scoped NNReal

namespace DifferentialGeometry.Analysis.Parabolic

variable {𝕜 T A X Y Z : Type*} [NontriviallyNormedField 𝕜]
  [SeminormedAddCommGroup A] [NormedSpace 𝕜 A]
  [SeminormedAddCommGroup X] [NormedSpace 𝕜 X]
  [SeminormedAddCommGroup Y] [NormedSpace 𝕜 Y]
  [SeminormedAddCommGroup Z] [NormedSpace 𝕜 Z]

def shiftedRemainder
    (m : A →L[𝕜] Y →L[𝕜] Y)
    (Q : X →L[𝕜] Y) (J : X →L[𝕜] Z) (D : Z →L[𝕜] Y)
    (d : Y →L[𝕜] Y) (q : A)
    (alpha : T → Z → A) (reaction : T → Z → Y)
    (f : X) (t : T) (v : X) : Y :=
  m (alpha t (J v) - q) (Q v) + m (alpha t (J v)) (Q f) +
    reaction t (J v) - d (D (J v))

theorem shiftedRemainder_zero
    (m : A →L[𝕜] Y →L[𝕜] Y)
    (Q : X →L[𝕜] Y) (J : X →L[𝕜] Z) (D : Z →L[𝕜] Y)
    (d : Y →L[𝕜] Y) (q : A)
    (alpha : T → Z → A) (reaction : T → Z → Y)
    (f : X) (t : T) :
    shiftedRemainder m Q J D d q alpha reaction f t 0 =
      m (alpha t 0) (Q f) + reaction t 0 := by
  simp only [shiftedRemainder, map_zero, zero_add, sub_zero]

theorem shifted_remainder_zero_norm_le
    (m : A →L[𝕜] Y →L[𝕜] Y)
    (Q : X →L[𝕜] Y) (J : X →L[𝕜] Z) (D : Z →L[𝕜] Y)
    (d : Y →L[𝕜] Y) (q : A)
    (alpha : T → Z → A) (reaction : T → Z → Y)
    (f : X) (t : T) :
    ‖shiftedRemainder m Q J D d q alpha reaction f t 0‖ ≤
      ‖m‖ * ‖alpha t 0‖ * ‖Q f‖ + ‖reaction t 0‖ := by
  rw [shiftedRemainder_zero]
  exact (norm_add_le _ _).trans (add_le_add (m.le_opNorm₂ _ _) le_rfl)

theorem shifted_remainder_operator_identity
    (m : A →L[𝕜] Y →L[𝕜] Y)
    (Q : X →L[𝕜] Y) (J : X →L[𝕜] Z) (D : Z →L[𝕜] Y)
    (d : Y →L[𝕜] Y) (q : A)
    (alpha : T → Z → A) (reaction : T → Z → Y)
    (f : X) (t : T) (v : X) :
    (m q (Q v) + d (D (J v))) + shiftedRemainder m Q J D d q alpha reaction f t v =
      m (alpha t (J v)) (Q (f + v)) + reaction t (J v) := by
  simp only [shiftedRemainder, map_add, map_sub, sub_apply]
  module

private theorem shifted_remainder_eq_recentered_add
    (m : A →L[𝕜] Y →L[𝕜] Y)
    (Q : X →L[𝕜] Y) (J : X →L[𝕜] Z) (D : Z →L[𝕜] Y)
    (d : Y →L[𝕜] Y) (q : A)
    (alpha : T → Z → A) (reaction : T → Z → Y)
    (f : X) (t : T) (v : X) :
    shiftedRemainder m Q J D d q alpha reaction f t v =
      recenteredRemainder m Q J D d q
        (fun t z => alpha t (z - J f)) (fun t z => reaction t (z - J f)) f t v +
        m q (Q f) + d (D (J f)) := by
  simp only [shiftedRemainder, recenteredRemainder, add_sub_cancel_left,
    map_add, map_sub, sub_apply]
  module

theorem shifted_remainder_uniform_tame_estimate
    (m : A →L[𝕜] Y →L[𝕜] Y)
    (Q : X →L[𝕜] Y) (J : X →L[𝕜] Z) (D : Z →L[𝕜] Y)
    (d : Y →L[𝕜] Y) (q : A) (b₀ : Y)
    (f₀ : X) {δ R : ℝ} (hδ : 0 ≤ δ) (hR : 0 ≤ R)
    (alpha : Metric.closedBall f₀ δ → T → Z → A)
    (reaction : Metric.closedBall f₀ δ → T → Z → Y)
    (s : Set T) (K L M M₀ : ℝ≥0)
    (halip : ∀ f t, t ∈ s → LipschitzOnWith L (alpha f t) (Metric.closedBall 0 R))
    (haclose : ∀ f t, t ∈ s → ∀ z, ‖z‖ ≤ R →
      ‖alpha f t z - q‖ ≤ (K : ℝ) * R)
    (hreaction : ∀ f t, t ∈ s →
      LipschitzOnWith M (reaction f t) (Metric.closedBall 0 R))
    (hreaction_zero : ∀ f t, t ∈ s → ‖reaction f t 0 - b₀‖ ≤ (M₀ : ℝ) * R) :
    let Cq := ‖Q f₀‖ + ‖Q‖ * δ
    let Aconst : ℝ≥0 := ‖m‖₊ * K * ‖Q‖₊
    let Bconst : ℝ≥0 := ‖m‖₊ * L * Cq.toNNReal + M + ‖d‖₊ * ‖D‖₊
    let Cconst : ℝ≥0 := ‖m‖₊ * L * ‖Q‖₊
    let D₀ := ‖m‖ * (‖q‖ + (K : ℝ) * R) * Cq + ‖b₀‖ + (M₀ : ℝ) * R
    ∀ f t, t ∈ s →
      (∀ u v : X, ‖J u‖ ≤ R → ‖J v‖ ≤ R →
        ‖shiftedRemainder m Q J D d q (alpha f) (reaction f) f t u -
          shiftedRemainder m Q J D d q (alpha f) (reaction f) f t v‖ ≤
          (Aconst : ℝ) * R * ‖u - v‖ + (Bconst : ℝ) * ‖J (u - v)‖ +
            (Cconst : ℝ) * (‖u‖ + ‖v‖) * ‖J (u - v)‖) ∧
      ‖shiftedRemainder m Q J D d q (alpha f) (reaction f) f t 0‖ ≤ D₀ := by
  dsimp only
  have hCq : 0 ≤ ‖Q f₀‖ + ‖Q‖ * δ := by positivity
  intro f t ht
  have hQf : ‖Q (f : X)‖ ≤ ‖Q f₀‖ + ‖Q‖ * δ := by
    have hf : ‖(f : X) - f₀‖ ≤ δ := by
      simpa only [Metric.mem_closedBall, dist_eq_norm] using f.property
    calc
      ‖Q (f : X)‖ ≤ ‖Q f₀‖ + ‖Q (f : X) - Q f₀‖ := norm_le_norm_add_norm_sub' _ _
      _ = ‖Q f₀‖ + ‖Q ((f : X) - f₀)‖ := by rw [map_sub]
      _ ≤ ‖Q f₀‖ + ‖Q‖ * δ := add_le_add le_rfl
        ((Q.le_opNorm _).trans (mul_le_mul_of_nonneg_left hf (norm_nonneg Q)))
  constructor
  · intro u v hu hv
    have ha_lip : ∀ z, ‖z‖ ≤ R → ∀ w, ‖w‖ ≤ R →
        ‖alpha f t z - alpha f t w‖ ≤ (L : ℝ) * ‖z - w‖ := by
      intro z hz w hw
      simpa only [dist_eq_norm] using (halip f t ht).dist_le_mul z
        (by simpa only [Metric.mem_closedBall, dist_zero_right] using hz) w
        (by simpa only [Metric.mem_closedBall, dist_zero_right] using hw)
    have hB_lip : ∀ z, ‖z‖ ≤ R → ∀ w, ‖w‖ ≤ R →
        ‖reaction f t z - reaction f t w‖ ≤ (M : ℝ) * ‖z - w‖ := by
      intro z hz w hw
      simpa only [dist_eq_norm] using (hreaction f t ht).dist_le_mul z
        (by simpa only [Metric.mem_closedBall, dist_zero_right] using hz) w
        (by simpa only [Metric.mem_closedBall, dist_zero_right] using hw)
    have hraw := recentered_tame_estimate m Q J D d q
      (fun t z => alpha f t (z - J f)) (fun t z => reaction f t (z - J f)) (f : X) t
      (by simpa only [add_sub_cancel_left] using ha_lip)
      (by simpa only [add_sub_cancel_left] using haclose f t ht)
      (by simpa only [add_sub_cancel_left] using hB_lip) hu hv
    rw [shifted_remainder_eq_recentered_add, shifted_remainder_eq_recentered_add,
      add_sub_add_right_eq_sub, add_sub_add_right_eq_sub]
    refine hraw.trans ?_
    simp only [NNReal.coe_add, NNReal.coe_mul, coe_nnnorm, Real.coe_toNNReal _ hCq]
    gcongr
  · have ha0 : ‖alpha f t 0‖ ≤ ‖q‖ + (K : ℝ) * R := by
      exact (norm_le_norm_add_norm_sub' _ q).trans
        (add_le_add le_rfl (haclose f t ht 0 (by simpa only [norm_zero] using hR)))
    have hB0 : ‖reaction f t 0‖ ≤ ‖b₀‖ + (M₀ : ℝ) * R :=
      (norm_le_norm_add_norm_sub' _ b₀).trans (add_le_add le_rfl (hreaction_zero f t ht))
    simp only [shiftedRemainder, map_zero, zero_add, sub_zero]
    calc
      ‖m (alpha f t 0) (Q (f : X)) + reaction f t 0‖ ≤
          ‖m (alpha f t 0) (Q (f : X))‖ + ‖reaction f t 0‖ := norm_add_le _ _
      _ ≤ ‖m‖ * (‖q‖ + (K : ℝ) * R) * (‖Q f₀‖ + ‖Q‖ * δ) +
          (‖b₀‖ + (M₀ : ℝ) * R) :=
        add_le_add (m.le_of_opNorm₂_le_of_le le_rfl ha0 hQf) hB0
      _ = _ := by ring

end DifferentialGeometry.Analysis.Parabolic
end
-- ====== end DifferentialGeometry/Analysis/Parabolic/QuasiLinear/TensorMaximalRegularity/Nemytskii/ShiftedTame.lean ======

-- ====== begin DifferentialGeometry/Analysis/Parabolic/QuasiLinear/TensorMaximalRegularity/Nemytskii/ShiftedTimeDependent.lean ======
section


noncomputable section
open MeasureTheory Set Filter
namespace DifferentialGeometry.Analysis.Parabolic
open DifferentialGeometry.Analysis.Parabolic.QuasiLinear

variable {A X Y Z : Type*}
  [SeminormedAddCommGroup A] [NormedSpace ℝ A]
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [SeminormedAddCommGroup Z] [NormedSpace ℝ Z]

theorem shiftedRemainder_timeNemyMeas
    (m : A →L[ℝ] Y →L[ℝ] Y)
    (Q : X →L[ℝ] Y) (J : X →L[ℝ] Z) (D : Z →L[ℝ] Y)
    (d : Y →L[ℝ] Y) (q : A)
    (alpha : ℝ → Z → A) (reaction : ℝ → Z → Y) (f : X)
    {R τ : ℝ} {S : Set X} (hzero : (0 : X) ∈ S)
    (hS : ∀ u : S, ‖J (u : X)‖ ≤ R)
    (ha : Continuous (fun p : Set.Icc (0 : ℝ) τ × Metric.closedBall (0 : Z) R =>
      alpha p.1 p.2))
    (hB : Continuous (fun p : Set.Icc (0 : ℝ) τ × Metric.closedBall (0 : Z) R =>
      reaction p.1 p.2)) :
    Continuous (fun p : Set.Icc (0 : ℝ) τ × S =>
      shiftedRemainder m Q J D d q alpha reaction f p.1 (p.2 : X)) ∧
      TimeNemyMeas hzero
        (fun t (u : S) => shiftedRemainder m Q J D d q alpha reaction f t (u : X)) τ := by
  let hj : S → Metric.closedBall (0 : Z) R := fun u =>
    ⟨J (u : X), by simpa only [Metric.mem_closedBall, dist_zero_right] using hS u⟩
  have hjc : Continuous hj :=
    (J.continuous.comp continuous_subtype_val).subtype_mk _
  have hJ : Continuous (fun p : Set.Icc (0 : ℝ) τ × S => J (p.2 : X)) :=
    J.continuous.comp (continuous_subtype_val.comp continuous_snd)
  have hQ : Continuous (fun p : Set.Icc (0 : ℝ) τ × S => Q (p.2 : X)) :=
    Q.continuous.comp (continuous_subtype_val.comp continuous_snd)
  have ha' : Continuous (fun p : Set.Icc (0 : ℝ) τ × S => alpha p.1 (J (p.2 : X))) :=
    ha.comp (continuous_fst.prodMk (hjc.comp continuous_snd))
  have hB' : Continuous (fun p : Set.Icc (0 : ℝ) τ × S => reaction p.1 (J (p.2 : X))) :=
    hB.comp (continuous_fst.prodMk (hjc.comp continuous_snd))
  have hN : Continuous (fun p : Set.Icc (0 : ℝ) τ × S =>
      m (alpha p.1 (J (p.2 : X)) - q) (Q (p.2 : X)) +
      m (alpha p.1 (J (p.2 : X))) (Q f) +
      reaction p.1 (J (p.2 : X)) - d (D (J (p.2 : X)))) :=
    ((((m.continuous.comp (ha'.sub continuous_const)).clm_apply hQ).add
      ((m.continuous.comp ha').clm_apply continuous_const)).add hB').sub
        (d.continuous.comp (D.continuous.comp hJ))
  refine ⟨?_, ?_⟩
  · simpa only [shiftedRemainder] using hN
  · apply QuasiLinear.timeNemy_of_contOn_Icc hzero
    simpa only [shiftedRemainder] using hN

end DifferentialGeometry.Analysis.Parabolic
end
end
-- ====== end DifferentialGeometry/Analysis/Parabolic/QuasiLinear/TensorMaximalRegularity/Nemytskii/ShiftedTimeDependent.lean ======
