/- Adapted from: here:o289
   Original native normal-projection bounds by session x1051,
   Submission/Obl/k4_profile_adapted_potential_completion/CoherentNormalProjection.lean.
   Only accepted library modules are imported; no frozen completion is assumed. -/
import Submission.Lib.K4ChartLifting.NormDensity
import Submission.Lib.K4PotentialStripAtlas.NativeBaseCells
import Submission.Lib.K4ModelReduction.ProjectionSmoothing

/-! Original volume ceilings in native time/normal coordinates, with
exact duration-times-area Jacobian and actual transverse-width cost. -/

noncomputable section

namespace Submission.Lib.K4NativeNormalProjection

open Set MeasureTheory
open Submission.Lib.K4ChartLifting (Frame)
open Submission.Lib.K4PotentialStripAtlas.Narrowing
open Submission.Lib.K4FinitePlankAtlases
open scoped RealInnerProductSpace


abbrev P2 := EuclideanSpace ℝ (Fin 2)
abbrev P3 := EuclideanSpace ℝ (Fin 3)
abbrev Ev := Submission.Lib.K4ChartLifting.Incidence
abbrev obs := Submission.Lib.K4ChartLifting.obs

/- Perpendicular-axis helpers adapted from this LOT tree o220,
   Submission/Obl/k4_angular_normal_pair_preparation/NormalAxes.lean;
   that file attributes these helpers to o104/x0472, SpineFrames.lean. -/
def perp (a : P2) : P2 := WithLp.toLp 2 ![-a 1, a 0]

private theorem norm_sq_two (a : P2) : ‖a‖ ^ 2 = a 0 ^ 2 + a 1 ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity)]
  simp [Fin.sum_univ_two, sq_abs]

theorem norm_perp (a : P2) : ‖perp a‖ = ‖a‖ := by
  have h1 := norm_sq_two (perp a)
  have h2 := norm_sq_two a
  change ‖perp a‖ ^ 2 = (-a 1) ^ 2 + a 0 ^ 2 at h1
  have hs : ‖perp a‖ ^ 2 = ‖a‖ ^ 2 := by rw [h1, h2]; ring
  nlinarith [norm_nonneg (perp a), norm_nonneg a]

theorem inner_perp_self (a : P2) : inner ℝ a (perp a) = 0 := by
  simp [perp, PiLp.inner_apply, Fin.sum_univ_two]
  ring

def pairBase (x : P3) : ℝ × ℝ := (x 0, x 1)

theorem pairPlane_measurePreserving :
    MeasurePreserving (fun x : P2 => (x 0, x 1)) volume volume := by
  exact (volume_preserving_finTwoArrow ℝ).comp (PiLp.volume_preserving_ofLp (Fin 2))

theorem measurable_pairBase : Measurable pairBase := by
  change Measurable (fun x : P3 => (x 0, x 1))
  exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).measurable.prodMk
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).measurable

/-- Integrating out an ACTUALLY bounded transverse coordinate costs its
literal interval length. No probability normalization is performed. -/
theorem coordinate_projection_cap (μ : Measure P3) (C : ENNReal)
    (hdom : μ ≤ C • volume) (K : ℝ) (hbox : ∀ᵐ x ∂μ, |x 2| ≤ K) :
    μ.map pairBase ≤ (C * ENNReal.ofReal (2 * K)) • volume := by
  have hproj : μ.map Submission.Lib.K4ModelReduction.baseProjection ≤
      (C * ENNReal.ofReal (2 * K)) • volume := by
    apply Measure.le_iff.mpr
    intro U hU
    rw [Measure.map_apply Submission.Lib.K4ModelReduction.baseProjection_measurable hU]
    have heq : μ (Submission.Lib.K4ModelReduction.baseProjection ⁻¹' U) =
        μ {x : P3 | x 2 ∈ Icc (-K) K ∧
          Submission.Lib.K4ModelReduction.baseProjection x ∈ U} := by
      apply measure_congr
      filter_upwards [hbox] with x hx
      have hb : x 2 ∈ Icc (-K) K := abs_le.mp hx
      simp only [mem_preimage, hb, true_and]
    rw [heq, Measure.smul_apply, smul_eq_mul]
    calc
      _ ≤ (C • volume) {x : P3 | x 2 ∈ Icc (-K) K ∧
          Submission.Lib.K4ModelReduction.baseProjection x ∈ U} := hdom _
      _ = (C * ENNReal.ofReal (2 * K)) * volume U := by
        rw [Measure.smul_apply, smul_eq_mul]
        have hv := Submission.Lib.K4ModelReduction.base_cylinder_volume 0 K U hU
        simp only [zero_sub, zero_add] at hv
        rw [hv, mul_assoc]
  have hpair := Measure.map_mono hproj pairPlane_measurePreserving.measurable
  rw [Measure.map_smul, pairPlane_measurePreserving.map_eq,
    Measure.map_map pairPlane_measurePreserving.measurable
      Submission.Lib.K4ModelReduction.baseProjection_measurable] at hpair
  exact hpair
  all_goals exact pairPlane_measurePreserving.measurable.aemeasurable

theorem frame_base_cap (μ : Measure P3) (C : ENNReal) (hdom : μ ≤ C • volume)
    (F : Frame) (hq : F.q ≠ 0) (hD : IsUnit F.D.det) :
    μ.map F.obsBase ≤ (C * ENNReal.ofReal |F.obsMatrix.det|⁻¹) • volume := by
  have hh := Measure.map_mono hdom F.measurable_obsBase
  rwa [Measure.map_smul, F.map_obsBase_volume hq hD, smul_smul] at hh
  exact F.measurable_obsBase.aemeasurable

def rotation (n : P2) : Frame where
  t₀ := 0
  q := 1
  c := 0
  u := 0
  D := plankFrame 1 1 n (perp n)

theorem rotation_det (n : P2) (hn : ‖n‖ = 1) : |(rotation n).D.det| = 1 := by
  simpa only [rotation, one_mul] using plankFrame_abs_det
    (by norm_num : (0 : ℝ) < 1) (by norm_num : (0 : ℝ) < 1)
    hn ((norm_perp n).trans hn) (inner_perp_self n)

theorem rotation_volume (n : P2) (hn : ‖n‖ = 1) :
    Measure.map (rotation n).obsBase volume = volume := by
  have hd : IsUnit (rotation n).D.det := isUnit_iff_ne_zero.mpr (by
    intro hz
    have hh := rotation_det n hn
    rw [hz, abs_zero] at hh
    exact zero_ne_one hh)
  rw [(rotation n).map_obsBase_volume (by norm_num [rotation]) hd]
  have hj : |(rotation n).obsMatrix.det|⁻¹ = 1 := by
    rw [Frame.det_obsMatrix, Matrix.det_nonsing_inv, Ring.inverse_eq_inv']
    simp only [rotation, inv_one, one_mul, abs_inv, inv_inv]
    exact rotation_det n hn
  rw [hj, ENNReal.ofReal_one, one_smul]

def spatial (x : P3) : P2 := WithLp.toLp 2 ![x 1, x 2]

theorem rotation_coordinates (n : P2) (hn : ‖n‖ = 1) (x : P3) :
    (rotation n).obsBase x =
      WithLp.toLp 2 ![x 0, inner ℝ (spatial x) n, inner ℝ (spatial x) (perp n)] := by
  have hi := plankFrame_inverse (by norm_num : (1 : ℝ) ≠ 0)
    (by norm_num : (1 : ℝ) ≠ 0) hn ((norm_perp n).trans hn) (inner_perp_self n)
  unfold Frame.obsBase
  change WithLp.toLp 2 _ = _
  dsimp only [rotation]
  rw [hi]
  ext i
  fin_cases i <;> simp [plankFrameInverse, spatial, PiLp.inner_apply, Fin.sum_univ_two]

/-- A real native frame and a unit spatial normal turn an original
three-dimensional base ceiling into a planar ceiling, with its exact
frame Jacobian and actual transverse chart width. -/
theorem native_normal_cap (μ : Measure P3) (C : ENNReal) (hdom : μ ≤ C • volume)
    (F : Frame) (hq : F.q ≠ 0) (hD : IsUnit F.D.det)
    (n : P2) (hn : ‖n‖ = 1) (K : ℝ)
    (hbox : ∀ᵐ x ∂μ, ‖spatial (F.obsBase x)‖ ≤ K) :
    μ.map (fun x => ((F.obsBase x) 0, inner ℝ (spatial (F.obsBase x)) n)) ≤
      ((C * ENNReal.ofReal |F.obsMatrix.det|⁻¹) * ENNReal.ofReal (2 * K)) • volume := by
  let T := (rotation n).obsBase ∘ F.obsBase
  have hT : Measurable T := (rotation n).measurable_obsBase.comp F.measurable_obsBase
  have hTdom : μ.map T ≤ (C * ENNReal.ofReal |F.obsMatrix.det|⁻¹) • volume := by
    have hh := Measure.map_mono (frame_base_cap μ C hdom F hq hD)
      (rotation n).measurable_obsBase
    rwa [Measure.map_smul, rotation_volume n hn,
      Measure.map_map (rotation n).measurable_obsBase F.measurable_obsBase] at hh
    exact (rotation n).measurable_obsBase.aemeasurable
  have hTbox : ∀ᵐ x ∂μ.map T, |x 2| ≤ K := by
    apply (ae_map_iff hT.aemeasurable
      (measurableSet_le (EuclideanSpace.proj (2 : Fin 3)).measurable.abs measurable_const)).mpr
    filter_upwards [hbox] with x hx
    change |((rotation n).obsBase (F.obsBase x)) 2| ≤ K
    rw [rotation_coordinates n hn]
    exact (abs_real_inner_le_norm _ _).trans
      (by simpa only [norm_perp, hn, mul_one] using hx)
  have hh := coordinate_projection_cap (μ.map T)
    (C * ENNReal.ofReal |F.obsMatrix.det|⁻¹) hTdom K hTbox
  rw [Measure.map_map measurable_pairBase hT] at hh
  have heq : pairBase ∘ T =
      fun x => ((F.obsBase x) 0, inner ℝ (spatial (F.obsBase x)) n) := by
    funext x
    change pairBase ((rotation n).obsBase (F.obsBase x)) = _
    rw [rotation_coordinates n hn]
    rfl
  rwa [heq] at hh


/-- The native base Jacobian is exactly original duration times spatial
area; no incoming format exponent enters this factor. -/
theorem frame_jacobian (F : Frame) :
    |F.obsMatrix.det|⁻¹ = |F.q| * |F.D.det| := by
  rw [Frame.det_obsMatrix, Matrix.det_nonsing_inv, Ring.inverse_eq_inv',
    abs_mul, abs_inv, abs_inv, mul_inv_rev, inv_inv, inv_inv]
  ring

def physicalBase (z : Ev) : P3 := (obs 1 1 z).1

theorem measurable_physicalBase : Measurable physicalBase :=
  (Submission.Lib.K4ChartLifting.measurable_obs 1 1).fst

theorem measurable_spatial : Measurable spatial := by
  apply (PiLp.volume_preserving_toLp (Fin 2)).measurable.comp
  apply measurable_pi_iff.mpr
  intro i
  fin_cases i
  · exact (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).measurable
  · exact (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).measurable

theorem spatial_physicalBase (F : Frame) (z : Ev) :
    spatial (F.obsBase (physicalBase z)) = packetPosition F.D F.c F.u z.1 z.2 := by
  have hb : (fun j : Fin 3 => (F.obsBase (physicalBase z)) j) =
      Submission.Lib.K4PotentialStripAtlas.PacketBaseDiameter.baseAt F z.1 z.2 :=
    Submission.Lib.K4PotentialStripAtlas.NativeBaseCells.baseAt_observed F 1 1 z
  ext j
  fin_cases j
  · exact congrFun hb (1 : Fin 3)
  · exact congrFun hb (2 : Fin 3)

def normalProjection (F : Frame) (n : P2) (z : Ev) : ℝ × ℝ :=
  ((F.obsBase (physicalBase z)) 0, inner ℝ (spatial (F.obsBase (physicalBase z))) n)

/-- The projection uses the native time and actual normalized normal
position. The original hidden coordinate has not been conditioned. -/
theorem normalProjection_eq (F : Frame) (n : P2) (z : Ev) :
    normalProjection F n z = ((z.2 - F.t₀) / F.q,
      inner ℝ (packetPosition F.D F.c F.u z.1 z.2) n) := by
  simp only [normalProjection, spatial_physicalBase]
  rfl

theorem event_normal_cap (ρ : Measure Ev) (C : ENNReal)
    (hdom : ρ.map physicalBase ≤ C • volume)
    (F : Frame) (hq : F.q ≠ 0) (hD : IsUnit F.D.det)
    (n : P2) (hn : ‖n‖ = 1) (K : ℝ)
    (hbox : ∀ᵐ z ∂ρ, ‖packetPosition F.D F.c F.u z.1 z.2‖ ≤ K) :
    ρ.map (normalProjection F n) ≤
      ((C * ENNReal.ofReal |F.obsMatrix.det|⁻¹) * ENNReal.ofReal (2 * K)) • volume := by
  have hm : Measurable (fun x : P3 => ‖spatial (F.obsBase x)‖) :=
    (measurable_spatial.comp F.measurable_obsBase).norm
  have hbox' : ∀ᵐ x ∂ρ.map physicalBase, ‖spatial (F.obsBase x)‖ ≤ K := by
    apply (ae_map_iff measurable_physicalBase.aemeasurable
      (measurableSet_le hm measurable_const)).mpr
    simpa only [spatial_physicalBase] using hbox
  have hh := native_normal_cap (ρ.map physicalBase) C hdom F hq hD n hn K hbox'
  have hproj : Measurable (fun x : P3 =>
      ((F.obsBase x) 0, inner ℝ (spatial (F.obsBase x)) n)) :=
    ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).measurable.comp F.measurable_obsBase).prodMk
      ((measurable_spatial.comp F.measurable_obsBase).inner measurable_const)
  rw [Measure.map_map hproj measurable_physicalBase] at hh
  exact hh

end Submission.Lib.K4NativeNormalProjection
