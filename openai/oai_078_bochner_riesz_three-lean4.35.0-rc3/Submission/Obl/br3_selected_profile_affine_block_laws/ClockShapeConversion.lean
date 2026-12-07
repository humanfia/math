/-
Adapted from this LOT tree, obligation o134, branch x0483, commit 816af6ce246dc5efa8c94c79dbfa5a54fcc08539.
Source: Submission/Obl/br3_selected_critical_information_profile/ClockShapeConversion.lean.
Relocated to o210 by x0837; all earlier attributions are retained below.
-/

/-
Adapted from this LOT tree, obligation o063, branch x0237, commit bdcfae2.
Source: Submission/Obl/br3_compact_positive_aspect_rate_improvement/ClockShapeConversion.lean. Written in this workspace by x0237.
Original attributions retained below; relocated to o134 by x0483.
-/

import Submission.Obl.br3_selected_profile_affine_block_laws.ClockShapeGeometry
import Submission.Obl.br3_selected_profile_affine_block_laws.ClockEntropy
import Submission.Lib.BR3ScalarExpansion
import Submission.Lib.BR3PacketCut.IntersectionEntropy
import Submission.Lib.BR3ApertureCoherence.FiniteLawScores
import Submission.Lib.BR3ApertureCoherence.CoarseScoreSplitting
import Submission.Lib.BR3PacketAssembly.AlmostEverywhere

namespace Submission.Obl.br3_selected_profile_affine_block_laws

open scoped Classical
open Finset MeasureTheory
open Submission.Lib.BR3Transport
open Submission.Lib.BR3RootSupremum
open Submission.Lib.BR3ApertureCoherence
open Submission.Lib.BR3PacketFinite.Information

/-- Four target coordinates, each normalized by its own target width.
The frame is already determined by the retained old label. -/
noncomputable def targetCoordinates {N M : ℕ} (B A P : ℝ)
    (old : Fin N → Fin M) (Q : Fin M → ℂ) (V W : Fin N → ℂ) (ω : Fin N) : Fin 4 → ℝ :=
  ![((V ω * Q (old ω)).re) / B, ((V ω * Q (old ω)).im) / A,
    ((W ω * Q (old ω)).re) / (B * P), ((W ω * Q (old ω)).im) / (A * P)]

/-- The actual converted observation keeps the entire old label and
records the four target floor cells. -/
structure ClockShapeCode {N M : ℕ} (B A P : ℝ)
    (old : Fin N → Fin M) (Q : Fin M → ℂ) (V W : Fin N → ℂ) where
  m : ℕ
  obs : Fin N → Fin m
  oldLabel : Fin m → Fin M
  index : Fin m → Fin 4 → ℤ
  decode_injective : Function.Injective (fun j => (oldLabel j, index j))
  old_eq : ∀ ω, oldLabel (obs ω) = old ω
  index_eq : ∀ ω i, index (obs ω) i = ⌊targetCoordinates B A P old Q V W ω i⌋

noncomputable def makeClockShapeCode {N M : ℕ} (B A P : ℝ)
    (old : Fin N → Fin M) (Q : Fin M → ℂ) (V W : Fin N → ℂ) :
    ClockShapeCode B A P old Q V W := by
  classical
  let index (ω : Fin N) := fun i : Fin 4 => ⌊targetCoordinates B A P old Q V W ω i⌋
  let values := univ.image (fun ω => (old ω, index ω))
  let D := {v // v ∈ values}
  let E := (Fintype.equivFin D).symm
  let d (ω : Fin N) : D := ⟨(old ω, index ω), mem_image.mpr ⟨ω, mem_univ _, rfl⟩⟩
  let obs := fun ω => E.symm (d ω)
  have hdecode (ω : Fin N) : E (obs ω) = d ω := E.apply_symm_apply (d ω)
  exact {
    m := Fintype.card D
    obs := obs
    oldLabel := fun j => (E j).val.1
    index := fun j => (E j).val.2
    decode_injective := fun _ _ h => E.injective (Subtype.ext h)
    old_eq := fun ω => by simp only [hdecode]; rfl
    index_eq := fun ω i => by simp only [hdecode]; rfl
  }

/-- The lower endpoints of two scalar floor cells give an exact-width
rectangle in a unit frame. The scalar floor estimate is imported. -/
theorem rectangle_of_floor_cells {v Q : ℂ} {B A : ℝ}
    (hB : 0 < B) (hA : 0 < A) (hQ : ‖Q‖ = 1) (k l : ℤ)
    (hk : k = ⌊(v * Q).re / B⌋) (hl : l = ⌊(v * Q).im / A⌋) :
    InRectangle v (Complex.mk ((k : ℝ) * B) ((l : ℝ) * A) / Q) Q B A := by
  have hQ0 : Q ≠ 0 := by intro hz; simp [hz] at hQ
  have heq : (v - Complex.mk ((k : ℝ) * B) ((l : ℝ) * A) / Q) * Q =
      v * Q - Complex.mk ((k : ℝ) * B) ((l : ℝ) * A) := by
    field_simp
  unfold InRectangle
  rw [heq]
  constructor
  · change |(v * Q).re - (k : ℝ) * B| ≤ B
    rw [hk]
    simpa only [Real.dist_eq, mul_comm] using
      Submission.Lib.BR3ScalarExpansion.dist_floor_bin_le hB (v * Q).re
  · change |(v * Q).im - (l : ℝ) * A| ≤ A
    rw [hl]
    simpa only [Real.dist_eq, mul_comm] using
      Submission.Lib.BR3ScalarExpansion.dist_floor_bin_le hA (v * Q).im

/-- Normalized coordinate differences read the four sides of the two
rectangles directly. Each coordinate keeps its own target scale. -/
theorem normalized_pair_coordinates_bound {B A P R : ℝ} {v w z u Q : ℂ}
    (hB : 0 < B) (hA : 0 < A) (hP : 0 < P)
    (hv : InRectangle v z Q (R * B) (R * A))
    (hw : InRectangle w u Q (R * (B * P)) (R * (A * P))) (i : Fin 4) :
    |(![(v * Q).re / B, (v * Q).im / A, (w * Q).re / (B * P), (w * Q).im / (A * P)] i) -
      (![(z * Q).re / B, (z * Q).im / A, (u * Q).re / (B * P), (u * Q).im / (A * P)] i)| ≤ R := by
  have hdiv {x y S : ℝ} (hS : 0 < S) (hxy : |x - y| ≤ R * S) : |x / S - y / S| ≤ R := by
    rw [← sub_div, abs_div, abs_of_pos hS]
    exact (div_le_iff₀ hS).mpr hxy
  fin_cases i
  · exact hdiv hB (by simpa only [sub_mul, Complex.sub_re] using hv.1)
  · exact hdiv hA (by simpa only [sub_mul, Complex.sub_im] using hv.2)
  · exact hdiv (mul_pos hB hP) (by simpa only [sub_mul, Complex.sub_re] using hw.1)
  · exact hdiv (mul_pos hA hP) (by simpa only [sub_mul, Complex.sub_im] using hw.2)

/-- The reference point for the converted target cells follows the old
position center by the precise change of clock times the velocity center. -/
noncomputable def clockShapeReference {M : ℕ} (ρ br ar r : ℝ)
    (R z w : Fin M → ℂ) (ct cr : Fin M → ℝ) : Fin M → Fin 4 → ℝ :=
  targetCoordinates (ρ ^ br) (ρ ^ ar) (ρ ^ r) id (targetFrame ρ br ar R) z
    (fun j => w j + (cr j - ct j) • z j)

theorem clock_shape_coordinate_uncertainty {N M n : ℕ} {ρ bt aₜ br ar t r : ℝ}
    (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (hba : bt ≤ aₜ) (hrt : r ≤ t)
    (old : Fin N → Fin M) (T : Fin N → Fin n) (V A₀ : Fin n → ℂ)
    (R z w : Fin M → ℂ) (ct cr : Fin M → ℝ) (hR : ∀ j, ‖R j‖ = 1)
    (ω : Fin N) (hshift : |cr (old ω) - ct (old ω)| ≤ ρ ^ r)
    (hv : InRectangle (V (T ω)) (z (old ω)) (R (old ω)) (ρ ^ bt) (ρ ^ aₜ))
    (hp : InRectangle (A₀ (T ω) + ct (old ω) • V (T ω)) (w (old ω)) (R (old ω))
      (ρ ^ (bt + t)) (ρ ^ (aₜ + t))) :
    ∀ i, |targetCoordinates (ρ ^ br) (ρ ^ ar) (ρ ^ r) old (targetFrame ρ br ar R)
        (fun ω => V (T ω)) (fun ω => A₀ (T ω) + cr (old ω) • V (T ω)) ω i -
      clockShapeReference ρ br ar r R z w ct cr (old ω) i| ≤
        130 * ρ ^ (-(|br - bt| + |ar - aₜ|)) := by
  have hh := clock_shape_uncertainty hρ hρ1 hba hrt (hR _)
    (targetFrame_norm ρ br ar R hR _) (targetFrame_close hρ R _) hshift hv hp
  dsimp only at hh
  intro i
  have hv' : InRectangle (V (T ω)) (z (old ω)) (targetFrame ρ br ar R (old ω))
      ((130 * ρ ^ (-(|br - bt| + |ar - aₜ|))) * ρ ^ br)
      ((130 * ρ ^ (-(|br - bt| + |ar - aₜ|))) * ρ ^ ar) := hh.1
  have hw' : InRectangle (A₀ (T ω) + cr (old ω) • V (T ω))
      (w (old ω) + (cr (old ω) - ct (old ω)) • z (old ω)) (targetFrame ρ br ar R (old ω))
      ((130 * ρ ^ (-(|br - bt| + |ar - aₜ|))) * (ρ ^ br * ρ ^ r))
      ((130 * ρ ^ (-(|br - bt| + |ar - aₜ|))) * (ρ ^ ar * ρ ^ r)) := by
    simpa only [Real.rpow_add hρ] using hh.2
  simpa only [targetCoordinates, clockShapeReference, id_eq] using
    normalized_pair_coordinates_bound (Real.rpow_pos_of_pos hρ br) (Real.rpow_pos_of_pos hρ ar)
      (Real.rpow_pos_of_pos hρ r) hv' hw' i

namespace ClockShapeCode

/-- Once the particle is given, the four recorded target cells are
determined by the retained old observation. -/
theorem obs_factorsThrough {n N M : ℕ} {B A P : ℝ}
    (T : Fin N → Fin n) (old : Fin N → Fin M) (Q : Fin M → ℂ)
    (V : Fin n → ℂ) (W : Fin n → Fin M → ℂ)
    (C : ClockShapeCode B A P old Q (V ∘ T) (fun ω => W (T ω) (old ω))) :
    C.obs.FactorsThrough (fun ω => (T ω, old ω)) := by
  intro ω ω' heq
  have hT := congrArg Prod.fst heq
  have hold := congrArg Prod.snd heq
  change T ω = T ω' at hT
  change old ω = old ω' at hold
  apply C.decode_injective
  apply Prod.ext
  · change C.oldLabel (C.obs ω) = C.oldLabel (C.obs ω')
    rw [C.old_eq, C.old_eq, hold]
  · funext i
    change C.index (C.obs ω) i = C.index (C.obs ω') i
    rw [C.index_eq, C.index_eq]
    simp only [targetCoordinates, Function.comp_apply, hT, hold]

/-- Adding the actual target cells preserves conditional dependence
with every other observation when the original particle is conditioned
on. This remains exact after arbitrary sample-law changes. -/
theorem information_eq_old {n N M k : ℕ} {B A P : ℝ}
    (p : Fin N → ℝ) (T : Fin N → Fin n) (old : Fin N → Fin M)
    (Q : Fin M → ℂ) (V : Fin n → ℂ) (W : Fin n → Fin M → ℂ)
    (hp : ∀ ω, 0 ≤ p ω) (hprob : ∑ ω, p ω = 1) (X : Fin N → Fin k)
    (C : ClockShapeCode B A P old Q (V ∘ T) (fun ω => W (T ω) (old ω))) :
    information (tableMeasure p) X C.obs T = information (tableMeasure p) X old T := by
  have : IsProbabilityMeasure (tableMeasure p) := tableMeasure_probability p hp hprob
  have hn : Nonempty (Fin N) := nonempty_of_isProbabilityMeasure (tableMeasure p)
  let recover := Function.extend (fun ω => (T ω, old ω)) C.obs
    (fun _ => C.obs (Classical.choice hn))
  have hrecover (ω : Fin N) : recover (T ω, old ω) = C.obs ω :=
    (C.obs_factorsThrough T old Q V W).extend_apply _ ω
  have hh := conditional_congr_right_ae (tableMeasure p) X
    (fun ω => (C.obs ω, T ω)) (fun ω => (old ω, T ω))
    Measurable.of_discrete Measurable.of_discrete Measurable.of_discrete
    (fun q => (C.oldLabel q.1, q.2)) (fun q => (recover (q.2, q.1), q.2))
    (Filter.Eventually.of_forall (fun ω => Prod.ext (C.old_eq ω).symm rfl))
    (Filter.Eventually.of_forall (fun ω => Prod.ext (hrecover ω).symm rfl))
  rw [information_eq_conditional, information_eq_conditional, hh]

noncomputable def velocityCenter {N M : ℕ} {B A P : ℝ}
    {old : Fin N → Fin M} {Q : Fin M → ℂ} {V W : Fin N → ℂ}
    (C : ClockShapeCode B A P old Q V W) (j : Fin C.m) : ℂ :=
  Complex.mk ((C.index j 0 : ℝ) * B) ((C.index j 1 : ℝ) * A) / Q (C.oldLabel j)

noncomputable def positionCenter {N M : ℕ} {B A P : ℝ}
    {old : Fin N → Fin M} {Q : Fin M → ℂ} {V W : Fin N → ℂ}
    (C : ClockShapeCode B A P old Q V W) (j : Fin C.m) : ℂ :=
  Complex.mk ((C.index j 2 : ℝ) * (B * P)) ((C.index j 3 : ℝ) * (A * P)) / Q (C.oldLabel j)

theorem compat {N M : ℕ} {B A P : ℝ}
    {old : Fin N → Fin M} {Q : Fin M → ℂ} {V W : Fin N → ℂ}
    (C : ClockShapeCode B A P old Q V W) (hB : 0 < B) (hA : 0 < A) (hP : 0 < P)
    (hQ : ∀ j, ‖Q j‖ = 1) (ω : Fin N) :
    InRectangle (V ω) (C.velocityCenter (C.obs ω)) (Q (C.oldLabel (C.obs ω))) B A ∧
      InRectangle (W ω) (C.positionCenter (C.obs ω)) (Q (C.oldLabel (C.obs ω))) (B * P) (A * P) := by
  constructor
  · apply rectangle_of_floor_cells hB hA (hQ _)
    · simpa [targetCoordinates, C.old_eq] using C.index_eq ω 0
    · simpa [targetCoordinates, C.old_eq] using C.index_eq ω 1
  · apply rectangle_of_floor_cells (mul_pos hB hP) (mul_pos hA hP) (hQ _)
    · simpa [targetCoordinates, C.old_eq] using C.index_eq ω 2
    · simpa [targetCoordinates, C.old_eq] using C.index_eq ω 3

/-- A current-law coordinate uncertainty bound gives the full conditional
entropy cost of the converted observation, including its retained old label. -/
theorem conditional_entropy_of_uncertainty {N M : ℕ} {B A P ρ D R : ℝ}
    {old : Fin N → Fin M} {Q : Fin M → ℂ} {V W : Fin N → ℂ}
    (C : ClockShapeCode B A P old Q V W)
    (μ : Measure (Fin N)) [IsProbabilityMeasure μ]
    (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (hD : 0 ≤ D) (hR : 0 ≤ R)
    (reference : Fin M → Fin 4 → ℝ)
    (huncertainty : ∀ᵐ ω ∂μ, ∀ i,
      |targetCoordinates B A P old Q V W ω i - reference (old ω) i| ≤ R * ρ ^ (-D)) :
    conditional μ C.obs old ≤ 4 * (D * Real.log (1 / ρ) + Real.log (2 * R + 5)) := by
  have : Nonempty (Fin C.m) := (nonempty_of_isProbabilityMeasure μ).map C.obs
  have hh := Submission.Lib.BR3PacketCut.Information.conditional_grid_entropy_of_known_label
    μ C.obs old C.index C.oldLabel id C.decode_injective
    (Filter.Eventually.of_forall C.old_eq) (targetCoordinates B A P old Q V W) reference
    hρ hρ1 hD hR (a := 0)
    (by intro ω i; simpa only [Real.rpow_zero, div_one] using C.index_eq ω i)
    (by simpa only [zero_sub] using huncertainty)
  simpa only [Fintype.card_fin, Nat.cast_ofNat] using hh

/-- The earlier-clock/target-shape conversion has a uniform conditional
entropy cost on EVERY current law with the original positive support. -/
theorem conditional_entropy_clock_shape {n N M : ℕ} {ρ bt aₜ br ar t r : ℝ}
    (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (hba : bt ≤ aₜ) (hrt : r ≤ t)
    (p : Fin N → ℝ) (T : Fin N → Fin n) (old : Fin N → Fin M) (V A₀ : Fin n → ℂ)
    (R z w : Fin M → ℂ) (ct cr : Fin M → ℝ) (hR : ∀ j, ‖R j‖ = 1)
    (hp : ∀ ω, 0 ≤ p ω) (hprob : ∑ ω, p ω = 1)
    (hshift : ∀ ω, 0 < p ω → |cr (old ω) - ct (old ω)| ≤ ρ ^ r)
    (hgeom : ∀ ω, 0 < p ω →
      InRectangle (V (T ω)) (z (old ω)) (R (old ω)) (ρ ^ bt) (ρ ^ aₜ) ∧
      InRectangle (A₀ (T ω) + ct (old ω) • V (T ω)) (w (old ω)) (R (old ω))
        (ρ ^ (bt + t)) (ρ ^ (aₜ + t)))
    (C : ClockShapeCode (ρ ^ br) (ρ ^ ar) (ρ ^ r) old (targetFrame ρ br ar R)
      (fun ω => V (T ω)) (fun ω => A₀ (T ω) + cr (old ω) • V (T ω))) :
    conditional (tableMeasure p) C.obs old ≤
      4 * ((|br - bt| + |ar - aₜ|) * Real.log (1 / ρ) + Real.log 265) := by
  have : IsProbabilityMeasure (tableMeasure p) := tableMeasure_probability p hp hprob
  have huncertainty : ∀ᵐ ω ∂tableMeasure p, ∀ i,
      |targetCoordinates (ρ ^ br) (ρ ^ ar) (ρ ^ r) old (targetFrame ρ br ar R)
        (fun ω => V (T ω)) (fun ω => A₀ (T ω) + cr (old ω) • V (T ω)) ω i -
        clockShapeReference ρ br ar r R z w ct cr (old ω) i| ≤
          130 * ρ ^ (-(|br - bt| + |ar - aₜ|)) := by
    filter_upwards [Submission.Lib.BR3PacketAssembly.Information.tableMeasure_ae_positive p hp] with ω hω
    exact clock_shape_coordinate_uncertainty hρ hρ1 hba hrt old T V A₀ R z w ct cr hR ω
      (hshift ω hω) (hgeom ω hω).1 (hgeom ω hω).2
  have hh := C.conditional_entropy_of_uncertainty (tableMeasure p) hρ hρ1
    (add_nonneg (abs_nonneg _) (abs_nonneg _)) (show (0 : ℝ) ≤ 130 by norm_num)
    (clockShapeReference ρ br ar r R z w ct cr) huncertainty
  convert hh using 1
  norm_num

/-- The converted observation is an actual aperture at the earlier
clock, on the original particle coordinates and current finite law. -/
noncomputable def toAperture {n N M k : ℕ} {ρ br ar r L : ℝ}
    (hρ : 0 < ρ) (hbr : 0 ≤ br) (hba : br ≤ ar) (hL : ar + r ≤ L)
    (p : Fin N → ℝ) (T : Fin N → Fin n) (old : Fin N → Fin M)
    (coarseTime : Fin M → Fin k) (τ : Fin k → ℝ) (V A₀ : Fin n → ℂ) (Q : Fin M → ℂ)
    (hp : ∀ ω, 0 ≤ p ω) (hprob : ∑ ω, p ω = 1)
    (hnorm : ∀ i, ‖V i‖ ≤ 2 ∧ ‖A₀ i‖ ≤ 2) (hQ : ∀ j, ‖Q j‖ = 1)
    (hτ : ∀ j, τ j ∈ Set.Icc (0 : ℝ) 1)
    (hsep : ∀ j l, τ j ≠ τ l → ρ ^ r ≤ |τ j - τ l|)
    (C : ClockShapeCode (ρ ^ br) (ρ ^ ar) (ρ ^ r) old Q (fun ω => V (T ω))
      (fun ω => A₀ (T ω) + τ (coarseTime (old ω)) • V (T ω))) : ApertureData ρ r L := by
  apply apertureOfFiniteLaw p T C.obs V A₀ (fun _ => br) (fun _ => ar)
    (fun j => τ (coarseTime (C.oldLabel j))) (fun j => Q (C.oldLabel j))
    C.velocityCenter C.positionCenter hp hprob hnorm
  · intro j
    exact ⟨hbr, hba, hL, hτ _, hQ _⟩
  · intro j l hjl
    exact hsep _ _ hjl
  · intro ω _
    simpa only [C.old_eq, Real.rpow_add hρ] using
      C.compat (Real.rpow_pos_of_pos hρ _) (Real.rpow_pos_of_pos hρ _) (Real.rpow_pos_of_pos hρ _) hQ ω

/-- The conversion changes neither the particles nor their current law. -/
theorem toAperture_particleLaw {n N M k : ℕ} {ρ br ar r L : ℝ}
    (hρ : 0 < ρ) (hbr : 0 ≤ br) (hba : br ≤ ar) (hL : ar + r ≤ L)
    (p : Fin N → ℝ) (T : Fin N → Fin n) (old : Fin N → Fin M)
    (coarseTime : Fin M → Fin k) (τ : Fin k → ℝ) (V A₀ : Fin n → ℂ) (Q : Fin M → ℂ)
    (hp : ∀ ω, 0 ≤ p ω) (hprob : ∑ ω, p ω = 1)
    (hnorm : ∀ i, ‖V i‖ ≤ 2 ∧ ‖A₀ i‖ ≤ 2) (hQ : ∀ j, ‖Q j‖ = 1)
    (hτ : ∀ j, τ j ∈ Set.Icc (0 : ℝ) 1)
    (hsep : ∀ j l, τ j ≠ τ l → ρ ^ r ≤ |τ j - τ l|)
    (C : ClockShapeCode (ρ ^ br) (ρ ^ ar) (ρ ^ r) old Q (fun ω => V (T ω))
      (fun ω => A₀ (T ω) + τ (coarseTime (old ω)) • V (T ω))) :
    (C.toAperture hρ hbr hba hL p T old coarseTime τ V A₀ Q hp hprob hnorm hQ hτ hsep).μ =
      Submission.Lib.BR3PacketFinite.Information.fiberMass p T := by
  funext i
  unfold toAperture
  exact apertureOfFiniteLaw_particle_marginal ..

theorem toAperture_score {n N M k : ℕ} {ρ br ar r L γ : ℝ}
    (hρ : 0 < ρ) (hρ1 : ρ < 1) (hbr : 0 ≤ br) (hba : br ≤ ar) (hL : ar + r ≤ L)
    (p : Fin N → ℝ) (T : Fin N → Fin n) (old : Fin N → Fin M)
    (coarseTime : Fin M → Fin k) (τ : Fin k → ℝ) (hinj : Function.Injective τ)
    (V A₀ : Fin n → ℂ) (Q : Fin M → ℂ)
    (hp : ∀ ω, 0 ≤ p ω) (hprob : ∑ ω, p ω = 1)
    (hnorm : ∀ i, ‖V i‖ ≤ 2 ∧ ‖A₀ i‖ ≤ 2) (hQ : ∀ j, ‖Q j‖ = 1)
    (hτ : ∀ j, τ j ∈ Set.Icc (0 : ℝ) 1)
    (hsep : ∀ j l, τ j ≠ τ l → ρ ^ r ≤ |τ j - τ l|)
    (C : ClockShapeCode (ρ ^ br) (ρ ^ ar) (ρ ^ r) old Q (fun ω => V (T ω))
      (fun ω => A₀ (T ω) + τ (coarseTime (old ω)) • V (T ω))) :
    (C.toAperture hρ hbr hba hL p T old coarseTime τ V A₀ Q hp hprob hnorm hQ hτ hsep).score γ =
      apertureWeight γ br ar - mutualInformation (tableMeasure p) T C.obs / Real.log (1 / ρ) +
        2 * conditional (tableMeasure p) (coarseTime ∘ old) T / Real.log (1 / ρ) := by
  let clock := coarseTime ∘ C.oldLabel
  have hshape (j : Fin C.m) : 0 ≤ br ∧ br ≤ ar ∧ ar + r ≤ L ∧
      τ (clock j) ∈ Set.Icc (0 : ℝ) 1 ∧ ‖Q (C.oldLabel j)‖ = 1 :=
    ⟨hbr, hba, hL, hτ _, hQ _⟩
  have hsep' (j l : Fin C.m) (hjl : τ (clock j) ≠ τ (clock l)) :
      ρ ^ r ≤ |τ (clock j) - τ (clock l)| := hsep _ _ hjl
  have hcompat (ω : Fin N) (_ : 0 < p ω) :
      InRectangle (V (T ω)) (C.velocityCenter (C.obs ω)) (Q (C.oldLabel (C.obs ω))) (ρ ^ br) (ρ ^ ar) ∧
      InRectangle (A₀ (T ω) + τ (clock (C.obs ω)) • V (T ω))
        (C.positionCenter (C.obs ω)) (Q (C.oldLabel (C.obs ω))) (ρ ^ (br + r)) (ρ ^ (ar + r)) := by
    simpa only [clock, Function.comp_def, C.old_eq, Real.rpow_add hρ] using
      C.compat (Real.rpow_pos_of_pos hρ _) (Real.rpow_pos_of_pos hρ _) (Real.rpow_pos_of_pos hρ _) hQ ω
  have hh := apertureOfFiniteLaw_information_score (γ := γ) hρ hρ1 p T C.obs clock τ hinj V A₀
    (fun _ => br) (fun _ => ar) (fun j => Q (C.oldLabel j)) C.velocityCenter C.positionCenter
    hp hprob hnorm hshape hsep' hcompat
  have hmean : (∑ ω, p ω * apertureWeight γ br ar) = apertureWeight γ br ar := by
    rw [← sum_mul, hprob, one_mul]
  have hclock : clock ∘ C.obs = coarseTime ∘ old := funext fun ω => congrArg coarseTime (C.old_eq ω)
  rw [hmean, hclock] at hh
  exact hh

/-- Retaining the old label and recording the actual target cells costs
only the depth variation, the clock-entropy difference, and a fixed
logarithmic error in the information score. -/
theorem information_score_comparison {n N M kf kc : ℕ} {B A P ρ bt aₜ br ar γ timeLoss : ℝ}
    {old : Fin N → Fin M} {Q : Fin M → ℂ} {V W : Fin N → ℂ}
    (C : ClockShapeCode B A P old Q V W)
    (hρ : 0 < ρ) (hρ1 : ρ < 1) (hγ : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (p : Fin N → ℝ) (T : Fin N → Fin n)
    (fineTime : Fin N → Fin kf) (coarseTime : Fin N → Fin kc)
    (hp : ∀ ω, 0 ≤ p ω) (hprob : ∑ ω, p ω = 1)
    (hcost : conditional (tableMeasure p) C.obs old ≤
      4 * ((|br - bt| + |ar - aₜ|) * Real.log (1 / ρ) + Real.log 265))
    (hclock : conditional (tableMeasure p) fineTime T / Real.log (1 / ρ) -
      conditional (tableMeasure p) coarseTime T / Real.log (1 / ρ) ≤ timeLoss) :
    (apertureWeight γ bt aₜ - mutualInformation (tableMeasure p) T old / Real.log (1 / ρ) +
      2 * conditional (tableMeasure p) fineTime T / Real.log (1 / ρ)) -
        6 * (|br - bt| + |ar - aₜ|) - 2 * timeLoss - 4 * Real.log 265 / Real.log (1 / ρ) ≤
      apertureWeight γ br ar - mutualInformation (tableMeasure p) T C.obs / Real.log (1 / ρ) +
        2 * conditional (tableMeasure p) coarseTime T / Real.log (1 / ρ) := by
  have : IsProbabilityMeasure (tableMeasure p) := tableMeasure_probability p hp hprob
  let D := |br - bt| + |ar - aₜ|
  have hcostD : conditional (tableMeasure p) C.obs old ≤
      4 * (D * Real.log (1 / ρ) + Real.log 265) := hcost
  have horders := mutual_information_two_orders (tableMeasure p) T C.obs old
    Measurable.of_discrete Measurable.of_discrete Measurable.of_discrete
  have hn := information_nonneg (tableMeasure p)
    (Measurable.of_discrete : Measurable T) (Measurable.of_discrete : Measurable old)
    (Measurable.of_discrete : Measurable C.obs)
  have hi := Submission.Lib.BR3PacketCut.information_le_first_conditional
    (tableMeasure p) C.obs T old Measurable.of_discrete Measurable.of_discrete Measurable.of_discrete
  rw [information_symm (tableMeasure p) Measurable.of_discrete
    Measurable.of_discrete Measurable.of_discrete] at hi
  have hmutual : mutualInformation (tableMeasure p) T C.obs - mutualInformation (tableMeasure p) T old ≤
      4 * (D * Real.log (1 / ρ) + Real.log 265) := by
    linarith only [horders, hn, hi, hcostD]
  have hell : 0 < Real.log (1 / ρ) := Real.log_pos ((one_lt_div hρ).mpr hρ1)
  have hdivide := div_le_div_of_nonneg_right hmutual hell.le
  have hsimp : (4 * (D * Real.log (1 / ρ) + Real.log 265)) / Real.log (1 / ρ) =
      4 * D + 4 * Real.log 265 / Real.log (1 / ρ) := by
    field_simp [hell.ne']
  rw [sub_div, hsimp] at hdivide
  have hb : bt - br ≤ |br - bt| := by linarith [neg_le_abs (br - bt)]
  have ha : aₜ - ar ≤ |ar - aₜ| := by linarith [neg_le_abs (ar - aₜ)]
  have hweight : apertureWeight γ bt aₜ - apertureWeight γ br ar ≤ 2 * D := by
    have h₁ := mul_le_mul_of_nonneg_left hb (by linarith : 0 ≤ 1 + γ)
    have h₂ := mul_le_mul_of_nonneg_left ha (by linarith : 0 ≤ 1 - γ)
    have h₃ := mul_nonneg (by linarith : 0 ≤ 1 - γ) (abs_nonneg (br - bt))
    have h₄ := mul_nonneg (by linarith : 0 ≤ 1 + γ) (abs_nonneg (ar - aₜ))
    unfold apertureWeight D
    nlinarith only [h₁, h₂, h₃, h₄]
  linear_combination hweight + hdivide + 2 * hclock

/-- The full physical conversion estimate: the code, its current-law
entropy cost, geometry and exact earlier-clock score are all supplied by
the preceding constructors. Only the actual fine/coarse time-entropy
difference is left explicit. -/
theorem actual_score_lower {n N M kf kc : ℕ} {ρ bt aₜ br ar t r L γ timeLoss : ℝ}
    (hρ : 0 < ρ) (hρ1 : ρ < 1) (hγ : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (hbtat : bt ≤ aₜ) (hrt : r ≤ t) (hbr : 0 ≤ br) (hbrar : br ≤ ar) (hL : ar + r ≤ L)
    (p : Fin N → ℝ) (T : Fin N → Fin n) (old : Fin N → Fin M)
    (fineTime : Fin M → Fin kf) (coarseTime : Fin M → Fin kc)
    (τf : Fin kf → ℝ) (τc : Fin kc → ℝ) (hτcinj : Function.Injective τc)
    (V A₀ : Fin n → ℂ) (R z w : Fin M → ℂ) (hR : ∀ j, ‖R j‖ = 1)
    (hp : ∀ ω, 0 ≤ p ω) (hprob : ∑ ω, p ω = 1)
    (hnorm : ∀ i, ‖V i‖ ≤ 2 ∧ ‖A₀ i‖ ≤ 2)
    (hτc : ∀ j, τc j ∈ Set.Icc (0 : ℝ) 1)
    (hsep : ∀ j l, τc j ≠ τc l → ρ ^ r ≤ |τc j - τc l|)
    (hshift : ∀ ω, 0 < p ω → |τc (coarseTime (old ω)) - τf (fineTime (old ω))| ≤ ρ ^ r)
    (hgeom : ∀ ω, 0 < p ω →
      InRectangle (V (T ω)) (z (old ω)) (R (old ω)) (ρ ^ bt) (ρ ^ aₜ) ∧
      InRectangle (A₀ (T ω) + τf (fineTime (old ω)) • V (T ω)) (w (old ω)) (R (old ω))
        (ρ ^ (bt + t)) (ρ ^ (aₜ + t)))
    (hclock : conditional (tableMeasure p) (fineTime ∘ old) T / Real.log (1 / ρ) -
      conditional (tableMeasure p) (coarseTime ∘ old) T / Real.log (1 / ρ) ≤ timeLoss)
    (C : ClockShapeCode (ρ ^ br) (ρ ^ ar) (ρ ^ r) old (targetFrame ρ br ar R)
      (fun ω => V (T ω)) (fun ω => A₀ (T ω) + τc (coarseTime (old ω)) • V (T ω))) :
    (apertureWeight γ bt aₜ - mutualInformation (tableMeasure p) T old / Real.log (1 / ρ) +
      2 * conditional (tableMeasure p) (fineTime ∘ old) T / Real.log (1 / ρ)) -
        6 * (|br - bt| + |ar - aₜ|) - 2 * timeLoss - 4 * Real.log 265 / Real.log (1 / ρ) ≤
      (C.toAperture hρ hbr hbrar hL p T old coarseTime τc V A₀ (targetFrame ρ br ar R)
        hp hprob hnorm (targetFrame_norm ρ br ar R hR) hτc hsep).score γ := by
  have hcost := C.conditional_entropy_clock_shape hρ hρ1.le hbtat hrt p T old V A₀ R z w
    (τf ∘ fineTime) (τc ∘ coarseTime) hR hp hprob hshift hgeom
  rw [C.toAperture_score hρ hρ1 hbr hbrar hL p T old coarseTime τc hτcinj V A₀
    (targetFrame ρ br ar R) hp hprob hnorm (targetFrame_norm ρ br ar R hR) hτc hsep]
  exact C.information_score_comparison hρ hρ1 hγ hγ1 p T (fineTime ∘ old) (coarseTime ∘ old)
    hp hprob hcost hclock

/-- The actual physical conversion estimate with the clock-entropy loss
discharged by the separation and proximity of the two recorded clocks.
All constants are uniform in the current sample law and alphabets. -/
theorem actual_score_lower_of_separated_clocks {n N M kf kc : ℕ} {ρ bt aₜ br ar t r L γ : ℝ}
    (hρ : 0 < ρ) (hρ1 : ρ < 1) (hγ : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (hbtat : bt ≤ aₜ) (hrt : r ≤ t) (hbr : 0 ≤ br) (hbrar : br ≤ ar) (hL : ar + r ≤ L)
    (p : Fin N → ℝ) (T : Fin N → Fin n) (old : Fin N → Fin M)
    (fineTime : Fin M → Fin kf) (coarseTime : Fin M → Fin kc)
    (τf : Fin kf → ℝ) (τc : Fin kc → ℝ)
    (hτfinj : Function.Injective τf) (hτcinj : Function.Injective τc)
    (V A₀ : Fin n → ℂ) (R z w : Fin M → ℂ) (hR : ∀ j, ‖R j‖ = 1)
    (hp : ∀ ω, 0 ≤ p ω) (hprob : ∑ ω, p ω = 1)
    (hnorm : ∀ i, ‖V i‖ ≤ 2 ∧ ‖A₀ i‖ ≤ 2)
    (hτc : ∀ j, τc j ∈ Set.Icc (0 : ℝ) 1)
    (hsepf : ∀ j l, τf j ≠ τf l → ρ ^ t ≤ |τf j - τf l|)
    (hsepc : ∀ j l, τc j ≠ τc l → ρ ^ r ≤ |τc j - τc l|)
    (hshift : ∀ ω, 0 < p ω → |τc (coarseTime (old ω)) - τf (fineTime (old ω))| ≤ ρ ^ r)
    (hgeom : ∀ ω, 0 < p ω →
      InRectangle (V (T ω)) (z (old ω)) (R (old ω)) (ρ ^ bt) (ρ ^ aₜ) ∧
      InRectangle (A₀ (T ω) + τf (fineTime (old ω)) • V (T ω)) (w (old ω)) (R (old ω))
        (ρ ^ (bt + t)) (ρ ^ (aₜ + t)))
    (C : ClockShapeCode (ρ ^ br) (ρ ^ ar) (ρ ^ r) old (targetFrame ρ br ar R)
      (fun ω => V (T ω)) (fun ω => A₀ (T ω) + τc (coarseTime (old ω)) • V (T ω))) :
    (apertureWeight γ bt aₜ - mutualInformation (tableMeasure p) T old / Real.log (1 / ρ) +
      2 * conditional (tableMeasure p) (fineTime ∘ old) T / Real.log (1 / ρ)) -
        6 * (|br - bt| + |ar - aₜ|) - 2 * (t - r) -
          (4 * Real.log 265 + 2 * Real.log 4) / Real.log (1 / ρ) ≤
      (C.toAperture hρ hbr hbrar hL p T old coarseTime τc V A₀ (targetFrame ρ br ar R)
        hp hprob hnorm (targetFrame_norm ρ br ar R hR) hτc hsepc).score γ := by
  have hclock := conditional_clock_gap hρ hρ1 hrt p T (fineTime ∘ old) (coarseTime ∘ old)
    τf τc hτfinj hp hprob hsepf (fun ω hω => by
      simpa only [Function.comp_def, abs_sub_comm] using hshift ω hω)
  have hh := actual_score_lower hρ hρ1 hγ hγ1 hbtat hrt hbr hbrar hL p T old
    fineTime coarseTime τf τc hτcinj V A₀ R z w hR hp hprob hnorm hτc hsepc hshift hgeom hclock C
  convert hh using 1
  ring

end ClockShapeCode

end Submission.Obl.br3_selected_profile_affine_block_laws
