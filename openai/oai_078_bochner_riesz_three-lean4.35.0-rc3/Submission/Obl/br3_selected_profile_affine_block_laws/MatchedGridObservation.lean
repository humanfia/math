/-
Adapted from this LOT tree, obligation o134, branch x0483, commit 816af6ce246dc5efa8c94c79dbfa5a54fcc08539.
Source: Submission/Obl/br3_selected_critical_information_profile/MatchedGridObservation.lean.
Relocated to o210 by x0837; all earlier attributions are retained below.
-/

/-
Adapted from this LOT tree, obligation o080, branch x0559, current commit b8e8179.
Source: Submission/Obl/br3_positive_least_critical_aspect_exclusion/MatchedGridObservation.lean. Written in this workspace by x0559 and the authors attributed below.
Original attributions retained below; relocated to o134 by x0483.
-/

/-
Adapted from this LOT tree, obligation o040, branch x0145, commit cad7e04d0ac834b513c8aa681591e54946b0a571.
Source: Submission/Obl/br3_transport_of_cap_bounds/MatchedGridObservation.lean.
Relocated into o080; all previous provenance comments retained.
-/

import Submission.Obl.br3_selected_profile_affine_block_laws.MatchedProfile
import Submission.Obl.br3_selected_profile_affine_block_laws.MatchedApertureClock
import Submission.Obl.br3_selected_profile_affine_block_laws.SlopeFrameGeometry
import Submission.Obl.br3_selected_profile_affine_block_laws.DepthCoordinates

namespace Submission.Obl.br3_selected_profile_affine_block_laws.PhysicalProfile

open Finset
open scoped Classical

variable {Ω : Type*} [Fintype Ω] {n : ℕ}

def matchedApertureDepths (m i v : ℝ) : Fin 4 → ℝ :=
  ![i, i + v, i + m * v, i + (1 + m) * v]

def matchedAperturePoint (m i v : ℝ) : Fin 5 → ℝ :=
  Fin.snoc (matchedApertureDepths m i v) v

noncomputable def dyadicGridCenter {d : ℕ} (ρ : ℝ) (L : Fin d → ℝ) (q : Fin d → ℤ) : Fin d → ℝ :=
  fun k => (q k : ℝ) / (2 : ℝ) ^ parameterDepthLevel ρ (L k)

lemma dyadicGridCenter_grid {d : ℕ} (ρ : ℝ) (L : Fin d → ℝ) (data : Ω → Fin d → ℝ) (ω : Ω) (k : Fin d) :
    dyadicGridCenter ρ L (dataDepthGrid ρ L data ω) k = scalarDepthRepresentative ρ (L k) (data ω k) := rfl

noncomputable abbrev MatchedGridLabel (ρ m v : ℝ) (time normal : Ω → ℝ) :=
  ↑(univ.image (matchedLabelGrid ρ m v time normal))

noncomputable abbrev MatchedGridTime (ρ v : ℝ) (time : Ω → ℝ) :=
  ↑(univ.image (fun ω (_ : Fin 1) => scalarDepthBin ρ v (time ω)))

noncomputable abbrev MatchedGridAlphabet (ρ m i v : ℝ) (time normal : Ω → ℝ)
    (particle : Ω → Fin n) (V A : Fin n → ℂ) :=
  ↑(univ.image (dataDepthGrid ρ (matchedApertureDepths m i v)
    (matchedPrefixData ρ m v time normal (V ∘ particle) (A ∘ particle)))) ×
    MatchedGridLabel ρ m v time normal

/-- The exact full grid observation used in the matched physical profile. -/
noncomputable def matchedGridObservation (ρ m i v : ℝ) (time normal : Ω → ℝ)
    (particle : Ω → Fin n) (V A : Fin n → ℂ) (ω : Ω) :
    MatchedGridAlphabet ρ m i v time normal particle V A :=
  (finiteGridTag (dataDepthGrid ρ (matchedApertureDepths m i v)
      (matchedPrefixData ρ m v time normal (V ∘ particle) (A ∘ particle))) ω,
    finiteGridTag (matchedLabelGrid ρ m v time normal) ω)

noncomputable def matchedGridTimeCode (ρ m v : ℝ) (time normal : Ω → ℝ)
    (q : MatchedGridLabel ρ m v time normal) : MatchedGridTime ρ v time := by
  refine ⟨fun _ => q.val 0, ?_⟩
  obtain ⟨ω, _, hω⟩ := mem_image.mp q.property
  refine mem_image.mpr ⟨ω, mem_univ _, ?_⟩
  funext k
  exact congrFun hω 0

noncomputable def matchedGridTimeClock (ρ v : ℝ) (time : Ω → ℝ) (q : MatchedGridTime ρ v time) : ℝ :=
  (q.val 0 : ℝ) / (2 : ℝ) ^ parameterDepthLevel ρ v

lemma matchedGridTimeCode_actual (ρ m v : ℝ) (time normal : Ω → ℝ) (ω : Ω) :
    matchedGridTimeCode ρ m v time normal (finiteGridTag (matchedLabelGrid ρ m v time normal) ω) =
      finiteGridTag (fun ω (_ : Fin 1) => scalarDepthBin ρ v (time ω)) ω := rfl

lemma matchedGridTimeClock_actual (ρ m v : ℝ) (time normal : Ω → ℝ) (ω : Ω) :
    matchedGridTimeClock ρ v time
      (matchedGridTimeCode ρ m v time normal (finiteGridTag (matchedLabelGrid ρ m v time normal) ω)) =
      scalarDepthRepresentative ρ v (time ω) := rfl

lemma matchedGridTimeClock_injective (ρ v : ℝ) (time : Ω → ℝ) :
    Function.Injective (matchedGridTimeClock ρ v time) := by
  intro a b hab
  have hscale : (2 : ℝ) ^ parameterDepthLevel ρ v ≠ 0 := by positivity
  have hz : (a.val 0 : ℝ) = (b.val 0 : ℝ) := (div_left_inj' hscale).mp hab
  have hi : a.val 0 = b.val 0 := Int.cast_inj.mp hz
  apply Subtype.ext
  funext k
  have hk : k = 0 := Subsingleton.elim _ _
  simpa only [hk] using hi

lemma matchedGridLabel_time_unit (ρ m v : ℝ) (time normal : Ω → ℝ)
    (htime : ∀ ω, time ω ∈ Set.Icc (0 : ℝ) 1) (q : MatchedGridLabel ρ m v time normal) :
    matchedGridTimeClock ρ v time (matchedGridTimeCode ρ m v time normal q) ∈ Set.Icc (0 : ℝ) 1 := by
  obtain ⟨ω, _, hω⟩ := mem_image.mp q.property
  have hq : q = finiteGridTag (matchedLabelGrid ρ m v time normal) ω := Subtype.ext hω.symm
  rw [hq, matchedGridTimeClock_actual]
  exact scalarDepthRepresentative_unit ρ v (htime ω)

lemma matchedGridLabel_slope_bound (ρ m v : ℝ) (time normal : Ω → ℝ)
    (hnormal : ∀ ω, |normal ω| ≤ 1) (q : MatchedGridLabel ρ m v time normal) :
    |matchedLabelSlope ρ m v q.val| ≤ 1 := by
  obtain ⟨ω, _, hω⟩ := mem_image.mp q.property
  rw [← hω, matchedLabelSlope_grid]
  simpa only [Nat.cast_one] using scalarDepthRepresentative_abs_le_nat ρ (m * v) (normal ω) 1
    (by simpa only [Nat.cast_one] using hnormal ω)

lemma matchedGridTimeClock_separated {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ < 1)
    (v : ℝ) (time : Ω → ℝ) (a b : MatchedGridTime ρ v time)
    (hab : matchedGridTimeClock ρ v time a ≠ matchedGridTimeClock ρ v time b) :
    ρ ^ dyadicClockDepth ρ (parameterDepthLevel ρ v) ≤
      |matchedGridTimeClock ρ v time a - matchedGridTimeClock ρ v time b| := by
  obtain ⟨ω, _, hω⟩ := mem_image.mp a.property
  obtain ⟨ω', _, hω'⟩ := mem_image.mp b.property
  have ha : a = finiteGridTag (fun ω (_ : Fin 1) => scalarDepthBin ρ v (time ω)) ω := Subtype.ext hω.symm
  have hb : b = finiteGridTag (fun ω (_ : Fin 1) => scalarDepthBin ρ v (time ω)) ω' := Subtype.ext hω'.symm
  rw [ha, hb] at hab ⊢
  rw [dyadicClockDepth_width hρ hρ1]
  exact scalarDepthRepresentative_separated ρ v (time ω) (time ω') hab

lemma dyadicGridCenter_error {d : ℕ} {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1)
    (L : Fin d → ℝ) (hL : ∀ k, 0 ≤ L k) (data : Ω → Fin d → ℝ) (ω : Ω) (k : Fin d) :
    |data ω k - dyadicGridCenter ρ L (dataDepthGrid ρ L data ω) k| ≤ ρ ^ L k := by
  rw [dyadicGridCenter_grid]
  have h := scalarDepthRepresentative_error ρ (L k) (data ω k)
  rw [abs_of_nonneg h.1]
  exact h.2.le.trans (parameterDepthLevel_mesh_le hρ hρ1 (hL k))

noncomputable def matchedGridVelocityCenter (ρ m i v : ℝ) (data : Fin 4 → ℤ) (label : Fin 2 → ℤ) : ℂ :=
  slopeFrameCenter (matchedLabelSlope ρ m v label)
    (dyadicGridCenter ρ (matchedApertureDepths m i v) data 0)
    (dyadicGridCenter ρ (matchedApertureDepths m i v) data 2)

noncomputable def matchedGridPositionCenter (ρ m i v : ℝ) (data : Fin 4 → ℤ) (label : Fin 2 → ℤ) : ℂ :=
  slopeFrameCenter (matchedLabelSlope ρ m v label)
    (dyadicGridCenter ρ (matchedApertureDepths m i v) data 1)
    (dyadicGridCenter ρ (matchedApertureDepths m i v) data 3)

/-- The canonical observation is exactly the observation in the finite
physical profile, without any replacement of its current law. -/
lemma matchedPhysicalProfile_at_aperture [MeasurableSpace Ω]
    (μ : MeasureTheory.Measure Ω) (particle : Ω → Fin n) (V A : Fin n → ℂ)
    (ρ m i v : ℝ) (time normal : Ω → ℝ) :
    matchedPhysicalProfile μ particle V A ρ m time normal (matchedAperturePoint m i v) =
      Submission.Lib.BR3PacketFinite.Information.mutualInformation μ particle
        (matchedGridObservation ρ m i v time normal particle V A) / Real.log (1 / ρ) := by
  unfold matchedPhysicalProfile finiteClockProfile matchedAperturePoint
  rw [depthTimeSplit_snoc]
  rfl

end Submission.Obl.br3_selected_profile_affine_block_laws.PhysicalProfile
