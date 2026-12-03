import Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource.NativeAtlasFrames
import Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource.NativeOriginalFrames
import Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource.NativeFormattedSource

/-! The exact formatted source supplier for the ACTUAL original geometric
intercept class in the ACTUAL bounded atlas frame. All exponents are fixed
before the class, precision and subsequent arbitrary H selection. -/

namespace Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource

open MeasureTheory Set
open Submission.Lib.K4ChartLifting
open Submission.Obl.k4_original_observation_atlas_encoding
open Submission.Obl.k4_native_base_flattening
open Submission.Obl.k4_horizon_light_cell_mass (Raw rawChart)

noncomputable section

def nativeGeometricClassExponent (Mν Mf MT : ℕ) : ℕ :=
  Mν + Mf + (Mf + 2) + (7 * (Mf + MT + 3) + 4) + 4

def nativeGeometricClassDegree (Dν Df : ℕ) : ℕ :=
  max (max Dν Df) (max (max Df 1) (max Df 2))

def originalGeometricClassExponent (Mν Mf Mp MT : ℕ) : ℕ :=
  Mν + Mf + (Mf + 2) + (7 * (Mp + MT + 3) + 4) + 4

section Actual

variable {W m Mp Dp : ℕ} {p : OriginalPath W} {N L κ₁ δ₀ σ : ℝ}
    {ω : Fin W → ℝ} {ν : Fin W → Measure Trajectory}
    {E : Fin W → Set Incidence} {B : Fin W → ℝ} {f : ℝ → ℝ} {s : ℕ → ℝ}
    (hp : p.Valid 0 N L ω ν E B f κ₁ m s δ₀ Mp Dp σ)
    {a : AtlasData p} {Ξ : ℝ} {Mf Df : ℕ} {α e : ℝ}
    {H : Fin W → Set Incidence}
    (ha : a.Valid N L ω ν E B m s Ξ Mf Df 2 α e H)

include hp ha in
theorem AtlasData.Valid.native_geometricInterceptClass_density
    (hN : 2 ≤ N) (hα0 : 0 ≤ α) (hα1 : α ≤ 1) {MT Mν Dν : ℕ}
    (hT : (2 : ℝ) ^ p.T a.level ≤ N ^ MT) (v : Fin a.n)
    [IsFiniteMeasure (ν (p.world (a.original v)))]
    (hν : PriorFormat N Mν Dν (ν (p.world (a.original v))))
    {width : ℝ} (hw : 0 < width) (code : ℤ) :
    let F := a.plankFrame N α v
    let μ := ((ν (p.world (a.original v))).restrict (a.assigned v)).map F.normTraj
    let C := F.normEvent (a.assigned v) (a.geometricInterceptClass v width code)
    ∃ raw : Raw → ℝ,
      NativeMixtureFormat N (nativeGeometricClassExponent Mν Mf MT)
        (nativeGeometricClassDegree Dν Df) raw ∧
      Measurable raw ∧ (∀ x, 0 ≤ raw x) ∧ Integrable raw volume ∧
      (∀ x, |raw x| ≤ N ^ (2 * nativeGeometricClassExponent Mν Mf MT)) ∧
      ((μ.prod volume).restrict C).map rawChart =
        volume.withDensity (fun x => ENNReal.ofReal (raw x)) ∧
      ENNReal.ofReal F.q • ((μ.prod volume).restrict C) =
        ((((ν (p.world (a.original v))).prod volume).restrict
          (a.geometricInterceptClass v width code)).map F.normInc) := by
  have hsize := ha.plankFrame_sizes hp hN hα0 hα1 hT v
  have hc := (ha.2.2.2.2.2.2.2.2.1 v).2.1
  obtain ⟨_, _, _, _, _, _, hA, _, hfmt, _, hpoint, _⟩ := hc
  apply formatted_native_original_source hN (a.plankFrame N α v) hsize.1 hsize.2.1
    (ν (p.world (a.original v))) hν (a.assigned v)
    (a.geometricInterceptClass v width code) hA
    (ha.geometricInterceptClass_measurable v width code)
    (fun i => (hfmt i).1) (ha.fmt_geometricInterceptClass hp hN v hw code)
    ?_ hsize.2.2.1 hsize.2.2.2
  intro z hz
  have hzp := hpoint z hz.1
  refine ⟨hzp.2.1, hzp.2.2.1.1, ?_⟩
  calc
    z.2 ≤ ((p.bin (a.original v) : ℝ) + 1) / (2 : ℝ) ^ p.T a.level :=
      hzp.2.2.1.2
    _ = (a.plankFrame N α v).t₀ + (a.plankFrame N α v).q := by
      dsimp [AtlasData.plankFrame]
      ring

include hp ha in
/-- The same full geometric class in the ORIGINAL parent packet's bounded
frame. This is the frame used by the coarse-cell/T1 assembly. -/
theorem AtlasData.Valid.original_geometricInterceptClass_density
    (hN : 2 ≤ N) (hσ : σ ≤ 1) {MT Mν Dν : ℕ}
    (hT : (2 : ℝ) ^ p.T a.level ≤ N ^ MT) (v : Fin a.n)
    [IsFiniteMeasure (ν (p.world (a.original v)))]
    (hν : PriorFormat N Mν Dν (ν (p.world (a.original v))))
    {width : ℝ} (hw : 0 < width) (code : ℤ) :
    let F := originalPlankFrame p (a.original v)
    let μ := ((ν (p.world (a.original v))).restrict (a.assigned v)).map F.normTraj
    let C := F.normEvent (a.assigned v) (a.geometricInterceptClass v width code)
    ∃ raw : Raw → ℝ,
      NativeMixtureFormat N (originalGeometricClassExponent Mν Mf Mp MT)
        (nativeGeometricClassDegree Dν Df) raw ∧
      Measurable raw ∧ (∀ x, 0 ≤ raw x) ∧ Integrable raw volume ∧
      (∀ x, |raw x| ≤ N ^ (2 * originalGeometricClassExponent Mν Mf Mp MT)) ∧
      ((μ.prod volume).restrict C).map rawChart =
        volume.withDensity (fun x => ENNReal.ofReal (raw x)) ∧
      ENNReal.ofReal F.q • ((μ.prod volume).restrict C) =
        ((((ν (p.world (a.original v))).prod volume).restrict
          (a.geometricInterceptClass v width code)).map F.normInc) := by
  have hlev := (ha.2.2.2.2.2.2.2.2.1 v).1
  have hT' : (2 : ℝ) ^ p.T (p.lev (a.original v)) ≤ N ^ MT := by rwa [hlev]
  have hsize := originalPlankFrame_sizes hp hN hσ (a.original v) hT'
  have hc := (ha.2.2.2.2.2.2.2.2.1 v).2.1
  obtain ⟨_, _, _, _, _, _, hA, _, hfmt, _, hpoint, _⟩ := hc
  apply formatted_native_original_source hN (originalPlankFrame p (a.original v))
    hsize.1 hsize.2.1 (ν (p.world (a.original v))) hν (a.assigned v)
    (a.geometricInterceptClass v width code) hA
    (ha.geometricInterceptClass_measurable v width code)
    (fun i => (hfmt i).1) (ha.fmt_geometricInterceptClass hp hN v hw code)
    ?_ hsize.2.2.1 hsize.2.2.2
  intro z hz
  have hzp := hpoint z hz.1
  refine ⟨hzp.2.1, ?_, ?_⟩
  · change (p.bin (a.original v) : ℝ) / (2 : ℝ) ^ p.T (p.lev (a.original v)) ≤ _
    rw [hlev]
    exact hzp.2.2.1.1
  · calc
      z.2 ≤ ((p.bin (a.original v) : ℝ) + 1) / (2 : ℝ) ^ p.T a.level :=
        hzp.2.2.1.2
      _ = (originalPlankFrame p (a.original v)).t₀ +
          (originalPlankFrame p (a.original v)).q := by
        dsimp [originalPlankFrame, originalClockStart, originalClockLength]
        rw [hlev]
        ring

end Actual
end
end Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource
