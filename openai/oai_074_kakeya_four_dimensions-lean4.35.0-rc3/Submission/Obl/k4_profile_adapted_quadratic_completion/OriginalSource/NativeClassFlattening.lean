import Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource.NativeGeometricClass
import Submission.Obl.k4_profile_adapted_quadratic_completion.Narrow.IntegerMeshFlattening

/-!
One fixed NATURAL mesh for all actual original geometric classes in their
bounded native atlas frames. The mesh exponent precedes the sample, path,
atlas, class, precision and arbitrary measurable H.
-/

namespace Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource

open MeasureTheory Set
open Submission.Lib.K4ChartLifting
open Submission.Obl.k4_native_base_flattening
open Submission.Obl.k4_horizon_light_cell_mass (Raw rawChart)

noncomputable section

theorem uniform_native_geometric_class_flattening {d : ProblemData} {S η : ℝ}
    (hd : d.Valid S η) :
    ∀ Mf Df MT errorPower : ℕ, ∃ meshPower : ℕ,
    ∀ (k m Mp Dp : ℕ) (κ₁ δ₀ σ : ℝ) (s : ℕ → ℝ)
      (p : OriginalPath (d.W k)) (a : AtlasData p)
      (H : Fin (d.W k) → Set Incidence) (Ξ α e : ℝ),
      p.Valid 0 (d.N k) d.L (d.ω k) (d.ν k) (d.E k) (d.B k) d.f
        κ₁ m s δ₀ Mp Dp σ →
      a.Valid (d.N k) d.L (d.ω k) (d.ν k) (d.E k) (d.B k)
        m s Ξ Mf Df 2 α e H →
      0 ≤ α → α ≤ 1 → (2 : ℝ) ^ p.T a.level ≤ d.N k ^ MT →
      ∀ (v : Fin a.n) (width : ℝ), 0 < width → ∀ code : ℤ,
      let F := a.plankFrame (d.N k) α v
      let μ := ((d.ν k (p.world (a.original v))).restrict (a.assigned v)).map F.normTraj
      let C := F.normEvent (a.assigned v) (a.geometricInterceptClass v width code)
      ∃ raw g : Raw → ℝ,
        Measurable raw ∧ (∀ x, 0 ≤ raw x) ∧ Integrable raw volume ∧
        ((μ.prod volume).restrict C).map rawChart =
          volume.withDensity (fun x => ENNReal.ofReal (raw x)) ∧
        Measurable g ∧ (∀ x, 0 ≤ g x) ∧
        (∀ x y, (∀ i ∉ baseCoordinates, x i = y i) →
          (∀ i ∈ baseCoordinates,
            ⌊(((⌈d.N k⌉₊ ^ meshPower : ℕ) : ℝ) * x i)⌋ =
              ⌊(((⌈d.N k⌉₊ ^ meshPower : ℕ) : ℝ) * y i)⌋) → g x = g y) ∧
        Submission.Lib.K4ModelReduction.densityL1Distance volume g raw ≤
          ENNReal.ofReal ((d.N k ^ errorPower)⁻¹) := by
  obtain ⟨Mν, Dν, hdata⟩ := hd.2.2.2.2.2.2.2.2.1
  intro Mf Df MT errorPower
  obtain ⟨meshPower, hmesh⟩ := Narrow.uniform_integer_native_flattening
    (nativeGeometricClassExponent Mν Mf MT) (nativeGeometricClassDegree Dν Df) errorPower
  refine ⟨meshPower, ?_⟩
  intro k m Mp Dp κ₁ δ₀ σ s p a H Ξ α e hp ha hα0 hα1 hT v width hw code
  have hwdata := (hdata k).2.2.2.1 (p.world (a.original v))
  have : IsProbabilityMeasure (d.ν k (p.world (a.original v))) := hwdata.1
  obtain ⟨raw, hformat, hraw, hraw0, hrawi, _, hlaw, _⟩ :=
    ha.native_geometricInterceptClass_density hp (hd.1 k) hα0 hα1 hT v
      hwdata.2.2.2.2.2.2.1 hw code
  obtain ⟨g, hg, hgb, hcell, _, herr⟩ := hmesh (d.N k) (hd.1 k) raw hformat
  exact ⟨raw, g, hraw, hraw0, hrawi, hlaw, hg, fun x => (hgb x).1, hcell, herr⟩

/-- The mesh for the coarse-cell/T1 argument uses the ORIGINAL packet frame.
Its exponent is fixed after the parent format, before all sample/class data.
It carries the unchanged atlas geometric class in this different coordinate
frame; no selected source is quantitatively averaged. -/
theorem uniform_original_geometric_class_flattening {d : ProblemData} {S η : ℝ}
    (hd : d.Valid S η) :
    ∀ Mp Mf Df MT errorPower : ℕ, ∃ meshPower : ℕ,
    ∀ (k m Dp : ℕ) (κ₁ δ₀ σ : ℝ) (s : ℕ → ℝ)
      (p : OriginalPath (d.W k)) (a : AtlasData p)
      (H : Fin (d.W k) → Set Incidence) (Ξ α e : ℝ),
      p.Valid 0 (d.N k) d.L (d.ω k) (d.ν k) (d.E k) (d.B k) d.f
        κ₁ m s δ₀ Mp Dp σ →
      a.Valid (d.N k) d.L (d.ω k) (d.ν k) (d.E k) (d.B k)
        m s Ξ Mf Df 2 α e H →
      σ ≤ 1 → (2 : ℝ) ^ p.T a.level ≤ d.N k ^ MT →
      ∀ (v : Fin a.n) (width : ℝ), 0 < width → ∀ code : ℤ,
      let F := originalPlankFrame p (a.original v)
      let μ := ((d.ν k (p.world (a.original v))).restrict (a.assigned v)).map F.normTraj
      let C := F.normEvent (a.assigned v) (a.geometricInterceptClass v width code)
      ∃ raw g : Raw → ℝ,
        Measurable raw ∧ (∀ x, 0 ≤ raw x) ∧ Integrable raw volume ∧
        ((μ.prod volume).restrict C).map rawChart =
          volume.withDensity (fun x => ENNReal.ofReal (raw x)) ∧
        Measurable g ∧ (∀ x, 0 ≤ g x) ∧
        (∀ x y, (∀ i ∉ baseCoordinates, x i = y i) →
          (∀ i ∈ baseCoordinates,
            ⌊(((⌈d.N k⌉₊ ^ meshPower : ℕ) : ℝ) * x i)⌋ =
              ⌊(((⌈d.N k⌉₊ ^ meshPower : ℕ) : ℝ) * y i)⌋) → g x = g y) ∧
        Submission.Lib.K4ModelReduction.densityL1Distance volume g raw ≤
          ENNReal.ofReal ((d.N k ^ errorPower)⁻¹) := by
  obtain ⟨Mν, Dν, hdata⟩ := hd.2.2.2.2.2.2.2.2.1
  intro Mp Mf Df MT errorPower
  obtain ⟨meshPower, hmesh⟩ := Narrow.uniform_integer_native_flattening
    (originalGeometricClassExponent Mν Mf Mp MT) (nativeGeometricClassDegree Dν Df) errorPower
  refine ⟨meshPower, ?_⟩
  intro k m Dp κ₁ δ₀ σ s p a H Ξ α e hp ha hσ hT v width hw code
  have hwdata := (hdata k).2.2.2.1 (p.world (a.original v))
  have : IsProbabilityMeasure (d.ν k (p.world (a.original v))) := hwdata.1
  obtain ⟨raw, hformat, hraw, hraw0, hrawi, _, hlaw, _⟩ :=
    ha.original_geometricInterceptClass_density hp (hd.1 k) hσ hT v
      hwdata.2.2.2.2.2.2.1 hw code
  obtain ⟨g, hg, hgb, hcell, _, herr⟩ := hmesh (d.N k) (hd.1 k) raw hformat
  exact ⟨raw, g, hraw, hraw0, hrawi, hlaw, hg, fun x => (hgb x).1, hcell, herr⟩

end
end Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource
