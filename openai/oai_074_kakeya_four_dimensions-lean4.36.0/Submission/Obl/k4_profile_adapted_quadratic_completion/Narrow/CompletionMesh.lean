import Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource.NativeClassFlattening
import Submission.Obl.k4_profile_adapted_quadratic_completion.Narrow.FormatClosure

/-! Fix the old averaging mesh and final chart format before the tolerance. -/
namespace Submission.Obl.k4_profile_adapted_quadratic_completion.Narrow
open MeasureTheory Set
open Submission.Lib.K4ChartLifting (Trajectory)
open Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource
  (ProblemData OriginalPath AtlasData Incidence uniform_original_geometric_class_flattening)
open Submission.Obl.k4_horizon_light_cell_mass (Raw rawChart)
open Submission.Obl.k4_native_base_flattening (baseCoordinates)
open scoped ENNReal
noncomputable section
set_option autoImplicit false

def completionClassPower (Mf : ℕ) (L : ℝ) : ℕ := 4 * Mf + ⌈L⌉₊ + 10

def completionMeshPower {d : ProblemData} {S η : ℝ} (hd : d.Valid S η) (Mp Mf Df : ℕ) : ℕ :=
  Classical.choose (uniform_original_geometric_class_flattening hd Mp Mf Df ⌈d.L⌉₊
    (completionClassPower Mf d.L + 20))

def completionFinePower {d : ProblemData} {S η : ℝ} (hd : d.Valid S η) (Mp Mf Df : ℕ) : ℕ :=
  2 * (completionMeshPower hd Mp Mf Df + 1)

def completionDensityPower (d : ProblemData) : ℕ := ⌈max (d.f 0 + 2 * d.L + 1) 0⌉₊

def completionPlankPower {d : ProblemData} {S η : ℝ} (hd : d.Valid S η) (Mp Mf Df : ℕ) : ℕ :=
  1 + 3 * completionFinePower hd Mp Mf Df + (completionDensityPower d + 2 * Mp + 11)

def completionFormatPower {d : ProblemData} {S η : ℝ} (hd : d.Valid S η) (Mp Mf Df : ℕ) : ℕ :=
  max (completionClassPower Mf d.L + completionPlankPower hd Mp Mf Df)
    (plankOutputExponent Mp Mf ⌈d.L⌉₊ (completionFinePower hd Mp Mf Df)
      (completionPlankPower hd Mp Mf Df))

theorem completion_mesh_flattening {d : ProblemData} {S η : ℝ} (hd : d.Valid S η)
    {k m Mp Dp : ℕ} {p : OriginalPath (d.W k)} {κ₁ δ₀ σ : ℝ} {s : ℕ → ℝ}
    (hp : p.Valid 0 (d.N k) d.L (d.ω k) (d.ν k) (d.E k) (d.B k) d.f κ₁ m s δ₀ Mp Dp σ)
    {a : AtlasData p} {Ξ : ℝ} {Mf Df : ℕ} {α e : ℝ} {H : Fin (d.W k) → Set Incidence}
    (ha : a.Valid (d.N k) d.L (d.ω k) (d.ν k) (d.E k) (d.B k) m s Ξ Mf Df 2 α e H)
    (hσ : σ ≤ 1) (hT : (2 : ℝ) ^ p.T a.level ≤ d.N k ^ ⌈d.L⌉₊)
    (width : ℝ) (hw : 0 < width) (l : Fin a.n × ℤ) :
    ∃ raw g : Raw → ℝ, Measurable raw ∧ (∀ x, 0 ≤ raw x) ∧ Integrable raw volume ∧
      (a.oldNativeClassLaw (d.ν k) width l).map rawChart =
        volume.withDensity (fun x => ENNReal.ofReal (raw x)) ∧
      Measurable g ∧ (∀ x, 0 ≤ g x) ∧
      (∀ x y, (∀ i ∉ baseCoordinates, x i = y i) →
        (∀ i ∈ baseCoordinates,
          ⌊(((⌈d.N k⌉₊ ^ completionMeshPower hd Mp Mf Df : ℕ) : ℝ) * x i)⌋ =
            ⌊(((⌈d.N k⌉₊ ^ completionMeshPower hd Mp Mf Df : ℕ) : ℝ) * y i)⌋) → g x = g y) ∧
      Submission.Lib.K4ModelReduction.densityL1Distance volume g raw ≤
        ENNReal.ofReal ((d.N k ^ (completionClassPower Mf d.L + 20))⁻¹) := by
  exact (Classical.choose_spec (uniform_original_geometric_class_flattening hd Mp Mf Df ⌈d.L⌉₊
    (completionClassPower Mf d.L + 20))) k m Dp κ₁ δ₀ σ s p a H Ξ α e hp ha hσ hT l.1 width hw l.2
end
end Submission.Obl.k4_profile_adapted_quadratic_completion.Narrow
