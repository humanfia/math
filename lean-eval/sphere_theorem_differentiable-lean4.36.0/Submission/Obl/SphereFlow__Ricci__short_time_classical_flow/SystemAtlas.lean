import Submission.Obl.SphereFlow__Ricci__short_time_classical_flow.Sys.Interface
import Submission.Obl.SphereFlow__SurfaceParabolic__short_time.Geometry.AssemblyAtlas

/-! The finite Euclidean atlas required by the analytic system theorem. -/

open Set Filter
open scoped Manifold ContDiff Topology

set_option linter.unusedSectionVars false

namespace Submission.Obl.SphereFlow__Ricci__short_time_classical_flow
namespace SystemGeometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] {d : ℕ}

/-- A manifold chart followed by a fixed linear identification with Euclidean space. -/
noncomputable def euclideanChart (e : E ≃L[ℝ] Sys.Rn d) (x : M) :
    OpenPartialHomeomorph M (Sys.Rn d) :=
  (chartAt H x).trans (I.toHomeomorph.trans e.toHomeomorph).toOpenPartialHomeomorph

@[simp] lemma euclideanChart_apply (e : E ≃L[ℝ] Sys.Rn d) (x y : M) :
    euclideanChart (I := I) e x y = e (extChartAt I x y) := rfl

@[simp] lemma euclideanChart_symm_apply (e : E ≃L[ℝ] Sys.Rn d) (x : M) (z : Sys.Rn d) :
    (euclideanChart (I := I) e x).symm z = (extChartAt I x).symm (e.symm z) := rfl

@[simp] lemma euclideanChart_source (e : E ≃L[ℝ] Sys.Rn d) (x : M) :
    (euclideanChart (I := I) e x).source = (chartAt H x).source := by
  simp [euclideanChart]

@[simp] lemma euclideanChart_target (e : E ≃L[ℝ] Sys.Rn d) (x : M) :
    (euclideanChart (I := I) e x).target = e.symm ⁻¹' (extChartAt I x).target := by
  ext z
  simp [euclideanChart, I.range_eq_univ]

lemma euclideanChart_contMDiffAt (e : E ≃L[ℝ] Sys.Rn d) (x : M) {y : M}
    (hy : y ∈ (euclideanChart (I := I) e x).source) :
    ContMDiffAt I 𝓘(ℝ, Sys.Rn d) ∞ (euclideanChart (I := I) e x) y :=
  e.contDiff.contMDiff.contMDiffAt.comp y
    (contMDiffAt_extChartAt' (by simpa using hy))

lemma euclideanChart_symm_contMDiffAt (e : E ≃L[ℝ] Sys.Rn d) (x : M) {z : Sys.Rn d}
    (hz : z ∈ (euclideanChart (I := I) e x).target) :
    ContMDiffAt 𝓘(ℝ, Sys.Rn d) I ∞ (euclideanChart (I := I) e x).symm z := by
  have hz' : e.symm z ∈ (extChartAt I x).target := by simpa using hz
  exact ((contMDiffWithinAt_extChartAt_symm_target x hz').contMDiffAt
    ((isOpen_extChartAt_target x).mem_nhds hz')).comp z e.symm.contDiff.contMDiff.contMDiffAt

lemma euclideanChart_transition (e : E ≃L[ℝ] Sys.Rn d) (x y : M) :
    ContDiffOn ℝ ∞ (euclideanChart (I := I) e y ∘ (euclideanChart (I := I) e x).symm)
      ((euclideanChart (I := I) e x).target ∩
        (euclideanChart (I := I) e x).symm ⁻¹' (euclideanChart (I := I) e y).source) := by
  intro z hz
  exact (contMDiffAt_iff_contDiffAt.mp
    ((euclideanChart_contMDiffAt e y hz.2).comp z
      (euclideanChart_symm_contMDiffAt e x hz.1))).contDiffWithinAt

lemma smooth_read_in_euclideanChart (e : E ≃L[ℝ] Sys.Rn d) (x : M) {a : M → ℝ}
    (ha : ContMDiff I 𝓘(ℝ, ℝ) ∞ a) :
    ContDiffOn ℝ ∞ (a ∘ (euclideanChart (I := I) e x).symm)
      (euclideanChart (I := I) e x).target := by
  intro z hz
  exact (contMDiffAt_iff_contDiffAt.mp
    (ha.contMDiffAt.comp z (euclideanChart_symm_contMDiffAt e x hz))).contDiffWithinAt

lemma smooth_of_euclideanCharts (e : E ≃L[ℝ] Sys.Rn d) {ι : Type*}
    (pt : ι → M) (hcover : ∀ x, ∃ i, x ∈ (chartAt H (pt i)).source) {a : M → ℝ}
    (ha : ∀ i, ContDiffOn ℝ ∞ (a ∘ (euclideanChart (I := I) e (pt i)).symm)
      (euclideanChart (I := I) e (pt i)).target) : ContMDiff I 𝓘(ℝ, ℝ) ∞ a := by
  intro x
  obtain ⟨i, hi⟩ := hcover x
  have hx : x ∈ (euclideanChart (I := I) e (pt i)).source := by simpa using hi
  have hz := (euclideanChart (I := I) e (pt i)).map_source hx
  have hread := (ha i).contDiffAt ((euclideanChart (I := I) e (pt i)).open_target.mem_nhds hz)
  apply (hread.contMDiffAt.comp x (euclideanChart_contMDiffAt e (pt i) hx)).congr_of_eventuallyEq
  filter_upwards [(euclideanChart (I := I) e (pt i)).open_source.mem_nhds hx] with y hy
  simp only [Function.comp_apply, (euclideanChart (I := I) e (pt i)).left_inv hy]

/-- A quadratic smooth partition subordinate to finitely many Euclidean charts. -/
theorem exists_system_atlas [T2Space M] [CompactSpace M] (e : E ≃L[ℝ] Sys.Rn d) :
    ∃ (A : Sys.Atlas d M) (pt : A.ι → M),
      (∀ i, A.ch i = euclideanChart (I := I) e (pt i)) ∧
      (∀ x, ∃ i, x ∈ (chartAt H (pt i)).source) ∧
      (∀ i, ContMDiff I 𝓘(ℝ, ℝ) ∞ (A.σ i)) := by
  classical
  obtain ⟨n, pt, hcover⟩ :=
    Submission.Obl.SphereFlow__SurfaceParabolic__short_time.Assembly.exists_fin_chart_cover
      (H := H) (M := M)
  obtain ⟨ρ, hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate (I := I) isClosed_univ
    (fun i : Fin n => (chartAt H (pt i)).source)
    (fun i => (chartAt H (pt i)).open_source) (fun x _ => mem_iUnion.mpr (hcover x))
  let S : M → ℝ := fun x => ∑ i, ρ i x ^ 2
  have hS : ∀ x, 0 < S x := by
    intro x
    obtain ⟨i, hi⟩ := ρ.exists_pos_of_mem (mem_univ x)
    exact (pow_pos hi 2).trans_le (Finset.single_le_sum (fun j _ => sq_nonneg (ρ j x))
      (Finset.mem_univ i))
  let σ : Fin n → M → ℝ := fun i x => ρ i x / Real.sqrt (S x)
  have hσ (i j : Fin n) : ContDiffOn ℝ ∞ (σ j ∘ (euclideanChart (I := I) e (pt i)).symm)
      (euclideanChart (I := I) e (pt i)).target := by
    have hr (k : Fin n) := smooth_read_in_euclideanChart e (pt i) (ρ k).contMDiff
    have hs : ContDiffOn ℝ ∞ (S ∘ (euclideanChart (I := I) e (pt i)).symm)
        (euclideanChart (I := I) e (pt i)).target :=
      ContDiffOn.sum (fun k _ => (hr k).pow 2)
    exact (hr j).div (hs.sqrt (fun z _ => (hS _).ne'))
      (fun z _ => (Real.sqrt_pos.mpr (hS _)).ne')
  let A : Sys.Atlas d M := {
    ι := Fin n
    ch := fun i => euclideanChart (I := I) e (pt i)
    trans_smooth := fun i j => euclideanChart_transition e (pt i) (pt j)
    σ := σ
    σ_smooth := hσ
    σ_supp := by
      intro i
      rw [euclideanChart_source]
      apply Set.Subset.trans (closure_mono ?_) (hρ i)
      intro x hx
      contrapose! hx
      apply Function.notMem_support.mpr
      exact div_eq_zero_iff.mpr (Or.inl (Function.notMem_support.mp hx))
    σ_nonneg := fun i x => div_nonneg (ρ.nonneg i x) (Real.sqrt_nonneg _)
    σ_sum := by
      intro x
      change (∑ i, (ρ i x / Real.sqrt (S x)) ^ 2) = 1
      simp only [div_pow, Real.sq_sqrt (hS x).le, ← Finset.sum_div]
      exact div_self (hS x).ne' }
  refine ⟨A, pt, fun _ => rfl, hcover, ?_⟩
  intro j
  exact smooth_of_euclideanCharts e pt hcover (fun i => hσ i j)

end SystemGeometry
end Submission.Obl.SphereFlow__Ricci__short_time_classical_flow
