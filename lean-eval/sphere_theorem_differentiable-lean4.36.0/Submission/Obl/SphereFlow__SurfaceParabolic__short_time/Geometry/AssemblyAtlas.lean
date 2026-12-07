import Mathlib
import Submission.Obl.SphereFlow__SurfaceParabolic__short_time.Interface
import Submission.Obl.SphereFlow__SurfaceParabolic__short_time.Charts
import Submission.Obl.SphereFlow__SurfaceParabolic__short_time.Geometry.AssemblyCharts

/-!
# A finite `R2`-atlas of a compact boundaryless surface

`exists_chR2_atlas`: a compact boundaryless surface carries an `Atlas` (in the sense of
`Interface.lean`) whose charts are the charts `chR2 I hdim (pt i)` at finitely many base points
`pt i`, with the quadratic partition of unity `σ i = ρ i / √(∑ j, ρ j ^ 2)` built from a smooth
partition of unity `ρ` subordinate to the chart sources.
-/

open Set Filter Topology
open scoped ContDiff Manifold

namespace Submission.Obl.SphereFlow__SurfaceParabolic__short_time.Assembly

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- Finitely many base points whose chart sources cover a compact charted space. -/
theorem exists_fin_chart_cover [CompactSpace M] :
    ∃ (n : ℕ) (pt : Fin n → M), ∀ x, ∃ i, x ∈ (chartAt H (pt i)).source := by
  obtain ⟨t, ht⟩ := CompactSpace.elim_nhds_subcover (fun x : M => (chartAt H x).source)
    (fun x => (chartAt H x).open_source.mem_nhds (mem_chart_source H x))
  refine ⟨t.card, fun i => (t.equivFin.symm i).1, fun x => ?_⟩
  have hx : x ∈ ⋃ y ∈ t, (chartAt H y).source := by rw [ht]; trivial
  obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.mp hx
  exact ⟨t.equivFin ⟨y, hy⟩, by simpa using hxy⟩

variable [IsManifold I ∞ M]

/-- A compact boundaryless surface has a finite `R2`-atlas made of the charts `chR2`. -/
theorem exists_chR2_atlas [T2Space M] [CompactSpace M] (hdim : Module.finrank ℝ E = 2) :
    ∃ (A : Atlas M) (pt : A.ι → M), (∀ i, A.ch i = chR2 I hdim (pt i)) ∧
      (∀ x, ∃ i, x ∈ (chartAt H (pt i)).source) := by
  obtain ⟨n, pt, hcov⟩ := exists_fin_chart_cover (H := H) (M := M)
  obtain ⟨ρ, hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate (I := I) isClosed_univ
    (fun i : Fin n => (chartAt H (pt i)).source) (fun i => (chartAt H (pt i)).open_source)
    (fun x _ => mem_iUnion.mpr (hcov x))
  have hSpos : ∀ x, 0 < ∑ j, ρ j x ^ 2 := by
    intro x
    obtain ⟨i, hi⟩ := ρ.exists_pos_of_mem (mem_univ x)
    exact lt_of_lt_of_le (pow_pos hi 2)
      (Finset.single_le_sum (f := fun j => ρ j x ^ 2) (fun j _ => sq_nonneg _)
        (Finset.mem_univ i))
  have hρc : ∀ (i j : Fin n), ContDiffOn ℝ ∞ ((ρ j : M → ℝ) ∘ (chR2 I hdim (pt i)).symm)
      (chR2 I hdim (pt i)).target :=
    fun i j => contDiffOn_comp_chR2_symm hdim (pt i) (ρ j).contMDiff.contMDiffOn
  refine ⟨{ ι := Fin n
            ch := fun i => chR2 I hdim (pt i)
            trans_smooth := fun i j => chR2_trans_contDiffOn hdim (pt i) (pt j)
            σ := fun i x => ρ i x / Real.sqrt (∑ j, ρ j x ^ 2)
            σ_smooth := ?_
            σ_supp := ?_
            σ_nonneg := ?_
            σ_sum := ?_ }, pt, fun i => rfl, hcov⟩
  · intro i j
    have hS : ContDiffOn ℝ ∞ (fun z => ∑ k, ρ k ((chR2 I hdim (pt i)).symm z) ^ 2)
        (chR2 I hdim (pt i)).target :=
      ContDiffOn.sum fun k _ => (hρc i k).pow 2
    exact (hρc i j).div (hS.sqrt fun z _ => (hSpos _).ne')
      fun z _ => (Real.sqrt_pos.mpr (hSpos _)).ne'
  · intro i
    show tsupport _ ⊆ (chR2 I hdim (pt i)).source
    rw [chR2_source]
    refine (closure_mono ?_).trans (hρ i)
    intro x hx
    simp only [Function.mem_support] at hx ⊢
    intro h
    apply hx
    simp [h]
  · intro i x
    exact div_nonneg (ρ.nonneg i x) (Real.sqrt_nonneg _)
  · intro x
    simp only [div_pow, Real.sq_sqrt (hSpos x).le]
    rw [← Finset.sum_div, div_self (hSpos x).ne']

end Submission.Obl.SphereFlow__SurfaceParabolic__short_time.Assembly
