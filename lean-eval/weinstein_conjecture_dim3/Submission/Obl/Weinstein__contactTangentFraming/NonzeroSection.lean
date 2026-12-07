import Mathlib

namespace Submission.Obl.Weinstein__contactTangentFraming

open Bundle Set Filter Function Module
open scoped Manifold ContDiff Topology ENNReal

noncomputable section

variable {E H M F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M] {I : ModelWithCorners ℝ E H}
  [IsManifold I ∞ M] [NormedAddCommGroup F] [NormedSpace ℝ F]

private theorem exists_notMem_chart_image {x : M} {s : Set M} {f : M → F}
    (hdim : finrank ℝ E < finrank ℝ F) (hs : s ⊆ (extChartAt I x).source)
    (hf : ContMDiffOn I 𝓘(ℝ, F) ∞ f s) : ∃ c : F, c ∉ f '' s := by
  let e := extChartAt I x
  let t := e.target ∩ e.symm ⁻¹' s
  have hsmooth : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ (f ∘ e.symm) t :=
    hf.comp ((contMDiffOn_extChartAt_symm x).mono inter_subset_left) inter_subset_right
  have hsmall : dimH t < (finrank ℝ F : ℝ≥0∞) := calc
    _ ≤ dimH (univ : Set E) := dimH_mono (subset_univ t)
    _ = _ := Real.dimH_univ_eq_finrank E
    _ < _ := by exact_mod_cast hdim
  obtain ⟨c, hc⟩ := (hsmooth.contDiffOn.differentiableOn (by simp)
    |>.dense_compl_image_of_dimH_lt_finrank hsmall).nonempty
  refine ⟨c, fun ⟨y, hy, heq⟩ => hc ⟨e y, ⟨e.map_source (hs hy), ?_⟩, ?_⟩⟩
  · simpa [e.left_inv (hs hy)] using hy
  · simpa [comp_def, e.left_inv (hs hy)] using heq

variable {V : M → Type*} [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)]
  [∀ x, TopologicalSpace (V x)] [TopologicalSpace (TotalSpace F V)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V I]

/-- Add a bump times a constant vector in local bundle coordinates. On the support,
the constants causing zeros are the image of a lower-dimensional smooth map. -/
private theorem avoid_zero_on_bump [T2Space M] (hdim : finrank ℝ E < finrank ℝ F)
    {x : M} (b : SmoothBumpFunction I x)
    (e : Trivialization F (TotalSpace.proj : TotalSpace F V → M)) [MemTrivializationAtlas e]
    (hb : tsupport b ⊆ e.baseSet) (s : Cₛ^∞⟮I; F, V⟯) :
    ∃ s' : Cₛ^∞⟮I; F, V⟯, ∀ y, (b y ≠ 0 ∨ s y ≠ 0) → s' y ≠ 0 := by
  let g := fun y => (e ⟨y, s y⟩).2
  have hg : ContMDiffOn I 𝓘(ℝ, F) ∞ g e.baseSet :=
    e.contMDiffOn_section_baseSet_iff.mp s.contMDiff.contMDiffOn
  have hratio : ContMDiffOn I 𝓘(ℝ, F) ∞ (fun y => (b y)⁻¹ • g y) (support b) :=
    (b.contMDiff.contMDiffOn.inv₀ (fun _ hy => hy)).smul (hg.mono (subset_closure.trans hb))
  obtain ⟨c, hc⟩ := exists_notMem_chart_image hdim
    (extChartAt_source I x ▸ b.support_subset_source) hratio
  let u (y : M) := e.symm y c
  have hu : ContMDiffOn I (I.prod 𝓘(ℝ, F)) ∞ (fun y => TotalSpace.mk' F y (u y)) e.baseSet := by
    apply e.contMDiffOn_section_baseSet_iff.mpr
    exact (contMDiffOn_const (c := c)).congr (fun y hy => by simp [u, e.apply_mk_symm hy])
  let p : Cₛ^∞⟮I; F, V⟯ :=
    ⟨(b : M → ℝ) • u, b.contMDiff.contMDiffOn.smul_section_of_tsupport e.open_baseSet hb hu⟩
  refine ⟨s - p, fun y h hy => ?_⟩
  change s y - b y • u y = 0 at hy
  by_cases hby : b y = 0
  · exact (h.resolve_left (not_ne_iff.mpr hby)) (by simpa [hby] using hy)
  · have hbase := hb (subset_tsupport b hby)
    have he : g y = b y • c := by
      have he := congrArg (e.linearEquivAt ℝ y hbase) (sub_eq_zero.mp hy)
      simpa [g, u, e.apply_mk_symm hbase] using he
    exact hc ⟨y, hby, by simp [he, smul_smul, hby]⟩

/-- A smooth real vector bundle of rank greater than the dimension of a compact manifold
admits a nowhere-zero smooth section. -/
theorem exists_nowhere_zero_section [T2Space M] [CompactSpace M]
    (hdim : finrank ℝ E < finrank ℝ F) :
    ∃ s : Cₛ^∞⟮I; F, V⟯, ∀ x, s x ≠ 0 := by
  classical
  let U (x : M) := (trivializationAt F V x).baseSet
  obtain ⟨ι, b, hb⟩ := SmoothBumpCovering.exists_isSubordinate I (s := (univ : Set M))
    (U := U) isClosed_univ (fun x _ =>
      (trivializationAt F V x).open_baseSet.mem_nhds (FiberBundle.mem_baseSet_trivializationAt' x))
  let := b.fintype
  have hstep (J : Finset ι) : ∃ s : Cₛ^∞⟮I; F, V⟯, ∀ y, (∃ i ∈ J, b i y ≠ 0) → s y ≠ 0 := by
    induction J using Finset.induction_on with
    | empty => exact ⟨0, by simp⟩
    | insert i J hi ih =>
      obtain ⟨s, hs⟩ := ih
      obtain ⟨s', hs'⟩ := avoid_zero_on_bump hdim (b i) (trivializationAt F V (b.c i)) (hb i) s
      refine ⟨s', fun y ⟨j, hj, hjy⟩ => hs' y ?_⟩
      rcases Finset.mem_insert.mp hj with rfl | hj
      · exact Or.inl hjy
      · exact Or.inr (hs y ⟨_, hj, hjy⟩)
  obtain ⟨s, hs⟩ := hstep Finset.univ
  exact ⟨s, fun y => hs y ⟨_, Finset.mem_univ _, b.mem_support_ind y (mem_univ _)⟩⟩

end

end Submission.Obl.Weinstein__contactTangentFraming
