import Submission.P2M.Context_d01dece784074564adbadf29754f2d62
import Submission.Theorems.Thm_Geometry_Equichordal_openQuotientMap_exists_openEmbedding_of_same_fibers
import Submission.Theorems.Thm_Geometry_Equichordal_analyticAt_exists_open_primitive_factorization
import Mathlib.Topology.OpenPartialHomeomorph.Continuity
import Mathlib.Topology.OpenPartialHomeomorph.Composition
                                                                                            
                                                                                       
                                                        
                                                         

open Geometry.Equichordal Topology Filter Metric Set

private theorem open_restrict_of_map_nhds {M : Type*} [TopologicalSpace M]
    (f : ℂ → M) (U : Set ℂ) (hU : IsOpen U)
    (hf : ∀ z ∈ U, Filter.map f (𝓝 z) = 𝓝 (f z)) :
    Continuous (U.domRestrict f) ∧ IsOpenMap (U.domRestrict f) := by
  constructor
  · apply continuousOn_iff_continuous_domRestrict.mp
    intro z hz
    exact (show ContinuousAt f z from (hf z hz).le).continuousWithinAt
  · apply isOpenMap_iff_nhds_le.mpr
    intro z
    change 𝓝 (f z.1) ≤ Filter.map (f ∘ Subtype.val) (𝓝 z)
    rw [← Filter.map_map, map_nhds_subtype_val, hU.nhdsWithin_eq z.2, hf z.1 z.2]

theorem _root_.P2M_Sol_7ff7471849a04883bd08add2776b05b9.solution {M E : Type*} [TopologicalSpace M]
    [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    (f : ℂ → M) (k : M → E) (a : ℂ)
    (U : Set ℂ) (hU : IsOpen U) (haU : a ∈ U)
    (hopen : ∀ z ∈ U, Filter.map f (𝓝 z) = 𝓝 (f z))
    (W : Set M) (hW : IsOpen W) (haW : f a ∈ W) (hkinj : InjOn k W)
    (han : AnalyticAt ℂ (k ∘ f) a)
    (hnon : ¬ ∀ᶠ z in 𝓝 a, k (f z) = k (f a)) :
    ∃ A : OpenPartialHomeomorph ℂ M,
      0 ∈ A.source ∧ A 0 = f a ∧ A.target ⊆ W ∧
      AnalyticOnNhd ℂ (k ∘ A) A.source ∧ InjOn (k ∘ A) A.source ∧
      ∃ V : Set ℂ, IsOpen V ∧ a ∈ V ∧ V ⊆ U ∧ f '' V = A.target ∧
        AnalyticOnNhd ℂ (A.symm ∘ f) V := by
  classical
  obtain ⟨r, hr, ψ, h, V, hV, haV, hψ, hψinj, hψa, hha, hh, hhmap,
    hfactor, hhopen, _⟩ := analyticAt_exists_open_primitive_factorization
      (k ∘ f) a han hnon
  have hfa : ContinuousAt f a := (hopen a haU).le
  have hN : V ∩ U ∩ f ⁻¹' W ∈ 𝓝 a :=
    inter_mem (inter_mem (hV.mem_nhds haV) (hU.mem_nhds haU))
      (hfa.preimage_mem_nhds (hW.mem_nhds haW))
  obtain ⟨O, hOsub, hO, haO⟩ := _root_.mem_nhds_iff.mp hN
  have hOV : O ⊆ V := fun z hz => (hOsub hz).1.1
  have hOU : O ⊆ U := fun z hz => (hOsub hz).1.2
  have hOW : MapsTo f O W := fun z hz => (hOsub hz).2
  obtain ⟨hfO, hfOopen⟩ := open_restrict_of_map_nhds f O hO
    (fun z hz => hopen z (hOU hz))
  obtain ⟨hhO, hhOopen⟩ := open_restrict_of_map_nhds h O hO
    (fun z hz => hhopen z (hOV hz))
  let H := h '' O
  have hH : IsOpen H := by
    simpa only [Set.range_domRestrict] using hhOopen.isOpen_range
  let p : O → H := fun z => ⟨h z.1, ⟨z.1, z.2, rfl⟩⟩
  have hp : IsOpenQuotientMap p := by
    refine ⟨?_, hhO.subtype_mk _, hhOopen.codRestrict _⟩
    rintro ⟨w, z, hz, rfl⟩
    exact ⟨⟨z, hz⟩, rfl⟩
  have hker : ∀ z w : O, p z = p w ↔ f z.1 = f w.1 := by
    intro z w
    constructor
    · intro heq
      apply hkinj (hOW z.2) (hOW w.2)
      change (k ∘ f) z.1 = (k ∘ f) w.1
      rw [hfactor z.1 (hOV z.2), hfactor w.1 (hOV w.2)]
      exact congrArg ψ (congrArg Subtype.val heq)
    · intro heq
      apply Subtype.ext
      apply hψinj (ball_subset_closedBall (hhmap (hOV z.2)))
        (ball_subset_closedBall (hhmap (hOV w.2)))
      rw [← hfactor z.1 (hOV z.2), ← hfactor w.1 (hOV w.2)]
      exact congrArg k heq
  obtain ⟨e, he, hep, herange, _⟩ :=
    openQuotientMap_exists_openEmbedding_of_same_fibers p (O.domRestrict f)
      hp hfO hfOopen hker
  letI : Nonempty H := ⟨⟨h a, ⟨a, haO, rfl⟩⟩⟩
  let A : OpenPartialHomeomorph ℂ M :=
    (hH.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph
      (Subtype.val : H → ℂ)).symm.trans (he.toOpenPartialHomeomorph e)
  have hAs : A.source = H := by simp [A]
  have hAt : A.target = range e := by simp [A]
  have hAe (w : H) : A w.1 = e w := by
    simp only [A, OpenPartialHomeomorph.trans_apply,
      IsOpenEmbedding.toOpenPartialHomeomorph_apply,
      IsOpenEmbedding.toOpenPartialHomeomorph_left_inv]
  have hAf (z : ℂ) (hz : z ∈ O) : A (h z) = f z := by
    rw [hAe (p ⟨z, hz⟩)]
    exact congrFun hep ⟨z, hz⟩
  have hzero : (0 : ℂ) ∈ A.source := by
    rw [hAs]
    exact ⟨a, haO, hha⟩
  have hAψ : ∀ z ∈ A.source, (k ∘ A) z = ψ z := by
    intro z hz
    rw [hAs] at hz
    obtain ⟨w, hw, rfl⟩ := hz
    change k (A (h w)) = ψ (h w)
    rw [hAf w hw]
    exact hfactor w (hOV hw)
  have hAball : A.source ⊆ closedBall 0 r := by
    rw [hAs]
    rintro z ⟨w, hw, rfl⟩
    exact ball_subset_closedBall (hhmap (hOV hw))
  refine ⟨A, hzero, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← hha]
    exact hAf a haO
  · rw [hAt, herange]
    rintro _ ⟨z, rfl⟩
    exact hOW z.2
  · intro z hz
    apply (hψ z (hAball hz)).congr
    filter_upwards [A.open_source.mem_nhds hz] with w hw
    exact (hAψ w hw).symm
  · intro z hz w hw heq
    apply hψinj (hAball hz) (hAball hw)
    rw [← hAψ z hz, ← hAψ w hw]
    exact heq
  · refine ⟨O, hO, haO, hOU, ?_, ?_⟩
    · rw [hAt, herange, Set.range_domRestrict]
    · intro w hw
      apply (hh w (hOV hw)).congr
      filter_upwards [hO.mem_nhds hw] with z hz
      change h z = A.symm (f z)
      rw [← hAf z hz, A.left_inv (by rw [hAs]; exact ⟨z, hz, rfl⟩)]

