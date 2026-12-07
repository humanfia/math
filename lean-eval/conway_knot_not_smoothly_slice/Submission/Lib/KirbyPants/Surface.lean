import Submission.Lib.KirbyPants.RealGraph

namespace Submission.Lib.KirbyPants

open Set Function Filter Topology LeanEval.KnotTheory
open Submission.Lib.KirbyBands
open Submission.Lib.MarkedHandles (loopImage)

noncomputable section

private def combination {E : Type*} [AddCommGroup E] [Module ℝ E] (v : Fin 3 → E) :
    (Fin 3 → ℝ) →ₗ[ℝ] E :=
  ∑ i, (LinearMap.proj i : (Fin 3 → ℝ) →ₗ[ℝ] ℝ).smulRight (v i)

private theorem combination_apply {E : Type*} [AddCommGroup E] [Module ℝ E] (v : Fin 3 → E) (w) :
    combination v w = ∑ i, w i • v i := by
  simp [combination, LinearMap.sum_apply]

/-- Projection-injectivity gives an affine formula on the entire projected triangle,
including when the recorded triangle is a point or a segment. -/
theorem affine_formula_of_projection {E F : Type*} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup F] [Module ℝ F] (v : Fin 3 → E × F)
    (h : InjOn Prod.fst (convexHull ℝ (range v))) :
    ∃ A : E →ᵃ[ℝ] F, ∀ z ∈ convexHull ℝ (range v), A z.1 = z.2 := by
  let P := combination (fun i => ((v i).1, (1 : ℝ)))
  let V := combination v
  have hfst (w) : (P w).1 = (V w).1 := by simp [P, V, combination_apply, Prod.fst_sum]
  have hsnd (w) : (P w).2 = ∑ i, w i := by simp [P, combination_apply, Prod.snd_sum]
  let c : Fin 3 → ℝ := fun _ => 1 / 3
  have hc : ∑ i, c i = 1 := by norm_num [c, Fin.sum_univ_three]
  have hmem (w : Fin 3 → ℝ) (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1) :
      V w ∈ convexHull ℝ (range v) :=
    mem_convexHull_of_exists_fintype w v hw hs (fun i => mem_range_self _) (combination_apply v w).symm
  have hker : P.rangeRestrict.ker ≤ V.ker := by
    intro w hw
    have hzero : P w = 0 := by simpa [LinearMap.ker_rangeRestrict, LinearMap.mem_ker] using hw
    have near : ∀ᶠ t : ℝ in 𝓝 (0 : ℝ), ∀ i, 0 < c i + t * w i := by
      apply eventually_all.mpr
      intro i
      exact (show Continuous (fun t : ℝ => c i + t * w i) by fun_prop).continuousAt.eventually
        (Ioi_mem_nhds (by norm_num [c] : 0 < c i + 0 * w i))
    obtain ⟨t, ht, ht0⟩ := ((near.filter_mono nhdsWithin_le_nhds).and
      (self_mem_nhdsWithin : ∀ᶠ t : ℝ in 𝓝[>] 0, t ∈ Ioi 0)).exists
    have hP : P (c + t • w) = P c := by rw [map_add, map_smul, hzero, smul_zero, add_zero]
    have he := h (hmem (c + t • w) (fun i => (ht i).le)
      ((hsnd _).symm.trans ((congrArg Prod.snd hP).trans ((hsnd _).trans hc))))
      (hmem c (by intro i; norm_num [c]) hc)
      ((hfst _).symm.trans ((congrArg Prod.fst hP).trans (hfst _)))
    rw [map_add, map_smul, add_eq_left, smul_eq_zero] at he
    exact he.resolve_left (ne_of_gt ht0)
  have sur := LinearMap.range_eq_top.mp P.range_rangeRestrict
  let L := LinearMap.liftOfSurjective sur ⟨V, hker⟩
  obtain ⟨D, hD⟩ := L.exists_extend
  have hval (w) : D (P w) = V w :=
    (LinearMap.congr_fun hD (P.rangeRestrict w)).trans (LinearMap.equivOfSurjective_apply sur hker)
  let A : E →ᵃ[ℝ] F := AffineMap.snd.comp (D.toAffineMap.comp
    ((AffineMap.id ℝ E).prod (AffineMap.const ℝ E (1 : ℝ))))
  have eqv : EqOn (A.comp (AffineMap.fst : E × F →ᵃ[ℝ] E)) (AffineMap.snd : E × F →ᵃ[ℝ] F) (range v) := by
    rintro _ ⟨i, rfl⟩
    have eq := hval (Pi.single i 1)
    simp only [P, V, combination_apply, Pi.single_apply, ite_smul, one_smul, zero_smul] at eq
    change (D ((v i).1, 1)).2 = (v i).2
    simpa using congrArg Prod.snd eq
  exact ⟨A, fun _ hz => AffineMap.eqOn_affineSpan eqv (convexHull_subset_affineSpan _ hz)⟩


/-- A finite piecewise affine embedding of a rectangular pair of pants. -/
structure EmbeddedPants (dot old fixed outer : Set R3) where
  f : RealPlane → R3
  embedding : IsEmbedding (realPants.domRestrict f)
  faces : List (Fin 3 → RealPlane)
  cover : (⋃ t ∈ faces, convexHull ℝ (range t)) = realPants
  affine : ∀ t ∈ faces, ∃ A : RealPlane →ᵃ[ℝ] R3, EqOn f A (convexHull ℝ (range t))
  disjoint : Disjoint (f '' realPants) dot
  old_eq : f '' realRim 1 2 1 2 = old
  fixed_eq : f '' realRim 3 4 1 2 = fixed
  outer_eq : f '' realRim 0 5 0 3 = outer

private theorem fst_hull (v : Fin 3 → RealVertex) :
    Prod.fst '' convexHull ℝ (range v) = convexHull ℝ (range (Prod.fst ∘ v)) := by
  rw [Set.range_comp]
  exact (LinearMap.fst ℝ RealPlane R3).image_convexHull _

private theorem rims_in_domain :
    realRim 1 2 1 2 ⊆ realPants ∧ realRim 3 4 1 2 ⊆ realPants ∧ realRim 0 5 0 3 ⊆ realPants := by
  refine ⟨?_, ?_, ?_⟩ <;>
    rintro ⟨x,y⟩ hx <;>
    norm_num [realRim, realPants, realRectangle, realInside, Set.mem_sdiff, Set.mem_prod,
      mem_Icc, mem_Ioo] at hx ⊢ <;> grind

/-- The slide certificate gives a single embedded real PL surface with the three
ordered cuffs. Finiteness and projection injectivity suffice even for redundant faces. -/
theorem embeddedPants_of_slide {r b g b' : Loop} (hs : Slide r b g b') :
    Nonempty (EmbeddedPants (loopImage r) (loopImage b) (loopImage g) (loopImage b')) := by
  classical
  obtain ⟨faces, hd, hi, hj, hr, hb, hg, ho⟩ := realGraph_of_slide hs
  let G := realGraph faces
  have bij : BijOn Prod.fst G realPants := ⟨mapsTo_iff_image_subset.mpr hd.le, hi, hd.ge⟩
  let e := bij.equiv Prod.fst
  let : CompactSpace G := isCompact_iff_compactSpace.mp (isCompact_realGraph faces)
  have he : Continuous e := (continuous_fst.comp continuous_subtype_val).subtype_mk _
  let H := he.homeoOfEquivCompactToT2
  let f (u : RealPlane) := if h : u ∈ realPants then (H.symm ⟨u,h⟩).val.2 else 0
  have fx (u : realPants) : f u.val = (H.symm u).val.2 := dite_eq_left u.2
  have fgraph {z : RealVertex} (hz : z ∈ G) : f z.1 = z.2 :=
    (fx (H ⟨z,hz⟩)).trans (congrArg (fun q : G => q.val.2) (H.symm_apply_apply ⟨z,hz⟩))
  have gsnd : IsEmbedding (fun z : G => z.val.2) :=
    ((continuous_snd.comp continuous_subtype_val).isClosedEmbedding
      (fun x y heq => Subtype.ext (hj x.2 y.2 heq))).isEmbedding
  have image_eq {C : Set RealPlane} (hC : C ⊆ realPants) : f '' C = imageOver G C := by
    ext x
    constructor
    · rintro ⟨u, hu, rfl⟩
      obtain ⟨z, hz, rfl⟩ := hd.ge (hC hu)
      exact ⟨z, ⟨hz,hu⟩, (fgraph hz).symm⟩
    · rintro ⟨z, ⟨hz, hu⟩, rfl⟩
      exact ⟨z.1, hu, fgraph hz⟩
  let face (t : Patch) := Prod.fst ∘ (castVertex ∘ t)
  refine ⟨⟨f, ?_, faces.map face, ?_, ?_, ?_,
    (image_eq rims_in_domain.1).trans hb, (image_eq rims_in_domain.2.1).trans hg,
    (image_eq rims_in_domain.2.2).trans ho⟩⟩
  · have eq : realPants.domRestrict f = (fun z : G => z.val.2) ∘ H.symm := funext fx
    rw [eq]
    exact gsnd.comp H.symm.isEmbedding
  · rw [← hd]
    ext x
    simp only [mem_iUnion, List.mem_map]
    constructor
    · rintro ⟨u, ⟨t,ht,rfl⟩, hx⟩
      obtain ⟨z,hz,rfl⟩ := (fst_hull _).ge hx
      exact ⟨z, ⟨t,ht,hz⟩, rfl⟩
    · rintro ⟨z, ⟨t,ht,hz⟩, rfl⟩
      exact ⟨face t, ⟨t,ht,rfl⟩, (fst_hull _).le (mem_image_of_mem _ hz)⟩
  · intro u hu
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hu
    have hsub : convexHull ℝ (range (castVertex ∘ t)) ⊆ G := fun z hz => ⟨t,ht,hz⟩
    obtain ⟨A,hA⟩ := affine_formula_of_projection (castVertex ∘ t) (hi.mono hsub)
    refine ⟨A, fun x hx => ?_⟩
    obtain ⟨z,hz,rfl⟩ := (fst_hull _).ge hx
    exact (fgraph (hsub hz)).trans (hA z hz).symm
  · apply hr.mono_left
    rintro _ ⟨u,hu,rfl⟩
    obtain ⟨z, hz, rfl⟩ := hd.ge hu
    exact ⟨z,hz,(fgraph hz).symm⟩

end
end Submission.Lib.KirbyPants
