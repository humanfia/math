-- Adapted from this LOT tree, o093/x0192 at 34cb04e, Submission/Obl/Piccirillo__boundaryProductOfIncompressibleTorus/FiberChart.lean.
import Submission.Obl.Piccirillo__extendProperDiskAcrossCutBall.Filling.CompressChart
import Submission.Obl.Piccirillo__extendProperDiskAcrossCutBall.Filling.FiberLift

/-! Euclidean neighborhoods of the single exceptional fiber of a sphere quotient. -/

noncomputable section

namespace Submission.Obl.Piccirillo__extendProperDiskAcrossCutBall.Filling

open Set Function Topology LeanEval.KnotTheory

/-- A puncture of the three-sphere has a full Euclidean chart. -/
def sphere_puncture (z : OnePoint R3) : ↥({z}ᶜ : Set (OnePoint R3)) ≃ₜ R3 := by
  let S := Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1
  let e : OnePoint R3 ≃ₜ S := onePointEquivSphereOfFinrankEq (by simp)
  letI : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) := ⟨by simp⟩
  let v := stereographic' 3 (e z)
  let w := e.subtype (p := fun x => x ∈ ({z}ᶜ : Set _)) (q := fun y => y ∈ v.source)
    (fun x => by rw [stereographic'_source]; simp)
  exact ((w.trans v.toHomeomorphSourceTarget).trans (Homeomorph.setCongr (stereographic'_target _))).trans
    (Homeomorph.Set.univ _)

private theorem squeeze_marked_chart {M : Type*} [TopologicalSpace M] {U : Set M} (ho : IsOpen U)
    (D : Set M) (L : Submodule ℝ R3) (j : U → R3) (hj : IsOpenEmbedding j)
    (hmark : ∀ x : U, j x ∈ L ↔ x.val ∈ D) (a : U) (haD : a.val ∈ D) {O : Set M} (hO : IsOpen O) (ha : a.val ∈ O) :
    ∃ (V N : Set M) (e : U ≃ₜ V), IsOpen V ∧ V ⊆ O ∧ IsOpen N ∧ a.val ∈ N ∧ N ⊆ U ∧
      (∀ x : U, x.val ∈ N → (e x).val = x.val) ∧ ∀ x : U, (e x).val ∈ D ↔ x.val ∈ D := by
  let P := j '' (Subtype.val ⁻¹' O)
  have hP : IsOpen P := hj.isOpenMap _ (hO.preimage continuous_subtype_val)
  obtain ⟨f,hf,hfP,hfmark,L',hL,haL,hfix⟩ := compress_space_subspace L hP (mem_image_of_mem j ha)
    ((hmark a).mpr haD)
  let d := hj.isEmbedding.toHomeomorph
  have memP (x : U) : f (j x) ∈ P := hfP (mem_range_self _)
  let k (x : U) : range j := ⟨f (j x),(image_subset_range _ _) (memP x)⟩
  have hk : IsOpenEmbedding k := .of_comp k (g := (Subtype.val : range j → R3))
    (hj.isOpen_range.isOpenEmbedding_subtypeVal) (hf.comp hj)
  let v (x : U) : M := (d.symm (k x)).val
  have hv : IsOpenEmbedding v :=
    ho.isOpenEmbedding_subtypeVal.comp (d.symm.isOpenEmbedding.comp hk)
  have eq (x : U) : j (d.symm (k x)) = f (j x) := congrArg Subtype.val (d.apply_symm_apply (k x))
  let N := Subtype.val '' (j ⁻¹' L')
  refine ⟨range v,N,hv.isEmbedding.toHomeomorph,hv.isOpen_range,?_,
    ho.isOpenEmbedding_subtypeVal.isOpenMap _ (hL.preimage hj.continuous),mem_image_of_mem _ haL,?_,?_,?_⟩
  · rintro _ ⟨x,rfl⟩
    obtain ⟨b,hb,eb⟩ := memP x
    change (d.symm (k x)).val ∈ O
    rw [hj.injective ((eq x).trans eb.symm)]
    exact hb
  · rintro _ ⟨x,_,rfl⟩
    exact x.property
  · intro x hx
    obtain ⟨y,hy,eqy⟩ := hx
    have ey : y = x := Subtype.ext eqy
    subst y
    change (d.symm (k x)).val = x.val
    exact congrArg Subtype.val (hj.injective ((eq x).trans (hfix hy)))
  · intro x
    change (d.symm (k x)).val ∈ D ↔ x.val ∈ D
    rw [← hmark,eq,hfmark,hmark]

/-- If the complement of a regular value embeds in Euclidean space and
contains the exceptional value, the exceptional fiber in the source sphere
has arbitrarily small open Euclidean neighborhoods. -/
theorem marked_chart_of_punctured_quotient {M : Type*} [TopologicalSpace M] [T2Space M]
    (p : C(OnePoint R3,M)) (hs : Surjective p) {a q : M} (haq : a ≠ q)
    (hsing : ∀ x y, p x = p y → p x = a ∨ x = y)
    (j : ↥({q}ᶜ : Set M) → R3) (hj : IsOpenEmbedding j)
    (L : Submodule ℝ R3) (D : Set (OnePoint R3)) (D' : Set M) (haD : a ∈ D')
    (hmark : ∀ x : ↥({q}ᶜ : Set M), j x ∈ L ↔ x.val ∈ D')
    (hpmark : ∀ x, p x ≠ a → (p x ∈ D' ↔ x ∈ D))
    (z : OnePoint R3) (hz : p z = q) (pun : ↥({z}ᶜ : Set (OnePoint R3)) ≃ₜ R3)
    (hpun : ∀ x, pun x ∈ L ↔ x.val ∈ D)
    {W : Set (OnePoint R3)} (hW : IsOpen W) (hAW : p ⁻¹' {a} ⊆ W) :
    ∃ c : R3 → OnePoint R3, IsOpenEmbedding c ∧ p ⁻¹' {a} ⊆ range c ∧ range c ⊆ W ∧
      ∀ x, c x ∈ D ↔ x ∈ L := by
  let O := (p '' Wᶜ)ᶜ
  have hO : IsOpen O := (p.continuous.isClosedMap _ hW.isClosed_compl).isOpen_compl
  have haO : a ∈ O := by rintro ⟨x,hx,ex⟩; exact hx (hAW ex)
  obtain ⟨V,N,e,hV,hin,hN,han,hNU,he,hDm⟩ := squeeze_marked_chart isOpen_compl_singleton
    D' L j hj hmark ⟨a,haq⟩ haD hO haO
  obtain ⟨H,hH,hHfix⟩ := lift_one_fiber p p.continuous.isProperMap hs a hsing e hN han hNU he
  have hHD (x : ↥(p ⁻¹' ({q}ᶜ : Set M))) : (H x).val ∈ D ↔ x.val ∈ D := by
    by_cases hh : p x.val = a
    · rw [hHfix x (hh ▸ han)]
    · have h' : p (H x).val ≠ a := by
        intro h
        have ep := he ⟨a,hNU han⟩ han
        have ee : e (({q}ᶜ : Set M).restrictPreimage p x) = e ⟨a,hNU han⟩ :=
          Subtype.ext (((hH x).symm.trans h).trans ep.symm)
        exact hh (congrArg Subtype.val (e.injective ee))
      rw [← hpmark _ h',hH,hDm]
      exact hpmark _ hh
  have eq : p ⁻¹' ({q}ᶜ : Set M) = {z}ᶜ := by
    ext x
    change (p x ≠ q) ↔ (x ≠ z)
    apply not_congr
    exact ⟨fun hx => (hsing _ _ (hx.trans hz.symm)).resolve_left (fun h => haq (h.symm.trans hx)),
      fun e => e ▸ hz⟩
  let E := (pun.symm.trans (Homeomorph.setCongr eq.symm)).trans H
  let c (x : R3) := (E x).val
  have range_eq : range c = p ⁻¹' V := by
    change range (Subtype.val ∘ E) = _
    rw [range_comp, E.surjective.range_eq,image_univ,Subtype.range_coe]
  refine ⟨c,(hV.preimage p.continuous).isOpenEmbedding_subtypeVal.comp E.isOpenEmbedding,?_,?_,?_⟩
  · rw [range_eq]
    intro x hx
    have h : p x = a := hx
    have hval := he ⟨a,hNU han⟩ han
    change p x ∈ V
    have hv : (e ⟨a,hNU han⟩).val ∈ V := (e ⟨a,hNU han⟩).property
    change (e ⟨a,hNU han⟩).val = a at hval
    simpa only [h,hval] using hv
  · rw [range_eq]
    exact fun x hx => not_not.mp (fun h => hin hx ⟨x,h,rfl⟩)

  · intro x
    exact (hHD _).trans ((hpun (pun.symm x)).symm.trans (by rw [pun.apply_symm_apply]))

theorem chart_of_punctured_quotient {M : Type*} [TopologicalSpace M] [T2Space M]
    (p : C(OnePoint R3,M)) (hs : Surjective p) {a q : M} (haq : a ≠ q)
    (hsing : ∀ x y, p x = p y → p x = a ∨ x = y)
    (j : ↥({q}ᶜ : Set M) → R3) (hj : IsOpenEmbedding j)
    {W : Set (OnePoint R3)} (hW : IsOpen W) (hAW : p ⁻¹' {a} ⊆ W) :
    ∃ c : R3 → OnePoint R3, IsOpenEmbedding c ∧ p ⁻¹' {a} ⊆ range c ∧ range c ⊆ W := by
  obtain ⟨z,hz⟩ := hs q
  obtain ⟨c,hc,hin,hout,_⟩ := marked_chart_of_punctured_quotient p hs haq hsing j hj
    ⊤ univ univ (mem_univ _) (by simp) (by simp) z hz (sphere_puncture z) (by simp) hW hAW
  exact ⟨c,hc,hin,hout⟩

end Submission.Obl.Piccirillo__extendProperDiskAcrossCutBall.Filling
