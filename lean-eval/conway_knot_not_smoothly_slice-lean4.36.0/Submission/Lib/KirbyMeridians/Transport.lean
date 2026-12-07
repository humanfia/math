import Submission.Lib.KnotTrace

namespace Submission.Lib.KirbyMeridians

open Set Function Filter Topology LeanEval.KnotTheory
open Submission.Lib.KnotTrace
open scoped Topology ContDiff

/-- A diffeomorphism between two trace subsets. Smoothness is relative to
each subset, as for the maps in `KnotTrace.EmbedsInFour`. -/
structure SmoothEquivOn (S T : Set TraceSpace) where
  f : TraceSpace → TraceSpace
  g : TraceSpace → TraceSpace
  map_f : MapsTo f S T
  map_g : MapsTo g T S
  left_inv : LeftInvOn g f S
  right_inv : RightInvOn g f T
  smooth_f : ContDiffOn ℝ ∞ f S
  smooth_g : ContDiffOn ℝ ∞ g T

namespace SmoothEquivOn

variable {S T : Set TraceSpace}

def homeo (e : SmoothEquivOn S T) : S ≃ₜ T where
  toFun := e.map_f.restrict _ _ _
  invFun := e.map_g.restrict _ _ _
  left_inv x := Subtype.ext (e.left_inv x.2)
  right_inv y := Subtype.ext (e.right_inv y.2)
  continuous_toFun := (continuousOn_iff_continuous_domRestrict.mp e.smooth_f.continuousOn).subtype_mk _
  continuous_invFun := (continuousOn_iff_continuous_domRestrict.mp e.smooth_g.continuousOn).subtype_mk _

theorem map_chart (e : SmoothEquivOn S T)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : Set E} {c : E → TraceSpace}
    (hU : IsOpen U) (hc : IsChartOn U c) (hS : MapsTo c U S) :
    IsChartOn U (e.f ∘ c) := by
  have hs := e.smooth_f.comp hc.1 hS
  refine ⟨hs, ?_, ?_⟩
  · exact IsEmbedding.subtypeVal.comp
      (e.homeo.isEmbedding.comp (hc.2.1.codRestrict S (fun x => hS x.2)))
  · intro x hx
    have hxU := hU.mem_nhds hx
    have df := (hs.contDiffAt hxU).differentiableAt (by decide)
    have dg := (e.smooth_g.differentiableOn (by decide) _ (e.map_f (hS hx))).hasFDerivWithinAt
    have h := dg.comp x df.hasFDerivAt.hasFDerivWithinAt (e.map_f.comp hS)
    have heq : EqOn (e.g ∘ (e.f ∘ c)) c U := fun _ hz => e.left_inv (hS hz)
    have he := (h.congr heq.symm (heq hx).symm).hasFDerivAt hxU
    intro v w hvw
    apply hc.2.2 x hx
    rw [he.fderiv]
    exact congrArg (fderivWithin ℝ e.g T (e.f (c x))) hvw

theorem open_image (e : SmoothEquivOn S T) {A : Set TraceSpace} (hA : A ⊆ S)
    (h : IsOpen (Subtype.val ⁻¹' A : Set S)) :
    IsOpen (Subtype.val ⁻¹' (e.f '' A) : Set T) := by
  have he : (Subtype.val ⁻¹' (e.f '' A) : Set T) =
      e.homeo.symm ⁻¹' (Subtype.val ⁻¹' A : Set S) := by
    ext y
    change (∃ a ∈ A, e.f a = y.val) ↔ e.g y.val ∈ A
    constructor
    · rintro ⟨a, ha, eq⟩
      rw [← eq, e.left_inv (hA ha)]
      exact ha
    · exact fun hy => ⟨_, hy, e.right_inv y.2⟩
  rw [he]
  exact h.preimage e.homeo.symm.continuous

theorem map_trace (e : SmoothEquivOn S T) {J : Knot} (h : IsZeroTrace J S) :
    IsZeroTrace J T := by
  obtain ⟨tube, b, k, hfr, hb, hk, hS, ob, ok, compat⟩ := h
  have cb : b '' zeroHandle ⊆ S := hS ▸ subset_union_left
  have ck : k '' twoHandle ⊆ S := hS ▸ subset_union_right
  have u : IsOpen zeroHandle := isOpen_lt continuous_snd continuous_const
  have hr : Continuous radius := by delta radius; fun_prop
  have v : IsOpen twoHandle := (isOpen_lt (hr.comp continuous_fst) continuous_const).inter
    (isOpen_lt (hr.comp continuous_snd) continuous_const)
  refine ⟨tube, e.f ∘ b, e.f ∘ k, hfr,
    e.map_chart u hb (mapsTo_iff_image_subset.mpr cb),
    e.map_chart v hk (mapsTo_iff_image_subset.mpr ck), ?_, ?_, ?_, ?_⟩
  · rw [image_comp, image_comp, ← image_union, ← hS]
    exact (Subset.antisymm e.map_f.image_subset fun y hy => ⟨_, e.map_g hy, e.right_inv hy⟩).symm
  · rw [image_comp]
    exact e.open_image cb ob
  · rw [image_comp]
    exact e.open_image ck ok
  · intro a ha p hp
    rw [← compat a ha p hp]
    exact e.left_inv.injOn.eq_iff (cb (mem_image_of_mem _ ha)) (ck (mem_image_of_mem _ hp))

end SmoothEquivOn
end Submission.Lib.KirbyMeridians
