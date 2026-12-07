-- Adapted from this LOT tree, o093/x0192 at 34cb04e, Submission/Obl/Piccirillo__boundaryProductOfIncompressibleTorus/CollapseMap.lean.
import Mathlib

/-! Collapsing a closed set to the point at infinity of its complement. -/

noncomputable section

namespace Submission.Obl.Piccirillo__extendProperDiskAcrossCutBall.Filling

open Set Function Topology

private def collapseFun {X : Type*} [TopologicalSpace X] (K : Set X) (x : X) : OnePoint (↥(Kᶜ)) := by
  classical
  exact if h : x ∈ K then OnePoint.infty else OnePoint.some ⟨x,h⟩

private theorem preimage_collapse {X : Type*} [TopologicalSpace X] (K : Set X)
    {V : Set (OnePoint (↥(Kᶜ)))} (h : OnePoint.infty ∉ V) :
    collapseFun K ⁻¹' V = Subtype.val '' (OnePoint.some ⁻¹' V) := by
  classical
  ext x
  by_cases hx : x ∈ K
  · simp only [mem_preimage,collapseFun,hx,dite_true,h,false_iff]
    rintro ⟨v,_,rfl⟩
    exact v.property hx
  · constructor
    · intro H
      exact ⟨⟨x,hx⟩,by simpa only [collapseFun,mem_preimage,hx,dite_false] using H,rfl⟩
    · rintro ⟨v,hv,rfl⟩
      simpa only [mem_preimage,collapseFun,hx,dite_false] using hv

/-- The quotient map to the one-point compactification of the open complement. -/
def collapseClosed {X : Type*} [TopologicalSpace X] [T2Space X] (K : Set X) (hK : IsClosed K) :
    C(X,OnePoint (↥(Kᶜ))) where
  toFun := collapseFun K
  continuous_toFun := by
    apply continuous_def.mpr
    intro V hv
    by_cases h : OnePoint.infty ∈ V
    · apply isClosed_compl_iff.mp
      rw [← preimage_compl,preimage_collapse K (by simpa)]
      exact (((OnePoint.isOpen_iff_of_mem h).mp hv).2.image continuous_subtype_val).isClosed
    · rw [preimage_collapse K h]
      exact hK.isOpen_compl.isOpenEmbedding_subtypeVal.isOpenMap _ (OnePoint.continuous_coe.isOpen_preimage V hv)

theorem collapse_closed_infty {X : Type*} [TopologicalSpace X] [T2Space X]
    {K : Set X} (hK : IsClosed K) (x : X) : collapseClosed K hK x = OnePoint.infty ↔ x ∈ K := by
  classical
  by_cases hx : x ∈ K <;> simp [collapseClosed,collapseFun,hx]

theorem collapse_closed_coe {X : Type*} [TopologicalSpace X] [T2Space X]
    {K : Set X} (hK : IsClosed K) (x : ↥(Kᶜ)) : collapseClosed K hK x.val = OnePoint.some x := by
  classical
  simp [collapseClosed,collapseFun,(show x.val ∉ K from x.property)]

theorem collapse_closed_surjective {X : Type*} [TopologicalSpace X] [T2Space X]
    {K : Set X} (hK : IsClosed K) (hn : K.Nonempty) : Surjective (collapseClosed K hK) := by
  intro y
  induction y using OnePoint.rec with
  | infty =>
    obtain ⟨x,hx⟩ := hn
    exact ⟨x,(collapse_closed_infty hK x).mpr hx⟩
  | coe x => exact ⟨_,collapse_closed_coe hK x⟩

theorem collapse_closed_eq_iff {X : Type*} [TopologicalSpace X] [T2Space X]
    {K : Set X} (hK : IsClosed K) (x y : X) :
    collapseClosed K hK x = collapseClosed K hK y ↔ x = y ∨ x ∈ K ∧ y ∈ K := by
  constructor
  · intro h
    by_cases hx : x ∈ K
    · exact Or.inr ⟨hx,(collapse_closed_infty hK _).mp (h.symm.trans ((collapse_closed_infty hK _).mpr hx))⟩
    · have hy : y ∉ K := fun hy => hx ((collapse_closed_infty hK _).mp
          (h.trans ((collapse_closed_infty hK _).mpr hy)))
      have e := (collapse_closed_coe hK ⟨x,hx⟩).symm.trans (h.trans (collapse_closed_coe hK ⟨y,hy⟩))
      exact Or.inl (congrArg Subtype.val (OnePoint.coe_injective e))
  · rintro (rfl|⟨hx,hy⟩)
    · rfl
    · exact ((collapse_closed_infty hK _).mpr hx).trans ((collapse_closed_infty hK _).mpr hy).symm

/-- Restriction to a saturated set over which every fiber has one point. -/
def regularRegion {X M : Type*} [TopologicalSpace X] [TopologicalSpace M]
    (p : C(X,M)) (hc : IsClosedMap p) (hs : Surjective p) (R : Set M)
    (hu : ∀ x y, p x ∈ R → p x = p y → x = y) : ↥(p ⁻¹' R) ≃ₜ R :=
  (Equiv.ofBijective (R.restrictPreimage p) ⟨fun x _y h =>
    Subtype.ext (hu _ _ x.property (congrArg Subtype.val h)),hs.restrictPreimage R⟩).toHomeomorphOfContinuousClosed
    p.continuous.restrictPreimage (hc.restrictPreimage R)

end Submission.Obl.Piccirillo__extendProperDiskAcrossCutBall.Filling
