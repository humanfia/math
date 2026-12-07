-- Adapted from this LOT tree, o093/x0192 at 34cb04e, Submission/Obl/Piccirillo__boundaryProductOfIncompressibleTorus/FiberLift.lean.
import Mathlib

/-! Lift an embedding through a closed quotient with one exceptional fiber. -/

noncomputable section

namespace Submission.Obl.Piccirillo__extendProperDiskAcrossCutBall.Filling

open Set Function Filter Topology

/-- A closed map detects convergence to a point whose fiber is a singleton. -/
theorem continuousAt_of_singleton_fiber {X M Y : Type*}
    [TopologicalSpace X] [TopologicalSpace M] [TopologicalSpace Y]
    {p : X → M} (hp : IsClosedMap p) {l : Y → X} {y : Y}
    (hc : ContinuousAt (p ∘ l) y) (hf : ∀ z, p z = p (l y) → z = l y) :
    ContinuousAt l y := by
  apply tendsto_nhds.mpr
  intro O ho hO
  let W := (p '' Oᶜ)ᶜ
  have hW : IsOpen W := (hp _ ho.isClosed_compl).isOpen_compl
  have hw : p (l y) ∈ W := by
    rintro ⟨z,hz,he⟩
    exact hz (hf z he ▸ hO)
  filter_upwards [hc (hW.mem_nhds hw)] with y' hy'
  exact not_not.mp (fun hn => hy' ⟨l y',hn,rfl⟩)

/-- A homeomorphism of regions in the quotient which is the identity near the
exceptional value lifts, fixing the whole exceptional fiber pointwise. -/
theorem lift_one_fiber {X M : Type*} [TopologicalSpace X] [T2Space X]
    [TopologicalSpace M] (p : X → M) (hp : IsProperMap p) (hs : Surjective p)
    (a : M) (hsing : ∀ x y, p x = p y → p x = a ∨ x = y)
    {U V N : Set M} (e : U ≃ₜ V) (ho : IsOpen N) (hN : a ∈ N)
    (hu : N ⊆ U) (he : ∀ x : U, x.val ∈ N → (e x).val = x.val) :
    ∃ H : ↥(p ⁻¹' U) ≃ₜ ↥(p ⁻¹' V),
      (∀ x, p (H x).val = (e (U.restrictPreimage p x)).val) ∧
      ∀ x, p x.val ∈ N → (H x).val = x.val := by
  classical
  let i := U.restrictPreimage p
  let j := V.restrictPreimage p
  let s := surjInv hs
  let lift (x : ↥(p ⁻¹' U)) : X := if p x.val = a then x.val else s (e (i x)).val
  have proj (x : ↥(p ⁻¹' U)) : p (lift x) = (e (i x)).val := by
    dsimp only [lift]
    split_ifs with h
    · exact (he (i x) (show p x.val ∈ N from h ▸ hN)).symm
    · exact rightInverse_surjInv hs _
  have fixed (x : ↥(p ⁻¹' U)) (hx : p x.val ∈ N) : lift x = x.val := by
    by_cases ha : p x.val = a
    · simp [lift,ha]
    · exact (hsing _ _ ((proj x).trans (he _ hx))).resolve_left (by rwa [proj,he _ hx])
  have ha (x : U) : (e x).val = a ↔ x.val = a := by
    let A : U := ⟨a,hu hN⟩
    have eq : (e A).val = a := he A hN
    exact ⟨fun h => congrArg Subtype.val (e.injective (Subtype.ext (h.trans eq.symm))),
      fun h => he x (h ▸ hN) |>.trans h⟩
  have cl : Continuous lift := by
    apply continuous_iff_continuousAt.mpr
    intro x
    by_cases h : p x.val = a
    · apply continuous_subtype_val.continuousAt.congr
      filter_upwards [(hp.continuous.comp continuous_subtype_val).continuousAt (ho.mem_nhds (show p x.val ∈ N from h ▸ hN))]
        with y hy
      exact (fixed y hy).symm
    · apply continuousAt_of_singleton_fiber hp.isClosedMap
      · have c := (continuous_subtype_val.comp (e.continuous.comp (hp.continuous.restrictPreimage (s := U)))).continuousAt (x := x)
        exact c.congr (Eventually.of_forall fun y => (proj y).symm)
      · intro y hy
        exact (hsing _ _ hy).resolve_left (fun H => h ((ha (i x)).mp
          ((proj x).symm.trans (hy.symm.trans H))))
  let L (x : ↥(p ⁻¹' U)) : ↥(p ⁻¹' V) := ⟨lift x,show p (lift x) ∈ V from proj x ▸ (e (i x)).property⟩
  have cL : Continuous L := cl.subtype_mk _
  have jL : j ∘ L = e ∘ i := funext fun x => Subtype.ext (proj x)
  have Lproper : IsProperMap L := isProperMap_of_comp_of_t2 cL (hp.continuous.restrictPreimage)
    (jL ▸ e.isProperMap.comp (hp.restrictPreimage U))
  have hinj : Injective L := by
    intro x y hxy
    have eq := e.injective (show e (i x) = e (i y) from
      Subtype.ext ((proj x).symm.trans ((congrArg (fun q : ↥(p ⁻¹' V) => p q.val) hxy).trans (proj y))))
    have h : p x.val = p y.val := congrArg Subtype.val eq
    apply Subtype.ext
    rcases hsing _ _ h with hx | hx
    · exact (fixed x (hx ▸ hN)).symm.trans ((congrArg Subtype.val hxy).trans
        (fixed y (h.symm.trans hx ▸ hN)))
    · exact hx
  have hsurj : Surjective L := by
    intro y
    let t := e.symm (j y)
    have et : e t = j y := e.apply_symm_apply _
    by_cases hy : p y.val = a
    · let x : ↥(p ⁻¹' U) := ⟨y.val,show p y.val ∈ U from hy ▸ hu hN⟩
      exact ⟨x,Subtype.ext (fixed x (hy ▸ hN))⟩
    · obtain ⟨z,hz⟩ := hs t.val
      let x : ↥(p ⁻¹' U) := ⟨z,show p z ∈ U from hz ▸ t.property⟩
      have ix : i x = t := Subtype.ext hz
      have h : p (lift x) = p y.val :=
        (proj x).trans (congrArg Subtype.val ((congrArg e ix).trans et))
      exact ⟨x,Subtype.ext ((hsing _ _ h).resolve_left (h ▸ hy))⟩
  exact ⟨(Equiv.ofBijective L ⟨hinj,hsurj⟩).toHomeomorphOfContinuousClosed cL
    Lproper.isClosedMap,proj,fixed⟩

end Submission.Obl.Piccirillo__extendProperDiskAcrossCutBall.Filling
