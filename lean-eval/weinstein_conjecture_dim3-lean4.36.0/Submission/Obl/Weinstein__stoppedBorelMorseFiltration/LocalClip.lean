-- Adapted from this LOT tree, o064/x0160 at 1fe4f52, LocalClip.lean.
import Submission.Obl.Weinstein__stoppedBorelMorseFiltration.UpperDescent

/-! Local critical-chart deformations can be cut off on the pointed block
and combined across a finite cover of a critical level. -/

noncomputable section

namespace Submission.Obl.Weinstein__stoppedBorelMorseFiltration.StoppedFlow.Clip

open Set Function Topology Filter
open Submission.Lib.FiniteMorseApproximation (Parameter)

variable {X : Type*} [TopologicalSpace X] {S : CappedSystem X} {p : Parameter} {c : ℝ}

theorem of_patch [T2Space X] {K U : Set (S.Space p)} (compact : IsCompact K) (hU : IsOpen U)
    (cover : K ⊆ U) (H : C(unitInterval × U,S.Space p)) (start : ∀ x, H (0,x) = x.val)
    (desc : ∀ t a, c ≤ a → ∀ (x : U), x.val ∈ level S p a → H (t,x) ∈ level S p a)
    (fixes : ∀ t (x : U), x.val ∈ center S p c → H (t,x) = x.val)
    (takes : ∀ x, H (1,x) ∈ level S p c) : Nonempty (Clip S p c K) := by
  classical
  let : CompactSpace (S.Space p) := IndexTopology.indexCompact S p
  let : T2Space (S.Space p) := IndexTopology.indexHausdorff S p
  obtain ⟨V,hV,hKV,hVU⟩ := compact.exists_isOpen_closure_subset (hU.mem_nhdsSet.mpr cover)
  obtain ⟨b,h₁,_,hs,hb⟩ := exists_continuousMap_one_of_isCompact_subset_isOpen
    (isClosed_closure (s := V)).isCompact hU hVU
  let β : C(S.Space p,unitInterval) := ⟨fun x => ⟨b x,hb x⟩,b.continuous.subtype_mk _⟩
  let G (z : unitInterval × S.Space p) := if h : z.2 ∈ U then H (z.1 * β z.2,⟨z.2,h⟩) else z.2
  have inside {t : unitInterval} {x : S.Space p} (hx : x ∈ U) : G (t,x) = H (t*β x,⟨x,hx⟩) := dite_eq_left hx
  have outside {t : unitInterval} {x : S.Space p} (hx : x ∉ tsupport b) : G (t,x) = x := by
    by_cases h : x ∈ U
    · have eqn : β x = 0 := Subtype.ext (show b x = 0 from image_eq_zero_of_notMem_tsupport hx)
      rw [inside h,eqn,mul_zero,start]
    · exact dite_eq_right h
  have cont : Continuous G := by
    let D := (Prod.snd : unitInterval × S.Space p → S.Space p) ⁻¹' U
    have hD : ContinuousOn G D := by
      rw [continuousOn_iff_continuous_domRestrict]
      let v : C(D,U) := ⟨fun z => ⟨z.val.2,z.property⟩,(continuous_snd.comp continuous_subtype_val).subtype_mk _⟩
      let t : C(D,unitInterval) := ⟨fun z => z.val.1 * β z.val.2,by fun_prop⟩
      exact (H.continuous.comp (t.continuous.prodMk v.continuous)).congr (fun z => (inside z.property).symm)
    apply continuous_iff_continuousAt.mpr
    intro z
    by_cases h : z.2 ∈ U
    · exact hD.continuousAt ((hU.preimage continuous_snd).mem_nhds h)
    · have hz : z.2 ∈ (tsupport b)ᶜ := fun hs' => h (hs hs')
      exact continuous_snd.continuousAt.congr_of_eventuallyEq
        (((isClosed_tsupport b).isOpen_compl.preimage continuous_snd).eventually_mem hz |>.mono (fun y hy => outside hy))
  let f : C(S.Space p,S.Space p) := ⟨fun x => G (1,x),cont.comp (continuous_const.prodMk continuous_id)⟩
  let F : (ContinuousMap.id (S.Space p)).Homotopy f := {
    toContinuousMap := ⟨G,cont⟩
    map_zero_left := fun x => by
      by_cases h : x ∈ U
      · rw [inside h,zero_mul,start]; rfl
      · exact dite_eq_right h
    map_one_left := fun _ => rfl }
  refine ⟨⟨f,F,?_,?_,V,hV,hKV,?_⟩⟩
  · intro t a ha x hx
    by_cases h : x ∈ U
    · change G (t,x) ∈ _
      rw [inside h]
      exact desc _ _ ha _ hx
    · change G (t,x) ∈ _
      rwa [show G (t,x) = x from dite_eq_right h]
  · intro t x hx
    by_cases h : x ∈ U
    · exact (inside h).trans (fixes _ _ hx)
    · exact dite_eq_right h
  · intro x hx
    have eqn : β x = 1 := Subtype.ext (h₁ (subset_closure hx))
    change G (1,x) ∈ _
    rw [inside (hVU (subset_closure hx)),eqn,one_mul]
    exact takes _

/-- One patch at a time suffices, even when several critical orbits share
an action. The patches may overlap. -/
theorem finite_union {ι : Type*} (I : Finset ι) (K : ι → Set (S.Space p))
    (hc : ∀ i ∈ I, K i ⊆ center S p c) (patch : ∀ i ∈ I, Nonempty (Clip S p c (K i))) :
    Nonempty (Clip S p c (⋃ i ∈ I, K i)) := by
  classical
  induction I using Finset.induction_on with
  | empty => simpa using (show Nonempty (Clip S p c ∅) from ⟨empty⟩)
  | insert i I hi ih =>
    obtain ⟨a⟩ := ih (fun j hj => hc j (Finset.mem_insert_of_mem hj))
      (fun j hj => patch j (Finset.mem_insert_of_mem hj))
    obtain ⟨b⟩ := patch i (Finset.mem_insert_self _ _)
    simpa [union_comm] using (show Nonempty (Clip S p c ((⋃ j ∈ I, K j) ∪ K i)) from
      ⟨join a b (hc _ (Finset.mem_insert_self _ _))⟩)

end Submission.Obl.Weinstein__stoppedBorelMorseFiltration.StoppedFlow.Clip
