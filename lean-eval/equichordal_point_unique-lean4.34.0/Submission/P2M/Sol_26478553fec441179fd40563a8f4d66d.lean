import Submission.P2M.Context_30742d994f3e42e2a689b471a62191ef
import Mathlib.Topology.Maps.Proper.Basic
import Mathlib.Topology.Connected.Clopen
                                         
                                        

open Set Topology Function

theorem _root_.P2M_Sol_26478553fec441179fd40563a8f4d66d.solution {M X B : Type*} [TopologicalSpace M] [TopologicalSpace X]
    [T2Space X] [TopologicalSpace B]
    (q : X → B) (hq : Continuous q) (U : Set B) (hU : IsOpen U)
    (e : M → X) (he : Continuous e) (heo : IsOpen (range e))
    (heU : ∀ m, q (e m) ∈ U)
    (hp : IsProperMap (fun m => (⟨q (e m), heU m⟩ : U))) :
    IsClopen (Subtype.val ⁻¹' range e : Set (q ⁻¹' U)) ∧
      ∀ A : Set X, IsPreconnected A → A ⊆ q ⁻¹' U →
        (A ∩ range e).Nonempty →
        A ⊆ range e ∧
          (IsClosed A → ∀ K : Set B, IsCompact K → K ⊆ U →
            q '' A ⊆ K → IsCompact A) := by
  let V := q ⁻¹' U
  let e' : M → V := fun m => ⟨e m, heU m⟩
  let q' : V → U := fun x => ⟨q x.val, x.property⟩
  have he' : Continuous e' := he.subtype_mk _
  have hq' : Continuous q' := (hq.comp continuous_subtype_val).subtype_mk _
  have hep : IsProperMap e' := isProperMap_of_comp_of_t2 he' hq' hp
  have hrange : range e' = (Subtype.val ⁻¹' range e : Set V) := by
    ext x
    constructor
    · rintro ⟨m, rfl⟩
      exact ⟨m, rfl⟩
    · rintro ⟨m, hm⟩
      exact ⟨m, Subtype.ext hm⟩
  have hcl : IsClopen (Subtype.val ⁻¹' range e : Set V) :=
    ⟨hrange ▸ hep.isClosed_range, heo.preimage continuous_subtype_val⟩
  refine ⟨hcl, ?_⟩
  intro A hAc hAV hAe
  have hAV' : A ⊆ range (Subtype.val : V → X) := by
    intro a ha
    exact ⟨⟨a, hAV ha⟩, rfl⟩
  have hconn : IsPreconnected (Subtype.val ⁻¹' A : Set V) :=
    hAc.preimage_of_isOpenMap Subtype.val_injective
      (hU.preimage hq).isOpenMap_subtype_val hAV'
  have hmeet : ((Subtype.val ⁻¹' A : Set V) ∩ Subtype.val ⁻¹' range e).Nonempty := by
    obtain ⟨a, ha, hea⟩ := hAe
    exact ⟨⟨a, hAV ha⟩, ha, hea⟩
  have hsub : A ⊆ range e := by
    intro a ha
    exact hconn.subset_isClopen hcl hmeet (show (⟨a, hAV ha⟩ : V) ∈
      Subtype.val ⁻¹' A from ha)
  refine ⟨hsub, ?_⟩
  intro hA K hK hKU hAK
  have hKUc : IsCompact ((Subtype.val : U → B) ⁻¹' K) := by
    rw [IsEmbedding.subtypeVal.isCompact_iff]
    simpa [image_preimage_eq_of_subset (show K ⊆ range (Subtype.val : U → B) by
      simpa using hKU)] using hK
  have hc := (hp.isCompact_preimage hKUc).image he
  apply hc.of_isClosed_subset hA
  intro a ha
  obtain ⟨m, rfl⟩ := hsub ha
  exact ⟨m, hAK ⟨e m, ha, rfl⟩, rfl⟩

