import Submission.P2M.Context_0fec169a3666420d84764fc7def97de2
import Mathlib.Topology.Maps.Proper.CompactlyGenerated
import Mathlib.Topology.Connected.LocallyConnected
import Mathlib.Topology.Connected.Clopen
import Mathlib.Topology.Sets.Opens
import Mathlib.Topology.Compactness.LocallyCompact
                                                      
                                                  
                                        
                                  
                                                  

open Set Topology Function TopologicalSpace

theorem _root_.P2M_Sol_bf2019a76842486cac5921d3486b1f4a.solution {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [LocallyConnectedSpace X] [T2Space Y] [LocallyCompactSpace Y]
    (f : X → Y) (hf : Continuous f) (hfo : IsOpenMap f)
    (U : Opens Y) (hU : IsConnected (U : Set Y))
    (x : X) (hx : f x ∈ U)
    (hcompact : IsCompact (closure (connectedComponentIn (f ⁻¹' U) x))) :
    ∃ V : Opens X, (V : Set X) = connectedComponentIn (f ⁻¹' U) x ∧
      IsConnected (V : Set X) ∧
      ∃ g : V → U, (∀ y, (g y : Y) = f y) ∧
        IsProperMap g ∧ IsOpenMap g ∧ Surjective g := by
  classical
  let C := connectedComponentIn (f ⁻¹' U) x
  have hCo : IsOpen C := (U.isOpen.preimage hf).connectedComponentIn
  have hxC : x ∈ C := mem_connectedComponentIn hx
  have hCsub : C ⊆ f ⁻¹' U := connectedComponentIn_subset _ _
  have hrel : IsClosed (Subtype.val ⁻¹' C : Set (f ⁻¹' U)) := by
    dsimp [C]
    rw [connectedComponentIn_eq_image (show x ∈ f ⁻¹' U from hx),
      preimage_image_eq _ Subtype.val_injective]
    exact isClosed_connectedComponent
  obtain ⟨F, hF, hFC⟩ := isClosed_induced_iff.mp hrel
  have hCF : C ⊆ F := by
    intro y hy
    have : (⟨y, hCsub hy⟩ : f ⁻¹' U) ∈ Subtype.val ⁻¹' C := hy
    rw [← hFC] at this
    exact this
  have hclose : closure C ∩ f ⁻¹' U ⊆ C := by
    rintro y ⟨hy, hyU⟩
    have hyF : y ∈ F := closure_minimal hCF hF hy
    have : (⟨y, hyU⟩ : f ⁻¹' U) ∈ Subtype.val ⁻¹' F := hyF
    rw [hFC] at this
    exact this
  let V : Opens X := ⟨C, hCo⟩
  let g : V → U := fun y => ⟨f y, hCsub y.property⟩
  have hgc : Continuous g := (hf.comp continuous_subtype_val).subtype_mk _
  have hgo : IsOpenMap g := (hfo.comp hCo.isOpenMap_subtype_val).subtype_mk _
  let : LocallyCompactSpace U := U.isOpen.locallyCompactSpace
  have hgp : IsProperMap g := by
    apply isProperMap_iff_isCompact_preimage.mpr
    refine ⟨hgc, fun K hK => ?_⟩
    rw [Subtype.isCompact_iff]
    have heq : Subtype.val '' (g ⁻¹' K) =
        closure C ∩ f ⁻¹' (Subtype.val '' K) := by
      ext y
      constructor
      · rintro ⟨z, hz, rfl⟩
        exact ⟨subset_closure z.property, ⟨g z, hz, rfl⟩⟩
      · rintro ⟨hyC, z, hzK, hzy⟩
        have hyU : f y ∈ U := hzy ▸ z.property
        have hy : y ∈ C := hclose ⟨hyC, hyU⟩
        refine ⟨⟨y, hy⟩, ?_, rfl⟩
        have hgz : g ⟨y, hy⟩ = z := Subtype.ext hzy.symm
        change g ⟨y, hy⟩ ∈ K
        rwa [hgz]
    rw [heq]
    exact hcompact.inter_right
      ((hK.image continuous_subtype_val).isClosed.preimage hf)
  let : PreconnectedSpace U := isPreconnected_iff_preconnectedSpace.mp hU.isPreconnected
  have hsur : Surjective g := by
    rw [← range_eq_univ]
    exact (show IsClopen (range g) from
      ⟨hgp.isClosed_range, hgo.isOpen_range⟩).eq_univ ⟨g ⟨x, hxC⟩, mem_range_self _⟩
  exact ⟨V, rfl, isConnected_connectedComponentIn_iff.mpr hx,
    g, fun _ => rfl, hgp, hgo, hsur⟩

