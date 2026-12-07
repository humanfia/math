import Submission.P2M.Context_aac8c22e158a447eb4c2ecb9d1eecc6a
import Submission.Theorems.Thm_Geometry_Equichordal_rawBoundaryTrajectory_bounded_preconnected_stage
import Submission.Theorems.Thm_Geometry_Equichordal_closed_open_map_connected_components_fiber_bound
import Mathlib.Topology.LocalAtTarget
import Mathlib.Topology.Connected.LocallyConnected
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Topology.Sets.Opens
                                                                                         
                                                                                         
                                     
                                                  
                                       
                                  

open Geometry.Equichordal Set Topology TopologicalSpace Filter Metric Function

theorem _root_.P2M_Sol_f01418573b644bafa8b0e9737e4931f1.solution (cfg : GeneralizedConfig) (D : BoundaryFanData cfg)
    (T : RawBoundaryTrajectory cfg D)
    {M : Type*} [TopologicalSpace M] [LocallyConnectedSpace M]
    (p : M → DirectLimit (BoundaryAnchoredHistory D) T.transition) (hp : Continuous p)
    (q : M → {z : ℂ // z ≠ 0}) (hq : IsProperMap q) (hqopen : IsOpenMap q)
    (hqfinite : ∀ z, (q ⁻¹' {z}).Finite)
    (hpq : ∀ m, T.parameter (p m) = (q m).val)
    (U : Opens {z : ℂ // z ≠ 0}) (hUconn : IsPreconnected (U : Set {z : ℂ // z ≠ 0}))
    (hUne : (U : Set {z : ℂ // z ≠ 0}).Nonempty)
    (hUbound : Bornology.IsBounded (Subtype.val '' (U : Set {z : ℂ // z ≠ 0}))) :
    Finite (ConnectedComponents (q ⁻¹' (U : Set {z : ℂ // z ≠ 0}))) ∧
      ∃ n : ℕ,
        p '' (q ⁻¹' (U : Set {z : ℂ // z ≠ 0})) ⊆
          range (fun H : BoundaryAnchoredHistory D n =>
            (⟦⟨n, H⟩⟧ : DirectLimit (BoundaryAnchoredHistory D) T.transition)) ∧
        IsCompact (closure (p '' (q ⁻¹' (U : Set {z : ℂ // z ≠ 0})))) := by
  classical
  let V : Set M := q ⁻¹' (U : Set {z : ℂ // z ≠ 0})
  have hVopen : IsOpen V := U.isOpen.preimage hq.continuous
  have : LocallyConnectedSpace V := hVopen.locallyConnectedSpace
  have : PreconnectedSpace U := isPreconnected_iff_preconnectedSpace.mp hUconn
  let qU : V → U := (U : Set {z : ℂ // z ≠ 0}).restrictPreimage q
  obtain ⟨z, hz⟩ := hUne
  let zU : U := ⟨z, hz⟩
  have hfiber : (qU ⁻¹' {zU}).Finite := by
    apply ((hqfinite z).preimage (f := (Subtype.val : V → M))
      Subtype.val_injective.injOn).subset
    intro m hm
    exact congrArg Subtype.val hm
  have hfin : Finite (ConnectedComponents V) :=
    (closed_open_map_connected_components_fiber_bound qU
      (hq.isClosedMap.restrictPreimage _) (hqopen.restrictPreimage _)).2.2 zU hfiber |>.1
  have := hfin
  letI : Fintype (ConnectedComponents V) := Fintype.ofFinite _
  let P : V → DirectLimit (BoundaryAnchoredHistory D) T.transition := p ∘ Subtype.val
  have hPc : Continuous P := hp.comp continuous_subtype_val
  choose a ha using (ConnectedComponents.surjective_coe :
    Surjective (ConnectedComponents.mk : V → ConnectedComponents V))
  have hcomponent (c : ConnectedComponents V) : ∃ n : ℕ,
      P '' connectedComponent (a c) ⊆
        range (fun H : BoundaryAnchoredHistory D n =>
          (⟦⟨n, H⟩⟧ : DirectLimit (BoundaryAnchoredHistory D) T.transition)) := by
    have hbound : Bornology.IsBounded (T.parameter '' (P '' connectedComponent (a c))) := by
      apply hUbound.subset
      rintro y ⟨w, ⟨m, hm, rfl⟩, rfl⟩
      exact ⟨q m.val, m.property, hpq m.val |>.symm⟩
    exact (rawBoundaryTrajectory_bounded_preconnected_stage cfg D T
      (P '' connectedComponent (a c))
      (isPreconnected_connectedComponent.image _ hPc.continuousOn) hbound).imp
        (fun _ hn => hn.1)
  choose N hN using hcomponent
  let n : ℕ := Finset.univ.sup N
  have hstage : p '' V ⊆ range (fun H : BoundaryAnchoredHistory D n =>
      (⟦⟨n, H⟩⟧ : DirectLimit (BoundaryAnchoredHistory D) T.transition)) := by
    rintro w ⟨m, hm, rfl⟩
    let x : V := ⟨m, hm⟩
    let c : ConnectedComponents V := ConnectedComponents.mk x
    have hx : x ∈ connectedComponent (a c) :=
      ConnectedComponents.coe_eq_coe'.mp (ha c).symm
    obtain ⟨H, hH⟩ := hN c (mem_image_of_mem P hx)
    have hle : N c ≤ n := Finset.le_sup (f := N) (Finset.mem_univ c)
    refine ⟨T.transition (N c) n hle H, ?_⟩
    exact (DirectLimit.eq_of_le (f := T.transition) ⟨N c, H⟩ n hle).symm.trans hH
  refine ⟨hfin, n, hstage, ?_⟩
  exact (T.stage_precompact n).of_isClosed_subset isClosed_closure (closure_mono hstage)

