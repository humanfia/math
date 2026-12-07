import Submission.P2M.Context_a11315b147af4539b465e17068eb5d0b
import Mathlib.Topology.Connected.LocallyConnected
import Mathlib.Topology.Connected.Clopen
import Mathlib.Data.Set.Card
                                                  
                                        
                            

open Set Topology

theorem _root_.P2M_Sol_301958d614a848828a207b4a42cf7d43.solution {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [LocallyConnectedSpace X] [PreconnectedSpace Y]
    (q : X → Y) (hclosed : IsClosedMap q) (hopen : IsOpenMap q) :
    (∀ x : X, q '' connectedComponent x = univ) ∧
    (∀ y : Y, Function.Surjective
      (fun x : q ⁻¹' {y} => ConnectedComponents.mk x.val)) ∧
    (∀ y : Y, (q ⁻¹' {y}).Finite →
      Finite (ConnectedComponents X) ∧
        Nat.card (ConnectedComponents X) ≤ (q ⁻¹' {y}).ncard) := by
  have honto : ∀ x : X, q '' connectedComponent x = univ := by
    intro x
    exact (show IsClopen (q '' connectedComponent x) from
      ⟨hclosed _ isClosed_connectedComponent,
        hopen _ isOpen_connectedComponent⟩).eq_univ
      ⟨q x, x, mem_connectedComponent, rfl⟩
  have hsurj : ∀ y : Y, Function.Surjective
      (fun x : q ⁻¹' {y} => ConnectedComponents.mk x.val) := by
    intro y c
    obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe c
    obtain ⟨z, hzx, hzy⟩ : y ∈ q '' connectedComponent x := by
      rw [honto x]
      trivial
    exact ⟨⟨z, hzy⟩, ConnectedComponents.coe_eq_coe'.mpr hzx⟩
  refine ⟨honto, hsurj, fun y hy => ?_⟩
  have himage : ConnectedComponents.mk '' (q ⁻¹' {y}) = univ := by
    apply eq_univ_of_forall
    intro c
    obtain ⟨x, hx⟩ := hsurj y c
    exact ⟨x.val, x.property, hx⟩
  have hfinite : (univ : Set (ConnectedComponents X)).Finite :=
    himage ▸ hy.image ConnectedComponents.mk
  refine ⟨finite_univ_iff.mp hfinite, ?_⟩
  simpa only [himage, ncard_univ] using
    (show (ConnectedComponents.mk '' (q ⁻¹' {y})).ncard ≤ (q ⁻¹' {y}).ncard from
      ncard_image_le hy)

