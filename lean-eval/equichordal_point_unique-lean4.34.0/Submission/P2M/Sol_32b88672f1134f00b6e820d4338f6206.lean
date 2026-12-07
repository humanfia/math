import Submission.P2M.Context_bc5bb597a1844a41adee76d333d991d0
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Topology.Separation.Hausdorff
import Mathlib.Topology.ContinuousOn
                                         
                                            
                                    

open Set

theorem _root_.P2M_Sol_32b88672f1134f00b6e820d4338f6206.solution {ι X Y : Type*} [Finite ι]
    [TopologicalSpace ι] [DiscreteTopology ι]
    [TopologicalSpace X] [TopologicalSpace Y] [T2Space Y]
    (f : ι → X → Y) (hf : ∀ i, Continuous (f i))
    (hinj : ∀ x, Function.Injective (fun i ↦ f i x)) :
    ∃ e : (ι × X) ≃ₜ {p : X × Y | ∃ i, f i p.1 = p.2},
      ∀ i x, (e (i, x)).val = (x, f i x) := by
  classical
  let F : (ι × X) → {p : X × Y | ∃ i, f i p.1 = p.2} :=
    fun p ↦ ⟨(p.2, f p.1 p.2), p.1, rfl⟩
  have hcont : Continuous F := by
    exact (continuous_prod_of_discrete_left.mpr
      fun i ↦ continuous_id.prodMk (hf i)).subtype_mk _
  have hbij : Function.Bijective F := by
    constructor
    · rintro ⟨i, x⟩ ⟨j, y⟩ h
      have hxy := congrArg (fun p ↦ p.val.1) h
      change x = y at hxy
      subst y
      have hij := congrArg (fun p ↦ p.val.2) h
      exact Prod.ext (hinj x hij) rfl
    · rintro ⟨⟨x, y⟩, i, hi⟩
      exact ⟨(i, x), Subtype.ext (Prod.ext rfl hi)⟩
  have hclosed : IsClosedMap F := by
    intro s hs
    have heq : F '' s = Subtype.val ⁻¹'
        (⋃ i : ι, {p : X × Y | (i, p.1) ∈ s ∧ f i p.1 = p.2}) := by
      ext p
      constructor
      · rintro ⟨⟨i, x⟩, hx, rfl⟩
        exact mem_iUnion.mpr ⟨i, hx, rfl⟩
      · intro hp
        obtain ⟨i, hi, he⟩ := mem_iUnion.mp hp
        exact ⟨(i, p.val.1), hi, Subtype.ext (Prod.ext rfl he)⟩
    rw [heq]
    apply IsClosed.preimage continuous_subtype_val
    apply isClosed_iUnion_of_finite
    intro i
    exact (hs.preimage (continuous_const.prodMk continuous_fst)).inter
      (isClosed_eq ((hf i).comp continuous_fst) continuous_snd)
  exact ⟨(Equiv.ofBijective F hbij).toHomeomorphOfContinuousClosed hcont hclosed,
    fun _ _ ↦ rfl⟩

