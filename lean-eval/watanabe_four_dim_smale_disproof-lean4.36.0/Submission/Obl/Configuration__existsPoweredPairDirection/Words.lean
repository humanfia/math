import Mathlib

/-! # Reordering products of maps with a common boundary value -/

namespace Submission.Obl.Configuration__existsPoweredPairDirection

open Set Function Filter Topology ContinuousMap
open scoped unitInterval

noncomputable section

variable {X G : Type*} [TopologicalSpace X] [TopologicalSpace G] [Group G] [IsTopologicalGroup G]

theorem mul_rel {a b c d : C(X,G)} {s : Set X} (h : a.HomotopicRel b s) (k : c.HomotopicRel d s) :
    (a*c).HomotopicRel (b*d) s := by
  obtain ⟨H⟩ := h
  obtain ⟨K⟩ := k
  exact ⟨{ toFun := fun z ↦ H z * K z
           continuous_toFun := H.continuous.mul K.continuous
           map_zero_left := fun x ↦ by simp
           map_one_left := fun x ↦ by simp
           prop' := fun t x hx ↦ congrArg₂ (·*·) (H.prop t x hx) (K.prop t x hx) }⟩

theorem swap_rel {a b : C(X,G)} {s : Set X} (he : EqOn a b s) (hb : b.Homotopic 1) :
    (a*b).HomotopicRel (b*a) s := by
  obtain ⟨H⟩ := hb
  let c := a*b⁻¹
  have hc (x) (hx : x ∈ s) : c x = 1 := by simp [c, he hx]
  refine ⟨{ toFun := fun z ↦ c z.2 * H z * (c z.2)⁻¹ * (H z)⁻¹ * (b z.2 * a z.2)
            continuous_toFun := by fun_prop
            map_zero_left := ?_, map_one_left := ?_, prop' := ?_ }⟩
  · intro x
    simp [c, mul_assoc]
  · intro x
    simp
  · intro t x hx
    change c x * H (t,x) * (c x)⁻¹ * (H (t,x))⁻¹ * (b x * a x) = a x * b x
    simp [hc x hx, he hx]

theorem perm_prod_rel {ι : Type*} (f : ι → C(X,G)) {s : Set X}
    (he : ∀ i j, EqOn (f i) (f j) s) (hn : ∀ i, (f i).Homotopic 1)
    {l l' : List ι} (h : l.Perm l') : ((l.map f).prod).HomotopicRel ((l'.map f).prod) s := by
  induction h with
  | nil => exact .refl _
  | cons a _ ih => exact mul_rel (.refl _) ih
  | swap a b l =>
    simpa only [List.map_cons,List.prod_cons,← mul_assoc] using
      mul_rel (swap_rel (he b a) (hn a)) (.refl (l.map f).prod)
  | trans _ _ ih ih' => exact ih.trans ih'

/-- Enumerate a finite type without placing a preferred order in the statements. -/
def enumeration (α : Type*) [Fintype α] : List α :=
  List.ofFn (Fintype.equivFin α).symm

theorem perm_enumeration {α : Type*} [Fintype α] (e : Equiv.Perm α) :
    ((enumeration α).map e).Perm (enumeration α) := by
  classical
  have hn : (enumeration α).Nodup := List.nodup_ofFn.mpr (Fintype.equivFin α).symm.injective
  apply (List.perm_ext_iff_of_nodup (hn.map e.injective) hn).mpr
  simp [enumeration, List.mem_ofFn]
  intro a
  exact iff_of_true (((Fintype.equivFin α).symm.trans e).surjective a) ((Fintype.equivFin α).symm.surjective a)

end
end Submission.Obl.Configuration__existsPoweredPairDirection
