import Submission.Obl.Weinstein__repairRegularPlaneProjection.Projection

/-! # Assembly of the repairs on connected components -/

open Set Function
open scoped Manifold ContDiff

namespace Submission.Obl.Weinstein__repairRegularPlaneProjection

variable {X : Type*} [TopologicalSpace X] [ChartedSpace Plane X] [IsManifold J ∞ X]

/-- Combine one repair on each component meeting the finite defect set. The corrections
are globally continuous and at most one of them changes the field at any given point. -/
theorem assemble_component_repairs (A : Field X 3) (hA : Continuous (evalField A))
    (hfin : (defects A).Finite) {U : Set X} (hU : defects A ⊆ U)
    (hlocal : ∀ x ∈ defects A, ∃ b : Field X 3, Continuous (evalField b) ∧
      (∀ y ∈ connectedComponentIn U x, Injective (b y)) ∧
      ∀ y ∉ connectedComponentIn U x, b y = A y) :
    ∃ a : Field X 3, Continuous (evalField a) ∧ (∀ x, Injective (a x)) ∧
      ∀ x ∉ U, a x = A x := by
  classical
  let components := (connectedComponentIn U) '' defects A
  let : Fintype components := (hfin.image _).fintype
  have localField (C : components) : ∃ b : Field X 3, Continuous (evalField b) ∧
      (∀ y ∈ C.val, Injective (b y)) ∧ ∀ y ∉ C.val, b y = A y := by
    obtain ⟨x, hx, hCx⟩ := C.property
    simpa only [← hCx] using hlocal x hx
  choose b hbcont hbinj hboff using localField
  let a (x : X) := A x + ∑ C : components, (b C x - A x)
  have heq (x : X) (C : components) (hx : x ∈ C.val) : C.val = connectedComponentIn U x := by
    obtain ⟨y, _, hCy⟩ := C.property
    rw [← hCy] at hx ⊢
    exact connectedComponentIn_eq hx
  have onComponent (C : components) (x : X) (hx : x ∈ C.val) : a x = b C x := by
    have hz (K : components) (hne : K ≠ C) : b K x - A x = 0 := by
      apply sub_eq_zero.mpr
      apply hboff K
      exact fun hk => hne (Subtype.ext ((heq x K hk).trans (heq x C hx).symm))
    simp only [a, Finset.sum_eq_single_of_mem C (Finset.mem_univ _) (fun K _ hn => hz K hn)]
    abel
  have offComponent (x : X) (hx : ∀ C : components, x ∉ C.val) : a x = A x := by
    simp [a, fun C => hboff C x (hx C)]
  refine ⟨a, ?_, ?_, ?_⟩
  · have H : Continuous (fun p : TX X =>
        evalField A p + ∑ C : components, (evalField (b C) p - evalField A p)) :=
      hA.add (continuous_finsetSum _ (fun C _ => (hbcont C).sub hA))
    change Continuous (fun p : TX X => (A p.1 + ∑ C : components, (b C p.1 - A p.1)) p.2)
    simpa only [evalField, LinearMap.add_apply, LinearMap.sum_apply, LinearMap.sub_apply] using H
  · intro x
    by_cases h : ∃ C : components, x ∈ C.val
    · obtain ⟨C, hx⟩ := h
      rw [onComponent C x hx]
      exact hbinj C x hx
    · rw [offComponent x (not_exists.mp h)]
      by_contra hx
      have hd : x ∈ defects A := hx
      exact h ⟨⟨connectedComponentIn U x, x, hd, rfl⟩, mem_connectedComponentIn (hU hd)⟩
  · intro x hx
    apply offComponent
    rintro ⟨K, y, _, rfl⟩ hmem
    exact hx (connectedComponentIn_subset U y hmem)

end Submission.Obl.Weinstein__repairRegularPlaneProjection
