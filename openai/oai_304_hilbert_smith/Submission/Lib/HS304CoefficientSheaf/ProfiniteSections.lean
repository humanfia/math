import Mathlib

/-!
# Lifting sheaf sections over compact zero-dimensional spaces

A locally surjective sheaf morphism is surjective on global sections over a
profinite space. Local lifts are glued over a finite disjoint clopen cover.
-/

namespace Submission.Lib.HS304CoefficientSheaf

open CategoryTheory TopologicalSpace Opposite Set

set_option backward.isDefEq.respectTransparency false in
/-- Local surjectivity implies global surjectivity on a compact Hausdorff
zero-dimensional space; no injectivity hypothesis on the morphism is needed. -/
theorem profinite_sections_surjective (R : Type) [Ring R]
    (X : TopCat.{0}) [CompactSpace X] [T2Space X] [TotallyDisconnectedSpace X]
    {F G : X.Sheaf (ModuleCat.{0} R)} (f : F ⟶ G)
    (hf : TopCat.Presheaf.IsLocallySurjective f.hom) :
    Function.Surjective (f.hom.app (op ⊤)) := by
  classical
  intro t
  have hlocal := (TopCat.Presheaf.isLocallySurjective_iff f.hom).mp hf ⊤ t
  choose V hV hLift hxV using fun x : X => hlocal x (by trivial)
  choose sf hsf using hLift
  have hcover : IsOpenCover V := .mk (eq_top_iff.mpr (by
    intro x hx
    exact Opens.mem_iSup.mpr ⟨x, hxV x⟩))
  obtain ⟨n, W, hW, hWcover, hWd⟩ := hcover.exists_finite_nonempty_disjoint_clopen_cover
  choose r hr using fun j => (hW j).2
  let O : Fin n → Opens X := fun j => ⟨W j, (W j).isOpen⟩
  have hOcover : (⊤ : Opens X) ≤ iSup O := by
    intro x hx
    obtain ⟨j, hj⟩ := mem_iUnion.mp (hWcover hx)
    exact Opens.mem_iSup.mpr ⟨j, hj⟩
  let sj : ∀ j, F.obj.obj (op (O j)) := fun j =>
    F.obj.map (homOfLE (hr j)).op (sf (r j))
  have hcomp : TopCat.Presheaf.IsCompatible F.obj O sj := by
    intro i j
    by_cases hij : i = j
    · subst j
      rfl
    · apply TopCat.Presheaf.section_ext F
      intro x hx
      have hd : Disjoint (W i : Set X) (W j : Set X) := Clopens.coe_disjoint.mpr (hWd hij)
      exact False.elim (Set.disjoint_left.mp hd hx.1 hx.2)
  obtain ⟨s, hs, -⟩ := F.existsUnique_gluing' O ⊤ (fun j => homOfLE le_top) hOcover sj hcomp
  refine ⟨s, ?_⟩
  apply G.eq_of_locally_eq' O ⊤ (fun j => homOfLE le_top) hOcover
  intro j
  rw [← ConcreteCategory.comp_apply, ← f.hom.naturality, ConcreteCategory.comp_apply, hs]
  change f.hom.app (op (O j)) (F.obj.map (homOfLE (hr j)).op (sf (r j))) = _
  rw [← ConcreteCategory.comp_apply, f.hom.naturality, ConcreteCategory.comp_apply, hsf]
  simp only [TopCat.Presheaf.restrictOpen, TopCat.Presheaf.restrict,
    ← ConcreteCategory.comp_apply, ← G.obj.map_comp]
  rfl

end Submission.Lib.HS304CoefficientSheaf
