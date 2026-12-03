import Submission.Lib.HS304CoefficientSheaf.CompactCoefficientExtension

/-!
# Sheaf lifts near compact zero-dimensional sets

Local lifts of a sheaf section can be glued on a neighborhood of a compact
zero-dimensional subset, using a finite clopen partition of that subset and
disjoint ambient neighborhoods of its pieces.
-/

namespace Submission.Lib.HS304CoefficientSheaf

open CategoryTheory TopologicalSpace Opposite Set

set_option backward.isDefEq.respectTransparency false in
/-- A locally surjective module-sheaf morphism lifts a given section on some
open neighborhood of every compact zero-dimensional subset of its domain. -/
theorem sheaf_lift_near_compact_zeroDimensional (R : Type) [Ring R]
    (X : TopCat.{0}) [T2Space X] {F G : X.Sheaf (ModuleCat.{0} R)} (f : F ⟶ G)
    (hf : TopCat.Presheaf.IsLocallySurjective f.hom)
    (U : Opens X) (t : G.obj.obj (op U)) (K : Set X) (hK : IsCompact K)
    [TotallyDisconnectedSpace K] (hKU : K ⊆ U) :
    ∃ (V : Opens X) (hVU : V ≤ U) (_hKV : K ⊆ V) (s : F.obj.obj (op V)),
      f.hom.app (op V) s = G.obj.map (homOfLE hVU).op t := by
  classical
  letI : CompactSpace K := isCompact_iff_compactSpace.mp hK
  have hlocal := (TopCat.Presheaf.isLocallySurjective_iff f.hom).mp hf U t
  choose D hDU hLift hxD using fun x : K => hlocal x.1 (hKU x.2)
  choose sf hsf using hLift
  let DK : K → Opens K := fun x => ⟨Subtype.val ⁻¹' (D x : Set X),
    (D x).isOpen.preimage continuous_subtype_val⟩
  have hDK : IsOpenCover DK := .mk (eq_top_iff.mpr (by
    intro x hx
    exact Opens.mem_iSup.mpr ⟨x, hxD x⟩))
  obtain ⟨n, W, hW, hWcover, hWd⟩ := hDK.exists_finite_nonempty_disjoint_clopen_cover
  choose r hr using fun j => (hW j).2
  let C : Fin n → Set X := fun j => Subtype.val '' (W j : Set K)
  have hC : ∀ j, IsCompact (C j) := fun j =>
    ((W j).isClosed.isCompact).image continuous_subtype_val
  have hCd : Pairwise (fun i j => Disjoint (C i) (C j)) := by
    intro i j hij
    apply Set.disjoint_left.mpr
    rintro x ⟨u, hu, rfl⟩ ⟨v, hv, hvu⟩
    have hve : v = u := Subtype.ext hvu
    have hdis : Disjoint (W i : Set K) (W j : Set K) := Clopens.coe_disjoint.mpr (hWd hij)
    exact Set.disjoint_left.mp hdis hu (hve ▸ hv)
  obtain ⟨B, hB, hBd⟩ := compact_family_open_separation C hC hCd
  let O : Fin n → Opens X := fun j => ⟨B j ∩ (D (r j) : Set X), (hB j).1.inter (D (r j)).isOpen⟩
  have hOC : ∀ j, C j ⊆ O j := by
    rintro j x hx
    refine ⟨(hB j).2 hx, ?_⟩
    obtain ⟨z, hz, rfl⟩ := hx
    exact hr j hz
  have hOD : ∀ j, O j ≤ D (r j) := fun j x hx => hx.2
  have hOU : ∀ j, O j ≤ U := fun j => (hOD j).trans (hDU (r j))
  let V : Opens X := iSup O
  have hVU : V ≤ U := iSup_le hOU
  have hKV : K ⊆ V := by
    intro x hx
    obtain ⟨j, hj⟩ := mem_iUnion.mp (hWcover (Set.mem_univ ⟨x, hx⟩))
    exact Opens.mem_iSup.mpr ⟨j, hOC j ⟨⟨x, hx⟩, hj, rfl⟩⟩
  let sj : ∀ j, F.obj.obj (op (O j)) := fun j =>
    F.obj.map (homOfLE (hOD j)).op (sf (r j))
  have hcomp : TopCat.Presheaf.IsCompatible F.obj O sj := by
    intro i j
    by_cases hij : i = j
    · subst j
      rfl
    · apply TopCat.Presheaf.section_ext F
      intro x hx
      exact False.elim (Set.disjoint_left.mp (hBd hij) hx.1.1 hx.2.1)
  obtain ⟨s, hs, -⟩ := F.existsUnique_gluing O sj hcomp
  refine ⟨V, hVU, hKV, s, ?_⟩
  apply G.eq_of_locally_eq O
  intro j
  rw [← ConcreteCategory.comp_apply, ← f.hom.naturality, ConcreteCategory.comp_apply, hs]
  change f.hom.app (op (O j)) (F.obj.map (homOfLE (hOD j)).op (sf (r j))) = _
  rw [← ConcreteCategory.comp_apply, f.hom.naturality, ConcreteCategory.comp_apply, hsf]
  simp only [TopCat.Presheaf.restrictOpen, TopCat.Presheaf.restrict,
    ← ConcreteCategory.comp_apply, ← G.obj.map_comp]
  exact ConcreteCategory.congr_hom
    (G.obj.map_comp (homOfLE hVU).op (Opens.leSupr O j).op) t

end Submission.Lib.HS304CoefficientSheaf
