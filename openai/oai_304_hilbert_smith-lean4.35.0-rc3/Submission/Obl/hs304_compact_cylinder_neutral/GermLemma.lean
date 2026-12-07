import Submission.Lib.HS304SheafCharacters.CompactPairShrink
import Submission.Lib.HS304SheafCharacters.SheafCharacters
import Mathlib.Topology.Sheaves.Stalks
import Mathlib.Tactic.FinCases

/-!
# Sections near a compact set are determined by stalks on it

Let `η : M ⟶ N` be a morphism of module sheaves on a Hausdorff space which is
bijective on the stalks at every point of a compact set `C`. Then every section
of `N` near `C` lifts, on a smaller neighborhood of `C`, to a section of `M`,
and a section of `M` killed by `η` vanishes near `C`. This is the germ form of
"sections over a compact set are germs of sections on its neighborhoods", used
for the stalks of proper direct images.
-/

namespace Submission.Obl.hs304_compact_cylinder_neutral

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite Set
open Submission.Lib.HS304SheafCharacters

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

variable {K : Type} [Field K] {X : TopCat.{0}}

namespace GermLemma

theorem res_trans (F : TopCat.Sheaf (ModuleCat.{0} K) X)
    {U V W : Opens X} (hWV : W ≤ V) (hVU : V ≤ U) (s : F.obj.obj (op U)) :
    F.obj.map (homOfLE hWV).op (F.obj.map (homOfLE hVU).op s) =
      F.obj.map (homOfLE (hWV.trans hVU)).op s := by
  rw [← Functor.map_comp_apply]
  rfl

theorem map_res {F G : TopCat.Sheaf (ModuleCat.{0} K) X} (f : F ⟶ G)
    {U V : Opens X} (hVU : V ≤ U) (s : F.obj.obj (op U)) :
    f.hom.app (op V) (F.obj.map (homOfLE hVU).op s) =
      G.obj.map (homOfLE hVU).op (f.hom.app (op U) s) :=
  congrArg (fun k => k s) (f.hom.naturality (homOfLE hVU).op)

theorem germ_res_apply' (F : TopCat.Sheaf (ModuleCat.{0} K) X)
    {U V : Opens X} (hVU : V ≤ U) (x : X) (hx : x ∈ V) (s : F.obj.obj (op U)) :
    F.presheaf.germ V x hx (F.obj.map (homOfLE hVU).op s) = F.presheaf.germ U x (hVU hx) s :=
  TopCat.Presheaf.germ_res_apply F.presheaf (homOfLE hVU) x hx s

theorem germ_map_apply {F G : TopCat.Sheaf (ModuleCat.{0} K) X} (f : F ⟶ G)
    (U : Opens X) (x : X) (hx : x ∈ U) (s : F.obj.obj (op U)) :
    (sheafStalk (K := K) x).map f (F.presheaf.germ U x hx s) =
      G.presheaf.germ U x hx (f.hom.app (op U) s) :=
  TopCat.Presheaf.stalkFunctor_map_germ_apply U x hx f.hom s

theorem inf_left_hom (V W : Opens X) :
    Opens.infLELeft V W = homOfLE (inf_le_left : V ⊓ W ≤ V) := Subsingleton.elim _ _

theorem inf_right_hom (V W : Opens X) :
    Opens.infLERight V W = homOfLE (inf_le_right : V ⊓ W ≤ W) := Subsingleton.elim _ _

theorem sup_hom {ι : Type} (A : ι → Opens X) (i : ι) :
    Opens.leSupr A i = homOfLE (le_iSup A i) := Subsingleton.elim _ _

end GermLemma

open GermLemma

/-- Two sections whose germs agree at every point of a set agree on an open
neighborhood of that set. -/
theorem exists_eq_near_of_germ_eq (F : TopCat.Sheaf (ModuleCat.{0} K) X)
    (U : Opens X) (s t : F.obj.obj (op U)) (C : Set X) (hCU : C ⊆ U)
    (h : ∀ (x : X) (hx : x ∈ C), F.presheaf.germ U x (hCU hx) s = F.presheaf.germ U x (hCU hx) t) :
    ∃ (V : Opens X) (hVU : V ≤ U), C ⊆ V ∧
      F.obj.map (homOfLE hVU).op s = F.obj.map (homOfLE hVU).op t := by
  classical
  have hloc : ∀ x : C, ∃ (W : Opens X) (hW : W ≤ U), x.1 ∈ W ∧
      F.obj.map (homOfLE hW).op s = F.obj.map (homOfLE hW).op t := by
    intro x
    obtain ⟨W, hxW, iU, iV, hst⟩ :=
      TopCat.Presheaf.germ_eq F.presheaf x.1 (hCU x.2) (hCU x.2) s t (h x.1 x.2)
    have e1 : iU = homOfLE (leOfHom iU) := Subsingleton.elim _ _
    have e2 : iV = homOfLE (leOfHom iU) := Subsingleton.elim _ _
    rw [e1] at hst
    rw [e2] at hst
    exact ⟨W, leOfHom iU, hxW, hst⟩
  choose W hWU hxW hst using hloc
  let V : Opens X := ⨆ x : C, W x
  have hVU : V ≤ U := iSup_le hWU
  refine ⟨V, hVU, fun x hx => Opens.mem_iSup.mpr ⟨⟨x, hx⟩, hxW ⟨x, hx⟩⟩, ?_⟩
  apply F.eq_of_locally_eq W
  intro x
  rw [sup_hom, res_trans, res_trans]
  exact hst x

variable [T2Space X]

omit [T2Space X] in
/-- A section killed by a morphism injective on the stalks along `C`
vanishes on a neighborhood of `C`. -/
theorem exists_eq_zero_near_of_map_eq_zero {M N : TopCat.Sheaf (ModuleCat.{0} K) X}
    (η : M ⟶ N) (C : Set X)
    (hinj : ∀ x ∈ C, Function.Injective ((sheafStalk (K := K) x).map η))
    (U : Opens X) (hCU : C ⊆ U) (s : M.obj.obj (op U)) (hs : η.hom.app (op U) s = 0) :
    ∃ (V : Opens X) (hVU : V ≤ U), C ⊆ V ∧ M.obj.map (homOfLE hVU).op s = 0 := by
  obtain ⟨V, hVU, hCV, h⟩ := exists_eq_near_of_germ_eq M U s 0 C hCU (by
    intro x hx
    apply hinj x hx
    rw [germ_map_apply, germ_map_apply, hs, map_zero, map_zero, map_zero])
  exact ⟨V, hVU, hCV, by rw [h, map_zero]⟩

/-- Two local lifts glue near the union of two compact sets, when the
morphism is injective on stalks along their intersection. -/
theorem lift_near_compact_pair {M N : TopCat.Sheaf (ModuleCat.{0} K) X}
    (η : M ⟶ N) (U : Opens X) (t : N.obj.obj (op U))
    (C D : Set X) (hC : IsCompact C) (hD : IsCompact D)
    (hinj : ∀ x ∈ C ∩ D, Function.Injective ((sheafStalk (K := K) x).map η))
    (V W : Opens X) (hVU : V ≤ U) (hWU : W ≤ U) (hCV : C ⊆ V) (hDW : D ⊆ W)
    (sV : M.obj.obj (op V)) (sW : M.obj.obj (op W))
    (hsV : η.hom.app (op V) sV = N.obj.map (homOfLE hVU).op t)
    (hsW : η.hom.app (op W) sW = N.obj.map (homOfLE hWU).op t) :
    ∃ (Z : Opens X) (hZU : Z ≤ U), C ∪ D ⊆ Z ∧ ∃ s : M.obj.obj (op Z),
      η.hom.app (op Z) s = N.obj.map (homOfLE hZU).op t := by
  let O := V ⊓ W
  let a : M.obj.obj (op O) := M.obj.map (homOfLE (inf_le_left : O ≤ V)).op sV
  let b : M.obj.obj (op O) := M.obj.map (homOfLE (inf_le_right : O ≤ W)).op sW
  have hab : η.hom.app (op O) (a - b) = 0 := by
    dsimp only [a, b]
    rw [map_sub, map_res η, map_res η, hsV, hsW, res_trans, res_trans]
    exact sub_self _
  have hCDO : C ∩ D ⊆ O := fun _ hx => ⟨hCV hx.1, hDW hx.2⟩
  obtain ⟨P, hPO, hCDP, hP⟩ :=
    exists_eq_zero_near_of_map_eq_zero η (C ∩ D) hinj O hCDO (a - b) hab
  have hPV : P ≤ V := hPO.trans inf_le_left
  have hPW : P ≤ W := hPO.trans inf_le_right
  have hmatch : M.obj.map (homOfLE hPV).op sV = M.obj.map (homOfLE hPW).op sW := by
    rw [map_sub, sub_eq_zero] at hP
    dsimp only [a, b] at hP
    rwa [res_trans, res_trans] at hP
  obtain ⟨V', W', hV'V, hW'W, hCV', hDW', hVW'⟩ :=
    compact_pair_shrink C D hC hD V W P hCV hDW hCDP
  have hagree (Z : Opens X) (hZP : Z ≤ P) :
      M.obj.map (homOfLE (hZP.trans hPV)).op sV =
      M.obj.map (homOfLE (hZP.trans hPW)).op sW := by
    simpa only [res_trans] using congrArg (M.obj.map (homOfLE hZP).op) hmatch
  let A : Fin 2 → Opens X := ![V', W']
  let sa : ∀ i, M.obj.obj (op (A i)) := fun
    | 0 => M.obj.map (homOfLE hV'V).op sV
    | 1 => M.obj.map (homOfLE hW'W).op sW
  have hAU : ∀ i, A i ≤ U := by
    intro i
    fin_cases i
    · exact hV'V.trans hVU
    · exact hW'W.trans hWU
  have hcomp : TopCat.Presheaf.IsCompatible M.obj A sa := by
    intro i j
    fin_cases i <;> fin_cases j
    · rfl
    · change M.obj.map (Opens.infLELeft V' W').op
        (M.obj.map (homOfLE hV'V).op sV) =
        M.obj.map (Opens.infLERight V' W').op (M.obj.map (homOfLE hW'W).op sW)
      simp only [inf_left_hom, inf_right_hom, res_trans]
      exact hagree (V' ⊓ W') hVW'
    · change M.obj.map (Opens.infLELeft W' V').op
        (M.obj.map (homOfLE hW'W).op sW) =
        M.obj.map (Opens.infLERight W' V').op (M.obj.map (homOfLE hV'V).op sV)
      have hp : W' ⊓ V' ≤ P := by simpa only [inf_comm] using hVW'
      simp only [inf_left_hom, inf_right_hom, res_trans]
      exact (hagree (W' ⊓ V') hp).symm
    · rfl
  have hsa : ∀ i, η.hom.app (op (A i)) (sa i) = N.obj.map (homOfLE (hAU i)).op t := by
    intro i
    fin_cases i
    · change η.hom.app (op V') (M.obj.map (homOfLE hV'V).op sV) = _
      rw [map_res η hV'V, hsV, res_trans]
      rfl
    · change η.hom.app (op W') (M.obj.map (homOfLE hW'W).op sW) = _
      rw [map_res η hW'W, hsW, res_trans]
      rfl
  obtain ⟨s, hs, -⟩ := M.existsUnique_gluing A sa hcomp
  let Z : Opens X := iSup A
  have hZU : Z ≤ U := iSup_le hAU
  have hCDZ : C ∪ D ⊆ Z := by
    rintro x (hx | hx)
    · exact Opens.mem_iSup.mpr ⟨0, hCV' hx⟩
    · exact Opens.mem_iSup.mpr ⟨1, hDW' hx⟩
  refine ⟨Z, hZU, hCDZ, s, ?_⟩
  apply N.eq_of_locally_eq A
  intro i
  change N.obj.map (Opens.leSupr A i).op (η.hom.app (op Z) s) =
    N.obj.map (Opens.leSupr A i).op (N.obj.map (homOfLE hZU).op t)
  have hsi : M.obj.map (Opens.leSupr A i).op s = sa i := hs i
  simp only [sup_hom] at hsi ⊢
  rw [← map_res η (le_iSup A i), hsi, hsa i, res_trans]

private theorem lift_near_finite_compact_union {M N : TopCat.Sheaf (ModuleCat.{0} K) X}
    (η : M ⟶ N) (U : Opens X) (t : N.obj.obj (op U)) (E : Set X)
    (hinj : ∀ x ∈ E, Function.Injective ((sheafStalk (K := K) x).map η))
    {ι : Type} (C : ι → Set X) (hC : ∀ i, IsCompact (C i))
    (V : ι → Opens X) (hVU : ∀ i, V i ≤ U) (hCV : ∀ i, C i ⊆ V i)
    (s : ∀ i, M.obj.obj (op (V i)))
    (hs : ∀ i, η.hom.app (op (V i)) (s i) = N.obj.map (homOfLE (hVU i)).op t)
    (A : Finset ι) (hCE : ∀ i ∈ A, C i ⊆ E) :
    ∃ (Z : Opens X) (hZU : Z ≤ U), (⋃ i ∈ A, C i) ⊆ Z ∧
      ∃ u : M.obj.obj (op Z), η.hom.app (op Z) u = N.obj.map (homOfLE hZU).op t := by
  classical
  induction A using Finset.induction with
  | empty =>
    refine ⟨⊥, bot_le, ?_, 0, ?_⟩
    · simp
    · apply TopCat.Presheaf.section_ext N ⊥
      intro x hx
      exact False.elim hx
  | insert i A hi ih =>
    obtain ⟨W, hWU, hCW, u, hu⟩ :=
      ih (fun j hj => hCE j (Finset.mem_insert_of_mem hj))
    have hCiE : C i ⊆ E := hCE i (Finset.mem_insert_self i A)
    obtain ⟨Z, hZU, hCZ, z, hz⟩ := lift_near_compact_pair η U t
      (⋃ j ∈ A, C j) (C i) (A.isCompact_biUnion (fun j _ => hC j)) (hC i)
      (fun x hx => hinj x (hCiE hx.2)) W (V i) hWU (hVU i) hCW (hCV i) u (s i) hu (hs i)
    refine ⟨Z, hZU, ?_, z, hz⟩
    intro x hx
    obtain ⟨j, hj, hxj⟩ := mem_iUnion₂.mp hx
    rcases Finset.mem_insert.mp hj with rfl | hj
    · exact hCZ (Or.inr hxj)
    · exact hCZ (Or.inl (mem_iUnion₂.mpr ⟨j, hj, hxj⟩))

/-- **Germ lemma.** A morphism of module sheaves which is bijective on the
stalks at the points of a compact set lifts sections near that set. -/
theorem exists_lift_near_compact {M N : TopCat.Sheaf (ModuleCat.{0} K) X}
    (η : M ⟶ N) (C : Set X) (hC : IsCompact C)
    (hbij : ∀ x ∈ C, Function.Bijective ((sheafStalk (K := K) x).map η))
    (U : Opens X) (hCU : C ⊆ U) (t : N.obj.obj (op U)) :
    ∃ (V : Opens X) (hVU : V ≤ U), C ⊆ V ∧ ∃ s : M.obj.obj (op V),
      η.hom.app (op V) s = N.obj.map (homOfLE hVU).op t := by
  classical
  have hloc : ∀ x : C, ∃ (V : Opens X) (hVU : V ≤ U), x.1 ∈ V ∧ ∃ s : M.obj.obj (op V),
      η.hom.app (op V) s = N.obj.map (homOfLE hVU).op t := by
    intro x
    obtain ⟨g, hg⟩ := (hbij x.1 x.2).2 (N.presheaf.germ U x.1 (hCU x.2) t)
    obtain ⟨W, hxW, s, rfl⟩ := TopCat.Presheaf.exists_germ_eq M.presheaf g
    rw [germ_map_apply] at hg
    obtain ⟨W', hxW', iW, iU, hst⟩ :=
      TopCat.Presheaf.germ_eq N.presheaf x.1 hxW (hCU x.2) _ t hg
    refine ⟨W', leOfHom iU, hxW', M.obj.map iW.op s, ?_⟩
    have := congrArg (fun k => k s) (η.hom.naturality iW.op)
    simp only [ConcreteCategory.comp_apply] at this
    rw [this]
    have e1 : iU = homOfLE (leOfHom iU) := Subsingleton.elim _ _
    rw [e1] at hst
    exact hst
  choose V hVU hxV s hs using hloc
  obtain ⟨A, hA⟩ := hC.elim_finite_subcover (fun x : C => (V x : Set X))
    (fun x => (V x).isOpen) (fun x hx => mem_iUnion.mpr ⟨⟨x, hx⟩, hxV ⟨x, hx⟩⟩)
  obtain ⟨D, hD, hDV, hCD⟩ := hC.finite_compact_cover A
    (fun x : C => (V x : Set X)) (fun x _ => (V x).isOpen) hA
  have hDC : ∀ x ∈ A, D x ⊆ C := fun x hx => by
    rw [hCD]
    exact subset_biUnion_of_mem (u := D) (Finset.mem_coe.mpr hx)
  obtain ⟨Z, hZU, hDZ, u, hu⟩ := lift_near_finite_compact_union η U t C
    (fun x hx => (hbij x hx).1) D hD V hVU hDV s hs A hDC
  refine ⟨Z, hZU, ?_, u, hu⟩
  rw [hCD]
  exact hDZ

end

end Submission.Obl.hs304_compact_cylinder_neutral
