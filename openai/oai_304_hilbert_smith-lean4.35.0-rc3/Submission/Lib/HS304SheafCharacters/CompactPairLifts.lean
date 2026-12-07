-- Adapted from: here:o004
import Submission.Lib.HS304SheafCharacters.CompactSectionExtension
import Submission.Lib.HS304SheafCharacters.CompactPairShrink
import Submission.Lib.HS304SheafCharacters.ModuleSheafExactSections
import Mathlib.Tactic.FinCases

/-!
# Gluing two lifts near compact sets

For a short exact module-sheaf sequence with compact section extension in
the kernel, two local lifts can be corrected by a global kernel section
and glued near the union of their compact supports.
-/

namespace Submission.Lib.HS304SheafCharacters

open scoped Submission.Lib.HS304SheafCharacters

noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite Set
open scoped Classical

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

variable {K : Type} [Field K] {X : TopCat.{0}}

private theorem res_trans (F : TopCat.Sheaf (ModuleCat.{0} K) X)
    {U V W : Opens X} (hWV : W ≤ V) (hVU : V ≤ U) (s : F.obj.obj (op U)) :
    F.obj.map (homOfLE hWV).op (F.obj.map (homOfLE hVU).op s) =
      F.obj.map (homOfLE (hWV.trans hVU)).op s := by
  rw [← Functor.map_comp_apply]
  rfl

private theorem map_res {F G : TopCat.Sheaf (ModuleCat.{0} K) X} (f : F ⟶ G)
    {U V : Opens X} (hVU : V ≤ U) (s : F.obj.obj (op U)) :
    f.hom.app (op V) (F.obj.map (homOfLE hVU).op s) =
      G.obj.map (homOfLE hVU).op (f.hom.app (op U) s) :=
  congrArg (fun k => k s) (f.hom.naturality (homOfLE hVU).op)

private theorem inf_left_hom (V W : Opens X) :
    Opens.infLELeft V W = homOfLE (inf_le_left : V ⊓ W ≤ V) := Subsingleton.elim _ _

private theorem inf_right_hom (V W : Opens X) :
    Opens.infLERight V W = homOfLE (inf_le_right : V ⊓ W ≤ W) := Subsingleton.elim _ _

private theorem sup_hom {ι : Type} (A : ι → Opens X) (i : ι) :
    Opens.leSupr A i = homOfLE (le_iSup A i) := Subsingleton.elim _ _

/-- Two local lifts glue near the union of compact sets when their
kernel has the compact-neighborhood section-extension property. -/
theorem sheaf_lift_near_compact_pair [T2Space X]
    (S : ShortComplex (TopCat.Sheaf (ModuleCat.{0} K) X)) (hS : S.ShortExact)
    (hker : HasCompactSectionExtension S.X₁)
    (U : Opens X) (t : S.X₃.obj.obj (op U))
    (C D : Set X) (hC : IsCompact C) (hD : IsCompact D)
    (V W : Opens X) (hVU : V ≤ U) (hWU : W ≤ U) (hCV : C ⊆ V) (hDW : D ⊆ W)
    (sV : S.X₂.obj.obj (op V)) (sW : S.X₂.obj.obj (op W))
    (hsV : S.g.hom.app (op V) sV = S.X₃.obj.map (homOfLE hVU).op t)
    (hsW : S.g.hom.app (op W) sW = S.X₃.obj.map (homOfLE hWU).op t) :
    ∃ (Z : Opens X) (hZU : Z ≤ U), C ∪ D ⊆ Z ∧ ∃ s : S.X₂.obj.obj (op Z),
      S.g.hom.app (op Z) s = S.X₃.obj.map (homOfLE hZU).op t := by
  let O := V ⊓ W
  let b : S.X₂.obj.obj (op O) :=
    S.X₂.obj.map (Opens.infLELeft V W).op sV - S.X₂.obj.map (Opens.infLERight V W).op sW
  have hb : S.g.hom.app (op O) b = 0 := by
    dsimp only [b, O]
    simp only [inf_left_hom, inf_right_hom]
    rw [map_sub, map_res S.g inf_le_left, map_res S.g inf_le_right, hsV, hsW,
      res_trans, res_trans]
    exact sub_self _
  obtain ⟨z, hz⟩ := moduleSheaf_sections_exact_of_left_exact hS.exact hS.mono_f O b hb
  have hCD : IsCompact (C ∩ D) := hC.inter_right hD.isClosed
  have hCDO : C ∩ D ⊆ O := fun _ hx => ⟨hCV hx.1, hDW hx.2⟩
  obtain ⟨a, P, hPO, hCDP, ha⟩ := hker O z (C ∩ D) hCD hCDO
  have hPV : P ≤ V := hPO.trans inf_le_left
  have hPW : P ≤ W := hPO.trans inf_le_right
  let aW := S.X₁.obj.map (homOfLE (show W ≤ ⊤ from le_top)).op a
  let sW' : S.X₂.obj.obj (op W) := sW + S.f.hom.app (op W) aW
  have hsW' : S.g.hom.app (op W) sW' = S.X₃.obj.map (homOfLE hWU).op t := by
    have hzero := congrArg (fun f : S.X₁ ⟶ S.X₃ => f.hom.app (op W) aW) S.zero
    change S.g.hom.app (op W) (S.f.hom.app (op W) aW) = 0 at hzero
    dsimp only [sW']
    rw [map_add, hzero, add_zero, hsW]
  have hza : S.f.hom.app (op P)
      (S.X₁.obj.map (homOfLE (show P ≤ ⊤ from le_top)).op a) =
      S.X₂.obj.map (homOfLE hPV).op sV - S.X₂.obj.map (homOfLE hPW).op sW := by
    rw [ha, map_res S.f hPO, hz]
    dsimp only [b]
    simp only [inf_left_hom, inf_right_hom]
    rw [map_sub, res_trans, res_trans]
  have hmatch : S.X₂.obj.map (homOfLE hPV).op sV =
      S.X₂.obj.map (homOfLE hPW).op sW' := by
    dsimp only [sW', aW]
    rw [map_add, ← map_res S.f hPW, res_trans, hza]
    abel
  obtain ⟨V', W', hV'V, hW'W, hCV', hDW', hVW'⟩ :=
    compact_pair_shrink C D hC hD V W P hCV hDW hCDP
  have hagree (Z : Opens X) (hZP : Z ≤ P) :
      S.X₂.obj.map (homOfLE (hZP.trans hPV)).op sV =
      S.X₂.obj.map (homOfLE (hZP.trans hPW)).op sW' := by
    simpa only [res_trans] using congrArg (S.X₂.obj.map (homOfLE hZP).op) hmatch
  let A : Fin 2 → Opens X := ![V', W']
  let sa : ∀ i, S.X₂.obj.obj (op (A i)) := fun
    | 0 => S.X₂.obj.map (homOfLE hV'V).op sV
    | 1 => S.X₂.obj.map (homOfLE hW'W).op sW'
  have hAU : ∀ i, A i ≤ U := by
    intro i
    fin_cases i
    · exact hV'V.trans hVU
    · exact hW'W.trans hWU
  have hcomp : TopCat.Presheaf.IsCompatible S.X₂.obj A sa := by
    intro i j
    fin_cases i <;> fin_cases j
    · rfl
    · change S.X₂.obj.map (Opens.infLELeft V' W').op
        (S.X₂.obj.map (homOfLE hV'V).op sV) =
        S.X₂.obj.map (Opens.infLERight V' W').op (S.X₂.obj.map (homOfLE hW'W).op sW')
      simp only [inf_left_hom, inf_right_hom, res_trans]
      exact hagree (V' ⊓ W') hVW'
    · change S.X₂.obj.map (Opens.infLELeft W' V').op
        (S.X₂.obj.map (homOfLE hW'W).op sW') =
        S.X₂.obj.map (Opens.infLERight W' V').op (S.X₂.obj.map (homOfLE hV'V).op sV)
      have hp : W' ⊓ V' ≤ P := by simpa only [inf_comm] using hVW'
      simp only [inf_left_hom, inf_right_hom, res_trans]
      exact (hagree (W' ⊓ V') hp).symm
    · rfl
  have hsa : ∀ i, S.g.hom.app (op (A i)) (sa i) =
      S.X₃.obj.map (homOfLE (hAU i)).op t := by
    intro i
    fin_cases i
    · change S.g.hom.app (op V') (S.X₂.obj.map (homOfLE hV'V).op sV) = _
      rw [map_res S.g hV'V, hsV, res_trans]
      rfl
    · change S.g.hom.app (op W') (S.X₂.obj.map (homOfLE hW'W).op sW') = _
      rw [map_res S.g hW'W, hsW', res_trans]
      rfl
  obtain ⟨s, hs, -⟩ := S.X₂.existsUnique_gluing A sa hcomp
  let Z : Opens X := iSup A
  have hZU : Z ≤ U := iSup_le hAU
  have hCDZ : C ∪ D ⊆ Z := by
    rintro x (hx | hx)
    · exact Opens.mem_iSup.mpr ⟨0, hCV' hx⟩
    · exact Opens.mem_iSup.mpr ⟨1, hDW' hx⟩
  refine ⟨Z, hZU, hCDZ, s, ?_⟩
  apply S.X₃.eq_of_locally_eq A
  intro i
  change S.X₃.obj.map (Opens.leSupr A i).op (S.g.hom.app (op Z) s) =
    S.X₃.obj.map (Opens.leSupr A i).op (S.X₃.obj.map (homOfLE hZU).op t)
  have hsi : S.X₂.obj.map (Opens.leSupr A i).op s = sa i := hs i
  simp only [sup_hom] at hsi ⊢
  rw [← map_res S.g (le_iSup A i), hsi, hsa i, res_trans]

end

end Submission.Lib.HS304SheafCharacters
