-- Adapted from this LOT tree, obligation o181, session x0840, commit 71d1ec6dda1fe4ad4add4fc5f94e1ed4c35d99a3,
-- Submission/Obl/hs304_local_point_ball_models/EtaleSection.lean. Original source credits are retained below.
import Submission.Lib.HS304SheafWitt
import Mathlib.Topology.Sheaves.EtaleSpace
import Mathlib.Topology.Homotopy.Lifting

/-!
# Global sections from the etale covering

A continuous section of the etale space of an actual module sheaf glues
to a sheaf section. Consequently a sheaf whose germs extend uniquely on
small open sets has global sections extending any chosen germ on a
simply connected, locally path connected base.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

open CategoryTheory TopologicalSpace Opposite
open Submission.Lib.HS304SheafWitt

namespace Submission.Obl.hs304_local_ball_dual_interior_constant.Direct

noncomputable section

variable {X : TopCat.{0}} (F : RealSheaf X)

private lemma etale_mk_injective (x : X) {a b : F.presheaf.stalk x}
    (h : (TopCat.Presheaf.EtaleSpace.mk x a : F.presheaf.EtaleSpace) =
      TopCat.Presheaf.EtaleSpace.mk x b) : a = b := by
  cases h
  rfl

private lemma etale_eq_of_representation (g : F.presheaf.EtaleSpace) (x : X)
    (hbase : g.base = x) (U : Opens X) (hx : x ∈ U) (s : F.obj.obj (op U))
    (h : ∃ hg : g.base ∈ U, g.germ = F.presheaf.germ U g.base hg s) :
    g = ⟨x, F.presheaf.germ U x hx s⟩ := by
  rcases g with ⟨b, a⟩
  change b = x at hbase
  subst b
  obtain ⟨hg, h⟩ := h
  exact congrArg (TopCat.Presheaf.EtaleSpace.mk x) h

theorem etale_lift_locally_represented (g : C(X, F.presheaf.EtaleSpace))
    (hg : ∀ x, (g x).base = x) (x : X) :
    ∃ (U : Opens X) (hx : x ∈ U) (s : F.obj.obj (op U)),
      ∀ y (hy : y ∈ U), g y = ⟨y, F.presheaf.germ U y hy s⟩ := by
  obtain ⟨V, hxV, s, hs⟩ := TopCat.Presheaf.EtaleSpace.exists_section_of_tendsto
    (g.continuous.tendsto x)
  have hxV' : x ∈ V := hg x ▸ hxV
  obtain ⟨W, hWs, hW, hxW⟩ := mem_nhds_iff.mp hs
  let U : Opens X := ⟨W, hW⟩ ⊓ V
  let t := F.obj.map (homOfLE (inf_le_right : U ≤ V)).op s
  refine ⟨U, ⟨hxW, hxV'⟩, t, ?_⟩
  intro y hy
  have hgy := etale_eq_of_representation F (g y) y (hg y) V hy.2 s (hWs hy.1)
  calc
    g y = ⟨y, F.presheaf.germ V y hy.2 s⟩ := hgy
    _ = ⟨y, F.presheaf.germ U y hy t⟩ := by
      apply congrArg (TopCat.Presheaf.EtaleSpace.mk y)
      exact (F.presheaf.germ_res_apply (homOfLE (inf_le_right : U ≤ V)) y hy s).symm

/-- A continuous section of the actual etale space is represented by an
actual global sheaf section. -/
theorem exists_section_of_etale_lift (g : C(X, F.presheaf.EtaleSpace))
    (hg : ∀ x, (g x).base = x) :
    ∃ s : F.obj.obj (op ⊤), ∀ x, g x = ⟨x, F.presheaf.germ ⊤ x (Set.mem_univ x) s⟩ := by
  choose U hxU s hs using etale_lift_locally_represented F g hg
  have hcompat : TopCat.Presheaf.IsCompatible F.obj U s := by
    intro i j
    apply TopCat.Presheaf.section_ext F (U i ⊓ U j) _ _
    intro y hy
    rw [F.presheaf.germ_res_apply, F.presheaf.germ_res_apply]
    exact etale_mk_injective F y ((hs i y hy.1).symm.trans (hs j y hy.2))
  have hcover : (⊤ : Opens X) ≤ iSup U := by
    intro x _
    exact Opens.mem_iSup.mpr ⟨x, hxU x⟩
  obtain ⟨t, ht, _⟩ := F.existsUnique_gluing' U ⊤ (fun x => homOfLE (le_top : U x ≤ ⊤))
    hcover s hcompat
  refine ⟨t, ?_⟩
  intro x
  calc
    g x = ⟨x, F.presheaf.germ (U x) x (hxU x) (s x)⟩ := hs x x (hxU x)
    _ = ⟨x, F.presheaf.germ ⊤ x (Set.mem_univ x) t⟩ := by
      apply congrArg (TopCat.Presheaf.EtaleSpace.mk x)
      rw [← ht x, F.presheaf.germ_res_apply]

/-- Local unique extension of germs on a simply connected base gives
global extension of every prescribed germ. -/
theorem global_section_of_local_germ_bijective
    [SimplyConnectedSpace X] [LocallyPathConnectedSpace X]
    (hlocal : ∀ x, ∃ (U : Opens X), x ∈ U ∧
      ∀ y (hy : y ∈ U), Function.Bijective (F.presheaf.germ U y hy))
    (x : X) (v : F.presheaf.stalk x) :
    ∃ s : F.obj.obj (op ⊤), F.presheaf.germ ⊤ x (Set.mem_univ x) s = v := by
  let p : F.presheaf.EtaleSpace → X := TopCat.Presheaf.EtaleSpace.base
  have hp : IsCoveringMap p := TopCat.Presheaf.EtaleSpace.isCoveringMap_base hlocal
  obtain ⟨g, ⟨hgx, hgp⟩, _⟩ := hp.existsUnique_continuousMap_lifts (ContinuousMap.id X) x
    (⟨x, v⟩ : F.presheaf.EtaleSpace) rfl
  obtain ⟨s, hs⟩ := exists_section_of_etale_lift F g (fun y => congrFun hgp y)
  exact ⟨s, etale_mk_injective F x ((hs x).symm.trans hgx)⟩

end

end Submission.Obl.hs304_local_ball_dual_interior_constant.Direct
