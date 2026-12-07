-- From o015/x0035, SimpleConnectivity.lean at 123f4a1, shared by x0100.
import Submission.Lib.SimplicialConnectedCover

open CategoryTheory Opposite SSet
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open scoped Simplicial
open Submission.Lib.SimplicialConnectedCover

namespace Submission.Obl.Serre__finiteStrictFiberHomologyStep.CoefficientSystem

noncomputable section

universe u

variable {B : SSet.{u}}

private def loopEdge {b : B _⦋0⦌} (s : B.PtSimplex 1 b) : Edge b b :=
  Edge.mk (SSet.yonedaEquiv s.map)
    (by rw [← SSet.stdSimplex.yonedaEquiv_δ_comp, s.δ_map, yonedaEquiv_const])
    (by rw [← SSet.stdSimplex.yonedaEquiv_δ_comp, s.δ_map, yonedaEquiv_const])

private def pointedLoop {b : B _⦋0⦌} (e : Edge b b) : B.PtSimplex 1 b where
  map := SSet.yonedaEquiv.symm e.edge
  comm := by
    apply boundary.hom_ext
    intro i
    rw [← Category.assoc, boundary.ι_ι, SSet.stdSimplex.δ_comp_yonedaEquiv_symm]
    fin_cases i <;> simp

private theorem edge_inverse [KanComplex B] {x y : B _⦋0⦌} (e : Edge x y) :
    ∃ d : Edge y x, SSet.FundamentalGroupoid.homMk d = inv (SSet.FundamentalGroupoid.homMk e) := by
  obtain ⟨t, ht₁, ht₂⟩ := horn₂₀.isPushout.exists_desc
      (SSet.yonedaEquiv.symm e.edge) (SSet.const x) (by
        rw [SSet.stdSimplex.δ_comp_yonedaEquiv_symm, e.src_eq, SSet.yonedaEquiv_symm_zero, comp_const])
  obtain ⟨s, hs⟩ := KanComplex.hornFilling t
  have h₂ : SSet.stdSimplex.δ 2 ≫ s = SSet.yonedaEquiv.symm e.edge := by simp [← ht₁, hs]
  have h₁ : SSet.stdSimplex.δ 1 ≫ s = SSet.const x := by simp [← ht₂, hs]
  let z := SSet.yonedaEquiv s
  have hz₂ : B.δ 2 z = e.edge := by rw [← SSet.stdSimplex.yonedaEquiv_δ_comp, h₂]; simp
  have hz₁ : B.δ 1 z = (Edge.id x).edge := by
    rw [← SSet.stdSimplex.yonedaEquiv_δ_comp, h₁]
    exact congrArg (fun θ : ⦋1⦌ ⟶ ⦋0⦌ ↦ B.map θ.op x) (Subsingleton.elim ..)
  let d : Edge y x := Edge.mk (B.δ 0 z)
    (by change B.δ 1 (B.δ 0 z) = y
        calc _ = B.δ 0 (B.δ 2 z) := (δ_comp_δ_apply (i := 0) (j := 1) (by decide) z).symm
             _ = y := by rw [hz₂, e.tgt_eq])
    (by change B.δ 0 (B.δ 0 z) = x
        calc _ = B.δ 0 (B.δ 1 z) := δ_comp_δ_self_apply z
             _ = x := by rw [hz₁, Edge.tgt_eq])
  have t' : Edge.CompStruct e d (Edge.id x) := Edge.CompStruct.mk z hz₂ rfl hz₁
  exact ⟨d, (IsIso.inv_eq_of_hom_inv_id (t'.homMk_comp.trans (SSet.FundamentalGroupoid.homMk_id _))).symm⟩

theorem edge_surjective_of_kan [KanComplex B] {x y : B _⦋0⦌} :
    Function.Surjective (SSet.FundamentalGroupoid.homMk : Edge x y →
      (SSet.FundamentalGroupoid.mk x ⟶ SSet.FundamentalGroupoid.mk y)) := by
  intro f
  refine SSet.FundamentalGroupoid.hom_rec (X := B)
    (motive := fun {x y} f ↦ ∃ e : Edge x.pt y.pt, SSet.FundamentalGroupoid.homMk e = f)
    (fun {_ _} e ↦ ⟨e, rfl⟩) ?_ ?_ f
  · rintro _ _ _ ⟨e, rfl⟩
    exact edge_inverse e
  · rintro _ _ _ _ _ ⟨e, rfl⟩ ⟨d, rfl⟩
    exact ⟨e.comp d, (e.compStruct d).homMk_comp.symm⟩

private theorem homMk_eq_of_relativeHomotopy {b : B _⦋0⦌} {f g : B.PtSimplex 1 b}
    (H : f.Homotopy g) :
    SSet.FundamentalGroupoid.homMk (loopEdge f) = SSet.FundamentalGroupoid.homMk (loopEdge g) := by
  let I := (Δ[1] : SSet.{u})
  let t : I _⦋1⦌ := SSet.yonedaEquiv (𝟙 I)
  let c (i : Fin 2) : I _⦋1⦌ := SSet.stdSimplex.const 1 i _
  let u := I.σ 1 t
  let v := I.σ 0 t
  let T := H.h.app _ (u, v)
  let U := H.h.app _ (v, u)
  have side (i : Fin 2) : H.h.app _ (c i, t) = (Edge.id b).edge := by
    have hc : c i ∈ (boundary 1).obj _ := by
      obtain ⟨j, hj⟩ := exists_ne i
      exact (mem_boundary_iff_notMem_range _).2 ⟨j, fun ⟨_, h⟩ ↦ hj h.symm⟩
    let a : (boundary 1).toSSet _⦋1⦌ := ⟨c i, hc⟩
    have h := congr($(H.rel).app _ (a, t))
    refine h.trans ?_
    exact congrArg (fun θ : ⦋1⦌ ⟶ ⦋0⦌ ↦ B.map θ.op b) (Subsingleton.elim ..)
  have faces (i : Fin 3) (s r : I _⦋2⦌) :
      B.δ i (H.h.app _ (s,r)) = H.h.app _ (I.δ i s, I.δ i r) :=
    (congr($(H.h.naturality (SimplexCategory.δ i).op) (s, r))).symm
  have face (i : Fin 3) (s r : I _⦋2⦌) (s' r' : I _⦋1⦌)
      (hs : I.δ i s = s') (hr : I.δ i r = r') :
      B.δ i (H.h.app _ (s,r)) = H.h.app _ (s',r') := by rw [faces, hs, hr]
  have hT₂ : B.δ 2 T = (loopEdge f).edge :=
    (face 2 u v t (c 0) (by decide) (by decide)).trans congr($(H.h₀).app _ t)
  have hT₀ : B.δ 0 T = (Edge.id b).edge :=
    (face 0 u v (c 1) t (by decide) (by decide)).trans (side 1)
  have hU₂ : B.δ 2 U = (Edge.id b).edge :=
    (face 2 v u (c 0) t (by decide) (by decide)).trans (side 0)
  have hU₀ : B.δ 0 U = (loopEdge g).edge :=
    (face 0 v u t (c 1) (by decide) (by decide)).trans congr($(H.h₁).app _ t)
  let d : Edge b b := Edge.mk (B.δ 1 T)
    (by calc _ = B.δ 1 (B.δ 2 T) := δ_comp_δ_self_apply T
             _ = b := by rw [hT₂, Edge.src_eq])
    (by calc _ = B.δ 0 (B.δ 0 T) := (δ_comp_δ_self_apply T).symm
             _ = b := by rw [hT₀, Edge.tgt_eq])
  have hTU : B.δ 1 U = B.δ 1 T := (face 1 v u t t (by decide) (by decide)).trans
    (face 1 u v t t (by decide) (by decide)).symm
  let a : Edge.CompStruct (loopEdge f) (.id b) d := Edge.CompStruct.mk T hT₂ hT₀ rfl
  let a' : Edge.CompStruct (.id b) (loopEdge g) d := Edge.CompStruct.mk U hU₂ hU₀ hTU
  simpa using a.homMk_comp.trans a'.homMk_comp.symm

def fundamentalLoopOfClass (b : B _⦋0⦌) :
    pointedClasses b 1 → (SSet.FundamentalGroupoid.mk b ⟶ SSet.FundamentalGroupoid.mk b) :=
  Quot.lift (fun f ↦ SSet.FundamentalGroupoid.homMk (loopEdge f))
    (fun _ _ ⟨h⟩ ↦ homMk_eq_of_relativeHomotopy h)

theorem fundamentalLoopOfClass_surjective [KanComplex B] (b : B _⦋0⦌) :
    Function.Surjective (fundamentalLoopOfClass b) := by
  intro f
  obtain ⟨e, rfl⟩ := edge_surjective_of_kan f
  refine ⟨(pointedLoop e).homotopyClass, congrArg SSet.FundamentalGroupoid.homMk (Edge.ext ?_)⟩
  exact SSet.yonedaEquiv.apply_symm_apply _

theorem fundamentalHom_nonempty [B.IsConnected] (x y : B _⦋0⦌) :
    Nonempty (SSet.FundamentalGroupoid.mk x ⟶ SSet.FundamentalGroupoid.mk y) := by
  have h := (π₀.mk_eq_mk_iff x y).mp (Subsingleton.elim _ _)
  induction h with
  | rel x y h => exact ⟨SSet.FundamentalGroupoid.homMk h.some⟩
  | refl x => exact ⟨𝟙 _⟩
  | symm x y h ih => exact ⟨inv ih.some⟩
  | trans x y z h h' ih ih' => exact ⟨ih.some ≫ ih'.some⟩

theorem fundamentalHom_subsingleton [KanComplex B] [B.IsConnected] (b : B _⦋0⦌)
    [Subsingleton (pointedClasses b 1)] (x y : B.FundamentalGroupoid) : Subsingleton (x ⟶ y) := by
  have := (fundamentalLoopOfClass_surjective b).subsingleton
  let e : SSet.FundamentalGroupoid.mk b ⟶ x := (fundamentalHom_nonempty b x.pt).some
  let d : y ⟶ SSet.FundamentalGroupoid.mk b := (fundamentalHom_nonempty y.pt b).some
  refine ⟨fun f g ↦ (cancel_epi e).mp ((cancel_mono d).mp ?_)⟩
  exact Subsingleton.elim _ _

end
end Submission.Obl.Serre__finiteStrictFiberHomologyStep.CoefficientSystem
