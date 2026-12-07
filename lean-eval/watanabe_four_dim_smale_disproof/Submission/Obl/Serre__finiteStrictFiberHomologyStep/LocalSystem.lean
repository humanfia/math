-- From o015/x0035, LocalSystem.lean at 431f3f1, shared by x0100.
import Submission.Obl.Serre__finiteStrictFiberHomologyStep.SimpleConnectivity

open CategoryTheory Opposite SSet
open scoped Simplicial
open Submission.Lib.SimplicialConnectedCover

namespace Submission.Obl.Serre__finiteStrictFiberHomologyStep.CoefficientSystem

noncomputable section

universe u

variable {B : SSet.{u}} {C : Type*} [Category* C]

abbrev simplexObject {d : SimplexCategory} (s : B.obj (op d)) : B.Elementsᵒᵖ :=
  op (B.elementsMk _ s)

private def simplexArrow {d e : SimplexCategory} {s : B.obj (op d)} {t : B.obj (op e)}
    (θ : d ⟶ e) (h : B.map θ.op t = s) : simplexObject s ⟶ simplexObject t :=
  (Functor.Elements.homMk θ.op h).op

private lemma simplexArrow_ext {s t : B.Elementsᵒᵖ} {f g : s ⟶ t}
    (h : f.unop.hom.unop = g.unop.hom.unop) : f = g := by
  exact Quiver.Hom.unop_inj (Functor.Elements.Hom.ext (Quiver.Hom.unop_inj h))

private def edgeSource {x y : B _⦋0⦌} (e : Edge x y) : simplexObject x ⟶ simplexObject e.edge :=
  simplexArrow (SimplexCategory.δ 1) e.src_eq

private def edgeTarget {x y : B _⦋0⦌} (e : Edge x y) : simplexObject y ⟶ simplexObject e.edge :=
  simplexArrow (SimplexCategory.δ 0) e.tgt_eq

variable (D : B.Elementsᵒᵖ ⥤ C) (hD : ∀ {i j : B.Elementsᵒᵖ} (a : i ⟶ j), IsIso (D.map a))

private def simplexIso {i j : B.Elementsᵒᵖ} (a : i ⟶ j) : D.obj i ≅ D.obj j :=
  letI := hD a
  asIso (D.map a)

def edgeTransport {x y : B _⦋0⦌} (e : Edge x y) : D.obj (simplexObject x) ≅ D.obj (simplexObject y) :=
  simplexIso D hD (edgeSource e) ≪≫ (simplexIso D hD (edgeTarget e)).symm

private theorem edgeTransport_to_simplex {x y : B _⦋0⦌} (e : Edge x y) {s : B.Elementsᵒᵖ}
    (a : simplexObject e.edge ⟶ s) :
    (edgeTransport D hD e).hom ≫ D.map (edgeTarget e ≫ a) = D.map (edgeSource e ≫ a) := by
  have := hD (edgeTarget e)
  simp [edgeTransport, simplexIso]

private theorem edgeTransport_comp {x y z : B _⦋0⦌} {e : Edge x y} {f : Edge y z} {g : Edge x z}
    (s : Edge.CompStruct e f g) :
    (edgeTransport D hD e).hom ≫ (edgeTransport D hD f).hom = (edgeTransport D hD g).hom := by
  let a := simplexArrow (SimplexCategory.δ 2) s.d₂
  let b := simplexArrow (SimplexCategory.δ 0) s.d₀
  let c := simplexArrow (SimplexCategory.δ 1) s.d₁
  have hx : edgeSource e ≫ a = edgeSource g ≫ c := simplexArrow_ext (by
    change SimplexCategory.δ (n := 0) 1 ≫ SimplexCategory.δ 2 = SimplexCategory.δ 1 ≫ SimplexCategory.δ 1
    decide)
  have hy : edgeTarget e ≫ a = edgeSource f ≫ b := simplexArrow_ext (by
    change SimplexCategory.δ (n := 0) 0 ≫ SimplexCategory.δ 2 = SimplexCategory.δ 1 ≫ SimplexCategory.δ 0
    decide)
  have hz : edgeTarget f ≫ b = edgeTarget g ≫ c := simplexArrow_ext (by
    change SimplexCategory.δ (n := 0) 0 ≫ SimplexCategory.δ 0 = SimplexCategory.δ 0 ≫ SimplexCategory.δ 1
    decide)
  have := hD (edgeTarget g ≫ c)
  apply (cancel_mono (D.map (edgeTarget g ≫ c))).mp
  rw [Category.assoc, edgeTransport_to_simplex, ← hz, edgeTransport_to_simplex,
    ← hy, edgeTransport_to_simplex, hx]

def simplexTransport : B.FundamentalGroupoid ⥤ Core C :=
  SSet.FundamentalGroupoid.desc (fun x ↦ Core.mk (D.obj (simplexObject x)))
    (fun e ↦ CoreHom.mk (edgeTransport D hD e))
    (fun s ↦ Core.hom_ext (edgeTransport_comp D hD s))

private theorem simplexTransport_homMk {x y : B _⦋0⦌} (e : Edge x y) :
    (simplexTransport D hD).map (SSet.FundamentalGroupoid.homMk e) =
      CoreHom.mk (edgeTransport D hD e) :=
  SSet.FundamentalGroupoid.desc_map_homMk (fun x ↦ Core.mk (D.obj (simplexObject x)))
    (fun f ↦ CoreHom.mk (edgeTransport D hD f)) (fun s ↦ Core.hom_ext (edgeTransport_comp D hD s)) e

private def baseTransport [B.IsConnected] (b x : B _⦋0⦌) :
    D.obj (simplexObject b) ≅ D.obj (simplexObject x) :=
  ((simplexTransport D hD).map (fundamentalHom_nonempty b x).some).iso

private theorem baseTransport_edge [KanComplex B] [B.IsConnected] (b : B _⦋0⦌)
    [Subsingleton (pointedClasses b 1)] {x y : B _⦋0⦌} (e : Edge x y) :
    (baseTransport D hD b x).hom ≫ (edgeTransport D hD e).hom = (baseTransport D hD b y).hom := by
  let T := simplexTransport D hD
  let p := (fundamentalHom_nonempty b x).some
  let q := (fundamentalHom_nonempty b y).some
  have h : p ≫ SSet.FundamentalGroupoid.homMk e = q := (fundamentalHom_subsingleton b _ _).elim _ _
  have h' := (T.map_comp p (SSet.FundamentalGroupoid.homMk e)).symm.trans (congrArg T.map h)
  have he : T.map (SSet.FundamentalGroupoid.homMk e) = CoreHom.mk (edgeTransport D hD e) :=
    simplexTransport_homMk D hD e
  have h'' : (T.map p).iso.hom ≫ (T.map (SSet.FundamentalGroupoid.homMk e)).iso.hom =
      (T.map q).iso.hom := congrArg (fun f ↦ f.iso.hom) h'
  rw [he] at h''
  exact h''

private def vertexValue (s : B.Elementsᵒᵖ) (i : Fin (s.unop.obj.unop.len + 1)) : B _⦋0⦌ :=
  B.map (SimplexCategory.const ⦋0⦌ _ i).op s.unop.val

private def vertexInclusion (s : B.Elementsᵒᵖ) (i : Fin (s.unop.obj.unop.len + 1)) :
    simplexObject (vertexValue s i) ⟶ s :=
  simplexArrow (SimplexCategory.const ⦋0⦌ _ i) rfl

private theorem joinFirstVertices {s t : B.Elementsᵒᵖ} (a : s ⟶ t) :
    ∃ (e : Edge (vertexValue t 0) (vertexValue s 0)) (c : simplexObject e.edge ⟶ t),
      edgeSource e ≫ c = vertexInclusion t 0 ∧ edgeTarget e ≫ c = vertexInclusion s 0 ≫ a := by
  let θ := a.unop.hom.unop
  let l := SimplexCategory.mkOfLe 0 (θ 0) (Fin.zero_le _)
  let z := B.map l.op t.unop.val
  have h₀ : SimplexCategory.δ 1 ≫ l = SimplexCategory.const ⦋0⦌ _ 0 := by
    ext j; fin_cases j; rfl
  have h₁ : SimplexCategory.δ 0 ≫ l = SimplexCategory.const ⦋0⦌ _ 0 ≫ θ := by
    ext j; fin_cases j; rfl
  let e : Edge (vertexValue t 0) (vertexValue s 0) := Edge.mk z (by
    change B.map _ (B.map l.op _) = B.map _ _
    rw [← B.map_comp_apply]
    exact congrArg (fun u ↦ B.map u.op t.unop.val) h₀) (by
    change B.map _ (B.map l.op _) = B.map _ s.unop.val
    rw [← a.unop.map_val, ← B.map_comp_apply, ← B.map_comp_apply]
    exact congrArg (fun u ↦ B.map u.op t.unop.val) h₁)
  exact ⟨e, simplexArrow l rfl, simplexArrow_ext h₀, simplexArrow_ext h₁⟩

def constantSimplexSystem [KanComplex B] [B.IsConnected] (b : B _⦋0⦌)
    [Subsingleton (pointedClasses b 1)] :
    (Functor.const _).obj (D.obj (simplexObject b)) ≅ D := by
  refine NatIso.ofComponents
    (fun s ↦ baseTransport D hD b (vertexValue s 0) ≪≫ simplexIso D hD (vertexInclusion s 0)) ?_
  intro s t a
  obtain ⟨e, c, hs, ht⟩ := joinFirstVertices a
  change 𝟙 _ ≫ (baseTransport D hD b _).hom ≫ D.map (vertexInclusion t 0) =
    ((baseTransport D hD b _).hom ≫ D.map (vertexInclusion s 0)) ≫ D.map a
  rw [Category.id_comp, Category.assoc, ← D.map_comp, ← hs, ← ht,
    ← edgeTransport_to_simplex D hD e c, ← Category.assoc, baseTransport_edge]

def constantSimplexSystemOp (D : B.Elements ⥤ C)
    (hD : ∀ {i j : B.Elements} (a : i ⟶ j), IsIso (D.map a))
    [KanComplex B] [B.IsConnected] (b : B _⦋0⦌) [Subsingleton (pointedClasses b 1)] :
    (Functor.const _).obj (D.obj (B.elementsMk _ b)) ≅ D := by
  let e := constantSimplexSystem D.op (fun {i j} a ↦ by
    have := hD a.unop
    exact inferInstanceAs (IsIso (D.map a.unop).op)) b
  exact (NatIso.unop e).symm

end
end Submission.Obl.Serre__finiteStrictFiberHomologyStep.CoefficientSystem
