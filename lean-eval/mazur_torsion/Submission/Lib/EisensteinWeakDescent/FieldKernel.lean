import Submission.Lib.EisensteinWeakDescent.ProperIndex
import Submission.Lib.AbelianQuotientPoints.PointFiniteness
import Submission.Lib.EtaleGroupPower
namespace Submission.Lib.EisensteinWeakDescent.FieldKernel
open AlgebraicGeometry CategoryTheory Limits MonObj
open scoped CategoryTheory.Obj
universe u
noncomputable section
variable {S T : Scheme.{u}}
/-- Points of a group scheme on a fixed test scheme are the sections of the
pullback group scheme. -/
def fiberEquiv (q : T ⟶ S) (G : Over S) [GrpObj G] :
    (Over.mk q ⟶ G) ≃* (Over.mk (𝟙 T) ⟶ (Over.pullback q).obj G) := by
  let F := Over.pullback q
  let t : Over.mk (𝟙 T) ⟶ F.obj (Over.mk q) :=
    Over.homMk (pullback.lift (𝟙 T) (𝟙 T) rfl) (pullback.lift_snd ..)
  let up (x : Over.mk q ⟶ G) := t ≫ F.map x
  have fst (x : Over.mk q ⟶ G) : (up x).left ≫ pullback.fst G.hom q = x.left := by
    dsimp [up,t,F]
    simp
  let down (x : Over.mk (𝟙 T) ⟶ F.obj G) : Over.mk q ⟶ G :=
    Over.homMk (x.left ≫ pullback.fst G.hom q) (by
      rw [Category.assoc,pullback.condition,← Category.assoc,show x.left ≫ pullback.snd G.hom q = 𝟙 T from x.w]
      exact Category.id_comp _)
  refine ⟨⟨up,down,fun x => Over.OverMorphism.ext (fst x),?_⟩,?_⟩
  · intro x
    exact Over.OverMorphism.ext (pullback.hom_ext (fst (down x)) ((up (down x)).w.trans x.w.symm))
  · intro x y
    change t ≫ F.map (x*y) = _ * _
    rw [Functor.map_mul,comp_mul]
variable (k : Type u) [Field k]
/-- The rational kernel of multiplication by n on a smooth proper commutative
group is finite when n is invertible in the field. -/
theorem finite_power_kernel (G : Over (Spec (.of k))) [GrpObj G] [IsCommMonObj G]
    [Smooth G.hom] [IsProper G.hom] (n : ℕ) (hn : (n:k) ≠ 0) :
    Finite (powMonoidHom n : (Over.mk (𝟙 (Spec (.of k))) ⟶ G) →* _).ker := by
  let m := (𝟙 G : G ⟶ G)^n
  have : Etale m.left := Submission.Lib.EtaleGroupPower.etale_power_of_invertible G n hn
  have : LocallyQuasiFinite m.left := by
    constructor
    intro U hU V hV i
    let := (m.left.appLE U V i).hom.toAlgebra
    have : Algebra.Etale Γ(G.left,U) Γ(G.left,V) := m.left.etale_appLE hU hV i
    exact inferInstanceAs (Algebra.QuasiFinite Γ(G.left,U) Γ(G.left,V))
  have : IsProper (m.left ≫ G.hom) := m.w.symm ▸ inferInstanceAs (IsProper G.hom)
  have := IsProper.of_comp m.left G.hom
  let pt := IsLocalRing.closedPoint k
  let one : Over.mk (𝟙 (Spec (.of k))) ⟶ G := 1
  have finiteFiber := m.left.finite_preimage (Set.finite_singleton (one.left pt))
  have := finiteFiber.to_subtype
  let f := powMonoidHom n (α := (Over.mk (𝟙 (Spec (.of k))) ⟶ G))
  have mem (x : f.ker) : x.val.left pt ∈ m.left ⁻¹' {one.left pt} := by
    have h : x.val ≫ m = one := by
      rw [show x.val ≫ m = x.val^n by change x.val ≫ (𝟙 G : G ⟶ G)^n = _; rw [comp_pow,Category.comp_id]]
      exact x.property
    exact congrArg (fun z : Over.mk (𝟙 (Spec (.of k))) ⟶ G => z.left pt) h
  apply Finite.of_injective (fun x : f.ker => (⟨x.val.left pt,mem x⟩ : ↥(m.left ⁻¹' {one.left pt})))
  intro x y h
  exact Subtype.ext (Submission.Lib.AbelianQuotientPoints.rationalPoint_injective G (congrArg Subtype.val h))
/-- Transfer of rational multiplication kernels along change of test base. -/
theorem finite_test_power_kernel {S : Scheme.{u}} (q : Spec (.of k) ⟶ S) (G : Over S)
    [GrpObj G] [IsCommMonObj G] [Smooth G.hom] [IsProper G.hom] (n : ℕ) (hn : (n:k) ≠ 0) :
    Finite (powMonoidHom n : (Over.mk q ⟶ G) →* _).ker := by
  let H := (Over.pullback q).obj G
  have : Smooth H.hom := inferInstanceAs (Smooth (pullback.snd G.hom q))
  have : IsProper H.hom := inferInstanceAs (IsProper (pullback.snd G.hom q))
  have := finite_power_kernel k H n hn
  let e := fiberEquiv q G
  let f := powMonoidHom n (α := (Over.mk q ⟶ G))
  let g := powMonoidHom n (α := (Over.mk (𝟙 (Spec (.of k))) ⟶ H))
  have mem (x : f.ker) : e x.val ∈ g.ker := by
    change (e x.val)^n = 1
    rw [← map_pow,show x.val^n = 1 from x.property,map_one]
  exact Finite.of_injective (fun x : f.ker => (⟨e x.val,mem x⟩ : g.ker))
    (fun _ _ h => Subtype.ext (e.injective (congrArg Subtype.val h)))
end
end Submission.Lib.EisensteinWeakDescent.FieldKernel
