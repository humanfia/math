import Submission.Lib.GeometricDivisors
namespace Submission.Obl.Mazur__prime_chart_generic_albanese_factor
open AlgebraicGeometry CategoryTheory MonObj CartesianMonoidalCategory
open Lib.PointedAlbanese
universe u
/-- Suppose a morphism after base change factors through the base change of a pointed
map to an abelian scheme. The integral Albanese property then gives a factorization
through the base change of the given Albanese. -/
theorem factor_of_pointed_model {S T : Scheme.{u}} (s : T ⟶ S)
    {X : Over S} {c : Over.mk (𝟙 S) ⟶ X}
    {J : Lib.PointedAlbanese.AbelianScheme S} {a : X ⟶ J.group.X}
    (ha : Lib.PointedAlbanese.IsAlbanese c J a)
    (P : Lib.PointedAlbanese.AbelianScheme S) (b : X ⟶ P.group.X)
    (hb : c ≫ b = η[P.group.X])
    {B : Grp (Over T)} {f : (Over.pullback s).obj X ⟶ B.X}
    (q : (Over.pullback s).mapGrp.obj P.group ⟶ B)
    (hq : (Over.pullback s).map b ≫ q.hom.hom = f) :
    ∃ h : (Over.pullback s).mapGrp.obj J.group ⟶ B,
      (Over.pullback s).map a ≫ h.hom.hom = f := by
  obtain ⟨v, ⟨hv, hav⟩, _⟩ := ha.2 P b hb
  let k : J.group ⟶ P.group := Grp.homMk v
  refine ⟨(Over.pullback s).mapGrp.map k ≫ q, ?_⟩
  let q' : (Over.pullback s).obj P.group.X ⟶ B.X := q.hom.hom
  change (Over.pullback s).map a ≫ (Over.pullback s).map v ≫ q' = f
  rw [← Category.assoc, ← Functor.map_comp, hav]
  exact hq
/-- Extending a map across an open preserves its value at the base-changed section. -/
theorem pointed_extension {S T : Scheme.{u}} (s : T ⟶ S) {U C : Over S} (j : U ⟶ C)
    (c : Over.mk (𝟙 S) ⟶ U) (B : AbelianScheme T)
    (f : (Over.pullback s).obj U ⟶ B.group.X)
    (hc : (Over.pullback s).map c ≫ f = toUnit _ ≫ η[B.group.X])
    (g : (Over.pullback s).obj C ⟶ B.group.X) (hg : (Over.pullback s).map j ≫ g = f) :
    Lib.GeometricDivisors.pullSection s (c ≫ j) ≫ g = η[B.group.X] := by
  let F := Over.pullback s
  change (Functor.LaxMonoidal.ε F ≫ F.map (c ≫ j)) ≫ g = _
  rw [Category.assoc, Functor.map_comp, Category.assoc, hg, hc, ← Category.assoc]
  have hu : Functor.LaxMonoidal.ε F ≫ toUnit _ = 𝟙 _ := toUnit_unique _ _
  exact (congrArg (· ≫ η[B.group.X]) hu).trans (Category.id_comp _)
/-- Restrict a pointed Abel map of a complete model to the open chart. If the
base-changed Abel map is Albanese on the complete curve, every pointed morphism
extending to that curve factors through the given integral Albanese after base change. -/
theorem factor_of_compactification {S T : Scheme.{u}} (s : T ⟶ S)
    {U C : Over S} {c : Over.mk (𝟙 S) ⟶ U} (j : U ⟶ C)
    {J : AbelianScheme S} {a : U ⟶ J.group.X} (ha : IsAlbanese c J a)
    (P : AbelianScheme S) (b : C ⟶ P.group.X) (hb : (c ≫ j) ≫ b = η[P.group.X])
    (hgeneric : IsAlbanese (Lib.GeometricDivisors.pullSection s (c ≫ j))
      (Lib.GeometricDivisors.baseChange s P) ((Over.pullback s).map b))
    (B : AbelianScheme T) (f : (Over.pullback s).obj U ⟶ B.group.X)
    (hc : (Over.pullback s).map c ≫ f = toUnit _ ≫ η[B.group.X])
    (g : (Over.pullback s).obj C ⟶ B.group.X) (hg : (Over.pullback s).map j ≫ g = f) :
    ∃ h : (Over.pullback s).mapGrp.obj J.group ⟶ B.group,
      (Over.pullback s).map a ≫ h.hom.hom = f := by
  let F := Over.pullback s
  have hpoint := pointed_extension s j c B f hc g hg
  obtain ⟨q, ⟨hq, hbq⟩, _⟩ := hgeneric.2 B g hpoint
  refine factor_of_pointed_model s ha P (j ≫ b) (by simpa only [Category.assoc] using hb)
    (Grp.homMk (A := (Lib.GeometricDivisors.baseChange s P).group) q) ?_
  let q' : F.obj P.group.X ⟶ B.group.X := q
  change F.map (j ≫ b) ≫ q' = f
  rw [Functor.map_comp, Category.assoc]
  exact (congrArg (F.map j ≫ ·) (show F.map b ≫ q' = g from hbq)).trans hg
end Submission.Obl.Mazur__prime_chart_generic_albanese_factor
