import Submission.Obl.Mazur__abelian_hom_of_geometric_divisor_relations.Families
import Mathlib.AlgebraicGeometry.Geometrically.Connected
namespace Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five
open AlgebraicGeometry CategoryTheory Limits CartesianMonoidalCategory MonoidalCategory MonObj
open Mazur__abelian_hom_of_geometric_divisor_relations
noncomputable section
universe u
variable {S : Scheme.{u}} (G : Grp (Over S))
structure ProperFamily where
  V : Over S
  proper : IsProper V.hom
  smooth : Smooth V.hom
  irred : GeometricallyIrreducible V.hom
  v : V ⟶ G.X
  c : 𝟙_ _ ⟶ V
  pointed : c ≫ v = 1
namespace ProperFamily
variable {G}
attribute [local instance] ProperFamily.proper ProperFamily.smooth ProperFamily.irred
def add (F H : ProperFamily G) : ProperFamily G where
  V := F.V ⊗ H.V
  proper := by rw [Over.tensorObj_hom]; infer_instance
  smooth := by rw [Over.tensorObj_hom]; infer_instance
  irred := by rw [Over.tensorObj_hom]; apply GeometricallyIrreducible.comp
  v := productMap F.v H.v
  c := lift F.c H.c
  pointed := by rw [lift_productMap, F.pointed, H.pointed, _root_.one_mul]
theorem range_add_left (F H : ProperFamily G) : Set.range F.v.left ⊆ Set.range (F.add H).v.left := by
  let j := lift (𝟙 F.V) (toUnit _ ≫ H.c)
  have h : j ≫ (F.add H).v = F.v := by
    change lift _ _ ≫ productMap _ _ = _
    rw [lift_productMap, Category.id_comp, Category.assoc, H.pointed, comp_one, _root_.mul_one]
  rintro _ ⟨x, rfl⟩
  exact ⟨j.left x, congr($(congrArg Over.Hom.left h) x)⟩
theorem range_add_right (F H : ProperFamily G) : Set.range H.v.left ⊆ Set.range (F.add H).v.left := by
  let j := lift (toUnit _ ≫ F.c) (𝟙 H.V)
  have h : j ≫ (F.add H).v = H.v := by
    change lift _ _ ≫ productMap _ _ = _
    rw [lift_productMap, Category.id_comp, Category.assoc, F.pointed, comp_one, _root_.one_mul]
  rintro _ ⟨x, rfl⟩
  exact ⟨j.left x, congr($(congrArg Over.Hom.left h) x)⟩
variable {C : Over S} [IsProper C.hom] [Smooth C.hom] [GeometricallyIrreducible C.hom]
variable (c : 𝟙_ _ ⟶ C) (a : C ⟶ G.X) (ha : c ≫ a = 1)
def multiple (n : ℤ) : ProperFamily G where
  V := C
  proper := inferInstance
  smooth := inferInstance
  irred := inferInstance
  v := a ^ n
  c := c
  pointed := by rw [GrpObj.comp_zpow, ha, one_zpow]
include c ha in
/-- Every signed sum comes from a single proper family over the original base. -/
theorem of_sum [IsCommMonObj G.X] {T : Over S} (D : (T ⟶ C) →₀ ℤ) :
    ∃ (F : ProperFamily G) (v : T ⟶ F.V), v ≫ F.v = D.prod (fun x n => (x ≫ a) ^ n) := by
  let P (z : T ⟶ G.X) := ∃ (F : ProperFamily G) (v : T ⟶ F.V), v ≫ F.v = z
  change P (∏ x ∈ D.support, (x ≫ a) ^ D x)
  apply Finset.prod_induction
  · rintro _ _ ⟨F, x, rfl⟩ ⟨H, y, rfl⟩
    exact ⟨F.add H, lift x y, lift_productMap ..⟩
  · let F := multiple c a ha 0
    exact ⟨F, toUnit _ ≫ F.c, by rw [Category.assoc, F.pointed, comp_one]⟩
  · intro x _
    exact ⟨multiple c a ha (D x), x, GrpObj.comp_zpow ..⟩
/-- Directedness gives irreducibility of the union. A family through its
generic point then surjects, because its image is closed. -/
theorem exists_surjective [IrreducibleSpace S] [IsSeparated G.X.hom]
    (cover : ∀ y : G.X.left, ∃ F : ProperFamily G, y ∈ Set.range F.v.left) :
    ∃ F : ProperFamily G, Surjective F.v.left := by
  have : Nonempty G.X.left := ⟨(η[G.X]).left (genericPoint S)⟩
  have : PreirreducibleSpace G.X.left := by
    constructor
    intro U V hU hV
    rintro ⟨x, _, hx⟩ ⟨y, _, hy⟩
    obtain ⟨F, hF⟩ := cover x
    obtain ⟨H, hH⟩ := cover y
    let J := F.add H
    obtain ⟨u, hu⟩ := range_add_left F H hF
    obtain ⟨v, hv⟩ := range_add_right F H hH
    have := GeometricallyIrreducible.irreducibleSpace J.V.hom J.V.hom.isOpenMap
    obtain ⟨z, hz⟩ := nonempty_preirreducible_inter (hU.preimage J.v.left.continuous)
      (hV.preimage J.v.left.continuous) ⟨u, show J.v.left u ∈ U from hu.symm ▸ hx⟩
      ⟨v, show J.v.left v ∈ V from hv.symm ▸ hy⟩
    exact ⟨J.v.left z, Set.mem_univ _, hz⟩
  have : IrreducibleSpace G.X.left := ⟨‹Nonempty G.X.left›⟩
  obtain ⟨F, hF⟩ := cover (genericPoint G.X.left)
  have : IsProper (F.v.left ≫ G.X.hom) := F.v.w ▸ F.proper
  have := IsProper.of_comp F.v.left G.X.hom
  exact ⟨F, ⟨fun x => ((genericPoint_spec _).specializes (Set.mem_univ x)).mem_closed
    F.v.left.isClosedMap.isClosed_range hF⟩⟩
theorem connected (F : ProperFamily G) : GeometricallyConnected F.V.hom := by
  refine ⟨geometrically_iff_of_isClosedUnderIsomorphisms.mpr fun K _ t => ?_⟩
  have := pullback_of_geometrically
    (GeometricallyIrreducible.geometrically_irreducibleSpace (f := F.V.hom)) K t
  infer_instance
end ProperFamily
end
end Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five
