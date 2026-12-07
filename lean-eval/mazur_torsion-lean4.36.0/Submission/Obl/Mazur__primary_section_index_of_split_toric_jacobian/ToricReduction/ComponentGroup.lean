-- From o093/x0213 at 443cb50.
-- Adapted from the working branch o035/x0178, ComponentGroup.
import Submission.Obl.Mazur__primary_section_index_of_split_toric_jacobian.ToricReduction.SpecialComponent
namespace Submission.Obl.Mazur__primary_section_index_of_split_toric_jacobian.ToricReduction
open CategoryTheory AlgebraicGeometry MonObj MonoidalCategory IsLocalRing TopologicalSpace
universe u
noncomputable section
set_option backward.isDefEq.respectTransparency false
variable {k : Type u} [Field k] {G H : Over (Spec (.of k))} [GrpObj G] [GrpObj H]
private theorem translate_mem_component (a b c : 𝟙_ (Over (Spec (.of k))) ⟶ G)
    (h : geomCenter a ∈ connectedComponent (geomCenter b)) :
    geomCenter (a*c) ∈ connectedComponent (geomCenter (b*c)) := by
  have e (z : 𝟙_ (Over (Spec (.of k))) ⟶ G) :
      (GrpObj.mulRight c).hom.left (geomCenter z) = geomCenter (z*c) :=
    congrArg geomCenter (translate_point_comp z c)
  simpa only [e] using (GrpObj.mulRight c).hom.left.continuous.mapsTo_connectedComponent _ h
/-- The subgroup of geometric points on the connected component of the identity. -/
def identityComponentPoints (G : Over (Spec (.of k))) [GrpObj G] :
    Subgroup (𝟙_ (Over (Spec (.of k))) ⟶ G) where
  carrier := {a | geomCenter a ∈ connectedComponent (geomCenter (1 : 𝟙_ (Over (Spec (.of k))) ⟶ G))}
  one_mem' := mem_connectedComponent
  mul_mem' {a b} ha hb := by
    have h := translate_mem_component a 1 b ha
    rw [_root_.one_mul, ← connectedComponent_eq hb] at h
    exact h
  inv_mem' {a} ha := by
    have h := translate_mem_component a 1 a⁻¹ ha
    rw [mul_inv_cancel, _root_.one_mul] at h
    exact (connectedComponent_eq_iff_mem.mp (connectedComponent_eq h))
variable (G) [IsCommMonObj G]
abbrev geometricComponents := (𝟙_ (Over (Spec (.of k))) ⟶ G) ⧸ identityComponentPoints G
abbrev componentClass := QuotientGroup.mk' (identityComponentPoints G)
theorem componentClass_eq_iff (a b : 𝟙_ (Over (Spec (.of k))) ⟶ G) :
    componentClass G a = componentClass G b ↔ geomCenter a ∈ connectedComponent (geomCenter b) := by
  change (QuotientGroup.mk a : geometricComponents G) = QuotientGroup.mk b ↔ _
  rw [QuotientGroup.eq_iff_div_mem]
  constructor
  · intro h
    have h' := translate_mem_component (a/b) 1 b h
    simpa using h'
  · intro h
    have h' := translate_mem_component a b b⁻¹ h
    change geomCenter (a/b) ∈ connectedComponent (geomCenter 1)
    simpa only [div_eq_mul_inv, mul_inv_cancel] using h'
/-- Geometric component classes identify with topological connected components
when the ground field is algebraically closed. -/
def componentsEquiv [IsAlgClosed k] [LocallyOfFiniteType G.hom] :
    geometricComponents G ≃ _root_.ConnectedComponents G.left := by
  let f : geometricComponents G → _root_.ConnectedComponents G.left :=
    Quotient.lift (fun y ↦ ConnectedComponents.mk (geomCenter y)) (by
      intro a b h
      exact ConnectedComponents.coe_eq_coe'.mpr ((componentClass_eq_iff G a b).mp (Quotient.sound h)))
  apply Equiv.ofBijective f
  constructor
  · intro a b
    induction a using QuotientGroup.induction_on with | _ a =>
      induction b using QuotientGroup.induction_on with | _ b =>
        exact fun h ↦ (componentClass_eq_iff G a b).mpr (ConnectedComponents.coe_eq_coe'.mp h)
  · intro c
    obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe c
    have := LocallyOfFiniteType.jacobsonSpace G.hom
    obtain ⟨z, hz, hclosed⟩ := nonempty_inter_closedPoints
      (closure_nonempty_iff.mpr (Set.singleton_nonempty x)) isClosed_closure.isLocallyClosed
    let y : 𝟙_ (Over (Spec (.of k))) ⟶ G := Over.homMk (pointOfClosedPoint G.hom z hclosed) (pointOfClosedPoint_comp ..)
    refine ⟨componentClass G y, ConnectedComponents.coe_eq_coe'.mpr ?_⟩
    change (pointOfClosedPoint G.hom z hclosed) (closedPoint k) ∈ connectedComponent x
    rw [pointOfClosedPoint_apply]
    exact (specializes_iff_mem_closure.mpr hz).mem_closed isClosed_connectedComponent mem_connectedComponent
/-- There are only finitely many geometric components for a finite-type group. -/
theorem finite_geometricComponents [IsAlgClosed k] [LocallyOfFiniteType G.hom] [QuasiCompact G.hom] :
    Finite (geometricComponents G) := by
  have := LocallyOfFiniteType.isLocallyNoetherian G.hom
  have := QuasiCompact.compactSpace_of_compactSpace G.hom
  have : IsNoetherian G.left := ⟨⟩
  have := (finite_irreducibleComponents_of_isNoetherian (X := G.left)).to_subtype
  let c (Z : irreducibleComponents G.left) := ConnectedComponents.mk (Z.property.1.nonempty.choose)
  have h : Function.Surjective c := by
    intro y
    obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe y
    let Z := irreducibleComponent x
    let W : irreducibleComponents G.left := ⟨Z, irreducibleComponent_mem_irreducibleComponents x⟩
    refine ⟨W, ConnectedComponents.coe_eq_coe'.mpr ?_⟩
    exact W.property.1.isConnected.isPreconnected.subset_connectedComponent
      mem_irreducibleComponent W.property.1.nonempty.choose_spec
  have := Finite.of_surjective c h
  exact Finite.of_injective _ (componentsEquiv G).injective
variable {G} [IsCommMonObj H]
def mapComponents (f : G ⟶ H) [IsMonHom f] : geometricComponents G →* geometricComponents H :=
  QuotientGroup.map _ _ (IsMonHom.monoidHom f (𝟙_ _)) (by
    intro a ha
    have h := f.left.continuous.mapsTo_connectedComponent (geomCenter (1 : 𝟙_ _ ⟶ G)) ha
    change geomCenter (a ≫ f) ∈ connectedComponent (geomCenter ((1 : 𝟙_ _ ⟶ G) ≫ f)) at h
    rwa [one_comp] at h)
@[simp] theorem mapComponents_apply (f : G ⟶ H) [IsMonHom f] (a : 𝟙_ _ ⟶ G) :
    mapComponents f (componentClass G a) = componentClass H (a ≫ f) := rfl
end
end Submission.Obl.Mazur__primary_section_index_of_split_toric_jacobian.ToricReduction
