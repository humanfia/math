-- Adapted from this LOT tree, o014 (x0096, x0043), f1bea47, Submission/Obl/Piccirillo__vertexMovesOfTopEquivalence/DiskTower.lean.
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression.LiftedFaces

/-! Finite ascent of a singular polyhedral disk through connected two-sheeted
covers of neighborhoods of its image. -/

noncomputable section
namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression

open Set Function Topology LeanEval.KnotTheory

variable {X : Type} [TopologicalSpace X] {f : C(X,R3)}

/-- A disk lifted into an ambient three-manifold locally modeled on its
original ambient space by the recorded projection. -/
structure LiftedDisk (f : C(X,R3)) where
  ambient : TopCat.{0}
  hausdorff : T2Space ambient
  projection : C(ambient,R3)
  localProjection : IsLocalHomeomorph projection
  disk : C(X,ambient)
  projects : ∀ x, projection (disk x) = f x

/-- Start in the prescribed open set containing the disk. -/
def LiftedDisk.inOpen {U : Set R3} (hU : IsOpen U) (hf : range f ⊆ U) : LiftedDisk f where
  ambient := TopCat.of U
  hausdorff := inferInstanceAs (T2Space U)
  projection := ⟨Subtype.val,continuous_subtype_val⟩
  localProjection := hU.isOpenEmbedding_subtypeVal.isLocalHomeomorph
  disk := ⟨fun x => ⟨f x,hf (mem_range_self x)⟩,f.continuous.subtype_mk _⟩
  projects _ := rfl

/-- One step consists of restricting to a neighborhood, passing to a connected
double cover, and lifting the disk. -/
structure DoubleCoverStep (L : LiftedDisk f) where
  neighborhood : Set L.ambient
  openNeighborhood : IsOpen neighborhood
  contains : range L.disk ⊆ neighborhood
  space : TopCat.{0}
  hausdorff : T2Space space
  connected : ConnectedSpace space
  cover : C(space,neighborhood)
  covering : IsCoveringMap cover
  twoSheets : ∀ b : neighborhood, Nonempty (Fin 2 ≃ ↥(cover ⁻¹' {b}))
  lift : C(X,space)
  commutes : ∀ x, (cover (lift x)).val = L.disk x

namespace DoubleCoverStep
variable {L : LiftedDisk f} (S : DoubleCoverStep L)

def down : C(S.space,L.ambient) := ⟨fun e => (S.cover e).val, continuous_subtype_val.comp S.cover.continuous⟩

def next : LiftedDisk f where
  ambient := S.space
  hausdorff := S.hausdorff
  projection := L.projection.comp S.down
  localProjection := L.localProjection.comp (S.openNeighborhood.isOpenEmbedding_subtypeVal.isLocalHomeomorph.comp
    S.covering.isLocalHomeomorph)
  disk := S.lift
  projects x := (congrArg L.projection (S.commutes x)).trans (L.projects x)

end DoubleCoverStep

/-- A finite sequence of genuine connected double covers. The neighborhood
condition can impose whatever geometric restrictions are needed for descent. -/
def DiskTowerStep (allowed : (L : LiftedDisk f) → Set L.ambient → Prop) (L L' : LiftedDisk f) :
    Prop := ∃ S : DoubleCoverStep L, allowed L S.neighborhood ∧ S.next = L'

/-- In a preconnected covering space a continuous global section forces a
single sheet. A section on a subspace extends if its inclusion has a homotopy
right inverse. -/
theorem injective_cover_of_section_on_retract {N E A : Type*}
    [TopologicalSpace N] [TopologicalSpace E] [TopologicalSpace A] [PreconnectedSpace E]
    (p : C(E,N)) (hc : IsCoveringMap p) (i : C(A,N)) (r : C(N,A))
    (H : (i.comp r).Homotopic (.id N)) (s : C(A,E)) (hs : ∀ x, p (s x) = i x) : Injective p := by
  obtain ⟨H⟩ := H
  let j := s.comp r
  have start (x : N) : H.toContinuousMap (0,x) = p (j x) :=
    (H.apply_zero x).trans (hs (r x)).symm
  let G := hc.liftHomotopy H.toContinuousMap j start
  let u : C(N,E) := ⟨fun x => G (1,x),G.continuous.comp (continuous_const.prodMk continuous_id)⟩
  have sec (x : N) : p (u x) = x :=
    (congrFun (hc.liftHomotopy_lifts H.toContinuousMap j start) (1,x)).trans (H.apply_one x)
  intro a b eq
  have unique : ⇑(u.comp p) = id := hc.eq_of_comp_eq (u.comp p).continuous continuous_id
    (funext (fun e => sec (p e))) (u (p a)) (congrArg u (sec (p a)))
  exact (congrFun unique a).symm.trans ((congrArg u eq).trans (congrFun unique b))

/-- An admissible tower of minimal intersection count has a section on the
disk image for every further admissible lift. -/
theorem terminal_disk_tower_of_rigid {ι : Type*} [Fintype ι] [CompactSpace X]
    (F : RigidFaceCover ι f) (initial : LiftedDisk f)
    (allowed : (L : LiftedDisk f) → Set L.ambient → Prop) :
    ∃ L : LiftedDisk f, Relation.ReflTransGen (DiskTowerStep allowed) initial L ∧
      ∀ S : DoubleCoverStep L, allowed L S.neighborhood →
        ∃ σ : C(range L.disk,S.space), (∀ x, σ ⟨L.disk x,mem_range_self x⟩ = S.lift x) ∧
          ∀ y, (S.cover (σ y)).val = y.val := by
  classical
  let P (n : ℕ) := ∃ L : LiftedDisk f, Relation.ReflTransGen (DiskTowerStep allowed) initial L ∧
    (F.intersections L.disk).card = n
  have ex : ∃ n, P n := ⟨_,initial,.refl,rfl⟩
  obtain ⟨L,hL,hmin⟩ := Nat.find_spec ex
  refine ⟨L,hL,fun S hS => ?_⟩
  let := L.hausdorff
  let := S.hausdorff
  have reach : Relation.ReflTransGen (DiskTowerStep allowed) initial S.next :=
    hL.tail ⟨S,hS,rfl⟩
  have le : (F.intersections L.disk).card ≤ (F.intersections S.lift).card := by
    rw [hmin]
    exact Nat.find_min' ex ⟨S.next,reach,rfl⟩
  exact F.section_of_intersection_count L.disk S.lift S.down L.projection S.next.localProjection.isLocallyInjective
    L.projects S.commutes le

/-- In the top stage no admissible neighborhood homotopy dominated by its
disk image can have a connected double cover. -/
theorem terminal_no_double_cover_of_rigid {ι : Type*} [Fintype ι] [CompactSpace X]
    [SimplyConnectedSpace X] [LocallyPathConnectedSpace X] (F : RigidFaceCover ι f)
    (initial : LiftedDisk f) (allowed : (L : LiftedDisk f) → Set L.ambient → Prop) :
    ∃ L : LiftedDisk f, Relation.ReflTransGen (DiskTowerStep allowed) initial L ∧
      ∀ (N : Set L.ambient) (inN : range L.disk ⊆ N), IsOpen N → allowed L N →
        ∀ r : C(N,range L.disk), ((ContinuousMap.inclusion inN).comp r).Homotopic (.id N) →
        ∀ (E : TopCat.{0}) [T2Space E] [ConnectedSpace E] (p : C(E,N)), IsCoveringMap p →
          ¬ ∀ b : N, Nonempty (Fin 2 ≃ ↥(p ⁻¹' {b})) := by
  obtain ⟨L,reach,terminal⟩ := terminal_disk_tower_of_rigid F initial allowed
  refine ⟨L,reach,?_⟩
  intro N inN op ok r retract E te ce p hc two
  let g : C(X,N) := ⟨fun x => ⟨L.disk x,inN (mem_range_self x)⟩,L.disk.continuous.subtype_mk _⟩
  let a : X := Classical.arbitrary X
  obtain ⟨e⟩ := two (g a)
  let v := (e 0).val
  have hv : p v = g a := (e 0).property
  obtain ⟨k,⟨_,hk⟩,_⟩ := hc.existsUnique_continuousMap_lifts g a v hv
  let S : DoubleCoverStep L := {
    neighborhood := N, openNeighborhood := op, contains := inN, space := E, hausdorff := te,
    connected := ce, cover := p, covering := hc, twoSheets := two, lift := k,
    commutes := fun x => congrArg Subtype.val (congrFun hk x) }
  obtain ⟨σ,_,hσ⟩ := terminal S ok
  have pinj := injective_cover_of_section_on_retract p hc (ContinuousMap.inclusion inN) r retract σ
    (fun b => Subtype.ext (hσ b))
  have ee := pinj ((show p (e 0).val = g a from (e 0).property).trans
    (show p (e 1).val = g a from (e 1).property).symm)
  exact (by decide : (0 : Fin 2) ≠ 1) (e.injective (Subtype.ext ee))

/-- The version for compact embedded faces with convex physical images. -/
abbrev terminal_disk_tower {ι : Type*} [Fintype ι] [CompactSpace X]
    (F : ConvexFaceCover ι f) := terminal_disk_tower_of_rigid F.toRigid

abbrev terminal_no_double_cover {ι : Type*} [Fintype ι] [CompactSpace X]
    [SimplyConnectedSpace X] [LocallyPathConnectedSpace X]
    (F : ConvexFaceCover ι f) := terminal_no_double_cover_of_rigid F.toRigid

/-- The actual flat square of a finite spanning disk has all the local and
global connectedness hypotheses required to lift it through any covering. -/
theorem flat_square_tower_of_rigid {K : Geometry.SimplicialComplex ℝ R3} (fin : K.faces.Finite)
    (space : K.space = flatSquare 2) (g : C(R3,R3))
    (F : RigidFaceCover K.faces (g.restrict K.space))
    {U : Set R3} (hU : IsOpen U) (hu : range (g.restrict K.space) ⊆ U)
    (allowed : (L : LiftedDisk (g.restrict K.space)) → Set L.ambient → Prop) :
    ∃ L : LiftedDisk (g.restrict K.space),
      Relation.ReflTransGen (DiskTowerStep allowed) (LiftedDisk.inOpen hU hu) L ∧
      ∀ (N : Set L.ambient) (inN : range L.disk ⊆ N), IsOpen N → allowed L N →
        ∀ r : C(N,range L.disk), ((ContinuousMap.inclusion inN).comp r).Homotopic (.id N) →
        ∀ (E : TopCat.{0}) [T2Space E] [ConnectedSpace E] (p : C(E,N)), IsCoveringMap p →
          ¬ ∀ b : N, Nonempty (Fin 2 ≃ ↥(p ⁻¹' {b})) := by
  let := fin.fintype
  let := isCompact_iff_compactSpace.mp (space.symm ▸ compact_flatSquare 2)
  have conv : Convex ℝ K.space := by
    rw [space]
    intro x hx y hy a b ha hb hab
    have hr := convex_closedBall (0 : Submission.Obl.Piccirillo__fillModelSolidTorusBoundary.Plane) 2
      (mem_closedBall_zero_iff.mpr hx.1) (mem_closedBall_zero_iff.mpr hy.1) ha hb hab
    refine ⟨mem_closedBall_zero_iff.mp hr,?_⟩
    change a * x 2 + b * y 2 = 0
    simp [hx.2,hy.2]
  have ne : K.space.Nonempty := by
    rw [space]
    refine ⟨0, ?_, rfl⟩
    change ‖(0 : Submission.Obl.Piccirillo__fillModelSolidTorusBoundary.Plane)‖ ≤ 2
    norm_num
  let := conv.contractibleSpace ne
  let := conv.locallyPathConnectedSpace
  exact terminal_no_double_cover_of_rigid F (LiftedDisk.inOpen hU hu) allowed

/-- Tower ascent for a facewise nondegenerate disk. -/
theorem flat_square_disk_tower {K : Geometry.SimplicialComplex ℝ R3} (fin : K.faces.Finite)
    (space : K.space = flatSquare 2) (g : C(R3,R3))
    (faces : ∀ s ∈ K.faces, ∃ L : R3 →ᵃ[ℝ] R3, EqOn g L (convexHull ℝ (s : Set R3)) ∧
      InjOn g (convexHull ℝ (s : Set R3)))
    {U : Set R3} (hU : IsOpen U) (hu : range (g.restrict K.space) ⊆ U)
    (allowed : (L : LiftedDisk (g.restrict K.space)) → Set L.ambient → Prop) :
    ∃ L : LiftedDisk (g.restrict K.space),
      Relation.ReflTransGen (DiskTowerStep allowed) (LiftedDisk.inOpen hU hu) L ∧
      ∀ (N : Set L.ambient) (inN : range L.disk ⊆ N), IsOpen N → allowed L N →
        ∀ r : C(N,range L.disk), ((ContinuousMap.inclusion inN).comp r).Homotopic (.id N) →
        ∀ (E : TopCat.{0}) [T2Space E] [ConnectedSpace E] (p : C(E,N)), IsCoveringMap p →
          ¬ ∀ b : N, Nonempty (Fin 2 ≃ ↥(p ⁻¹' {b})) :=
  flat_square_tower_of_rigid fin space g (convexCoverOfNondegenerate g faces).toRigid hU hu allowed

end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression
