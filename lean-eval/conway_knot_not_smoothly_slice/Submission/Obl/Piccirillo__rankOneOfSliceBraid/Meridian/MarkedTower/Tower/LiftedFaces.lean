-- Adapted from this LOT tree, o156/dad7e10, Submission/Obl/Piccirillo__plDiskSpanningTetrahedronMeridian/MarkedTower/Tower/LiftedFaces.lean.
-- Adapted from o150/x0392 at 715ed45, Tower/LiftedFaces.lean.
-- Adapted from this LOT tree, o014/x0043 at f1bea47, Submission/Obl/Piccirillo__vertexMovesOfTopEquivalence/LiftedFaces.lean.
import Mathlib
import ChallengeDeps

/-! Tracking intersections of a finite polyhedral disk through coverings and
restrictions to open neighborhoods. Two lifted faces either agree along their
entire original overlap or have disjoint images. -/

noncomputable section
namespace Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.Tower

open Set Function Topology Geometry LeanEval.KnotTheory

/-- Compact sheets on which the map embeds, with convex images. -/
structure ConvexFaceCover {X : Type*} [TopologicalSpace X] (ι : Type*) (f : C(X,R3)) where
  sheet : ι → Set X
  covers : ∀ x, ∃ i, x ∈ sheet i
  compact : ∀ i, IsCompact (sheet i)
  inj : ∀ i, InjOn f (sheet i)
  convex : ∀ i, Convex ℝ (f '' sheet i)

namespace ConvexFaceCover

variable {X ι : Type*} [TopologicalSpace X] {f : C(X,R3)} (F : ConvexFaceCover ι f)

private def param (i : ι) : F.sheet i ≃ₜ f '' F.sheet i := by
  let := (isCompact_iff_compactSpace).mp (F.compact i)
  exact Continuous.homeoOfEquivCompactToT2 (f := Equiv.Set.imageOfInjOn f (F.sheet i) (F.inj i))
    ((f.continuous.comp continuous_subtype_val).subtype_mk _)

private def read (i : ι) : C(f '' F.sheet i, X) :=
  ⟨fun y => ((F.param i).symm y).val, continuous_subtype_val.comp (F.param i).symm.continuous⟩

private theorem read_maps (i : ι) (y : f '' F.sheet i) : f (F.read i y) = y.val :=
  congrArg (fun z : f '' F.sheet i => z.val) ((F.param i).apply_symm_apply y)

private theorem read_at (i : ι) {x : X} (hx : x ∈ F.sheet i) :
    F.read i ⟨f x,mem_image_of_mem f hx⟩ = x :=
  congrArg (fun z : F.sheet i => z.val) ((F.param i).symm_apply_apply ⟨x,hx⟩)

/-- One coincident point determines the entire coincidence locus on an ordered
pair of faces for lifts through a locally injective map. -/
theorem overlap_rigid {Y : Type*} [TopologicalSpace Y] [T2Space Y]
    (q : Y → R3) (hq : IsLocallyInjective q) (g : C(X,Y)) (lift : ∀ x, q (g x) = f x)
    (i j : ι) (met : ∃ a ∈ F.sheet i, ∃ b ∈ F.sheet j, g a = g b) :
    ∀ a ∈ F.sheet i, ∀ b ∈ F.sheet j, f a = f b → g a = g b := by
  let V := (f '' F.sheet i) ∩ (f '' F.sheet j)
  let := isPreconnected_iff_preconnectedSpace.mp ((F.convex i).inter (F.convex j)).isPreconnected
  let u : C(V,X) := (F.read i).comp (ContinuousMap.inclusion inter_subset_left)
  let v : C(V,X) := (F.read j).comp (ContinuousMap.inclusion inter_subset_right)
  have fu (x : V) : f (u x) = x.val := F.read_maps i ⟨x.val,x.property.1⟩
  have fv (x : V) : f (v x) = x.val := F.read_maps j ⟨x.val,x.property.2⟩
  have same : q ∘ ⇑(g.comp u) = q ∘ ⇑(g.comp v) := funext fun x =>
    (lift (u x)).trans ((fu x).trans ((fv x).symm.trans (lift (v x)).symm))
  have mark {a b : X} (ha : a ∈ F.sheet i) (hb : b ∈ F.sheet j) (he : f a = f b) :
      ∃ x : V, u x = a ∧ v x = b := by
    let x : V := ⟨f a,mem_image_of_mem f ha,he.symm ▸ mem_image_of_mem f hb⟩
    refine ⟨x,F.read_at i ha,?_⟩
    exact (F.inj j) (((F.param j).symm ⟨x.val,x.property.2⟩).property) hb ((fv x).trans he)
  obtain ⟨a,ha,b,hb,hab⟩ := met
  obtain ⟨x,xa,xb⟩ := mark ha hb ((lift a).symm.trans ((congrArg q hab).trans (lift b)))
  have eq := (T2Space.isSeparatedMap q).eq_of_comp_eq hq (g.comp u).continuous (g.comp v).continuous
    same x (show g (u x) = g (v x) by rw [xa,xb,hab])
  intro a ha b hb he
  obtain ⟨x,xa,xb⟩ := mark ha hb he
  exact (congrArg g xa.symm).trans ((congrFun eq x).trans (congrArg g xb))

end ConvexFaceCover

/-- Coincidence on a pair of source pieces propagates between any two lifts
of the same physical disk. The source pieces may themselves have collapsed. -/
structure RigidFaceCover {X : Type*} [TopologicalSpace X] (ι : Type*) (f : C(X,R3)) where
  sheet : ι → Set X
  covers : ∀ x, ∃ i, x ∈ sheet i
  overlap_rigid : ∀ {Y : Type} [TopologicalSpace Y] [T2Space Y] (q : Y → R3),
    IsLocallyInjective q → ∀ (g : C(X,Y)), (∀ x, q (g x) = f x) → ∀ i j,
    (∃ a ∈ sheet i, ∃ b ∈ sheet j, g a = g b) →
    ∀ a ∈ sheet i, ∀ b ∈ sheet j, f a = f b → g a = g b

def ConvexFaceCover.toRigid {X ι : Type*} [TopologicalSpace X] {f : C(X,R3)}
    (F : ConvexFaceCover ι f) : RigidFaceCover ι f :=
  ⟨F.sheet, F.covers, F.overlap_rigid⟩

namespace RigidFaceCover
variable {X ι : Type*} [TopologicalSpace X] {f : C(X,R3)} (F : RigidFaceCover ι f)

/-- An ordered pair is counted precisely when the two lifted faces meet. -/
def intersections [Fintype ι] {Y : Type*} (g : X → Y) : Finset (ι × ι) := by
  classical
  exact Finset.univ.filter fun p => ∃ a ∈ F.sheet p.1, ∃ b ∈ F.sheet p.2, g a = g b

theorem mem_intersections [Fintype ι] {Y : Type*} (g : X → Y) (i j : ι) :
    (i,j) ∈ F.intersections g ↔ ∃ a ∈ F.sheet i, ∃ b ∈ F.sheet j, g a = g b := by
  classical simp [intersections]

theorem intersections_mono [Fintype ι] {Y Z : Type*} {g : X → Y} {k : X → Z}
    (p : Z → Y) (lift : ∀ x, p (k x) = g x) : F.intersections k ⊆ F.intersections g := by
  rintro ⟨i,j⟩ hh
  obtain ⟨a,ha,b,hb,he⟩ := (F.mem_intersections k i j).mp hh
  exact (F.mem_intersections g i j).mpr ⟨a,ha,b,hb,(lift a).symm.trans ((congrArg p he).trans (lift b))⟩

/-- If going up one level preserves the number of face pairs that meet, the
image below has a continuous section into the next level. -/
theorem section_of_intersection_count [Fintype ι] [CompactSpace X]
    {Y Z : Type} [TopologicalSpace Y] [T2Space Y] [TopologicalSpace Z] [T2Space Z]
    (g : C(X,Y)) (k : C(X,Z)) (p : Z → Y) (q : Y → R3)
    (hloc : IsLocallyInjective (q ∘ p)) (hg : ∀ x, q (g x) = f x) (hk : ∀ x, p (k x) = g x)
    (hcount : (F.intersections g).card ≤ (F.intersections k).card) :
    ∃ s : C(range g,Z), (∀ x, s ⟨g x,mem_range_self x⟩ = k x) ∧
      ∀ y, p (s y) = y.val := by
  have sub := F.intersections_mono p hk
  have eq : F.intersections k = F.intersections g := Finset.eq_of_subset_of_card_le sub hcount
  have fibers {a b : X} (hh : g a = g b) : k a = k b := by
    obtain ⟨i,hi⟩ := F.covers a
    obtain ⟨j,hj⟩ := F.covers b
    have meet := (F.mem_intersections g i j).mpr ⟨a,hi,b,hj,hh⟩
    rw [← eq] at meet
    apply F.overlap_rigid (q ∘ p) hloc k (fun x => (congrArg q (hk x)).trans (hg x)) i j
      ((F.mem_intersections k i j).mp meet) a hi b hj
    exact (hg a).symm.trans ((congrArg q hh).trans (hg b))
  let π : C(X,range g) := ⟨fun x => ⟨g x,mem_range_self x⟩,g.continuous.subtype_mk _⟩
  let choose (y : range g) := y.property.choose
  have chosen (y : range g) : g (choose y) = y.val := y.property.choose_spec
  let s (y : range g) := k (choose y)
  have factors (x : X) : s (π x) = k x := fibers (chosen (π x))
  have onto : Surjective π := fun y => ⟨choose y,Subtype.ext (chosen y)⟩
  have hq := π.continuous.isClosedMap.isQuotientMap π.continuous onto
  exact ⟨⟨s,hq.continuous_iff.mpr (k.continuous.congr (fun x => (factors x).symm))⟩,
    factors,fun y => (hk (choose y)).trans (chosen y)⟩

end RigidFaceCover

/-- The closed simplices of a nondegenerate polyhedral disk give a convex
face cover of its map to three-space. -/
def convexCoverOfNondegenerate {K : SimplicialComplex ℝ R3} (f : C(R3,R3))
    (hf : ∀ s ∈ K.faces, ∃ L : R3 →ᵃ[ℝ] R3, EqOn f L (convexHull ℝ (s : Set R3)) ∧
      InjOn f (convexHull ℝ (s : Set R3))) : ConvexFaceCover K.faces (f.restrict K.space) where
  sheet s := Subtype.val ⁻¹' convexHull ℝ (s.val : Set R3)
  covers x := by
    obtain ⟨s,hs,hx⟩ := K.mem_space_iff.mp x.property
    exact ⟨⟨s,hs⟩,hx⟩
  compact s := by
    rw [Subtype.isCompact_iff,image_preimage_eq_of_subset (by
      rw [Subtype.range_coe]; exact K.convexHull_subset_space s.property)]
    exact s.val.finite_toSet.isCompact_convexHull ℝ
  inj s := fun _ hx _ hy eq => Subtype.ext ((hf s.val s.property).choose_spec.2 hx hy eq)
  convex s := by
    obtain ⟨L,eq,_⟩ := hf s.val s.property
    have image : (f.restrict K.space) '' (Subtype.val ⁻¹' convexHull ℝ (s.val : Set R3)) =
        L '' convexHull ℝ (s.val : Set R3) := by
      ext y
      constructor
      · rintro ⟨x,hx,rfl⟩
        exact ⟨x.val,hx,(eq hx).symm⟩
      · rintro ⟨x,hx,rfl⟩
        exact ⟨⟨x,K.convexHull_subset_space s.property hx⟩,hx,eq hx⟩
    rw [image]
    exact (convex_convexHull ..).affine_image L

end Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.Tower
