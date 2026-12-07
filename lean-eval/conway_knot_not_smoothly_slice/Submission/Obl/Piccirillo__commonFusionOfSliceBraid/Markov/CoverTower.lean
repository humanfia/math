import Submission.Obl.Piccirillo__commonFusionOfSliceBraid.Markov.MarkedTriangulation

/-! A finite covering tower for the affine pieces of a singular disk. -/

noncomputable section
namespace Submission.Obl.Piccirillo__commonFusionOfSliceBraid.PolygonClocks.DiskTower

open Set Function Topology Geometry LeanEval.KnotTheory

-- Adapted from this tree, o014/x0043,
-- Piccirillo__vertexMovesOfTopEquivalence/LiftedFaces.lean.
/-- Coincidence on a pair of source pieces propagates between any two lifts
of the same physical disk. The source pieces may themselves have collapsed. -/
structure RigidFaceCover {X : Type*} [TopologicalSpace X] (ι : Type*) (f : C(X,R3)) where
  sheet : ι → Set X
  covers : ∀ x, ∃ i, x ∈ sheet i
  overlap_rigid : ∀ {Y : Type} [TopologicalSpace Y] [T2Space Y] (q : Y → R3),
    IsLocallyInjective q → ∀ (g : C(X,Y)), (∀ x, q (g x) = f x) → ∀ i j,
    (∃ a ∈ sheet i, ∃ b ∈ sheet j, g a = g b) →
    ∀ a ∈ sheet i, ∀ b ∈ sheet j, f a = f b → g a = g b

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

-- Adapted from this tree, o014/x0043,
-- Piccirillo__vertexMovesOfTopEquivalence/AffineDiskTower.lean.
section AffineCover
variable (K : SimplicialComplex ℝ R3)

private def sourceSegment {s : Finset R3} (hs : s ∈ K.faces) (p q : K.space)
    (hp : p.val ∈ convexHull ℝ (s : Set R3)) (hq : q.val ∈ convexHull ℝ (s : Set R3)) :
    C(unitInterval,K.space) where
  toFun t := ⟨AffineMap.lineMap p.val q.val (t:ℝ), K.convexHull_subset_space hs
    ((convex_convexHull ℝ _).lineMap_mem hp hq t.property)⟩
  continuous_toFun := Continuous.subtype_mk
    ((AffineMap.lineMap (k := ℝ) p.val q.val).continuous_of_finiteDimensional.comp continuous_subtype_val) _

private theorem image_sourceSegment {s : Finset R3} (hs : s ∈ K.faces) (p q : K.space)
    (hp : p.val ∈ convexHull ℝ (s : Set R3)) (hq : q.val ∈ convexHull ℝ (s : Set R3))
    (f : C(R3,R3)) (A : R3 →ᵃ[ℝ] R3) (aff : EqOn f A (convexHull ℝ (s : Set R3)))
    (t : unitInterval) : f (sourceSegment K hs p q hp hq t).val =
      AffineMap.lineMap (f p.val) (f q.val) (t:ℝ) := by
  change f (AffineMap.lineMap p.val q.val (t:ℝ)) = _
  rw [aff ((convex_convexHull ℝ _).lineMap_mem hp hq t.property), aff hp, aff hq,
    AffineMap.apply_lineMap]

/-- Two coincidences of affine sheets are joined by simultaneous straight
segments on which the images agree. Uniqueness of lifting propagates equality
along this interval with no rank condition on either affine formula. -/
def rigidCoverOfAffine (f : C(R3,R3))
    (forms : ∀ s ∈ K.faces, ∃ A : R3 →ᵃ[ℝ] R3, EqOn f A (convexHull ℝ (s : Set R3))) :
    RigidFaceCover K.faces (f.restrict K.space) where
  sheet s := Subtype.val ⁻¹' convexHull ℝ (s.val : Set R3)
  covers x := by
    obtain ⟨s,hs,hx⟩ := K.mem_space_iff.mp x.property
    exact ⟨⟨s,hs⟩,hx⟩
  overlap_rigid := by
    intro Y _ _ q loc g lift i j met a ha b hb endEq
    obtain ⟨p,hp,r,hr,startEq⟩ := met
    let left := sourceSegment K i.property p a hp ha
    let right := sourceSegment K j.property r b hr hb
    obtain ⟨A,hA⟩ := forms _ i.property
    obtain ⟨B,hB⟩ := forms _ j.property
    have pEq : f p.val = f r.val := (lift p).symm.trans ((congrArg q startEq).trans (lift r))
    have same : q ∘ ⇑(g.comp left) = q ∘ ⇑(g.comp right) := by
      funext t
      change q (g (left t)) = q (g (right t))
      rw [lift, lift]
      change f (left t).val = f (right t).val
      rw [image_sourceSegment K _ _ _ _ _ _ A hA, image_sourceSegment K _ _ _ _ _ _ B hB,
        pEq, show f a.val = f b.val from endEq]
    have l0 : left 0 = p := Subtype.ext (by simp [left,sourceSegment])
    have r0 : right 0 = r := Subtype.ext (by simp [right,sourceSegment])
    have l1 : left 1 = a := Subtype.ext (by simp [left,sourceSegment])
    have r1 : right 1 = b := Subtype.ext (by simp [right,sourceSegment])
    have all := (T2Space.isSeparatedMap q).eq_of_comp_eq loc (g.comp left).continuous
      (g.comp right).continuous same 0 (show g (left 0) = g (right 0) by rw [l0, r0, startEq])
    exact (congrArg g l1.symm).trans ((congrFun all 1).trans (congrArg g r1))
end AffineCover

-- Adapted from this tree, o014/x0043,
-- Piccirillo__vertexMovesOfTopEquivalence/DiskTower.lean. We retain both
-- sheets even for a disconnected cover so the terminal conclusion is a
-- section of every double cover.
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

/-- One step consists of restricting to a neighborhood, passing to a two-sheeted
cover, and lifting the disk. -/
structure DoubleCoverStep (L : LiftedDisk f) where
  neighborhood : Set L.ambient
  openNeighborhood : IsOpen neighborhood
  contains : range L.disk ⊆ neighborhood
  space : TopCat.{0}
  hausdorff : T2Space space
  cover : C(space,neighborhood)
  covering : IsCoveringMap cover
  twoSheets : ∀ b : neighborhood, Nat.card (cover ⁻¹' {b}) = 2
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

/-- A finite sequence of double covers. The neighborhood
condition can impose whatever geometric restrictions are needed for descent. -/
def DiskTowerStep (allowed : (L : LiftedDisk f) → Set L.ambient → Prop) (L L' : LiftedDisk f) :
    Prop := ∃ S : DoubleCoverStep L, allowed L S.neighborhood ∧ S.next = L'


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

private theorem cover_hausdorff {W Z : Type*} [TopologicalSpace W] [TopologicalSpace Z]
    [T2Space Z] {π : W → Z} (cov : IsCoveringMap π) : T2Space W := by
  refine ⟨fun x y ne => ?_⟩
  by_cases same : π x = π y
  · exact cov.isSeparatedMap _ _ same ne
  · obtain ⟨U,V,ou,ov,hx,hy,disj⟩ := t2_separation same
    exact ⟨π ⁻¹' U,π ⁻¹' V,ou.preimage cov.continuous,ov.preimage cov.continuous,hx,hy,disj.preimage _⟩

/-- At a finite stage every double cover of an admissible neighborhood
homotopy equivalent to the lifted disk image admits a continuous section. -/
theorem terminal_sections {ι : Type*} [Fintype ι] [CompactSpace X]
    [SimplyConnectedSpace X] [LocallyPathConnectedSpace X] (F : RigidFaceCover ι f)
    (initial : LiftedDisk f) (allowed : (L : LiftedDisk f) → Set L.ambient → Prop) :
    ∃ L : LiftedDisk f, Relation.ReflTransGen (DiskTowerStep allowed) initial L ∧
      ∀ (N : Set L.ambient) (_inN : range L.disk ⊆ N), IsOpen N → allowed L N →
        ∀ (e : ContinuousMap.HomotopyEquiv (range L.disk) N), (∀ x, (e x).val = x.val) →
        ∀ (W : Type) [TopologicalSpace W] (π : W → N), IsCoveringMap π →
          (∀ b, Nat.card (π ⁻¹' {b}) = 2) → ∃ s : N → W, Continuous s ∧ ∀ b, π (s b) = b := by
  classical
  obtain ⟨L,reach,minimal⟩ := terminal_disk_tower_of_rigid F initial allowed
  refine ⟨L,reach,?_⟩
  let := L.hausdorff
  intro N inN op ok e same W _ π cov degree
  let p : C(W,N) := ⟨π,cov.continuous⟩
  let b : C(X,N) := ⟨fun x => ⟨L.disk x,inN (mem_range_self x)⟩,L.disk.continuous.subtype_mk _⟩
  let a := Classical.arbitrary X
  obtain ⟨v⟩ := (Nat.card_pos_iff.mp (show 0 < Nat.card (π ⁻¹' {b a}) from (degree _).symm ▸ by decide)).1
  obtain ⟨k,⟨_,hk⟩,_⟩ := cov.existsUnique_continuousMap_lifts b a v.val v.property
  let S : DoubleCoverStep L := {
    neighborhood := N, openNeighborhood := op, contains := inN,
    space := TopCat.of W, hausdorff := cover_hausdorff cov, cover := p,
    covering := cov, twoSheets := degree, lift := k,
    commutes := fun x => congrArg Subtype.val (congrFun hk x) }
  obtain ⟨σ,_,hσ⟩ := minimal S ok
  obtain ⟨H⟩ := e.right_inv
  let j : C(N,W) := σ.comp e.invFun
  have start (x : N) : H.toContinuousMap (0,x) = π (j x) :=
    (H.apply_zero x).trans (Subtype.ext ((same _).trans (hσ _).symm))
  let G := cov.liftHomotopy H.toContinuousMap j start
  exact ⟨fun x => G (1,x),G.continuous.comp (continuous_const.prodMk continuous_id),
    fun x => (congrFun (cov.liftHomotopy_lifts H.toContinuousMap j start) (1,x)).trans (H.apply_one x)⟩

end Submission.Obl.Piccirillo__commonFusionOfSliceBraid.PolygonClocks.DiskTower
