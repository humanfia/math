import Submission.Port.RealIrreducible
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Topology.Subpath

-- v4.36 port: noncomputable section
noncomputable section


open Set Filter Function Topology

namespace Submission.Obl.symmetric_basin_polynomial_correspondence.Continuation

noncomputable section

abbrev PathClass {X : Type*} [TopologicalSpace X] (x y : X) :=
  Path.Homotopic.Quotient x y

private theorem pathClass_map_trans {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {a b c : X} (p : PathClass a b) (q : PathClass b c) (f : C(X, Y)) :
    (p.trans q).map f = (p.map f).trans (q.map f) := by
  induction p using Path.Homotopic.Quotient.ind with | mk p =>
  induction q using Path.Homotopic.Quotient.ind with | mk q =>
  exact congrArg Path.Homotopic.Quotient.mk (p.map_trans q f.continuous)

private theorem pathClass_map_refl {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (a : X) (f : C(X, Y)) :
    (Path.Homotopic.Quotient.refl a).map f = Path.Homotopic.Quotient.refl (f a) := by
  rfl

/-- A simply connected open set, used to trivialize the path cover. -/
structure PathCoverDomain (X : Type*) [TopologicalSpace X] where
  carrier : Set X
  isOpen : IsOpen carrier
  simplyConnected : SimplyConnectedSpace carrier

scoped instance {X : Type*} [TopologicalSpace X] (U : PathCoverDomain X) :
    SimplyConnectedSpace U.carrier := U.simplyConnected

def PathCoverDomain.path {X : Type*} [TopologicalSpace X]
    (U : PathCoverDomain X) (a b : U.carrier) : PathClass (a : X) (b : X) :=
  (Path.Homotopic.Quotient.mk (PathConnectedSpace.somePath a b)).map
    ⟨Subtype.val, continuous_subtype_val⟩

theorem PathCoverDomain.path_self {X : Type*} [TopologicalSpace X]
    (U : PathCoverDomain X) (a : U.carrier) :
    U.path a a = Path.Homotopic.Quotient.refl (a : X) := by
  have he : Path.Homotopic.Quotient.mk (PathConnectedSpace.somePath a a) =
      Path.Homotopic.Quotient.refl a := Subsingleton.elim _ _
  rw [path, he, pathClass_map_refl]
  rfl

theorem PathCoverDomain.path_trans {X : Type*} [TopologicalSpace X]
    (U : PathCoverDomain X) (a b c : U.carrier) :
    (U.path a b).trans (U.path b c) = U.path a c := by
  unfold path
  rw [← pathClass_map_trans]
  congr 1
  exact Subsingleton.elim _ _

theorem PathCoverDomain.path_eq_of_range {X : Type*} [TopologicalSpace X]
    (U : PathCoverDomain X) {a b : U.carrier} (p : Path (a : X) (b : X))
    (hp : ∀ t, p t ∈ U.carrier) : U.path a b = Path.Homotopic.Quotient.mk p := by
  let q : Path a b :=
    { toFun := fun t => ⟨p t, hp t⟩
      continuous_toFun := p.continuous.subtype_mk hp
      source' := Subtype.ext p.source
      target' := Subtype.ext p.target }
  have he : Path.Homotopic.Quotient.mk (PathConnectedSpace.somePath a b) =
      Path.Homotopic.Quotient.mk q := Subsingleton.elim _ _
  rw [path, he, ← Path.Homotopic.Quotient.mk_map]
  congr 1

/-- Points of the based path cover are homotopy classes with a variable endpoint. -/
def PathCover {X : Type*} [TopologicalSpace X] (a : X) := Σ x : X, PathClass a x

def PathCover.proj {X : Type*} [TopologicalSpace X] {a : X} (p : PathCover a) : X := p.1

def PathCover.base {X : Type*} [TopologicalSpace X] (a : X) : PathCover a :=
  ⟨a, Path.Homotopic.Quotient.refl a⟩

/-- A sheet over a simply connected open set, specified by one lifted point. -/
structure PathCoverChart {X : Type*} [TopologicalSpace X] (a : X) where
  domain : PathCoverDomain X
  center : domain.carrier
  path : PathClass a (center : X)

def PathCoverChart.insert {X : Type*} [TopologicalSpace X] {a : X}
    (C : PathCoverChart a) (x : C.domain.carrier) : PathCover a :=
  ⟨x, C.path.trans (C.domain.path C.center x)⟩

theorem PathCoverChart.proj_insert {X : Type*} [TopologicalSpace X] {a : X}
    (C : PathCoverChart a) (x : C.domain.carrier) : (C.insert x).proj = x := rfl

theorem PathCoverChart.insert_injective {X : Type*} [TopologicalSpace X] {a : X}
    (C : PathCoverChart a) : Injective C.insert := by
  intro x y h
  exact Subtype.ext (congrArg PathCover.proj h)

theorem PathCoverChart.insert_transport {X : Type*} [TopologicalSpace X] {a : X}
    (C : PathCoverChart a) {x y : C.domain.carrier} (p : Path (x : X) (y : X))
    (hp : ∀ t, p t ∈ C.domain.carrier) :
    (C.insert y).2 = (C.insert x).2.trans (Path.Homotopic.Quotient.mk p) := by
  change C.path.trans (C.domain.path C.center y) =
    (C.path.trans (C.domain.path C.center x)).trans (Path.Homotopic.Quotient.mk p)
  rw [Path.Homotopic.Quotient.trans_assoc,
    ← C.domain.path_eq_of_range p hp, C.domain.path_trans]

/-- Sheets agreeing at one point agree throughout a path-connected overlap. -/
theorem PathCoverChart.eq_on_overlap {X : Type*} [TopologicalSpace X] {a : X}
    (C D : PathCoverChart a) {W : Set X} (hW : IsPathConnected W)
    (hWC : W ⊆ C.domain.carrier) (hWD : W ⊆ D.domain.carrier)
    {x : X} (hx : x ∈ W)
    (he : C.insert ⟨x, hWC hx⟩ = D.insert ⟨x, hWD hx⟩) :
    ∀ y (hy : y ∈ W), C.insert ⟨y, hWC hy⟩ = D.insert ⟨y, hWD hy⟩ := by
  intro y hy
  obtain ⟨p, hp⟩ := hW.joinedIn x hx y hy
  have he' : (C.insert ⟨x, hWC hx⟩).2 = (D.insert ⟨x, hWD hx⟩).2 := by
    exact eq_of_heq (Sigma.mk.inj he).2
  apply @Sigma.ext X (fun t => PathClass a t)
    (C.insert ⟨y, hWC hy⟩) (D.insert ⟨y, hWD hy⟩) rfl
  apply heq_of_eq
  rw [C.insert_transport (x := ⟨x, hWC hx⟩) (y := ⟨y, hWC hy⟩) p (fun t => hWC (hp t)),
    D.insert_transport (x := ⟨x, hWD hx⟩) (y := ⟨y, hWD hy⟩) p (fun t => hWD (hp t)), he']
  rfl

def PathCover.fromCharts {X : Type*} [TopologicalSpace X] (a : X)
    (q : Σ C : PathCoverChart a, C.domain.carrier) : PathCover a := q.1.insert q.2

scoped instance instPathCoverTopology {X : Type*} [TopologicalSpace X] (a : X) :
    TopologicalSpace (PathCover a) :=
  TopologicalSpace.coinduced (PathCover.fromCharts a) inferInstance

theorem PathCoverChart.continuous_insert {X : Type*} [TopologicalSpace X] {a : X}
    (C : PathCoverChart a) : Continuous C.insert := by
  have hc : Continuous (PathCover.fromCharts a) := continuous_coinduced_rng
  exact hc.comp (continuous_sigmaMk (i := C))

theorem PathCover.continuous_proj {X : Type*} [TopologicalSpace X] (a : X) :
    Continuous (PathCover.proj : PathCover a → X) := by
  apply continuous_coinduced_dom.mpr
  apply continuous_sigma
  intro C
  exact continuous_subtype_val

/-- Local path connectedness makes every sheet insertion an open map. -/
theorem PathCoverChart.isOpenMap_insert {X : Type*} [TopologicalSpace X]
    [LocallyPathConnectedSpace X] {a : X} (C : PathCoverChart a) : IsOpenMap C.insert := by
  intro W hW
  apply isOpen_coinduced.mpr
  apply isOpen_sigma_iff.mpr
  intro D
  rw [isOpen_iff_mem_nhds]
  intro y hy
  obtain ⟨x, hx, he⟩ := hy
  change C.insert x = D.insert y at he
  obtain ⟨O, hOo, hOW⟩ := isOpen_induced_iff.mp hW
  have hxy : (x : X) = (y : X) := congrArg PathCover.proj he
  have hxO : (x : X) ∈ O := by
    rw [← hOW] at hx
    exact hx
  have hyC : (y : X) ∈ C.domain.carrier := hxy ▸ x.property
  have hyO : (y : X) ∈ O := hxy ▸ hxO
  obtain ⟨B, ⟨hBo, hyB, hBc⟩, hB⟩ := (isOpen_isPathConnected_basis (y : X)).mem_iff.mp
    ((D.domain.isOpen.inter (C.domain.isOpen.inter hOo)).mem_nhds
      ⟨y.property, hyC, hyO⟩)
  have hBD : B ⊆ D.domain.carrier := fun t ht => (hB ht).1
  have hBC : B ⊆ C.domain.carrier := fun t ht => (hB ht).2.1
  have he' : D.insert ⟨(y : X), hBD hyB⟩ = C.insert ⟨(y : X), hBC hyB⟩ := by
    have hx' : x = ⟨(y : X), hBC hyB⟩ := Subtype.ext hxy
    simpa only [hx'] using he.symm
  have hloc := D.eq_on_overlap C hBc hBD hBC hyB he'
  have hsub : Tendsto (fun t : D.domain.carrier => (t : X)) (𝓝 y) (𝓝 (y : X)) :=
    continuous_subtype_val.continuousAt.tendsto
  filter_upwards [hsub.eventually (hBo.mem_nhds hyB)] with t ht
  refine ⟨⟨t, hBC ht⟩, ?_, (hloc t ht).symm⟩
  rw [← hOW]
  exact (hB ht).2.2

theorem PathCoverChart.isOpenEmbedding_insert {X : Type*} [TopologicalSpace X]
    [LocallyPathConnectedSpace X] {a : X} (C : PathCoverChart a) :
    IsOpenEmbedding C.insert :=
  .of_continuous_injective_isOpenMap C.continuous_insert C.insert_injective C.isOpenMap_insert

/-- A sheet is exactly parametrized by its base projection. -/
theorem PathCoverChart.proj_injOn {X : Type*} [TopologicalSpace X] {a : X}
    (C : PathCoverChart a) : InjOn PathCover.proj (range C.insert) := by
  rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩ he
  exact congrArg C.insert (Subtype.ext he)

theorem PathCoverChart.image_proj {X : Type*} [TopologicalSpace X] {a : X}
    (C : PathCoverChart a) : PathCover.proj '' range C.insert = C.domain.carrier := by
  ext x
  constructor
  · rintro ⟨_, ⟨t, rfl⟩, rfl⟩
    exact t.property
  · intro hx
    exact ⟨C.insert ⟨x, hx⟩, mem_range_self _, rfl⟩

abbrev PathCoverDomain.sheet {X : Type*} [TopologicalSpace X] {a : X}
    (U : PathCoverDomain X) (x : U.carrier) (p : PathClass a (x : X)) : PathCoverChart a :=
  ⟨U, x, p⟩

theorem PathCoverDomain.sheet_center {X : Type*} [TopologicalSpace X] {a : X}
    (U : PathCoverDomain X) (x : U.carrier) (p : PathClass a (x : X)) :
    (U.sheet x p).insert x = ⟨x, p⟩ := by
  change (⟨x, p.trans (U.path x x)⟩ : PathCover a) = ⟨x, p⟩
  rw [U.path_self, Path.Homotopic.Quotient.trans_refl]

theorem PathCoverDomain.sheets_disjoint {X : Type*} [TopologicalSpace X] {a : X}
    (U : PathCoverDomain X) (x : U.carrier) :
    Pairwise (Disjoint on (fun p : PathClass a (x : X) => range (U.sheet x p).insert)) := by
  intro p q hpq
  apply disjoint_left.mpr
  rintro z ⟨s, hs⟩ ⟨t, ht⟩
  have hst : s = t := Subtype.ext (congrArg PathCover.proj (hs.trans ht.symm))
  subst t
  have he : p.trans (U.path x s) = q.trans (U.path x s) := by
    exact eq_of_heq (Sigma.mk.inj (hs.trans ht.symm)).2
  have he' := congrArg (fun r : PathClass a (s : X) => r.trans (U.path s x)) he
  rw [Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.trans_assoc,
    U.path_trans, U.path_self, Path.Homotopic.Quotient.trans_refl,
    Path.Homotopic.Quotient.trans_refl] at he'
  exact hpq he'

theorem PathCoverDomain.sheets_cover {X : Type*} [TopologicalSpace X] {a : X}
    (U : PathCoverDomain X) (x : U.carrier) :
    (PathCover.proj : PathCover a → X) ⁻¹' U.carrier ⊆
      ⋃ p : PathClass a (x : X), range (U.sheet x p).insert := by
  rintro ⟨y, q⟩ hy
  let t : U.carrier := ⟨y, hy⟩
  refine mem_iUnion.mpr ⟨q.trans (U.path t x), t, ?_⟩
  change (⟨y, (q.trans (U.path t x)).trans (U.path x t)⟩ : PathCover a) = ⟨y, q⟩
  rw [Path.Homotopic.Quotient.trans_assoc, U.path_trans, U.path_self,
    Path.Homotopic.Quotient.trans_refl]

theorem PathCoverChart.isOpen_iff_projection {X : Type*} [TopologicalSpace X]
    [LocallyPathConnectedSpace X] {a : X} (C : PathCoverChart a)
    {W : Set X} (hW : W ⊆ C.domain.carrier) :
    IsOpen W ↔ IsOpen ((PathCover.proj : PathCover a → X) ⁻¹' W ∩ range C.insert) := by
  constructor
  · intro hWo
    exact (hWo.preimage (PathCover.continuous_proj a)).inter
      C.isOpenEmbedding_insert.isOpen_range
  · intro hWo
    have hpre : IsOpen ((Subtype.val : C.domain.carrier → X) ⁻¹' W) := by
      convert hWo.preimage C.continuous_insert using 1
      ext t
      simp only [mem_preimage, mem_inter_iff, C.proj_insert, mem_range_self, and_true]
    have ho := C.domain.isOpen.isOpenMap_subtype_val _ hpre
    have he : Subtype.val '' ((Subtype.val : C.domain.carrier → X) ⁻¹' W) = W := by
      ext x
      constructor
      · rintro ⟨t, ht, rfl⟩
        exact ht
      · intro hx
        exact ⟨⟨x, hW hx⟩, hx, rfl⟩
    rwa [he] at ho

/-- The path-cover projection is a covering map whenever simply connected
open neighborhoods cover a locally path-connected, path-connected base. -/
theorem PathCover.isCoveringMap {X : Type*} [TopologicalSpace X]
    [LocallyPathConnectedSpace X] [PathConnectedSpace X] (a : X)
    (hb : ∀ x : X, ∃ U : PathCoverDomain X, x ∈ U.carrier) :
    IsCoveringMap (PathCover.proj : PathCover a → X) := by
  classical
  letI : Nonempty (PathCover a) := ⟨PathCover.base a⟩
  intro x
  obtain ⟨U, hx⟩ := hb x
  let t : U.carrier := ⟨x, hx⟩
  letI : TopologicalSpace (PathClass a x) := ⊥
  letI : DiscreteTopology (PathClass a x) := ⟨rfl⟩
  letI : Nonempty (PathClass a x) := ⟨Path.Homotopic.Quotient.mk
    (PathConnectedSpace.somePath a x)⟩
  let e : Bundle.Trivialization (PathClass a x) (PathCover.proj : PathCover a → X) :=
    U.isOpen.trivializationDiscrete (fun p => range (U.sheet t p).insert) U.carrier
      (fun p _ hW => (U.sheet t p).isOpen_iff_projection hW)
      (fun p => (U.sheet t p).proj_injOn)
      (fun p y hy => ⟨(U.sheet t p).insert ⟨y, hy⟩, mem_range_self _, rfl⟩)
      (U.sheets_disjoint t) (U.sheets_cover t)
  exact (IsEvenlyCovered.of_trivialization (t := e) hx).to_isEvenlyCovered_preimage

theorem PathCover.proj_surjective {X : Type*} [TopologicalSpace X]
    [PathConnectedSpace X] (a : X) : Surjective (PathCover.proj : PathCover a → X) := by
  intro x
  exact ⟨⟨x, Path.Homotopic.Quotient.mk (PathConnectedSpace.somePath a x)⟩, rfl⟩

end

end Submission.Obl.symmetric_basin_polynomial_correspondence.Continuation
