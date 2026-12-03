-- Adapted from: here:o039
import Mathlib

/-!
# Changing an endpoint of a path space

Concatenating with a fixed path is a homotopy equivalence on path spaces.
This supplies the comparison between the different fibers of a mapping-path
projection, including the based-loop fiber used in its finite-type premise.
-/

namespace Submission.Lib.HS304MappingPathSections.Paths

open scoped unitInterval

noncomputable section

universe u
variable {Y : Type u} [TopologicalSpace Y] {a b c d : Y}

def leftConcat (p : Path a b) : C(Path b c, Path a c) :=
  ⟨fun q => p.trans q, by fun_prop⟩

def leftConcatHomotopy {p q : Path a b} (H : p.Homotopy q) :
    ContinuousMap.Homotopy (leftConcat (c := c) p) (leftConcat q) where
  toFun z := (H.eval z.1).trans z.2
  continuous_toFun := by
    have hH : Continuous (fun t : unitInterval => H.eval t) :=
      Path.continuous_uncurry_iff.mp H.continuous
    exact (hH.comp continuous_fst).path_trans continuous_snd
  map_zero_left q := by simp [leftConcat]
  map_one_left q := by simp [leftConcat]

def reparam (f : C(unitInterval, unitInterval)) (hf0 : f 0 = 0) (hf1 : f 1 = 1) :
    C(Path a b, Path a b) where
  toFun p := p.reparam f f.continuous hf0 hf1
  continuous_toFun := by
    apply Path.continuous_uncurry_iff.mp
    change Continuous (fun z : Path a b × unitInterval => z.1 (f z.2))
    fun_prop

def reparamHomotopy (f : C(unitInterval, unitInterval)) (hf0 : f 0 = 0) (hf1 : f 1 = 1) :
    ContinuousMap.Homotopy (ContinuousMap.id (Path a b)) (reparam f hf0 hf1) where
  toFun z := (Path.Homotopy.reparam z.2 f f.continuous hf0 hf1).eval z.1
  continuous_toFun := by
    apply Path.continuous_uncurry_iff.mp
    change Continuous (fun z : (unitInterval × Path a b) × unitInterval =>
      z.1.2 ⟨(unitInterval.symm z.1.1 : ℝ) * (z.2 : ℝ) + (z.1.1 : ℝ) * (f z.2 : ℝ), _⟩)
    fun_prop
  map_zero_left p := Path.Homotopy.eval_zero _
  map_one_left p := Path.Homotopy.eval_one _

def assocHomotopy (p : Path a b) (q : Path b c) :
    ContinuousMap.Homotopy (leftConcat (c := d) (p.trans q))
      ((leftConcat p).comp (leftConcat q)) := by
  let f : C(unitInterval, unitInterval) :=
    ⟨fun t => ⟨Path.Homotopy.transAssocReparamAux t,
      Path.Homotopy.transAssocReparamAux_mem_I t⟩, by fun_prop⟩
  have hf0 : f 0 = 0 := Subtype.ext Path.Homotopy.transAssocReparamAux_zero
  have hf1 : f 1 = 1 := Subtype.ext Path.Homotopy.transAssocReparamAux_one
  let H := (reparamHomotopy (a := a) (b := d) f hf0 hf1).compContinuousMap
    ((leftConcat p).comp (leftConcat q))
  apply H.symm.cast
  · apply ContinuousMap.ext
    intro r
    exact (Path.Homotopy.trans_assoc_reparam p q r).symm
  · rfl

def rightReflHomotopy :
    ContinuousMap.Homotopy (leftConcat (c := b) (Path.refl a))
      (ContinuousMap.id (Path a b)) where
  toFun z := (Path.Homotopy.reflTrans z.2).eval z.1
  continuous_toFun := by
    apply Path.continuous_uncurry_iff.mp
    change Continuous (fun z : (unitInterval × Path a b) × unitInterval =>
      (Path.Homotopy.reflTrans z.1.2) (z.1.1, z.2))
    unfold Path.Homotopy.reflTrans Path.Homotopy.transRefl
    dsimp [Path.Homotopy.pathCast, Path.Homotopy.cast, Path.Homotopy.symm₂,
      Path.Homotopy.symm, Path.Homotopy.reparam, Path.symm,
      ContinuousMap.HomotopyRel.cast, ContinuousMap.HomotopyRel.symm,
      ContinuousMap.Homotopy.cast, ContinuousMap.Homotopy.symm]
    change Continuous (fun z : (unitInterval × Path a b) × unitInterval =>
      z.1.2 (unitInterval.symm
        ⟨(1 - (unitInterval.symm z.1.1 : ℝ)) * (unitInterval.symm z.2 : ℝ) +
          (unitInterval.symm z.1.1 : ℝ) *
            Path.Homotopy.transReflReparamAux (unitInterval.symm z.2), _⟩))
    fun_prop
  map_zero_left p := Path.Homotopy.eval_zero _
  map_one_left p := Path.Homotopy.eval_one _

/-- A fixed initial path can be cancelled up to homotopy, continuously
in the remaining path. -/
def cancelHomotopy (p : Path a b) :
    ContinuousMap.Homotopy
      ((leftConcat (c := c) p).comp (leftConcat p.symm))
      (ContinuousMap.id (Path a c)) :=
  (assocHomotopy p p.symm).symm.trans
    ((leftConcatHomotopy (c := c) (Path.Homotopy.reflTransSymm p).symm).trans
      rightReflHomotopy)

/-- Path spaces with initial endpoints joined by a path are homotopy equivalent. -/
def equiv (p : Path a b) : ContinuousMap.HomotopyEquiv (Path b c) (Path a c) where
  toFun := leftConcat p
  invFun := leftConcat p.symm
  left_inv := by
    exact ⟨(cancelHomotopy (c := c) p.symm).cast (by simp) rfl⟩
  right_inv := ⟨cancelHomotopy p⟩

end

end Submission.Lib.HS304MappingPathSections.Paths

namespace Submission.Lib.HS304MappingPathSections.Paths

open CategoryTheory

noncomputable section

variable (R : Type) [CommRing R] (M : Type) [AddCommGroup M] [Module R M]

abbrev homologyFunctor (n : ℕ) : TopCat.{0} ⥤ ModuleCat.{0} R :=
  (AlgebraicTopology.singularHomologyFunctor.{0, 0, 1} (ModuleCat.{0} R) n).obj
    (ModuleCat.of R M)

theorem homologyMap_homotopic {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {f g : C(X, Y)} (h : f.Homotopic g) (n : ℕ) :
    (homologyFunctor R M n).map (TopCat.ofHom f) =
      (homologyFunctor R M n).map (TopCat.ofHom g) := by
  obtain ⟨H⟩ := h
  exact TopCat.Homotopy.congr_homologyMap_singularChainComplexFunctor
    (show TopCat.Homotopy (TopCat.ofHom f) (TopCat.ofHom g) from H) (ModuleCat.of R M) n

/-- A homotopy equivalence induces an isomorphism for the literal singular
homology functor, with any module of constant coefficients. -/
def homologyIsoOfEquiv {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (e : ContinuousMap.HomotopyEquiv X Y) (n : ℕ) :
    (homologyFunctor R M n).obj (TopCat.of X) ≅
      (homologyFunctor R M n).obj (TopCat.of Y) where
  hom := (homologyFunctor R M n).map (TopCat.ofHom e.toFun)
  inv := (homologyFunctor R M n).map (TopCat.ofHom e.invFun)
  hom_inv_id := by
    rw [← Functor.map_comp]
    change (homologyFunctor R M n).map (TopCat.ofHom (e.invFun.comp e.toFun)) = _
    rw [homologyMap_homotopic R M e.left_inv n]
    exact (homologyFunctor R M n).map_id _
  inv_hom_id := by
    rw [← Functor.map_comp]
    change (homologyFunctor R M n).map (TopCat.ofHom (e.toFun.comp e.invFun)) = _
    rw [homologyMap_homotopic R M e.right_inv n]
    exact (homologyFunctor R M n).map_id _

variable {Y : Type} [TopologicalSpace Y] {a b c : Y}

/-- Every path space between joined endpoints has the same homology as
the loop space at the terminal endpoint. -/
def homologyIso (p : Path a b) (n : ℕ) :
    (homologyFunctor R M n).obj (TopCat.of (Path b c)) ≅
      (homologyFunctor R M n).obj (TopCat.of (Path a c)) :=
  homologyIsoOfEquiv R M (equiv p) n

theorem homology_finite_of_path (p : Path a b) (n : ℕ)
    [Module.Finite R ((homologyFunctor R M n).obj (TopCat.of (Path b c)))] :
    Module.Finite R ((homologyFunctor R M n).obj (TopCat.of (Path a c))) :=
  Module.Finite.equiv (homologyIso R M p n).toLinearEquiv

/-- The basepoint equality in the frozen fiber theorem supplies all of its
actual fibers with finite homology from the based loop-space premise. -/
theorem mapping_path_fiber_homology_finite
    {X : Type} [TopologicalSpace X] [PathConnectedSpace X]
    (f : C(X, Y)) (x : X) (b : Y) (hx : f x = b)
    (hloop : ∀ n, Module.Finite R
      ((homologyFunctor R M n).obj (TopCat.of (Path b b)))) (z : X) (n : ℕ) :
    Module.Finite R ((homologyFunctor R M n).obj (TopCat.of (Path (f z) b))) := by
  subst b
  let : Module.Finite R
      ((homologyFunctor R M n).obj (TopCat.of (Path (f x) (f x)))) := hloop n
  exact homology_finite_of_path R M ((PathConnectedSpace.somePath z x).map f.continuous) n

end

end Submission.Lib.HS304MappingPathSections.Paths

/-!
# Sections of a mapping-path projection over a contractible base

A section over `f : D -> Y` is a family of paths from `f d` to a fixed
point. Exchanging the two coordinates identifies this with a path in the
function space. A contraction of `D` and the path-space endpoint comparison
then identify its homotopy type with one fiber.
-/

namespace Submission.Lib.HS304MappingPathSections

open scoped unitInterval

noncomputable section

variable {D Y Z : Type} [TopologicalSpace D] [TopologicalSpace Y] [TopologicalSpace Z]
variable [LocallyCompactSpace D]

abbrev Sections (f : C(D, Y)) (b : Y) :=
  {γ : C(D, C(unitInterval, Y)) // ∀ d, γ d 0 = f d ∧ γ d 1 = b}

/-- Exponential law for families of paths with the prescribed endpoints. -/
def sectionPathHomeomorph (f : C(D, Y)) (b : Y) :
    Sections f b ≃ₜ Path f (ContinuousMap.const D b) where
  toFun γ :=
    { toContinuousMap :=
        ⟨fun t => ⟨fun d => γ.val d t, by fun_prop⟩,
          ContinuousMap.continuous_of_continuous_uncurry _ (by
            change Continuous (fun z : unitInterval × D => γ.val z.2 z.1)
            fun_prop)⟩
      source' := ContinuousMap.ext (fun d => (γ.property d).1)
      target' := ContinuousMap.ext (fun d => (γ.property d).2) }
  invFun α :=
    ⟨⟨fun d => ⟨fun t => α t d, by fun_prop⟩,
      ContinuousMap.continuous_of_continuous_uncurry _ (by
        change Continuous (fun z : D × unitInterval => α z.2 z.1)
        fun_prop)⟩,
      fun d => ⟨congrArg (fun k : C(D, Y) => k d) α.source,
        congrArg (fun k : C(D, Y) => k d) α.target⟩⟩
  left_inv γ := by
    apply Subtype.ext
    apply ContinuousMap.ext
    intro d
    apply ContinuousMap.ext
    intro t
    rfl
  right_inv α := by
    apply Path.ext
    funext t
    apply ContinuousMap.ext
    intro d
    rfl
  continuous_toFun := by
    apply continuous_induced_rng.mpr
    apply ContinuousMap.continuous_of_continuous_uncurry
    apply ContinuousMap.continuous_of_continuous_uncurry
    change Continuous (fun z : (Sections f b × unitInterval) × D =>
      z.1.1.val z.2 z.1.2)
    fun_prop
  continuous_invFun := by
    apply Continuous.subtype_mk
    apply ContinuousMap.continuous_of_continuous_uncurry
    apply ContinuousMap.continuous_of_continuous_uncurry
    change Continuous (fun z : (Path f (ContinuousMap.const D b) × D) × unitInterval =>
      z.1.1 z.2 z.1.2)
    fun_prop

/-- Paths between constant maps are continuous families of paths. -/
def constantPathHomeomorph (a b : Y) :
    Path (ContinuousMap.const D a) (ContinuousMap.const D b) ≃ₜ C(D, Path a b) where
  toFun α :=
    ⟨fun d =>
      { toContinuousMap := ⟨fun t => α t d, by fun_prop⟩
        source' := congrArg (fun k : C(D, Y) => k d) α.source
        target' := congrArg (fun k : C(D, Y) => k d) α.target }, by
      apply Path.continuous_uncurry_iff.mp
      change Continuous (fun z : D × unitInterval => α z.2 z.1)
      fun_prop⟩
  invFun γ :=
    { toContinuousMap :=
        ⟨fun t => ⟨fun d => γ d t, by fun_prop⟩,
          ContinuousMap.continuous_of_continuous_uncurry _ (by
            change Continuous (fun z : unitInterval × D => γ z.2 z.1)
            fun_prop)⟩
      source' := ContinuousMap.ext (fun d => (γ d).source)
      target' := ContinuousMap.ext (fun d => (γ d).target) }
  left_inv α := by
    apply Path.ext
    funext t
    apply ContinuousMap.ext
    intro d
    rfl
  right_inv γ := by
    apply ContinuousMap.ext
    intro d
    apply Path.ext
    funext t
    rfl
  continuous_toFun := by
    apply ContinuousMap.continuous_of_continuous_uncurry
    apply Path.continuous_uncurry_iff.mp
    change Continuous (fun z :
      (Path (ContinuousMap.const D a) (ContinuousMap.const D b) × D) × unitInterval =>
      z.1.1 z.2 z.1.2)
    fun_prop
  continuous_invFun := by
    apply continuous_induced_rng.mpr
    apply ContinuousMap.continuous_of_continuous_uncurry
    apply ContinuousMap.continuous_of_continuous_uncurry
    change Continuous (fun z : (C(D, Path a b) × unitInterval) × D => z.1.1 z.2 z.1.2)
    fun_prop

/-- Evaluation on a contractible domain is a homotopy equivalence of
function spaces. -/
def mappingEquiv (d₀ : D)
    (H : ContinuousMap.Homotopy (ContinuousMap.id D) (ContinuousMap.const D d₀)) :
    ContinuousMap.HomotopyEquiv C(D, Z) Z where
  toFun := ⟨fun g => g d₀, by fun_prop⟩
  invFun := ContinuousMap.const'
  left_inv := by
    let K : ContinuousMap.Homotopy (ContinuousMap.id C(D, Z))
        ((ContinuousMap.const').comp ⟨fun g : C(D, Z) => g d₀, by fun_prop⟩) :=
      { toFun := fun z => ⟨fun d => z.2 (H (z.1, d)), by fun_prop⟩
        continuous_toFun := by
          apply ContinuousMap.continuous_of_continuous_uncurry
          change Continuous (fun z : (unitInterval × C(D, Z)) × D => z.1.2 (H (z.1.1, z.2)))
          fun_prop
        map_zero_left := fun g => ContinuousMap.ext (fun d => by simp)
        map_one_left := fun g => ContinuousMap.ext (fun d => by simp) }
    exact ⟨K.symm⟩
  right_inv := by
    have h : (⟨fun g : C(D, Z) => g d₀, by fun_prop⟩ : C(C(D, Z), Z)).comp
        ContinuousMap.const' = ContinuousMap.id Z := rfl
    rw [h]

/-- A contraction turns a map into a path from that map to the constant
map at its value at the contracting point. -/
def contractionPath (d₀ : D)
    (H : ContinuousMap.Homotopy (ContinuousMap.id D) (ContinuousMap.const D d₀))
    (f : C(D, Y)) : Path f (ContinuousMap.const D (f d₀)) where
  toContinuousMap :=
    ⟨fun t => ⟨fun d => f (H (t, d)), by fun_prop⟩,
      ContinuousMap.continuous_of_continuous_uncurry _ (by
        change Continuous (fun z : unitInterval × D => f (H z))
        fun_prop)⟩
  source' := ContinuousMap.ext (fun d => by simp)
  target' := ContinuousMap.ext (fun d => by simp)

/-- The section space of a pulled-back mapping-path projection over a
contractible, locally compact domain has the homotopy type of its fiber. -/
def sectionEquiv (d₀ : D)
    (H : ContinuousMap.Homotopy (ContinuousMap.id D) (ContinuousMap.const D d₀))
    (f : C(D, Y)) (b : Y) :
    ContinuousMap.HomotopyEquiv (Sections f b) (Path (f d₀) b) :=
  (sectionPathHomeomorph f b).toHomotopyEquiv.trans
    ((Paths.equiv (c := ContinuousMap.const D b) (contractionPath d₀ H f)).symm.trans
      ((constantPathHomeomorph (D := D) (f d₀) b).toHomotopyEquiv.trans
        (mappingEquiv d₀ H)))

/-- Evaluation at one point, expressed as the actual path in that fiber. -/
def evaluation (f : C(D, Y)) (b : Y) (d₀ : D) :
    C(Sections f b, Path (f d₀) b) where
  toFun γ := ⟨γ.val d₀, (γ.property d₀).1, (γ.property d₀).2⟩
  continuous_toFun := by
    apply continuous_induced_rng.mpr
    change Continuous (fun γ : Sections f b => γ.val d₀)
    fun_prop

theorem sectionEquiv_toFun (d₀ : D)
    (H : ContinuousMap.Homotopy (ContinuousMap.id D) (ContinuousMap.const D d₀))
    (hH : ∀ t, H (t, d₀) = d₀) (f : C(D, Y)) (b : Y) :
    (sectionEquiv d₀ H f b).toFun =
      (Paths.leftConcat (Path.refl (f d₀))).comp (evaluation f b d₀) := by
  apply ContinuousMap.ext
  intro γ
  let P := contractionPath d₀ H f
  let α := sectionPathHomeomorph f b γ
  have heval : Continuous (fun g : C(D, Y) => g d₀) := by fun_prop
  change ((P.symm.trans α).map heval) = (Path.refl (f d₀)).trans (evaluation f b d₀ γ)
  have hP : P.symm.map heval = Path.refl (f d₀) := by
    apply Path.ext
    funext t
    exact congrArg f (hH (unitInterval.symm t))
  have hα : α.map heval = evaluation f b d₀ γ := by
    apply Path.ext
    rfl
  exact (Path.map_trans P.symm α heval).trans (congrArg₂ Path.trans hP hα)

/-- With a contraction fixing its vertex, the constructed equivalence is
homotopic to ordinary evaluation at that vertex. -/
def evaluationHomotopy (d₀ : D)
    (H : ContinuousMap.Homotopy (ContinuousMap.id D) (ContinuousMap.const D d₀))
    (hH : ∀ t, H (t, d₀) = d₀) (f : C(D, Y)) (b : Y) :
    ContinuousMap.Homotopy (sectionEquiv d₀ H f b).toFun (evaluation f b d₀) :=
  (Paths.rightReflHomotopy.compContinuousMap (evaluation f b d₀)).cast
    (sectionEquiv_toFun d₀ H hH f b).symm rfl

/-- Evaluation on sections over a pointed contractible domain is a
homotopy equivalence. This keeps the map used for naturality literal. -/
def evaluationEquiv (d₀ : D)
    (H : ContinuousMap.Homotopy (ContinuousMap.id D) (ContinuousMap.const D d₀))
    (hH : ∀ t, H (t, d₀) = d₀) (f : C(D, Y)) (b : Y) :
    ContinuousMap.HomotopyEquiv (Sections f b) (Path (f d₀) b) where
  toFun := evaluation f b d₀
  invFun := (sectionEquiv d₀ H f b).invFun
  left_inv :=
    ((ContinuousMap.Homotopic.refl (sectionEquiv d₀ H f b).invFun).comp
      ⟨(evaluationHomotopy d₀ H hH f b).symm⟩).trans (sectionEquiv d₀ H f b).left_inv
  right_inv :=
    (show ((evaluation f b d₀).comp (sectionEquiv d₀ H f b).invFun).Homotopic
      ((sectionEquiv d₀ H f b).toFun.comp (sectionEquiv d₀ H f b).invFun) from
      ⟨(evaluationHomotopy d₀ H hH f b).symm.compContinuousMap
        (sectionEquiv d₀ H f b).invFun⟩).trans (sectionEquiv d₀ H f b).right_inv

variable {X : Type} [TopologicalSpace X]

/-- Actual sections of the literal mapping-path projection over `baseMap`. -/
abbrev PullbackSections (f : C(X, Y)) (b : Y) (baseMap : C(D, X)) :=
  {s : C(D, {p : X × C(unitInterval, Y) // p.2 0 = f p.1 ∧ p.2 1 = b}) //
    ∀ d, (s d).val.1 = baseMap d}

def pullbackSectionsHomeomorph (f : C(X, Y)) (b : Y) (baseMap : C(D, X)) :
    PullbackSections f b baseMap ≃ₜ Sections (f.comp baseMap) b where
  toFun s :=
    ⟨⟨fun d => (s.val d).val.2, by fun_prop⟩,
      fun d => ⟨(s.val d).property.1.trans (congrArg f (s.property d)),
        (s.val d).property.2⟩⟩
  invFun γ :=
    ⟨⟨fun d => ⟨(baseMap d, γ.val d), (γ.property d).1, (γ.property d).2⟩, by
      apply Continuous.subtype_mk
      fun_prop⟩, fun d => rfl⟩
  left_inv s := by
    apply Subtype.ext
    apply ContinuousMap.ext
    intro d
    apply Subtype.ext
    apply Prod.ext
    · exact (s.property d).symm
    · rfl
  right_inv γ := by
    apply Subtype.ext
    apply ContinuousMap.ext
    intro d
    rfl
  continuous_toFun := by
    apply Continuous.subtype_mk
    apply ContinuousMap.continuous_of_continuous_uncurry
    change Continuous (fun z : PullbackSections f b baseMap × D => (z.1.val z.2).val.2)
    fun_prop
  continuous_invFun := by
    apply Continuous.subtype_mk
    apply ContinuousMap.continuous_of_continuous_uncurry
    apply Continuous.subtype_mk
    change Continuous (fun z : Sections (f.comp baseMap) b × D => (baseMap z.2, z.1.val z.2))
    fun_prop

/-- Evaluation is the equivalence on actual sections of the pulled-back
mapping-path projection over a pointed contractible domain. -/
def pullbackEvaluationEquiv (d₀ : D)
    (H : ContinuousMap.Homotopy (ContinuousMap.id D) (ContinuousMap.const D d₀))
    (hH : ∀ t, H (t, d₀) = d₀) (f : C(X, Y)) (b : Y) (baseMap : C(D, X)) :
    ContinuousMap.HomotopyEquiv (PullbackSections f b baseMap) (Path (f (baseMap d₀)) b) :=
  (pullbackSectionsHomeomorph f b baseMap).toHomotopyEquiv.trans
    (evaluationEquiv d₀ H hH (f.comp baseMap) b)

theorem pullbackEvaluationEquiv_apply (d₀ : D)
    (H : ContinuousMap.Homotopy (ContinuousMap.id D) (ContinuousMap.const D d₀))
    (hH : ∀ t, H (t, d₀) = d₀) (f : C(X, Y)) (b : Y) (baseMap : C(D, X))
    (s : PullbackSections f b baseMap) :
    (pullbackEvaluationEquiv d₀ H hH f b baseMap s).toContinuousMap = (s.val d₀).val.2 := rfl

section Convex

variable {E : Type} [AddCommGroup E] [TopologicalSpace E] [IsTopologicalAddGroup E]
variable [Module ℝ E] [ContinuousSMul ℝ E] {K : Set E}

/-- The straight contraction of a convex set to any chosen point fixes
that point throughout the homotopy. -/
def convexContraction (hK : Convex ℝ K) (k₀ : K) :
    ContinuousMap.Homotopy (ContinuousMap.id K) (ContinuousMap.const K k₀) where
  toFun z := ⟨AffineMap.lineMap (z.2 : E) (k₀ : E) (z.1 : ℝ),
    hK.lineMap_mem z.2.property k₀.property z.1.property⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    dsimp only [AffineMap.lineMap_apply]
    fun_prop
  map_zero_left k := by apply Subtype.ext; simp
  map_one_left k := by apply Subtype.ext; simp

theorem convexContraction_fixed (hK : Convex ℝ K) (k₀ : K) (t : unitInterval) :
    convexContraction hK k₀ (t, k₀) = k₀ := by
  apply Subtype.ext
  exact AffineMap.lineMap_same_apply (k₀ : E) (t : ℝ)

/-- In particular, evaluation on sections over a convex compact simplex
is a homotopy equivalence. -/
def convexEvaluationEquiv [LocallyCompactSpace K]
    (hK : Convex ℝ K) (k₀ : K) (f : C(K, Y)) (b : Y) :
    ContinuousMap.HomotopyEquiv (Sections f b) (Path (f k₀) b) :=
  evaluationEquiv k₀ (convexContraction hK k₀)
    (convexContraction_fixed hK k₀) f b

end Convex

end

end Submission.Lib.HS304MappingPathSections

namespace Submission.Lib.HS304MappingPathSections

open scoped unitInterval

noncomputable section

variable {D D' Y : Type} [TopologicalSpace D] [TopologicalSpace D'] [TopologicalSpace Y]
variable [LocallyCompactSpace D]

/-- Restrict a section along a continuous map of base domains. -/
def precomp (f : C(D, Y)) (b : Y) (g : C(D', D)) :
    C(Sections f b, Sections (f.comp g) b) where
  toFun γ := ⟨γ.val.comp g, fun d => γ.property (g d)⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    apply ContinuousMap.continuous_of_continuous_uncurry
    change Continuous (fun z : Sections f b × D' => z.1.val (g z.2))
    fun_prop

theorem evaluation_precomp (f : C(D, Y)) (b : Y) (g : C(D', D)) (d₀ : D') :
    (evaluation (f.comp g) b d₀).comp (precomp f b g) = evaluation f b (g d₀) := by
  apply ContinuousMap.ext
  intro γ
  apply Path.ext
  rfl

/-- A path initialSegment with its original source and variable terminal point. -/
def initialSegment {a c : D} (p : Path a c) (s : unitInterval) : Path a (p s) where
  toFun t := p ⟨(s : ℝ) * (t : ℝ), mul_nonneg s.property.1 t.property.1, by
    calc (s : ℝ) * (t : ℝ) ≤ 1 * (t : ℝ) :=
          mul_le_mul_of_nonneg_right s.property.2 t.property.1
      _ ≤ 1 := by simpa using t.property.2⟩
  continuous_toFun := by fun_prop
  source' := by simp
  target' := by simp

/-- Move the point at which a section is evaluated, retaining the initial
segment of the base path in the path coordinate. -/
def edgeHomotopy {a c : D} (p : Path a c) (f : C(D, Y)) (b : Y) :
    ContinuousMap.Homotopy
      ((Paths.leftConcat (Path.refl (f a))).comp (evaluation f b a))
      ((Paths.leftConcat (p.map f.continuous)).comp (evaluation f b c)) where
  toFun z := ((initialSegment p z.1).map f.continuous).trans
    ⟨z.2.val (p z.1), (z.2.property (p z.1)).1, (z.2.property (p z.1)).2⟩
  continuous_toFun := by
    apply Path.continuous_uncurry_iff.mp
    apply Path.trans_continuous_family
      (fun z : unitInterval × Sections f b => (initialSegment p z.1).map f.continuous)
    · change Continuous (fun z : (unitInterval × Sections f b) × unitInterval =>
        f (p ⟨(z.1.1 : ℝ) * (z.2 : ℝ), _⟩))
      fun_prop
    · change Continuous (fun z : (unitInterval × Sections f b) × unitInterval =>
        z.1.2.val (p z.1.1) z.2)
      fun_prop
  map_zero_left γ := by
    apply Path.ext
    funext t
    simp [Path.trans_apply, initialSegment, Path.map_coe, Function.comp_apply,
      Paths.leftConcat, evaluation]
  map_one_left γ := by
    apply Path.ext
    funext t
    simp [Path.trans_apply, initialSegment, Path.map_coe, Function.comp_apply,
      Paths.leftConcat, evaluation]

/-- Evaluation at the initial vertex is homotopic to evaluation at the
terminal vertex followed by transport along their joining edge. -/
def evaluationEdgeHomotopy {a c : D} (p : Path a c) (f : C(D, Y)) (b : Y) :
    ContinuousMap.Homotopy (evaluation f b a)
      ((Paths.leftConcat (p.map f.continuous)).comp (evaluation f b c)) :=
  (Paths.rightReflHomotopy.compContinuousMap (evaluation f b a)).symm.trans
    (edgeHomotopy p f b)

variable {X : Type} [TopologicalSpace X] {x₀ : X}

/-- A choice of path from a common basepoint makes vertex evaluation land
in one fixed path space. -/
def vertexCoordinate (f : C(X, Y)) (b : Y) (baseMap : C(D, X))
    (d : D) (p : Path x₀ (baseMap d)) :
    C(Sections (f.comp baseMap) b, Path (f x₀) b) :=
  (Paths.leftConcat (p.map f.continuous)).comp (evaluation (f.comp baseMap) b d)

/-- Every chosen vertex coordinate is a homotopy equivalence on a pointed
contractible domain. -/
def vertexCoordinateEquiv (d₀ : D)
    (H : ContinuousMap.Homotopy (ContinuousMap.id D) (ContinuousMap.const D d₀))
    (hH : ∀ t, H (t, d₀) = d₀) (f : C(X, Y)) (b : Y) (baseMap : C(D, X))
    (p : Path x₀ (baseMap d₀)) :
    ContinuousMap.HomotopyEquiv (Sections (f.comp baseMap) b) (Path (f x₀) b) :=
  (evaluationEquiv d₀ H hH (f.comp baseMap) b).trans (Paths.equiv (p.map f.continuous))

theorem vertexCoordinateEquiv_toFun (d₀ : D)
    (H : ContinuousMap.Homotopy (ContinuousMap.id D) (ContinuousMap.const D d₀))
    (hH : ∀ t, H (t, d₀) = d₀) (f : C(X, Y)) (b : Y) (baseMap : C(D, X))
    (p : Path x₀ (baseMap d₀)) :
    (vertexCoordinateEquiv d₀ H hH f b baseMap p).toFun =
      vertexCoordinate f b baseMap d₀ p := rfl

/-- In a simply connected base, the homotopy class of the fiber coordinate
does not depend on the vertex or on the path used to reach it. -/
theorem vertexCoordinates_homotopic [SimplyConnectedSpace X]
    (f : C(X, Y)) (b : Y) (baseMap : C(D, X)) {d₀ d₁ : D}
    (edge : Path d₀ d₁) (p₀ : Path x₀ (baseMap d₀)) (p₁ : Path x₀ (baseMap d₁)) :
    (vertexCoordinate f b baseMap d₀ p₀).Homotopic
      (vertexCoordinate f b baseMap d₁ p₁) := by
  obtain ⟨HB⟩ := SimplyConnectedSpace.paths_homotopic
    (p₀.trans (edge.map baseMap.continuous)) p₁
  let A₀ := p₀.map f.continuous
  let A₁ := p₁.map f.continuous
  let P := edge.map (f.comp baseMap).continuous
  have hp : (p₀.trans (edge.map baseMap.continuous)).map f.continuous = A₀.trans P := by
    rw [Path.map_trans, Path.map_map]
  let HB' : (A₀.trans P).Homotopy A₁ := (HB.map f).cast hp rfl
  let HE := (ContinuousMap.Homotopy.refl (Paths.leftConcat (c := b) A₀)).comp
    (evaluationEdgeHomotopy edge (f.comp baseMap) b)
  let HA := (Paths.assocHomotopy (d := b) A₀ P).symm.compContinuousMap
    (evaluation (f.comp baseMap) b d₁)
  let HL := (Paths.leftConcatHomotopy (c := b) HB').compContinuousMap
    (evaluation (f.comp baseMap) b d₁)
  exact ⟨(HE.cast rfl rfl).trans (HA.trans HL)⟩

/-- The vertex-coordinate identifications commute up to homotopy with
restriction along a map of simplex domains. This is the constant-coefficient
naturality needed for the second page of the Dress double complex. -/
theorem vertexCoordinate_precomp_homotopic [SimplyConnectedSpace X]
    (f : C(X, Y)) (b : Y) (baseMap : C(D, X)) (g : C(D', D))
    (d₀ : D) (d₁ : D') (edge : Path d₀ (g d₁))
    (p₀ : Path x₀ (baseMap d₀)) (p₁ : Path x₀ (baseMap (g d₁))) :
    (vertexCoordinate f b baseMap d₀ p₀).Homotopic
      ((vertexCoordinate f b (baseMap.comp g) d₁ p₁).comp
        (precomp (f.comp baseMap) b g)) := by
  obtain ⟨H⟩ := vertexCoordinates_homotopic f b baseMap edge p₀ p₁
  apply Nonempty.intro
  apply H.cast rfl
  apply ContinuousMap.ext
  intro γ
  apply Path.ext
  rfl

end

end Submission.Lib.HS304MappingPathSections

namespace Submission.Lib.HS304MappingPathSections

open CategoryTheory

noncomputable section

variable (R : Type) [CommRing R] (M : Type) [AddCommGroup M] [Module R M]
variable {D D' X Y : Type}
variable [TopologicalSpace D] [TopologicalSpace D'] [TopologicalSpace X] [TopologicalSpace Y]
variable [LocallyCompactSpace D] {x₀ : X}

/-- The integral or constant-coefficient homology of sections over a
contractible domain is canonically identified by the chosen vertex coordinate. -/
def vertexHomologyIso (d₀ : D)
    (H : ContinuousMap.Homotopy (ContinuousMap.id D) (ContinuousMap.const D d₀))
    (hH : ∀ t, H (t, d₀) = d₀) (f : C(X, Y)) (b : Y) (baseMap : C(D, X))
    (p : Path x₀ (baseMap d₀)) (n : ℕ) :
    (Paths.homologyFunctor R M n).obj (TopCat.of (Sections (f.comp baseMap) b)) ≅
      (Paths.homologyFunctor R M n).obj (TopCat.of (Path (f x₀) b)) :=
  Paths.homologyIsoOfEquiv R M (vertexCoordinateEquiv d₀ H hH f b baseMap p) n

theorem vertexHomologyIso_hom (d₀ : D)
    (H : ContinuousMap.Homotopy (ContinuousMap.id D) (ContinuousMap.const D d₀))
    (hH : ∀ t, H (t, d₀) = d₀) (f : C(X, Y)) (b : Y) (baseMap : C(D, X))
    (p : Path x₀ (baseMap d₀)) (n : ℕ) :
    (vertexHomologyIso R M d₀ H hH f b baseMap p n).hom =
      (Paths.homologyFunctor R M n).map
        (TopCat.ofHom (vertexCoordinate f b baseMap d₀ p)) := rfl

theorem section_homology_finite (d₀ : D)
    (H : ContinuousMap.Homotopy (ContinuousMap.id D) (ContinuousMap.const D d₀))
    (hH : ∀ t, H (t, d₀) = d₀) (f : C(X, Y)) (b : Y) (baseMap : C(D, X))
    (p : Path x₀ (baseMap d₀)) (n : ℕ)
    [Module.Finite R ((Paths.homologyFunctor R M n).obj (TopCat.of (Path (f x₀) b)))] :
    Module.Finite R
      ((Paths.homologyFunctor R M n).obj (TopCat.of (Sections (f.comp baseMap) b))) :=
  Module.Finite.equiv (vertexHomologyIso R M d₀ H hH f b baseMap p n).symm.toLinearEquiv

/-- Under simple connectivity of the base, restriction of section homology
is the identity on the common coefficient module after vertex identification. -/
theorem vertexCoordinate_homology_naturality [SimplyConnectedSpace X]
    (f : C(X, Y)) (b : Y) (baseMap : C(D, X)) (g : C(D', D))
    (d₀ : D) (d₁ : D') (edge : Path d₀ (g d₁))
    (p₀ : Path x₀ (baseMap d₀)) (p₁ : Path x₀ (baseMap (g d₁))) (n : ℕ) :
    (Paths.homologyFunctor R M n).map
        (TopCat.ofHom (vertexCoordinate f b baseMap d₀ p₀)) =
      (Paths.homologyFunctor R M n).map
          (TopCat.ofHom (precomp (f.comp baseMap) b g)) ≫
        (Paths.homologyFunctor R M n).map
          (TopCat.ofHom (vertexCoordinate f b (baseMap.comp g) d₁ p₁)) := by
  exact (Paths.homologyMap_homotopic R M
    (vertexCoordinate_precomp_homotopic f b baseMap g d₀ d₁ edge p₀ p₁) n).trans
      ((Paths.homologyFunctor R M n).map_comp
        (TopCat.ofHom (precomp (f.comp baseMap) b g))
        (TopCat.ofHom (vertexCoordinate f b (baseMap.comp g) d₁ p₁)))

end

end Submission.Lib.HS304MappingPathSections
