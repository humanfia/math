/-
Adapted from logical-intelligence/erdos-unit-distance, commit
b6493074dd103ca32ea4f5e9b0bc9cb3a0379f2e (Apache-2.0),
Internal/Cohomology/InhomogeneousHomogeneousIsoInternal.lean.
-/

import Submission.Tower.Cohomology.InhomogeneousClassAPI
import Submission.Tower.ProPGroups
import Mathlib.RepresentationTheory.Homological.ContCohomology.Functoriality
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Category.ModuleCat.Topology.Homology
import Mathlib.Algebra.Homology.Embedding.Restriction
import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.Algebra.Homology.ShortComplex.PreservesHomology
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Tactic.Ring
import Mathlib.Topology.CompactOpen
import Mathlib.Topology.Constructions

set_option linter.style.haveILetI false
set_option linter.unnecessarySimpa false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option maxErrors 30

/- Compatibility names for the pre-4.33 continuous-cohomology resolution used
by the audited source.  Mathlib's current `TopRep.resolutionX`, `TopRep.d`, and
`TopRep.homogeneousCochains` are the same construction with the coefficient
representation made explicit rather than packaged first as a functor. -/
namespace ContinuousCohomology

open CategoryTheory

variable (R G : Type*) [CommRing R] [TopologicalSpace R]
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

abbrev Iobj (X : TopRep R G) : TopRep R G := TopRep.coind₁ X

lemma Iobj_ρ_apply (X : TopRep R G) (g : G) (f : C(G, X)) (x : G) :
    (Iobj R G X).ρ g f x = X.ρ g (f (g⁻¹ * x)) := rfl

abbrev I : TopRep R G ⥤ TopRep R G := TopRep.coind₁Functor R G

@[reducible] def const : 𝟭 (TopRep R G) ⟶ I R G where
  app X := TopRep.ofHom X.ρ.coind₁ι
  naturality _ _ f := by ext; rfl

namespace MultiInd

@[reducible] noncomputable def functor (n : ℕ) : TopRep R G ⥤ TopRep R G where
  obj X := TopRep.resolutionX X n
  map {X Y} f := ContinuousCohomology.resolutionMap
    (ContinuousMonoidHom.id G) f n
  map_id X := ContinuousCohomology.resolutionMap_id X n
  map_comp {X Y Z} f g := by
    induction n with
    | zero => rfl
    | succ n ih =>
        ext F x
        change
          (ContinuousCohomology.resolutionMap
              (ContinuousMonoidHom.id G) (f ≫ g) n).hom (F x) =
            (ContinuousCohomology.resolutionMap
              (ContinuousMonoidHom.id G) g n).hom
              ((ContinuousCohomology.resolutionMap
                (ContinuousMonoidHom.id G) f n).hom (F x))
        exact congrArg (fun q => q.hom (F x)) ih

@[reducible] noncomputable def d (n : ℕ) :
    functor R G n ⟶ functor R G (n + 1) where
  app X := TopRep.d X n
  naturality {X Y} f := by
    apply TopRep.hom_ext
    apply ContIntertwiningMap.ext
    exact congrArg (fun q => q.hom.toContinuousLinearMap)
      (ContinuousCohomology.resolutionMap_comp_d
        (ContinuousMonoidHom.id G) f n)

lemma d_zero : d R G 0 = ContinuousCohomology.const R G := by
  apply CategoryTheory.NatTrans.ext
  funext X
  rfl

lemma d_succ (n : ℕ) :
    d R G (n + 1) =
      (functor R G (n + 1)).whiskerLeft (ContinuousCohomology.const R G) -
        (by exact Functor.whiskerRight (d R G n) (I R G)) := by
  apply CategoryTheory.NatTrans.ext
  funext X
  exact TopRep.d_succ X n

@[reassoc (attr := simp)]
lemma d_comp_d (n : ℕ) : d R G n ≫ d R G (n + 1) = 0 := by
  apply CategoryTheory.NatTrans.ext
  funext X
  change TopRep.d X n ≫ TopRep.d X (n + 1) = 0
  exact TopRep.d_comp_d X n

noncomputable def complex : CochainComplex (TopRep R G ⥤ TopRep R G) ℕ :=
  CochainComplex.of (functor R G) (d R G) (d_comp_d R G)

end MultiInd

noncomputable def homogeneousCochains : TopRep R G ⥤ CochainComplex (TopModuleCat R) ℕ :=
  (MultiInd.complex R G).asFunctor ⋙
    (TopRep.invariantsFunctor R G).mapHomologicalComplex _ ⋙
      (ComplexShape.embeddingUp'Add 1 1).restrictionFunctor _

/- Compatibility wrappers for the functorial maps used by the audited source.
The current API packages the same recursive precomposition map as
`resolutionMap`, and its restriction to invariants as `cochainsMap`. -/
section FunctorialCompatibility

variable (R : Type) [CommRing R] [TopologicalSpace R]
variable {G H : Type}
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [Group H] [TopologicalSpace H] [IsTopologicalGroup H]

noncomputable def multiIndMap (f : G →* H) (hf : Continuous f)
    (n : ℕ) (X : TopRep R H) :
    TopRep.res f (TopRep.resolutionX X n) ⟶
      TopRep.resolutionX (TopRep.res f X) n :=
  resolutionMap ⟨f, hf⟩ (𝟙 (TopRep.res f X)) n

noncomputable abbrev trivialRep (K : Type) [Group K]
    [TopologicalSpace K] [IsTopologicalGroup K] (X : TopModuleCat R) :
    TopRep R K :=
  TopRep.of (ContRepresentation.trivial R K X)

noncomputable def cochainsMapTrivial (f : G →* H) (hf : Continuous f)
    (X : TopModuleCat R) :
    TopRep.homogeneousCochains (trivialRep R H X) ⟶
      TopRep.homogeneousCochains (trivialRep R G X) :=
  cochainsMap (X := trivialRep R H X)
    (Y := trivialRep R G X) ⟨f, hf⟩
      (𝟙 (trivialRep R G X))

noncomputable def cohomologyMapTrivial (f : G →* H)
    (hf : Continuous f) (X : TopModuleCat R) (n : ℕ) :
    continuousCohomology n (trivialRep R H X) ⟶
      continuousCohomology n (trivialRep R G X) :=
  HomologicalComplex.homologyMap (cochainsMapTrivial R f hf X) n

end FunctorialCompatibility

end ContinuousCohomology

namespace Submission.Tower
namespace InhomogeneousHomogeneousIsoInternal

open CategoryTheory ContinuousCohomology

/- Avoid the two inherited paths from the prime-field structure on `ZMod p`
to its lower algebraic structures.  The concrete cochain complex was built
with `ZMod.commRing`; pin the same structures for the bridge. -/
private abbrev canonicalZModCommRing (p : ℕ) : CommRing (ZMod p) :=
  ZMod.commRing p

private abbrev canonicalZModRing (p : ℕ) : Ring (ZMod p) :=
  (ZMod.commRing p).toRing

private abbrev canonicalZModSemiring (p : ℕ) : Semiring (ZMod p) :=
  (ZMod.commRing p).toSemiring

attribute [local instance] canonicalZModCommRing canonicalZModRing canonicalZModSemiring

@[simp]
lemma forgetTopModule_map_hom {R : Type} [CommRing R] [TopologicalSpace R]
    {X Y : TopModuleCat R} (f : X ⟶ Y) :
    ((CategoryTheory.forget₂ (TopModuleCat R) (ModuleCat R)).map f).hom =
      f.hom.toLinearMap := rfl

noncomputable abbrev HomogForgotComplex (p : ℕ) [Fact p.Prime] (G : Type)
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] :
    CochainComplex (ModuleCat (ZMod p)) ℕ :=
  ((CategoryTheory.forget₂ (TopModuleCat (ZMod p)) (ModuleCat (ZMod p))).mapHomologicalComplex
    (ComplexShape.up ℕ)).obj
      (TopRep.homogeneousCochains (trivialZModpRep p G))

noncomputable abbrev HomogObjModule (p : ℕ) [Fact p.Prime] (G : Type)
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] (n : ℕ) :
    ModuleCat (ZMod p) :=
  (HomogForgotComplex p G).X n

noncomputable abbrev HomogObjType (p : ℕ) [Fact p.Prime] (G : Type)
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] (n : ℕ) : Type :=
  HomogObjModule p G n

noncomputable def homogObjDiff (p : ℕ) [Fact p.Prime] (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] (n : ℕ) :
    HomogObjType p G n →ₗ[ZMod p] HomogObjType p G (n + 1) :=
  ((TopRep.homogeneousCochains (trivialZModpRep p G)).d n (n + 1)).hom.toLinearMap

theorem homogObjDiff_eq_forgotten_d (p : ℕ) [Fact p.Prime] (G : Type)
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] (n : ℕ) :
    homogObjDiff p G n = ((HomogForgotComplex p G).d n (n + 1)).hom := by
  change
    ((TopRep.homogeneousCochains (trivialZModpRep p G)).d n (n + 1)).hom.toLinearMap =
      (((CategoryTheory.forget₂ (TopModuleCat (ZMod p)) (ModuleCat (ZMod p))).map
        ((TopRep.homogeneousCochains (trivialZModpRep p G)).d n (n + 1))).hom)
  exact (forgetTopModule_map_hom
    ((TopRep.homogeneousCochains (trivialZModpRep p G)).d n (n + 1))).symm

theorem inhomogToHomog_exists (p : ℕ) [Fact p.Prime] (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] (n : ℕ) : Nonempty (InhomogeneousCochains.Cochain p G n →ₗ[ZMod p] HomogObjType p G n) := by
  exact ⟨0⟩

noncomputable abbrev HomogTower (p : ℕ) [Fact p.Prime] (G : Type) [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] (n : ℕ) : Type :=
  (ContinuousCohomology.MultiInd.functor (ZMod p) G n).obj
    (trivialZModpRep p G)

noncomputable def towerAsC (p : ℕ) [Fact p.Prime] (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] :
    ∀ n : ℕ, HomogTower p G (n + 1) → C(G, HomogTower p G n)
  | 0, f => by
      change C(G, ZMod p)
      exact f
  | n + 1, f => by
      change C(G, HomogTower p G (n + 1))
      exact f

noncomputable def towerEval (p : ℕ) [Fact p.Prime] (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] :
    ∀ n : ℕ, HomogTower p G n → (Fin n → G) → ZMod p
  | 0, x, _ => x
  | n + 1, x, g => towerEval p G n ((towerAsC p G n x) (g 0)) (Fin.tail g)

theorem towerEval_ext (p : ℕ) [Fact p.Prime] (G : Type) [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] :
    ∀ (n : ℕ) (x y : HomogTower p G n),
      (∀ g : Fin n → G, towerEval p G n x g = towerEval p G n y g) → x = y := by
  intro n
  induction n with
  | zero =>
      intro x y h
      simpa [towerEval] using h Fin.elim0
  | succ n ih =>
      intro x y h
      have h' : towerAsC p G n x = towerAsC p G n y := by
        apply DFunLike.ext
        intro a
        apply ih
        intro g
        simpa [towerEval] using h (Fin.cons a g)
      cases n <;> exact h'

def consecutiveDifferencesTuple (G : Type) [Group G] (n : ℕ) : (Fin (n + 1) → G) → (Fin n → G) :=
  fun g k => (g (Fin.castSucc k))⁻¹ * g k.succ

noncomputable def selectedInhomogToHomog_aux (p : ℕ) [Fact p.Prime] (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] :
    ∀ n : ℕ, InhomogeneousCochains.Cochain p G n →ₗ[ZMod p] HomogObjType p G n := by
  classical
  by_cases h : ∃ ih : ∀ n : ℕ, InhomogeneousCochains.Cochain p G n →ₗ[ZMod p] HomogObjType p G n,
      ∀ (n : ℕ) (f : InhomogeneousCochains.Cochain p G n) (g : Fin (n + 1) → G),
        towerEval p G (n + 1) (ih n f).1 g = f (consecutiveDifferencesTuple G n g)
  · exact Classical.choose h
  · exact 0

noncomputable def inhomogToHomog (p : ℕ) [Fact p.Prime] (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] (n : ℕ) :
    InhomogeneousCochains.Cochain p G n →ₗ[ZMod p] HomogObjType p G n :=
  selectedInhomogToHomog_aux p G n

theorem homogToInhomog_exists (p : ℕ) [Fact p.Prime] (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] (n : ℕ) : Nonempty (HomogObjType p G n →ₗ[ZMod p] InhomogeneousCochains.Cochain p G n) := by
  exact ⟨0⟩

def prefixProdTuple (G : Type) [Group G] (n : ℕ) : (Fin n → G) → (Fin (n + 1) → G) :=
  Fin.partialProd

noncomputable def selectedHomogToInhomog_aux (p : ℕ) [Fact p.Prime] (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G] [CompactSpace G] [TotallyDisconnectedSpace G] :
    ∀ n : ℕ, HomogObjType p G n →ₗ[ZMod p] InhomogeneousCochains.Cochain p G n := by
  classical
  by_cases h : ∃ hi : ∀ n : ℕ, HomogObjType p G n →ₗ[ZMod p] InhomogeneousCochains.Cochain p G n,
      ∀ (n : ℕ) (x : HomogObjType p G n) (g : Fin n → G),
        (hi n x) g = towerEval p G (n + 1) x.1 (prefixProdTuple G n g)
  · exact Classical.choose h
  · exact 0

noncomputable def homogToInhomog (p : ℕ) [Fact p.Prime] (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G] [CompactSpace G] [TotallyDisconnectedSpace G] (n : ℕ) :
    HomogObjType p G n →ₗ[ZMod p] InhomogeneousCochains.Cochain p G n :=
  selectedHomogToInhomog_aux p G n

theorem continuous_consecutiveDifferencesTuple (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] (n : ℕ) : Continuous (consecutiveDifferencesTuple G n) := by
  classical
  refine continuous_pi ?_
  intro k
  have h₁ : Continuous fun g : Fin (n + 1) → G => (g (Fin.castSucc k))⁻¹ :=
    (continuous_apply (Fin.castSucc k)).inv
  have h₂ : Continuous fun g : Fin (n + 1) → G => g k.succ :=
    continuous_apply k.succ
  exact h₁.mul h₂

theorem consecutiveDifferences_leftMul (G : Type) [Group G] (n : ℕ) (a : G) (g : Fin (n + 1) → G) : (fun k : Fin n => ((a * g (Fin.castSucc k))⁻¹ * (a * g k.succ))) = fun k : Fin n => (g (Fin.castSucc k))⁻¹ * g k.succ := by
  funext k
  simp [mul_assoc]

theorem towerEval_action (p : ℕ) [Fact p.Prime] (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] (n : ℕ) (a : G) (x : HomogTower p G n) (g : Fin n → G) : towerEval p G n ((((ContinuousCohomology.MultiInd.functor (ZMod p) G n).obj (trivialZModpRep p G)).ρ a) x) g = towerEval p G n x (fun k : Fin n => a⁻¹ * g k) := by
  induction n with
  | zero =>
      rfl
  | succ n ih =>
      let rep :=
        (ContinuousCohomology.MultiInd.functor (ZMod p) G n).obj
          (trivialZModpRep p G)
      have hhead :
          (towerAsC p G n ((((ContinuousCohomology.I (ZMod p) G).obj rep).ρ a) x)) (g 0) =
            ((rep.ρ a) ((towerAsC p G n x) (a⁻¹ * g 0))) := by
        cases n <;> rfl
      have hhead' :
          (towerAsC p G n
              ((((ContinuousCohomology.MultiInd.functor (ZMod p) G (n + 1)).obj
                    (trivialZModpRep p G)).ρ a) x))
              (g 0) =
            ((rep.ρ a) ((towerAsC p G n x) (a⁻¹ * g 0))) := by
        simpa [rep, ContinuousCohomology.MultiInd.functor] using hhead
      rw [towerEval, towerEval, hhead']
      convert ih ((towerAsC p G n x) (a⁻¹ * g 0)) (Fin.tail g) using 1 <;> rfl

theorem towerCurry_data (p : ℕ) [Fact p.Prime] (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] : ∃ cur : ∀ n : ℕ, C(Fin n → G, ZMod p) → HomogTower p G n, ∀ (n : ℕ) (f : C(Fin n → G, ZMod p)) (g : Fin n → G), towerEval p G n (cur n f) g = f g := by
  have hcur :
      ∀ n : ℕ,
        ∃ cur_n : C(Fin n → G, ZMod p) → HomogTower p G n,
          (∀ (f : C(Fin n → G, ZMod p)) (g : Fin n → G),
            towerEval p G n (cur_n f) g = f g) ∧
          (∀ {X : Type} [TopologicalSpace X] (F : X → C(Fin n → G, ZMod p)),
            Continuous (fun q : X × (Fin n → G) => F q.1 q.2) →
              Continuous fun x => cur_n (F x)) := by
    intro n
    induction n with
    | zero =>
        let g0 : Fin 0 → G := finZeroElim
        refine ⟨fun f => f g0, ?_⟩
        constructor
        · intro f g
          have hg : g = g0 := Subsingleton.elim _ _
          simpa [towerEval, g0, hg]
        · intro X _ F hF
          have hFc : Continuous F := by
            refine ContinuousMap.continuous_of_continuous_uncurry F ?_
            convert hF using 1 <;> rfl
          simpa [g0] using hFc.eval_const g0
    | succ n ih =>
        rcases ih with ⟨cur_n, hspec_n, hcont_n⟩
        have hcons_a (a : G) : Continuous fun g : Fin n → G =>
            (Fin.cons a g : Fin (n + 1) → G) := by
          simpa using
            (Continuous.finCons
              (A := fun _ : Fin (n + 1) => G)
              (f := fun _ : Fin n → G => a)
              (g := fun g : Fin n → G => g)
              continuous_const continuous_id)
        let consCM : G → C(Fin n → G, Fin (n + 1) → G) := fun a =>
          { toFun := fun g => (Fin.cons a g : Fin (n + 1) → G)
            continuous_toFun := hcons_a a }
        have hcons_pair : Continuous fun q : G × (Fin n → G) =>
            (Fin.cons q.1 q.2 : Fin (n + 1) → G) := by
          simpa using
            (Continuous.finCons
              (A := fun _ : Fin (n + 1) => G)
              (f := fun q : G × (Fin n → G) => q.1)
              (g := fun q : G × (Fin n → G) => q.2)
              continuous_fst continuous_snd)
        let cur_succ : C(Fin (n + 1) → G, ZMod p) → HomogTower p G (n + 1) := fun f => by
          change C(G, HomogTower p G n)
          refine
            { toFun := fun a => cur_n (f.comp (consCM a))
              continuous_toFun := ?_ }
          have hunc : Continuous fun q : G × (Fin n → G) => (f.comp (consCM q.1)) q.2 := by
            change Continuous fun q : G × (Fin n → G) => f (Fin.cons q.1 q.2)
            convert f.continuous.comp hcons_pair using 1 <;> rfl
          exact hcont_n (F := fun a => f.comp (consCM a)) hunc
        refine ⟨cur_succ, ?_⟩
        constructor
        · intro f g
          have htower (a : G) : (towerAsC p G n (cur_succ f)) a = cur_n (f.comp (consCM a)) := by
            cases n <;> rfl
          simp [towerEval, htower]
          simpa [consCM] using hspec_n (f.comp (consCM (g 0))) (Fin.tail g)
        · intro X _ F hF
          change Continuous fun x => (cur_succ (F x) : C(G, HomogTower p G n))
          refine
            ContinuousMap.continuous_of_continuous_uncurry
              (f := fun x => (cur_succ (F x) : C(G, HomogTower p G n))) ?_
          change Continuous fun q : X × G => cur_n ((F q.1).comp (consCM q.2))
          have hunc : Continuous fun r : (X × G) × (Fin n → G) =>
              ((F r.1.1).comp (consCM r.1.2)) r.2 := by
            change Continuous fun r : (X × G) × (Fin n → G) =>
              F r.1.1 (Fin.cons r.1.2 r.2)
            have hcons_second : Continuous fun r : (X × G) × (Fin n → G) =>
                (Fin.cons r.1.2 r.2 : Fin (n + 1) → G) := by
              simpa using
                (Continuous.finCons
                  (A := fun _ : Fin (n + 1) => G)
                  (f := fun r : (X × G) × (Fin n → G) => r.1.2)
                  (g := fun r : (X × G) × (Fin n → G) => r.2)
                  continuous_fst.snd continuous_snd)
            have hmap : Continuous fun r : (X × G) × (Fin n → G) =>
                (r.1.1, (Fin.cons r.1.2 r.2 : Fin (n + 1) → G)) :=
              continuous_fst.fst.prodMk hcons_second
            convert hF.comp hmap using 1 <;> rfl
          exact hcont_n (F := fun q : X × G => (F q.1).comp (consCM q.2)) hunc
  classical
  refine ⟨fun n => Classical.choose (hcur n), ?_⟩
  intro n f g
  exact (Classical.choose_spec (hcur n)).1 f g

theorem inhomogToHomog_aux_data (p : ℕ) [Fact p.Prime] (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] : ∃ ih : ∀ n : ℕ, InhomogeneousCochains.Cochain p G n →ₗ[ZMod p] HomogObjType p G n, ∀ (n : ℕ) (f : InhomogeneousCochains.Cochain p G n) (g : Fin (n + 1) → G), towerEval p G (n + 1) (ih n f).1 g = f (consecutiveDifferencesTuple G n g) := by
  classical
  obtain ⟨cur, hcur⟩ := towerCurry_data p G
  let raw : ∀ n : ℕ, InhomogeneousCochains.Cochain p G n → HomogTower p G (n + 1) :=
    fun n f =>
      cur (n + 1) (f.comp ⟨consecutiveDifferencesTuple G n, continuous_consecutiveDifferencesTuple G n⟩)
  have raw_spec :
      ∀ (n : ℕ) (f : InhomogeneousCochains.Cochain p G n) (g : Fin (n + 1) → G),
        towerEval p G (n + 1) (raw n f) g = f (consecutiveDifferencesTuple G n g) := by
    intro n f g
    change towerEval p G (n + 1)
      (cur (n + 1) (f.comp
        ⟨consecutiveDifferencesTuple G n, continuous_consecutiveDifferencesTuple G n⟩)) g =
      (f.comp ⟨consecutiveDifferencesTuple G n,
        continuous_consecutiveDifferencesTuple G n⟩) g
    exact hcur (n + 1)
      (f.comp ⟨consecutiveDifferencesTuple G n,
        continuous_consecutiveDifferencesTuple G n⟩) g
  have hdiff (n : ℕ) (a : G) (g : Fin (n + 1) → G) :
      consecutiveDifferencesTuple G n (fun k => a⁻¹ * g k) = consecutiveDifferencesTuple G n g := by
    funext k
    have h := congrFun (consecutiveDifferences_leftMul G n a⁻¹ g) k
    simpa [consecutiveDifferencesTuple] using h
  have towerAsC_inj :
      ∀ (n : ℕ) {x y : HomogTower p G (n + 1)},
        towerAsC p G n x = towerAsC p G n y → x = y := by
    intro n x y h
    cases n <;> exact h
  have towerAsC_add :
      ∀ (n : ℕ) (x y : HomogTower p G (n + 1)),
        towerAsC p G n (x + y) = towerAsC p G n x + towerAsC p G n y := by
    intro n x y
    cases n <;> rfl
  have towerAsC_smul :
      ∀ (n : ℕ) (a : ZMod p) (x : HomogTower p G (n + 1)),
        towerAsC p G n (a • x) = a • towerAsC p G n x := by
    intro n a x
    cases n <;> rfl
  have towerEval_ext :
      ∀ (n : ℕ) (x y : HomogTower p G n),
        (∀ g : Fin n → G, towerEval p G n x g = towerEval p G n y g) → x = y := by
    intro n
    induction n with
    | zero =>
        intro x y h
        simpa [towerEval] using h Fin.elim0
    | succ n ih =>
        intro x y h
        apply towerAsC_inj n
        apply DFunLike.ext
        intro a
        apply ih
        intro g
        simpa [towerEval] using h (Fin.cons a g)
  have towerEval_add :
      ∀ (n : ℕ) (x y : HomogTower p G n) (g : Fin n → G),
        towerEval p G n (x + y) g = towerEval p G n x g + towerEval p G n y g := by
    intro n
    induction n with
    | zero =>
        intro x y g
        rfl
    | succ n ih =>
        intro x y g
        rw [towerEval, towerAsC_add]
        change towerEval p G n
            ((towerAsC p G n x) (g 0) + (towerAsC p G n y) (g 0)) (Fin.tail g) =
          towerEval p G n ((towerAsC p G n x) (g 0)) (Fin.tail g) +
            towerEval p G n ((towerAsC p G n y) (g 0)) (Fin.tail g)
        exact ih _ _ _
  have towerEval_smul :
      ∀ (n : ℕ) (a : ZMod p) (x : HomogTower p G n) (g : Fin n → G),
        towerEval p G n (a • x) g = a • towerEval p G n x g := by
    intro n
    induction n with
    | zero =>
        intro a x g
        rfl
    | succ n ih =>
        intro a x g
        rw [towerEval, towerAsC_smul]
        change towerEval p G n (a • (towerAsC p G n x) (g 0)) (Fin.tail g) =
          a • towerEval p G n ((towerAsC p G n x) (g 0)) (Fin.tail g)
        exact ih _ _ _
  let ih : ∀ n : ℕ, InhomogeneousCochains.Cochain p G n →ₗ[ZMod p] HomogObjType p G n :=
    fun n =>
      { toFun := fun f => ⟨raw n f, by
          change ∀ a : G,
            (((ContinuousCohomology.MultiInd.functor (ZMod p) G (n + 1)).obj
                (trivialZModpRep p G)).ρ a) (raw n f) = raw n f
          intro a
          apply towerEval_ext (n + 1)
          intro g
          rw [towerEval_action, raw_spec, raw_spec]
          rw [hdiff]
        ⟩
        map_add' := by
          intro f g
          apply Subtype.ext
          change raw n (f + g) = raw n f + raw n g
          apply towerEval_ext (n + 1)
          intro x
          rw [raw_spec, towerEval_add, raw_spec, raw_spec]
          rfl
        map_smul' := by
          intro a f
          apply Subtype.ext
          change raw n (a • f) = a • raw n f
          apply towerEval_ext (n + 1)
          intro x
          rw [raw_spec, towerEval_smul, raw_spec]
          rfl }
  refine ⟨ih, ?_⟩
  intro n f g
  change towerEval p G (n + 1) (raw n f) g = _
  exact raw_spec n f g

theorem selectedInhomogToHomog_aux_apply (p : ℕ) [Fact p.Prime] (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] (n : ℕ) (f : InhomogeneousCochains.Cochain p G n) (g : Fin (n + 1) → G) : towerEval p G (n + 1) (selectedInhomogToHomog_aux p G n f).1 g = f (consecutiveDifferencesTuple G n g) := by
  classical
  have h := inhomogToHomog_aux_data p G
  unfold selectedInhomogToHomog_aux
  simp only [dif_pos h]
  exact Classical.choose_spec h n f g

theorem continuous_prefixProdTuple (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] (n : ℕ) : Continuous (prefixProdTuple G n) := by
  refine continuous_pi ?_
  intro i
  refine Fin.inductionOn i ?_ ?_
  · simpa [prefixProdTuple] using (continuous_const : Continuous fun _ : (Fin n → G) => (1 : G))
  · intro i ih
    have heq : (fun a : Fin n → G => prefixProdTuple G n a i.succ) =
        fun a => Fin.partialProd a i.castSucc * a i := by
      funext a
      exact Fin.partialProd_succ a i
    rw [heq]
    exact ih.mul (continuous_apply i)

theorem prefixProdTuple_cons (G : Type) [Group G] (n : ℕ) (a : G) (g : Fin n → G) : prefixProdTuple G (n + 1) (Fin.cons a g) = Fin.cons (1 : G) (fun i : Fin (n + 1) => a * prefixProdTuple G n g i) := by
  ext i <;> cases i using Fin.cases with
  | zero =>
      rfl
  | succ i =>
      simp [prefixProdTuple, Fin.partialProd_succ']

theorem towerAsC_action_apply (p : ℕ) [Fact p.Prime] (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] (n : ℕ) (b x : G) (y : HomogTower p G (n + 2)) : (((ContinuousCohomology.MultiInd.functor (ZMod p) G (n + 1)).obj (trivialZModpRep p G)).ρ b) ((towerAsC p G (n + 1) y) x) = (towerAsC p G (n + 1) ((((ContinuousCohomology.MultiInd.functor (ZMod p) G (n + 2)).obj (trivialZModpRep p G)).ρ b) y)) (b * x) := by
  let rep :=
    ((ContinuousCohomology.MultiInd.functor (ZMod p) G (n + 1)).obj
      (trivialZModpRep p G))
  simpa [rep, HomogTower, towerAsC, ContinuousCohomology.MultiInd.functor, mul_assoc] using
    (ContinuousCohomology.Iobj_ρ_apply (R := ZMod p) (G := G) rep b
      (towerAsC p G (n + 1) y) (b * x)).symm

theorem partialTower_equivariant_eval_one (p : ℕ) [Fact p.Prime] (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] (A : Type) [TopologicalSpace A] [MulAction G A] [ContinuousSMul G A] (n : ℕ) (y : C(A, HomogTower p G (n + 2))) (hy : ∀ (a : A) (b : G), (((ContinuousCohomology.MultiInd.functor (ZMod p) G (n + 2)).obj (trivialZModpRep p G)).ρ b) (y a) = y (b • a)) (q : A × G) : (towerAsC p G (n + 1) (y (q.2⁻¹ • q.1))) (q.2⁻¹) = (((ContinuousCohomology.MultiInd.functor (ZMod p) G (n + 1)).obj (trivialZModpRep p G)).ρ q.2⁻¹) ((towerAsC p G (n + 1) (y q.1)) (1 : G)) := by
  rw [← hy q.1 q.2⁻¹]
  rw [towerAsC_action_apply (p := p) (G := G) (n := n) (b := q.2⁻¹) (x := (1 : G)) (y := y q.1)]
  simp

theorem continuous_inv_smul_prod (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] (A : Type) [TopologicalSpace A] [MulAction G A] [ContinuousSMul G A] : Continuous (fun q : A × G => q.2⁻¹ • q.1) := by
  convert (continuous_snd.inv.smul continuous_fst :
    Continuous (fun q : A × G => q.2⁻¹ • q.1)) using 1 <;> rfl

theorem continuous_partialTower_equivariant (p : ℕ) [Fact p.Prime] (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G] [CompactSpace G] [TotallyDisconnectedSpace G] (A : Type) [TopologicalSpace A] [MulAction G A] [ContinuousSMul G A] (n : ℕ) (y : C(A, HomogTower p G (n + 2))) (_hy : ∀ (a : A) (b : G), (((ContinuousCohomology.MultiInd.functor (ZMod p) G (n + 2)).obj (trivialZModpRep p G)).ρ b) (y a) = y (b • a)) : Continuous (fun q : A × G => (towerAsC p G (n + 1) (y (q.2⁻¹ • q.1))) (q.2⁻¹)) := by
  have hσ : Continuous (fun q : A × G => q.2⁻¹ • q.1) := continuous_inv_smul_prod G A
  have hycont : Continuous (fun q : A × G => y (q.2⁻¹ • q.1)) := y.continuous.comp hσ
  have hF : Continuous (fun q : A × G => towerAsC p G (n + 1) (y (q.2⁻¹ • q.1))) := by
    simpa [towerAsC] using hycont
  simpa using Continuous.eval hF continuous_snd.inv

theorem continuous_partialTower_equivariant_zero (p : ℕ) [Fact p.Prime] (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G] [CompactSpace G] [TotallyDisconnectedSpace G] (A : Type) [TopologicalSpace A] [MulAction G A] [ContinuousSMul G A] (y : C(A, HomogTower p G 2)) (hy : ∀ (a : A) (b : G), (((ContinuousCohomology.MultiInd.functor (ZMod p) G 2).obj (trivialZModpRep p G)).ρ b) (y a) = y (b • a)) : Continuous (fun q : A × G => (towerAsC p G 1 (y (q.2⁻¹ • q.1))) (q.2⁻¹)) := by
  simpa using continuous_partialTower_equivariant (p := p) (G := G) (A := A) (n := 0) y hy

theorem continuous_towerEval_prefixProd_equivariant (p : ℕ) [Fact p.Prime] (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G] [CompactSpace G] [TotallyDisconnectedSpace G] (A : Type) [TopologicalSpace A] [MulAction G A] [ContinuousSMul G A] (n : ℕ) (y : C(A, HomogTower p G (n + 1))) (hy : ∀ (a : A) (b : G), (((ContinuousCohomology.MultiInd.functor (ZMod p) G (n + 1)).obj (trivialZModpRep p G)).ρ b) (y a) = y (b • a)) : Continuous (fun z : A × (Fin n → G) => towerEval p G (n + 1) (y z.1) (prefixProdTuple G n z.2)) := by
  induction n generalizing A with
  | zero =>
      change Continuous (fun z : A × (Fin 0 → G) => ((show C(G, ZMod p) from y z.1) (1 : G)))
      have hy0 : Continuous (fun z : A × (Fin 0 → G) => (show C(G, ZMod p) from y z.1)) := by
        convert y.continuous.comp continuous_fst using 1 <;> rfl
      simpa using hy0.eval_const (1 : G)
  | succ n ih =>
      letI : SMul G (A × G) := ⟨fun c q => (q.1, q.2 * c⁻¹)⟩
      letI : MulAction G (A × G) :=
        { smul := fun c q => (q.1, q.2 * c⁻¹)
          one_smul := by
            intro q
            change (q.1, q.2 * (1 : G)⁻¹) = q
            simp
          mul_smul := by
            intro a b q
            change (q.1, q.2 * (a * b)⁻¹) = (q.1, (q.2 * b⁻¹) * a⁻¹)
            simp [mul_assoc] }
      letI : ContinuousSMul G (A × G) := by
        refine ⟨?_⟩
        change Continuous (fun p : G × (A × G) => (p.2.1, p.2.2 * p.1⁻¹))
        exact Continuous.prodMk continuous_snd.fst (continuous_snd.snd.mul continuous_fst.inv)
      let y' : C(A × G, HomogTower p G (n + 1)) :=
        ⟨fun q : A × G => (towerAsC p G (n + 1) (y (q.2⁻¹ • q.1))) (q.2⁻¹),
          continuous_partialTower_equivariant p G A n y hy⟩
      have hy' : ∀ (a : A × G) (b : G),
          (((ContinuousCohomology.MultiInd.functor (ZMod p) G (n + 1)).obj
              (trivialZModpRep p G)).ρ b) (y' a) =
            y' (b • a) := by
        intro a b
        have hrhs :
            y' (b • a) =
              (towerAsC p G (n + 1)
                ((((ContinuousCohomology.MultiInd.functor (ZMod p) G (n + 2)).obj
                    (trivialZModpRep p G)).ρ b)
                  (y (a.2⁻¹ • a.1))))
                (b * a.2⁻¹) := by
          calc
            y' (b • a)
                = (towerAsC p G (n + 1) (y ((b * a.2⁻¹) • a.1))) (b * a.2⁻¹) := by
                    change (towerAsC p G (n + 1) (y (((a.2 * b⁻¹)⁻¹) • a.1))) (((a.2 * b⁻¹)⁻¹)) =
                      (towerAsC p G (n + 1) (y ((b * a.2⁻¹) • a.1))) (b * a.2⁻¹)
                    simp [mul_assoc]
            _ = (towerAsC p G (n + 1) (y (b • (a.2⁻¹ • a.1)))) (b * a.2⁻¹) := by
                  simp [mul_smul]
            _ = (towerAsC p G (n + 1)
                  ((((ContinuousCohomology.MultiInd.functor (ZMod p) G (n + 2)).obj
                      (trivialZModpRep p G)).ρ b)
                    (y (a.2⁻¹ • a.1))))
                  (b * a.2⁻¹) := by
                    rw [← hy (a.2⁻¹ • a.1) b]
        rw [hrhs]
        change
          (((ContinuousCohomology.MultiInd.functor (ZMod p) G (n + 1)).obj
              (trivialZModpRep p G)).ρ b)
              ((towerAsC p G (n + 1) (y (a.2⁻¹ • a.1))) (a.2⁻¹)) =
            (towerAsC p G (n + 1)
              ((((ContinuousCohomology.MultiInd.functor (ZMod p) G (n + 2)).obj
                  (trivialZModpRep p G)).ρ b)
                (y (a.2⁻¹ • a.1))))
              (b * a.2⁻¹)
        have haction := ContinuousCohomology.Iobj_ρ_apply
          (R := ZMod p) (G := G)
          (X := ((ContinuousCohomology.MultiInd.functor (ZMod p) G (n + 1)).obj
            (trivialZModpRep p G)))
          (g := b)
          (f := towerAsC p G (n + 1) (y (a.2⁻¹ • a.1)))
          (x := b * a.2⁻¹)
        change
          (towerAsC p G (n + 1)
              ((((ContinuousCohomology.MultiInd.functor (ZMod p) G (n + 2)).obj
                  (trivialZModpRep p G)).ρ b)
                (y (a.2⁻¹ • a.1))))
              (b * a.2⁻¹) =
            (((ContinuousCohomology.MultiInd.functor (ZMod p) G (n + 1)).obj
                (trivialZModpRep p G)).ρ b)
              ((towerAsC p G (n + 1) (y (a.2⁻¹ • a.1)))
                (b⁻¹ * (b * a.2⁻¹))) at haction
        simpa only [inv_mul_cancel_left] using haction.symm
      let decomp : A × (Fin (n + 1) → G) → (A × G) × (Fin n → G) :=
        fun z => ((z.1, z.2 0), Fin.tail z.2)
      have hcont : Continuous (fun z : (A × G) × (Fin n → G) =>
          towerEval p G (n + 1) (y' z.1) (prefixProdTuple G n z.2)) :=
        ih (A := A × G) y' hy'
      have hdecomp : Continuous decomp := by
        have hfst : Continuous (fun z : A × (Fin (n + 1) → G) => (z.1, z.2 0)) :=
          Continuous.prodMk continuous_fst ((continuous_apply 0).comp continuous_snd)
        have htail : Continuous (fun z : A × (Fin (n + 1) → G) => Fin.tail z.2) :=
          continuous_snd.finTail
        exact Continuous.prodMk hfst htail
      have hcomp : Continuous (fun z : A × (Fin (n + 1) → G) =>
          towerEval p G (n + 1) (y' (z.1, z.2 0)) (prefixProdTuple G n (Fin.tail z.2))) := by
        convert hcont.comp hdecomp using 1 <;> rfl
      convert hcomp using 1
      funext z
      have hsmul : (z.2 0) • (z.1, z.2 0) = (z.1, (1 : G)) := by
        change (z.1, z.2 0 * (z.2 0)⁻¹) = (z.1, (1 : G))
        simp
      have hρ :
          (((ContinuousCohomology.MultiInd.functor (ZMod p) G (n + 1)).obj
              (trivialZModpRep p G)).ρ (z.2 0))
              (y' (z.1, z.2 0)) =
            (towerAsC p G (n + 1) (y z.1)) (1 : G) := by
        rw [hy' (z.1, z.2 0) (z.2 0), hsmul]
        simp [y']
      rw [show z.2 = Fin.cons (z.2 0) (Fin.tail z.2) by
        simpa using (Fin.cons_self_tail z.2).symm]
      rw [prefixProdTuple_cons]
      change towerEval p G (n + 1) ((towerAsC p G (n + 1) (y z.1)) (1 : G))
          (fun i : Fin (n + 1) => z.2 0 * prefixProdTuple G n (Fin.tail z.2) i) =
        towerEval p G (n + 1) (y' (z.1, z.2 0)) (prefixProdTuple G n (Fin.tail z.2))
      rw [← hρ]
      rw [towerEval_action]
      simp [mul_assoc]

theorem continuous_homogObj_prefixEval (p : ℕ) [Fact p.Prime] (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G] [CompactSpace G] [TotallyDisconnectedSpace G] (n : ℕ) (x : HomogObjType p G n) : Continuous (fun g : Fin n → G => towerEval p G (n + 1) x.1 (prefixProdTuple G n g)) := by
  let y : C(PUnit, HomogTower p G (n + 1)) := ContinuousMap.const _ x.1
  have hy :
      ∀ (a : PUnit) (b : G),
        (((ContinuousCohomology.MultiInd.functor (ZMod p) G (n + 1)).obj
            (trivialZModpRep p G)).ρ b) (y a) = y (b • a) := by
    intro a b
    have hx := x.2 b
    simp only [y] at hx ⊢
    exact hx
  have hcont := continuous_towerEval_prefixProd_equivariant p G PUnit n y hy
  have hpre : Continuous (fun g : Fin n → G => (PUnit.unit, g)) := by
    continuity
  exact hcont.comp hpre

theorem homogToInhomog_aux_data (p : ℕ) [Fact p.Prime] (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G] [CompactSpace G] [TotallyDisconnectedSpace G] : ∃ hi : ∀ n : ℕ, HomogObjType p G n →ₗ[ZMod p] InhomogeneousCochains.Cochain p G n, ∀ (n : ℕ) (x : HomogObjType p G n) (g : Fin n → G), (hi n x) g = towerEval p G (n + 1) x.1 (prefixProdTuple G n g) := by
  classical
  have h_eval_add :
      ∀ m (u v : HomogTower p G (m + 1)) (g0 : G),
        (towerAsC p G m (u + v)) g0 = (towerAsC p G m u) g0 + (towerAsC p G m v) g0 := by
    intro m u v g0
    cases m <;> rfl
  have h_eval_smul :
      ∀ m (a : ZMod p) (u : HomogTower p G (m + 1)) (g0 : G),
        (towerAsC p G m (a • u)) g0 = a • (towerAsC p G m u) g0 := by
    intro m a u g0
    cases m <;> rfl
  have towerEval_add :
      ∀ m (u v : HomogTower p G m) (g : Fin m → G),
        towerEval p G m (u + v) g = towerEval p G m u g + towerEval p G m v g := by
    intro m
    induction m with
    | zero =>
        intro u v g
        rfl
    | succ m ih =>
        intro u v g
        simp only [towerEval]
        rw [h_eval_add m u v (g 0)]
        exact ih _ _ _
  have towerEval_smul :
      ∀ m (a : ZMod p) (u : HomogTower p G m) (g : Fin m → G),
        towerEval p G m (a • u) g = a • towerEval p G m u g := by
    intro m
    induction m with
    | zero =>
        intro a u g
        rfl
    | succ m ih =>
        intro a u g
        simp only [towerEval]
        rw [h_eval_smul m a u (g 0)]
        exact ih _ _ _
  refine ⟨?_, ?_⟩
  intro n
  refine
    { toFun := fun x =>
        { toFun := fun g => towerEval p G (n + 1) x.1 (prefixProdTuple G n g)
          continuous_toFun := continuous_homogObj_prefixEval p G n x }
      map_add' := ?_
      map_smul' := ?_ }
  · intro x y
    ext g
    change towerEval p G (n + 1) (x.1 + y.1) (prefixProdTuple G n g) = _
    exact towerEval_add (n + 1) x.1 y.1 (prefixProdTuple G n g)
  · intro a x
    ext g
    change towerEval p G (n + 1) (a • x.1) (prefixProdTuple G n g) = _
    exact towerEval_smul (n + 1) a x.1 (prefixProdTuple G n g)
  · intro n x g
    rfl

theorem selectedHomogToInhomog_aux_apply (p : ℕ) [Fact p.Prime] (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G] [CompactSpace G] [TotallyDisconnectedSpace G] (n : ℕ) (x : HomogObjType p G n) (g : Fin n → G) : (selectedHomogToInhomog_aux p G n x) g = towerEval p G (n + 1) x.1 (prefixProdTuple G n g) := by
  classical
  have h := homogToInhomog_aux_data p G
  unfold selectedHomogToInhomog_aux
  simp only [dif_pos h]
  exact Classical.choose_spec h n x g

theorem partialProd_consecutiveDifferences (G : Type) [Group G] (n : ℕ) (g : Fin (n + 1) → G) : Fin.partialProd (fun k : Fin n => (g (Fin.castSucc k))⁻¹ * g k.succ) = fun i : Fin (n + 1) => (g 0)⁻¹ * g i := by
  ext i
  have h := congrArg (fun h : Fin (n + 1) → G => h i) (Fin.partialProd_left_inv g)
  simp only [Pi.smul_apply, smul_eq_mul] at h
  calc
    Fin.partialProd (fun k : Fin n => (g (Fin.castSucc k))⁻¹ * g k.succ) i =
        (g 0)⁻¹ * (g 0 * Fin.partialProd (fun k : Fin n => (g (Fin.castSucc k))⁻¹ * g k.succ) i) := by
          symm
          exact inv_mul_cancel_left (g 0) (Fin.partialProd (fun k : Fin n => (g (Fin.castSucc k))⁻¹ * g k.succ) i)
    _ = (g 0)⁻¹ * g i := by rw [h]

theorem homogObj_towerEval_leftMul (p : ℕ) [Fact p.Prime] (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] (n : ℕ) (x : HomogObjType p G n) (a : G) (g : Fin (n + 1) → G) : towerEval p G (n + 1) x.1 (fun i : Fin (n + 1) => a * g i) = towerEval p G (n + 1) x.1 g := by
  let rep : ℕ → TopRep (ZMod p) G
      | n => (ContinuousCohomology.MultiInd.functor (ZMod p) G n).obj
          (trivialZModpRep p G)
  have haux : ∀ n : ℕ, ∀ y : HomogTower p G n, ∀ a : G, ∀ g : Fin n → G,
      towerEval p G n ((((rep n).ρ a)) y) (fun i : Fin n => a * g i) = towerEval p G n y g := by
    intro n
    induction n with
    | zero =>
        intro y a g
        rfl
    | succ n ih =>
        intro y a g
        simp only [towerEval]
        have hhead : (towerAsC p G n ((((rep (n + 1)).ρ a)) y)) (a * g 0) =
            (((rep n).ρ a)) ((towerAsC p G n y) (g 0)) := by
          cases n with
          | zero =>
              change ((ContinuousCohomology.Iobj (ZMod p) G (rep 0)).ρ a) y (a * g 0) =
                  (((rep 0).ρ a)) ((towerAsC p G 0 y) (g 0))
              rw [ContinuousCohomology.Iobj_ρ_apply]
              simp only [mul_assoc, inv_mul_cancel_left]
              rfl
          | succ n =>
              change ((ContinuousCohomology.Iobj (ZMod p) G (rep (n + 1))).ρ a) y (a * g 0) =
                  (((rep (n + 1)).ρ a)) ((towerAsC p G (n + 1) y) (g 0))
              rw [ContinuousCohomology.Iobj_ρ_apply]
              simp only [mul_assoc, inv_mul_cancel_left]
              rfl
        rw [hhead]
        exact ih _ a (Fin.tail g)
  have hfixed : (((rep (n + 1)).ρ a)) x.1 = x.1 := x.2 a
  have h := haux (n + 1) x.1 a g
  rw [hfixed] at h
  exact h

theorem selectedInhomogToHomog_homogToInhomog_aux (p : ℕ) [Fact p.Prime] (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G] [CompactSpace G] [TotallyDisconnectedSpace G] (n : ℕ) : (selectedInhomogToHomog_aux p G n).comp (selectedHomogToInhomog_aux p G n) = (LinearMap.id : HomogObjType p G n →ₗ[ZMod p] HomogObjType p G n) := by
  have towerEval_ext :
      ∀ m (u v : HomogTower p G m),
        (∀ g : Fin m → G, towerEval p G m u g = towerEval p G m v g) → u = v := by
    intro m
    induction m with
    | zero =>
        intro u v h
        exact h (fun i => Fin.elim0 i)
    | succ m ih =>
        intro u v h
        have h' : towerAsC p G m u = towerAsC p G m v := by
          apply ContinuousMap.ext
          intro a
          apply ih
          intro g
          exact h (Fin.cons a g)
        cases m with
        | zero =>
            simpa [towerAsC] using h'
        | succ m =>
            simpa [towerAsC] using h'
  ext x
  apply Subtype.ext
  refine towerEval_ext (n + 1) _ _ ?_
  intro g
  rw [LinearMap.comp_apply, LinearMap.id_apply]
  rw [selectedInhomogToHomog_aux_apply]
  rw [selectedHomogToInhomog_aux_apply]
  have hprefix :
      prefixProdTuple G n (consecutiveDifferencesTuple G n g) =
        fun i : Fin (n + 1) => (g 0)⁻¹ * g i := by
    change Fin.partialProd (fun k : Fin n =>
      (g (Fin.castSucc k))⁻¹ * g k.succ) = _
    exact partialProd_consecutiveDifferences G n g
  rw [hprefix]
  simpa using homogObj_towerEval_leftMul p G n x (g 0)⁻¹ g

theorem inhomogToHomog_homogToInhomog (p : ℕ) [Fact p.Prime] (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G] [CompactSpace G] [TotallyDisconnectedSpace G] (n : ℕ) : (inhomogToHomog p G n).comp (homogToInhomog p G n) = (LinearMap.id : HomogObjType p G n →ₗ[ZMod p] HomogObjType p G n) := by
  simpa [inhomogToHomog, homogToInhomog] using selectedInhomogToHomog_homogToInhomog_aux p G n

theorem consecutiveDifferences_partialProd (G : Type) [Group G] (n : ℕ) (g : Fin n → G) : (fun k : Fin n => ((Fin.partialProd g) (Fin.castSucc k))⁻¹ * (Fin.partialProd g) k.succ) = g := by
  funext k
  rw [Fin.partialProd_succ]
  simp

theorem selectedHomogToInhomog_inhomogToHomog_aux (p : ℕ) [Fact p.Prime] (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G] [CompactSpace G] [TotallyDisconnectedSpace G] (n : ℕ) : (selectedHomogToInhomog_aux p G n).comp (selectedInhomogToHomog_aux p G n) = (LinearMap.id : InhomogeneousCochains.Cochain p G n →ₗ[ZMod p] InhomogeneousCochains.Cochain p G n) := by
  ext f g
  simp only [LinearMap.comp_apply, LinearMap.id_apply]
  rw [selectedHomogToInhomog_aux_apply, selectedInhomogToHomog_aux_apply]
  change f (fun k : Fin n =>
    ((Fin.partialProd g) (Fin.castSucc k))⁻¹ * (Fin.partialProd g) k.succ) = f g
  exact congrArg f (consecutiveDifferences_partialProd G n g)

theorem homogToInhomog_inhomogToHomog (p : ℕ) [Fact p.Prime] (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G] [CompactSpace G] [TotallyDisconnectedSpace G] (n : ℕ) : (homogToInhomog p G n).comp (inhomogToHomog p G n) = (LinearMap.id : InhomogeneousCochains.Cochain p G n →ₗ[ZMod p] InhomogeneousCochains.Cochain p G n) := by
  simpa only [homogToInhomog, inhomogToHomog] using
    selectedHomogToInhomog_inhomogToHomog_aux p G n

theorem consecutiveDifferences_succRemoveNth_prefixProd (G : Type) [Group G] (n : ℕ) (g : Fin (n + 1) → G) (j : Fin (n + 1)) : consecutiveDifferencesTuple G n (j.succ.removeNth (prefixProdTuple G (n + 1) g)) = Fin.contractNth j (· * ·) g := by
  ext k
  simpa [consecutiveDifferencesTuple, prefixProdTuple, Fin.removeNth] using Fin.inv_partialProd_mul_eq_contractNth g j k

theorem homogObjDiff_val_eq (p : ℕ) [Fact p.Prime] (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] (n : ℕ) (x : HomogObjType p G n) : (homogObjDiff p G n x).1 = (((ContinuousCohomology.MultiInd.d (ZMod p) G (n + 1)).app (trivialZModpRep p G)).hom x.1) := by
  exact TopRep.homogeneousCochains.d_apply
    (trivialZModpRep p G) n x

theorem neg_alternating_sum_shift (p : ℕ) [Fact p.Prime] (n : ℕ) (f : Fin n → ZMod p) : -((Finset.univ : Finset (Fin n)).sum (fun j : Fin n => (-1 : ZMod p) ^ ((j : ℕ) + 1) * f j)) = (Finset.univ : Finset (Fin n)).sum (fun j : Fin n => (-1 : ZMod p) ^ ((j : ℕ) + 1 + 1) * f j) := by
  induction n with
  | zero =>
      simp
  | succ n ih =>
      rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
      simpa [pow_succ, mul_assoc, add_assoc, add_left_comm, add_comm] using
        ih (fun i : Fin n => (-1 : ZMod p) * f i.succ)

theorem succSucc_removeNth_eq_cons_removeNth_tail (α : Type) (n : ℕ) (t : Fin (n + 3) → α) (j : Fin (n + 1)) : j.succ.succ.removeNth t = Fin.cons (t 0) (j.succ.removeNth (Fin.tail t)) := by
  have hins :
      Fin.insertNth j.succ.succ (t (j.succ.succ))
        (Fin.cons (t 0) (j.succ.removeNth (Fin.tail t))) = t := by
    rw [Fin.insertNth_succ_cons, ← Fin.cons_self_tail t]
    simpa using congrArg (Fin.cons (t 0)) (Fin.insertNth_self_removeNth j.succ (Fin.tail t))
  exact
    ((Fin.eq_insertNth_iff
        (p := j.succ.succ)
        (a := t (j.succ.succ))
        (f := Fin.cons (t 0) (j.succ.removeNth (Fin.tail t)))
        (g := t)).1 hins.symm).2

theorem towerEval_multiInd_d (p : ℕ) [Fact p.Prime] (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] (n : ℕ) (y : HomogTower p G (n + 1)) (t : Fin (n + 2) → G) : towerEval p G (n + 2) (((ContinuousCohomology.MultiInd.d (ZMod p) G (n + 1)).app (trivialZModpRep p G)).hom y) t = towerEval p G (n + 1) y (Fin.tail t) + ((Finset.univ : Finset (Fin (n + 1))).sum (fun j : Fin (n + 1) => (-1 : ZMod p) ^ ((j : ℕ) + 1) • towerEval p G (n + 1) y (j.succ.removeNth t))) := by
  have towerEval_sub : ∀ m (a b : HomogTower p G m) (u : Fin m → G),
      towerEval p G m (a - b) u = towerEval p G m a u - towerEval p G m b u := by
    have towerAsC_sub : ∀ m (a b : HomogTower p G (m + 1)) (x : G),
        towerAsC p G m (a - b) x =
          towerAsC p G m a x - towerAsC p G m b x := by
      intro m a b x
      cases m <;> rfl
    intro m
    induction m with
    | zero =>
        intro a b u
        rfl
    | succ m ih =>
        intro a b u
        change towerEval p G m
            ((towerAsC p G m (a - b)) (u 0)) (Fin.tail u) = _
        rw [towerAsC_sub]
        exact ih _ _ _
  induction n with
  | zero =>
      change C(G, ZMod p) at y
      rw [ContinuousCohomology.MultiInd.d_succ, ContinuousCohomology.MultiInd.d_zero]
      let X : TopRep (ZMod p) G :=
        trivialZModpRep p G
      let A :
          ContinuousCohomology.MultiInd.functor (ZMod p) G 1 ⟶
            ContinuousCohomology.MultiInd.functor (ZMod p) G 2 :=
        (ContinuousCohomology.MultiInd.functor (ZMod p) G 1).whiskerLeft
          (ContinuousCohomology.const (ZMod p) G)
      let B :
          ContinuousCohomology.MultiInd.functor (ZMod p) G 1 ⟶
            ContinuousCohomology.MultiInd.functor (ZMod p) G 2 :=
        CategoryTheory.Functor.whiskerRight (ContinuousCohomology.const (ZMod p) G)
          (ContinuousCohomology.I (ZMod p) G)
      change towerEval p G 2 (((A - B).app X).hom y) t =
        towerEval p G 1 y (Fin.tail t) +
          ((Finset.univ : Finset (Fin 1)).sum (fun j : Fin 1 =>
            (-1 : ZMod p) ^ ((j : ℕ) + 1) • towerEval p G 1 y (j.succ.removeNth t)))
      have hy : ((A - B).app X).hom y = (A.app X).hom y - (B.app X).hom y := by
        simpa [TopRep.hom_sub, ContIntertwiningMap.sub_apply] using
          congrArg (fun f => f.hom y) (CategoryTheory.NatTrans.app_sub X A B)
      have hsub : towerEval p G 2 (((A - B).app X).hom y) t =
          towerEval p G 2 ((A.app X).hom y) t - towerEval p G 2 ((B.app X).hom y) t := by
        rw [hy, towerEval_sub]
      have hA : towerEval p G 2 ((A.app X).hom y) t = y (Fin.tail t 0) := by
        rfl
      have hB : towerEval p G 2 ((B.app X).hom y) t = y (Fin.removeNth 1 t 0) := by
        rfl
      rw [hsub, hA, hB, Fin.sum_univ_one]
      simp [Fin.removeNth_zero, sub_eq_add_neg, towerEval, towerAsC]
  | succ n ih =>
      let X : TopRep (ZMod p) G :=
        trivialZModpRep p G
      rw [ContinuousCohomology.MultiInd.d_succ]
      let A :
          ContinuousCohomology.MultiInd.functor (ZMod p) G (n + 2) ⟶
            ContinuousCohomology.MultiInd.functor (ZMod p) G (n + 3) :=
        (ContinuousCohomology.MultiInd.functor (ZMod p) G (n + 2)).whiskerLeft
          (ContinuousCohomology.const (ZMod p) G)
      let B :
          ContinuousCohomology.MultiInd.functor (ZMod p) G (n + 2) ⟶
            ContinuousCohomology.MultiInd.functor (ZMod p) G (n + 3) :=
        CategoryTheory.Functor.whiskerRight
          (ContinuousCohomology.MultiInd.d (ZMod p) G (n + 1))
          (ContinuousCohomology.I (ZMod p) G)
      let y0 : HomogTower p G (n + 1) := (towerAsC p G (n + 1) y) (t 0)
      change towerEval p G (n + 3) (((A - B).app X).hom y) t =
        towerEval p G (n + 2) y (Fin.tail t) +
          ((Finset.univ : Finset (Fin (n + 2))).sum (fun j : Fin (n + 2) =>
            (-1 : ZMod p) ^ ((j : ℕ) + 1) • towerEval p G (n + 2) y (j.succ.removeNth t)))
      have hy : ((A - B).app X).hom y = (A.app X).hom y - (B.app X).hom y := by
        simpa [TopRep.hom_sub, ContIntertwiningMap.sub_apply] using
          congrArg (fun f => f.hom y) (CategoryTheory.NatTrans.app_sub X A B)
      have hsub : towerEval p G (n + 3) (((A - B).app X).hom y) t =
          towerEval p G (n + 3) ((A.app X).hom y) t - towerEval p G (n + 3) ((B.app X).hom y) t := by
        rw [hy, towerEval_sub]
      have hA : towerEval p G (n + 3) ((A.app X).hom y) t = towerEval p G (n + 2) y (Fin.tail t) := by
        rfl
      have hB0 : towerEval p G (n + 3) ((B.app X).hom y) t =
          towerEval p G (n + 2)
            (((ContinuousCohomology.MultiInd.d (ZMod p) G (n + 1)).app X).hom y0)
            (Fin.tail t) := by
        rfl
      have hih := ih y0 (Fin.tail t)
      have hremove1 : towerEval p G (n + 2) y ((0 : Fin (n + 2)).succ.removeNth t) =
          towerEval p G (n + 1) y0 (Fin.tail (Fin.tail t)) := by
        rfl
      have hshift (j : Fin (n + 1)) :
          towerEval p G (n + 2) y (j.succ.succ.removeNth t) =
            towerEval p G (n + 1) y0 (j.succ.removeNth (Fin.tail t)) := by
        rw [succSucc_removeNth_eq_cons_removeNth_tail]
        rfl
      let f : Fin (n + 1) → ZMod p := fun j =>
        towerEval p G (n + 1) y0 (j.succ.removeNth (Fin.tail t))
      have hs :
          -((Finset.univ : Finset (Fin (n + 1))).sum
              (fun j : Fin (n + 1) => (-1 : ZMod p) ^ ((j : ℕ) + 1) • f j)) =
            (Finset.univ : Finset (Fin (n + 1))).sum
              (fun j : Fin (n + 1) => (-1 : ZMod p) ^ ((j : ℕ) + 1 + 1) • f j) := by
        simpa [f, smul_eq_mul] using neg_alternating_sum_shift p (n + 1) f
      rw [hsub, hA, hB0, hih, sub_eq_add_neg, neg_add]
      conv_rhs => rw [Fin.sum_univ_succ]
      rw [hs]
      congr 1
      rw [hremove1]
      simp [pow_one]
      apply Finset.sum_congr rfl
      intro i hi
      rw [hshift]

theorem towerEval_homogObjDiff_prefixProd (p : ℕ) [Fact p.Prime] (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] (n : ℕ) (x : HomogObjType p G n) (g : Fin (n + 1) → G) : towerEval p G (n + 2) ((homogObjDiff p G n x).1) (prefixProdTuple G (n + 1) g) = towerEval p G (n + 1) x.1 (Fin.tail (prefixProdTuple G (n + 1) g)) + ((Finset.univ : Finset (Fin (n + 1))).sum (fun j : Fin (n + 1) => (-1 : ZMod p) ^ ((j : ℕ) + 1) • towerEval p G (n + 1) x.1 (j.succ.removeNth (prefixProdTuple G (n + 1) g)))) := by
  rw [homogObjDiff_val_eq p G n x]
  simpa using towerEval_multiInd_d p G n x.1 (prefixProdTuple G (n + 1) g)

theorem selectedInhomogToHomog_comm_d_aux (p : ℕ) [Fact p.Prime] (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G] [CompactSpace G] [TotallyDisconnectedSpace G] (n : ℕ) : (homogObjDiff p G n).comp (selectedInhomogToHomog_aux p G n) = (selectedInhomogToHomog_aux p G (n + 1)).comp (InhomogeneousCochains.d p G n) := by
  classical
  have hT :
      (selectedHomogToInhomog_aux p G (n + 1)).comp
          ((homogObjDiff p G n).comp (selectedInhomogToHomog_aux p G n)) =
        (selectedHomogToInhomog_aux p G (n + 1)).comp
          ((selectedInhomogToHomog_aux p G (n + 1)).comp
            (InhomogeneousCochains.d p G n)) := by
    ext f g
    simp only [LinearMap.comp_apply]
    conv_lhs =>
      rw [selectedHomogToInhomog_aux_apply]
      rw [towerEval_homogObjDiff_prefixProd]
    have hcp :
        consecutiveDifferencesTuple G (n + 1) (prefixProdTuple G (n + 1) g) = g := by
      change (fun k : Fin (n + 1) =>
        ((Fin.partialProd g) (Fin.castSucc k))⁻¹ * (Fin.partialProd g) k.succ) = g
      exact consecutiveDifferences_partialProd G (n + 1) g
    conv_rhs =>
      rw [selectedHomogToInhomog_aux_apply]
      rw [selectedInhomogToHomog_aux_apply]
      rw [hcp]
    have htail :
        Fin.tail (prefixProdTuple G (n + 1) g) =
          fun i : Fin (n + 1) => g 0 * prefixProdTuple G n (Fin.tail g) i := by
      funext i
      change Fin.partialProd g i.succ = g 0 * Fin.partialProd (Fin.tail g) i
      exact Fin.partialProd_succ' g i
    have hhead :
        towerEval p G (n + 1) ((selectedInhomogToHomog_aux p G n f).1)
            (Fin.tail (prefixProdTuple G (n + 1) g)) =
          f (Fin.tail g) := by
      rw [htail]
      rw [homogObj_towerEval_leftMul]
      rw [← selectedHomogToInhomog_aux_apply]
      change
        (((selectedHomogToInhomog_aux p G n).comp (selectedInhomogToHomog_aux p G n)) f)
            (Fin.tail g) = f (Fin.tail g)
      rw [selectedHomogToInhomog_inhomogToHomog_aux]
      rfl
    rw [hhead]
    have hsum :
        ∀ j : Fin (n + 1),
          towerEval p G (n + 1) ((selectedInhomogToHomog_aux p G n f).1)
              (j.succ.removeNth (prefixProdTuple G (n + 1) g)) =
            f (Fin.contractNth j (· * ·) g) := by
      intro j
      rw [selectedInhomogToHomog_aux_apply]
      rw [consecutiveDifferences_succRemoveNth_prefixProd]
    rw [InhomogeneousCochains.d_apply,
      InhomogeneousCochains.dAux.toFun]
    simp [hsum]
    rfl
  have h := congrArg (fun L => (selectedInhomogToHomog_aux p G (n + 1)).comp L) hT
  repeat rw [← LinearMap.comp_assoc] at h
  rw [selectedInhomogToHomog_homogToInhomog_aux] at h
  simp only [LinearMap.id_comp] at h
  exact h

theorem inhomogToHomog_comm_d (p : ℕ) [Fact p.Prime] (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G] [CompactSpace G] [TotallyDisconnectedSpace G] (n : ℕ) : (homogObjDiff p G n).comp (inhomogToHomog p G n) = (inhomogToHomog p G (n + 1)).comp (InhomogeneousCochains.d p G n) := by
  simpa [inhomogToHomog] using selectedInhomogToHomog_comm_d_aux p G n

noncomputable def inhomogCohomology_complexHomologyEquiv (p : ℕ) [Fact p.Prime] (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] (n : ℕ) :
    InhomogeneousClassAPI.Cohomology p G n ≃ₗ[ZMod p] (((InhomogeneousCochains.complex p G).homology n) : Type) := by
  classical
  let B : Submodule (ZMod p) (InhomogeneousCochains.Cochain p G n) :=
    LinearMap.ker (((InhomogeneousCochains.complex p G).sc n).g.hom)
  have hker : B = InhomogeneousClassAPI.Cocycles p G n := by
    change (ModuleCat.Hom.hom ((InhomogeneousCochains.complex p G).d n ((ComplexShape.up ℕ).next n))).ker =
      (InhomogeneousCochains.d p G n).ker
    rw [CochainComplex.next]
    simp [InhomogeneousCochains.complex]
    rfl
  have hf_range :
      LinearMap.range (((InhomogeneousCochains.complex p G).sc n).f.hom) =
        InhomogeneousClassAPI.Coboundaries p G n := by
    cases n with
    | zero =>
        change LinearMap.range (ModuleCat.Hom.hom ((InhomogeneousCochains.complex p G).d ((ComplexShape.up ℕ).prev 0) 0)) = ⊥
        rw [CochainComplex.prev_nat_zero]
        simp [InhomogeneousCochains.complex]
        change LinearMap.range (0 : InhomogeneousCochains.Cochain p G 0 →ₗ[ZMod p] InhomogeneousCochains.Cochain p G 0) = ⊥
        exact LinearMap.range_zero
    | succ m =>
        change LinearMap.range (ModuleCat.Hom.hom ((InhomogeneousCochains.complex p G).d ((ComplexShape.up ℕ).prev (m + 1)) (m + 1))) =
          LinearMap.range (InhomogeneousCochains.d p G m)
        rw [CochainComplex.prev_nat_succ]
        simp [InhomogeneousCochains.complex]
        rfl
  have hbnd1 :
      LinearMap.range (((InhomogeneousCochains.complex p G).sc n).moduleCatToCycles) =
        (InhomogeneousClassAPI.Coboundaries p G n).comap B.subtype := by
    ext x
    constructor
    · rintro ⟨y, rfl⟩
      change
        ((((InhomogeneousCochains.complex p G).sc n).f.hom y :
          (InhomogeneousCochains.complex p G).X n) ∈
            InhomogeneousClassAPI.Coboundaries p G n)
      rw [← hf_range]
      exact ⟨y, rfl⟩
    · intro hx
      change ((x.1 : (InhomogeneousCochains.complex p G).X n) ∈
        InhomogeneousClassAPI.Coboundaries p G n) at hx
      rw [← hf_range] at hx
      rcases hx with ⟨y, hy⟩
      refine ⟨y, ?_⟩
      apply Subtype.ext
      exact hy
  let e : B ≃ₗ[ZMod p] InhomogeneousClassAPI.Cocycles p G n :=
    LinearEquiv.ofEq _ _ hker
  have hmap :
      ((InhomogeneousClassAPI.Coboundaries p G n).comap B.subtype).map
        (e : B →ₗ[ZMod p] InhomogeneousClassAPI.Cocycles p G n) =
      InhomogeneousClassAPI.coboundariesInCocycles p G n := by
    ext x
    constructor
    · intro hx
      rcases hx with ⟨y, hy, rfl⟩
      simpa [e, InhomogeneousClassAPI.coboundariesInCocycles] using hy
    · intro hx
      refine ⟨e.symm x, ?_, ?_⟩
      · simpa [e, InhomogeneousClassAPI.coboundariesInCocycles] using hx
      · exact e.apply_symm_apply x
  let hrange :
      (LinearMap.range (((InhomogeneousCochains.complex p G).sc n).moduleCatToCycles)).map
        (e : B →ₗ[ZMod p] InhomogeneousClassAPI.Cocycles p G n) =
      InhomogeneousClassAPI.coboundariesInCocycles p G n := by
    rw [hbnd1]
    exact hmap
  let eQ :
      (B ⧸ LinearMap.range (((InhomogeneousCochains.complex p G).sc n).moduleCatToCycles)) ≃ₗ[ZMod p]
        InhomogeneousClassAPI.Cohomology p G n :=
    Submodule.Quotient.equiv
      (LinearMap.range (((InhomogeneousCochains.complex p G).sc n).moduleCatToCycles))
      (InhomogeneousClassAPI.coboundariesInCocycles p G n)
      e hrange
  let eH :
      (B ⧸ LinearMap.range (((InhomogeneousCochains.complex p G).sc n).moduleCatToCycles)) ≃ₗ[ZMod p]
        (((InhomogeneousCochains.complex p G).sc n).homology : Type) :=
    (((InhomogeneousCochains.complex p G).sc n).moduleCatHomologyIso.symm.toLinearEquiv)
  exact eQ.symm.trans eH

theorem inhomogCohomology_complexHomology_exists (p : ℕ) [Fact p.Prime] (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] (n : ℕ) :
    Nonempty (InhomogeneousClassAPI.Cohomology p G n ≃ₗ[ZMod p] (((InhomogeneousCochains.complex p G).homology n) : Type)) :=
  ⟨inhomogCohomology_complexHomologyEquiv p G n⟩

noncomputable def cohomologyIso (p : ℕ) [Fact p.Prime] (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G] [CompactSpace G] [TotallyDisconnectedSpace G] (n : ℕ) :
    InhomogeneousClassAPI.Cohomology p G n ≃ₗ[ZMod p]
      (continuousCohomology n (trivialZModpRep p G) : Type) := by
  classical
  let F := (CategoryTheory.forget₂ (TopModuleCat (ZMod p)) (ModuleCat (ZMod p)))
  let Kinh : CochainComplex (ModuleCat (ZMod p)) ℕ :=
    InhomogeneousCochains.complex p G
  let KhomTop : CochainComplex (TopModuleCat (ZMod p)) ℕ :=
    TopRep.homogeneousCochains (trivialZModpRep p G)
  let Khom : CochainComplex (ModuleCat (ZMod p)) ℕ :=
    (F.mapHomologicalComplex _).obj KhomTop
  let e₁ : InhomogeneousClassAPI.Cohomology p G n ≃ₗ[ZMod p] (Kinh.homology n : Type) :=
    inhomogCohomology_complexHomologyEquiv p G n
  let ecomp : ∀ i, Kinh.X i ≅ Khom.X i := fun i =>
    (LinearEquiv.ofLinearMap (inhomogToHomog p G i) (homogToInhomog p G i)
      (inhomogToHomog_homogToInhomog p G i)
      (homogToInhomog_inhomogToHomog p G i)).toModuleIso
  let eK : Kinh ≅ Khom :=
    HomologicalComplex.Hom.isoOfComponents ecomp (by
      intro i j hij
      obtain rfl : i + 1 = j := by simpa using hij
      dsimp [ecomp]
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro x
      change (KhomTop.d i (i + 1)).hom.toLinearMap
          (inhomogToHomog p G i x) =
        inhomogToHomog p G (i + 1) ((Kinh.d i (i + 1)).hom x)
      have hl := LinearMap.congr_fun (homogObjDiff_eq_forgotten_d p G i)
        (inhomogToHomog p G i x)
      have hmid := LinearMap.congr_fun (inhomogToHomog_comm_d p G i) x
      change homogObjDiff p G i (inhomogToHomog p G i x) =
        inhomogToHomog p G (i + 1) (InhomogeneousCochains.d p G i x) at hmid
      have hr : (Kinh.d i (i + 1)).hom x = InhomogeneousCochains.d p G i x := by
        apply InhomogeneousCochains.Cochain.ext
        intro g
        simp only [Kinh, InhomogeneousCochains.complex, CochainComplex.of_d]
        exact Eq.refl _
      exact hl.symm.trans (hmid.trans (congrArg (inhomogToHomog p G (i + 1)) hr.symm)))
  let e₂ : (Kinh.homology n : Type) ≃ₗ[ZMod p] (Khom.homology n : Type) :=
    (HomologicalComplex.homologyMapIso (K := Kinh) (L := Khom) eK n).toLinearEquiv
  let e₃ : (Khom.homology n : Type) ≃ₗ[ZMod p]
      (continuousCohomology n (trivialZModpRep p G) : Type) :=
    (((HomologicalComplex.sc (K := KhomTop) n).mapHomologyIso F).toLinearEquiv)
  exact e₁.trans (e₂.trans e₃)

theorem cohomologyIso_exists (p : ℕ) [Fact p.Prime] (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G] [CompactSpace G] [TotallyDisconnectedSpace G] (n : ℕ) :
    Nonempty (InhomogeneousClassAPI.Cohomology p G n ≃ₗ[ZMod p]
      (continuousCohomology n (trivialZModpRep p G) : Type)) :=
  ⟨cohomologyIso p G n⟩

noncomputable abbrev HomogObj (p : ℕ) [Fact p.Prime] (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] (n : ℕ) : TopModuleCat (ZMod p) :=
  (TopRep.homogeneousCochains (trivialZModpRep p G)).X n

theorem towerEval_prefixProd_cons (p : ℕ) [Fact p.Prime] (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] (n : ℕ) (x : HomogObjType p G (n + 1)) (a : G) (g : Fin n → G) : towerEval p G (n + 2) x.1 (prefixProdTuple G (n + 1) (Fin.cons a g)) = towerEval p G (n + 1) ((towerAsC p G (n + 1) x.1) a⁻¹) (prefixProdTuple G n g) := by
  rw [prefixProdTuple_cons]
  have htranslate :
      Fin.cons (1 : G) (fun i : Fin (n + 1) => a * prefixProdTuple G n g i) =
        (fun i : Fin (n + 2) => a * ((Fin.cons a⁻¹ (prefixProdTuple G n g) : Fin (n + 2) → G) i)) := by
    funext i
    refine Fin.cases ?h0 ?hs i
    · simpa using (mul_inv_cancel a).symm
    · intro j
      simp only [Fin.cons_succ]
  rw [htranslate]
  rw [homogObj_towerEval_leftMul]
  simp only [towerEval, Fin.cons_zero, Fin.tail_cons]

noncomputable def inhomogCochainPullback (p : ℕ) [Fact p.Prime]
    (G H : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    (f : G →* H) (hf : Continuous f) (n : ℕ) :
    InhomogeneousCochains.Cochain p H n →ₗ[ZMod p]
      InhomogeneousCochains.Cochain p G n :=
  { toFun := fun φ =>
      φ.comp ⟨fun gs : Fin n → G => fun i : Fin n => f (gs i), by
        simpa using continuous_pi fun i : Fin n => hf.comp (continuous_apply i)⟩
    map_add' := by intro φ ψ; rfl
    map_smul' := by intro a φ; rfl }

theorem inhomogToHomog_natural (p : ℕ) [Fact p.Prime]
    (G H : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    (f : G →* H) (hf : Continuous f) (n : ℕ) :
    ∀ (φ : InhomogeneousCochains.Cochain p H n)
      (g : Fin (n + 1) → G),
      towerEval p G (n + 1)
        (inhomogToHomog p G n
          (inhomogCochainPullback p G H f hf n φ)).1 g =
      towerEval p H (n + 1)
        (inhomogToHomog p H n φ).1 (fun i => f (g i)) := by
  intro φ g
  simp only [inhomogToHomog]
  rw [selectedInhomogToHomog_aux_apply, selectedInhomogToHomog_aux_apply]
  change φ (fun i : Fin n => f ((consecutiveDifferencesTuple G n g) i)) =
    φ (consecutiveDifferencesTuple H n fun i => f (g i))
  congr 1
  funext i
  simp [consecutiveDifferencesTuple, map_mul]

theorem inhomogCochainPullback_contractNth
    (G H : Type) [Group G] [Group H] (f : G →* H)
    (n : ℕ) (j : Fin (n + 1)) (g : Fin (n + 1) → G) :
    (fun i : Fin n => f ((Fin.contractNth j (· * ·) g) i)) =
      Fin.contractNth j (· * ·) (fun i => f (g i)) := by
  ext i
  exact congrFun
    (Fin.comp_contractNth (opα := (· * ·)) (opβ := (· * ·))
      (f := f) (hf := fun x y => map_mul f x y) j g) i

theorem inhomogCochainPullback_comm_d (p : ℕ) [Fact p.Prime]
    (G H : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    (f : G →* H) (hf : Continuous f) (n : ℕ) :
    (InhomogeneousCochains.d p G n).comp
      (inhomogCochainPullback p G H f hf n) =
    (inhomogCochainPullback p G H f hf (n + 1)).comp
      (InhomogeneousCochains.d p H n) := by
  ext φ g
  change
    φ (fun i : Fin n => f (g i.succ)) +
      (Finset.univ : Finset (Fin (n + 1))).sum
        (fun j : Fin (n + 1) =>
          (-1 : ZMod p) ^ ((j : ℕ) + 1) •
            φ (fun i : Fin n => f ((Fin.contractNth j (· * ·) g) i))) =
    φ (fun i : Fin n => f (g i.succ)) +
      (Finset.univ : Finset (Fin (n + 1))).sum
        (fun j : Fin (n + 1) =>
          (-1 : ZMod p) ^ ((j : ℕ) + 1) •
            φ (Fin.contractNth j (· * ·) (fun i => f (g i))))
  congr 1
  refine Finset.sum_congr rfl ?_
  intro j _
  congr 1
  exact congrArg φ (inhomogCochainPullback_contractNth G H f n j g)

noncomputable def inhomogComplexMap (p : ℕ) [Fact p.Prime]
    (G H : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    (f : G →* H) (hf : Continuous f) :
    InhomogeneousCochains.complex p H ⟶
      InhomogeneousCochains.complex p G where
  f n := ModuleCat.ofHom (inhomogCochainPullback p G H f hf n)
  comm' n m hij := by
    obtain rfl : n + 1 = m := by simpa using hij
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro φ
    apply InhomogeneousCochains.Cochain.ext
    intro g
    simp only [ModuleCat.hom_comp, ModuleCat.hom_ofHom,
      InhomogeneousCochains.complex, CochainComplex.of_d]
    exact congrArg (fun q => q g)
      (LinearMap.congr_fun
        (inhomogCochainPullback_comm_d p G H f hf n) φ)

theorem inhomogCochainPullback_ofProd (p : ℕ) [Fact p.Prime]
    (G H : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    (f : G →* H) (hf : Continuous f) (ω : C(H × H, ZMod p)) :
    inhomogCochainPullback p G H f hf 2 (InhomogeneousClassAPI.ofProd p H ω) =
      InhomogeneousClassAPI.ofProd p G
        (ω.comp ⟨fun gh : G × G => (f gh.1, f gh.2), by continuity⟩) := by
  ext g
  rfl

theorem cochainsMapTrivial_inhomogToHomog (p : ℕ) [Fact p.Prime]
    (G H : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    (f : G →* H) (hf : Continuous f) (n : ℕ)
    (φ : InhomogeneousCochains.Cochain p H n) :
    (((ContinuousCohomology.cochainsMapTrivial (ZMod p) f hf
        (TopModuleCat.of (ZMod p) (ZMod p))).f n).hom)
      (inhomogToHomog p H n φ) =
    inhomogToHomog p G n (inhomogCochainPullback p G H f hf n φ) := by
  have hmap :
      ∀ m (x : HomogTower p H m) (g : Fin m → G),
        towerEval p G m
            ((ContinuousCohomology.multiIndMap (ZMod p) f hf m
              (trivialZModpRep p H)).hom x) g =
          towerEval p H m x (fun i => f (g i)) := by
    intro m
    induction m with
    | zero =>
        intro x g
        rfl
    | succ m ih =>
        intro x g
        have hhead' :
            (towerAsC p G m
                (((ContinuousCohomology.multiIndMap (ZMod p) f hf (m + 1)
                    (trivialZModpRep p H)).hom x)))
                (g 0) =
              ((ContinuousCohomology.multiIndMap (ZMod p) f hf m
                  (trivialZModpRep p H)).hom
                ((towerAsC p H m x) (f (g 0)))) := by
          cases m <;> rfl
        change towerEval p G m
            ((towerAsC p G m
              ((ContinuousCohomology.multiIndMap (ZMod p) f hf (m + 1)
                (trivialZModpRep p H)).hom x)) (g 0)) (Fin.tail g) =
          towerEval p H m ((towerAsC p H m x) (f (g 0)))
            (fun i => f (Fin.tail g i))
        rw [hhead']
        simpa using ih ((towerAsC p H m x) (f (g 0))) (Fin.tail g)
  apply Subtype.ext
  have towerAsC_inj :
      ∀ (m : ℕ) {x y : HomogTower p G (m + 1)},
        towerAsC p G m x = towerAsC p G m y → x = y := by
    intro m x y hh
    cases m <;> exact hh
  have rec_ext :
      ∀ (m : ℕ) (u v : HomogTower p G m),
        (∀ g : Fin m → G, towerEval p G m u g = towerEval p G m v g) → u = v := by
    intro m
    induction m with
    | zero =>
        intro u v hh
        simpa [towerEval] using hh Fin.elim0
    | succ m ih =>
        intro u v hh
        apply towerAsC_inj m
        apply DFunLike.ext
        intro b
        apply ih
        intro g
        simpa [towerEval] using hh (Fin.cons b g)
  apply rec_ext (n + 1) _ _
  intro g
  change towerEval p G (n + 1)
      ((ContinuousCohomology.multiIndMap (ZMod p) f hf (n + 1)
        (trivialZModpRep p H)).hom
        ((inhomogToHomog p H n φ).1)) g =
    towerEval p G (n + 1) ((inhomogToHomog p G n (inhomogCochainPullback p G H f hf n φ)).1) g
  rw [hmap (n + 1) ((inhomogToHomog p H n φ).1) g]
  exact (inhomogToHomog_natural p G H f hf n φ g).symm

noncomputable def inhomogClassCycleRep (p : ℕ) [Fact p.Prime]
    (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (ω : C(G × G, ZMod p))
    (hω : InhomogeneousClassAPI.IsCocycle2 p G ω) :
    ((InhomogeneousCochains.complex p G).cycles 2 : Type) := by
  classical
  let K := InhomogeneousCochains.complex p G
  let B : Submodule (ZMod p) (InhomogeneousCochains.Cochain p G 2) :=
    LinearMap.ker ((K.sc 2).g.hom)
  have hker : B = InhomogeneousClassAPI.Cocycles p G 2 := by
    change (ModuleCat.Hom.hom (K.d 2 ((ComplexShape.up ℕ).next 2))).ker =
      (InhomogeneousCochains.d p G 2).ker
    rw [CochainComplex.next]
    simp [K, InhomogeneousCochains.complex]
    rfl
  let e : B ≃ₗ[ZMod p] InhomogeneousClassAPI.Cocycles p G 2 :=
    LinearEquiv.ofEq _ _ hker
  exact (K.sc 2).moduleCatCyclesIso.inv
    (e.symm (InhomogeneousClassAPI.ofIsCocycle2 p G ω hω))

theorem inhomogCohomology_complexHomologyEquiv_classMap_ofIsCocycle2
    (p : ℕ) [Fact p.Prime]
    (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (ω : C(G × G, ZMod p))
    (hω : InhomogeneousClassAPI.IsCocycle2 p G ω) :
    (inhomogCohomology_complexHomologyEquiv p G 2)
      (InhomogeneousClassAPI.classMap p G 2
        (InhomogeneousClassAPI.ofIsCocycle2 p G ω hω)) =
      ((InhomogeneousCochains.complex p G).homologyπ 2).hom
        (inhomogClassCycleRep p G ω hω) := by
  classical
  let K := InhomogeneousCochains.complex p G
  let B : Submodule (ZMod p) (InhomogeneousCochains.Cochain p G 2) :=
    LinearMap.ker ((K.sc 2).g.hom)
  have hker : B = InhomogeneousClassAPI.Cocycles p G 2 := by
    change (ModuleCat.Hom.hom (K.d 2 ((ComplexShape.up ℕ).next 2))).ker =
      (InhomogeneousCochains.d p G 2).ker
    rw [CochainComplex.next]
    simp [K, InhomogeneousCochains.complex]
    rfl
  have hf_range :
      LinearMap.range (((InhomogeneousCochains.complex p G).sc 2).f.hom) =
        InhomogeneousClassAPI.Coboundaries p G 2 := by
    change LinearMap.range (ModuleCat.Hom.hom ((InhomogeneousCochains.complex p G).d
      ((ComplexShape.up ℕ).prev (1 + 1)) (1 + 1))) =
      LinearMap.range (InhomogeneousCochains.d p G 1)
    rw [CochainComplex.prev_nat_succ]
    simp [InhomogeneousCochains.complex]
    rfl
  have hbnd1 :
      LinearMap.range
          (((InhomogeneousCochains.complex p G).sc 2).moduleCatToCycles) =
        (InhomogeneousClassAPI.Coboundaries p G 2).comap B.subtype := by
    ext x
    constructor
    · rintro ⟨y, rfl⟩
      change ((((InhomogeneousCochains.complex p G).sc 2).f.hom y :
        (InhomogeneousCochains.complex p G).X 2) ∈
          InhomogeneousClassAPI.Coboundaries p G 2)
      rw [← hf_range]
      exact ⟨y, rfl⟩
    · intro hx
      change ((x.1 : (InhomogeneousCochains.complex p G).X 2) ∈
        InhomogeneousClassAPI.Coboundaries p G 2) at hx
      rw [← hf_range] at hx
      rcases hx with ⟨y, hy⟩
      refine ⟨y, ?_⟩
      apply Subtype.ext
      exact hy
  let e : B ≃ₗ[ZMod p] InhomogeneousClassAPI.Cocycles p G 2 :=
    LinearEquiv.ofEq _ _ hker
  have hmap :
      ((InhomogeneousClassAPI.Coboundaries p G 2).comap B.subtype).map
        (e : B →ₗ[ZMod p] InhomogeneousClassAPI.Cocycles p G 2) =
      InhomogeneousClassAPI.coboundariesInCocycles p G 2 := by
    ext x
    constructor
    · intro hx
      rcases hx with ⟨y, hy, rfl⟩
      simpa [e, InhomogeneousClassAPI.coboundariesInCocycles] using hy
    · intro hx
      refine ⟨e.symm x, ?_, ?_⟩
      · simpa [e, InhomogeneousClassAPI.coboundariesInCocycles] using hx
      · exact e.apply_symm_apply x
  have hrange :
      (LinearMap.range
          (((InhomogeneousCochains.complex p G).sc 2).moduleCatToCycles)).map
        (e : B →ₗ[ZMod p] InhomogeneousClassAPI.Cocycles p G 2) =
      InhomogeneousClassAPI.coboundariesInCocycles p G 2 := by
    rw [hbnd1]
    exact hmap
  let eQ :
      (B ⧸ LinearMap.range
          (((InhomogeneousCochains.complex p G).sc 2).moduleCatToCycles)) ≃ₗ[ZMod p]
        InhomogeneousClassAPI.Cohomology p G 2 :=
    Submodule.Quotient.equiv
      (LinearMap.range
        (((InhomogeneousCochains.complex p G).sc 2).moduleCatToCycles))
      (InhomogeneousClassAPI.coboundariesInCocycles p G 2)
      e hrange
  let eH :
      (B ⧸ LinearMap.range
          (((InhomogeneousCochains.complex p G).sc 2).moduleCatToCycles)) ≃ₗ[ZMod p]
        (((InhomogeneousCochains.complex p G).sc 2).homology : Type) :=
    (((InhomogeneousCochains.complex p G).sc 2).moduleCatHomologyIso.symm.toLinearEquiv)
  let c : InhomogeneousClassAPI.Cocycles p G 2 :=
    InhomogeneousClassAPI.ofIsCocycle2 p G ω hω
  change eH (eQ.symm ((InhomogeneousClassAPI.coboundariesInCocycles p G 2).mkQ c)) =
      (K.homologyπ 2).hom ((K.sc 2).moduleCatCyclesIso.inv (e.symm c))
  have hQ :
      eQ.symm ((InhomogeneousClassAPI.coboundariesInCocycles p G 2).mkQ c) =
        (LinearMap.range ((K.sc 2).moduleCatToCycles)).mkQ (e.symm c) := by
    rfl
  rw [hQ]
  have hπ :=
    congrArg (fun f => f (e.symm c))
      (congrArg ModuleCat.Hom.hom
        (CategoryTheory.ShortComplex.moduleCatCyclesIso_inv_π (S := K.sc 2)))
  change (K.homologyπ 2).hom
      ((K.sc 2).moduleCatCyclesIso.inv (e.symm c)) =
    (K.sc 2).moduleCatHomologyIso.inv.hom
      ((LinearMap.range ((K.sc 2).moduleCatToCycles)).mkQ (e.symm c)) at hπ
  change (K.sc 2).moduleCatHomologyIso.inv.hom
      ((LinearMap.range ((K.sc 2).moduleCatToCycles)).mkQ (e.symm c)) =
    (K.homologyπ 2).hom ((K.sc 2).moduleCatCyclesIso.inv (e.symm c))
  exact hπ.symm

theorem inhomogClassCycleRep_natural (p : ℕ) [Fact p.Prime]
    (G H : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    (f : G →* H) (hf : Continuous f)
    (ω : C(H × H, ZMod p))
    (hωH : InhomogeneousClassAPI.IsCocycle2 p H ω)
    (hωG : InhomogeneousClassAPI.IsCocycle2 p G
      (ω.comp ⟨fun gh : G × G => (f gh.1, f gh.2), by continuity⟩)) :
    (HomologicalComplex.cyclesMap (inhomogComplexMap p G H f hf) 2).hom
      (inhomogClassCycleRep p H ω hωH) =
    inhomogClassCycleRep p G
      (ω.comp ⟨fun gh : G × G => (f gh.1, f gh.2), by continuity⟩) hωG := by
  classical
  let KH := InhomogeneousCochains.complex p H
  let KG := InhomogeneousCochains.complex p G
  let φ := inhomogComplexMap p G H f hf
  let BH : Submodule (ZMod p) (InhomogeneousCochains.Cochain p H 2) :=
    LinearMap.ker ((KH.sc 2).g.hom)
  have hkerH : BH = InhomogeneousClassAPI.Cocycles p H 2 := by
    change (ModuleCat.Hom.hom (KH.d 2 ((ComplexShape.up ℕ).next 2))).ker =
      (InhomogeneousCochains.d p H 2).ker
    rw [CochainComplex.next]
    simp [KH, InhomogeneousCochains.complex]
    rfl
  let eH : BH ≃ₗ[ZMod p] InhomogeneousClassAPI.Cocycles p H 2 :=
    LinearEquiv.ofEq _ _ hkerH
  let BG : Submodule (ZMod p) (InhomogeneousCochains.Cochain p G 2) :=
    LinearMap.ker ((KG.sc 2).g.hom)
  have hkerG : BG = InhomogeneousClassAPI.Cocycles p G 2 := by
    change (ModuleCat.Hom.hom (KG.d 2 ((ComplexShape.up ℕ).next 2))).ker =
      (InhomogeneousCochains.d p G 2).ker
    rw [CochainComplex.next]
    simp [KG, InhomogeneousCochains.complex]
    rfl
  let eG : BG ≃ₗ[ZMod p] InhomogeneousClassAPI.Cocycles p G 2 :=
    LinearEquiv.ofEq _ _ hkerG
  have hH :
      (KH.iCycles 2).hom (inhomogClassCycleRep p H ω hωH) =
        InhomogeneousClassAPI.ofProd p H ω := by
    change (KH.iCycles 2).hom
        ((KH.sc 2).moduleCatCyclesIso.inv
          (eH.symm (InhomogeneousClassAPI.ofIsCocycle2 p H ω hωH))) =
      (eH.symm (InhomogeneousClassAPI.ofIsCocycle2 p H ω hωH)).1
    have hi := congrArg
      (fun u => u.hom (eH.symm (InhomogeneousClassAPI.ofIsCocycle2 p H ω hωH)))
      (CategoryTheory.ShortComplex.moduleCatCyclesIso_inv_iCycles (S := KH.sc 2))
    change (KH.iCycles 2).hom
        ((KH.sc 2).moduleCatCyclesIso.inv
          (eH.symm (InhomogeneousClassAPI.ofIsCocycle2 p H ω hωH))) =
      (eH.symm (InhomogeneousClassAPI.ofIsCocycle2 p H ω hωH)).1 at hi
    exact hi
  have hG :
      (KG.iCycles 2).hom
          (inhomogClassCycleRep p G
            (ω.comp ⟨fun gh : G × G => (f gh.1, f gh.2), by continuity⟩) hωG) =
        InhomogeneousClassAPI.ofProd p G
          (ω.comp ⟨fun gh : G × G => (f gh.1, f gh.2), by continuity⟩) := by
    change (KG.iCycles 2).hom
        ((KG.sc 2).moduleCatCyclesIso.inv
          (eG.symm (InhomogeneousClassAPI.ofIsCocycle2 p G
            (ω.comp ⟨fun gh : G × G => (f gh.1, f gh.2), by continuity⟩) hωG))) =
      (eG.symm (InhomogeneousClassAPI.ofIsCocycle2 p G
        (ω.comp ⟨fun gh : G × G => (f gh.1, f gh.2), by continuity⟩) hωG)).1
    have hi := congrArg
      (fun u => u.hom
        (eG.symm
          (InhomogeneousClassAPI.ofIsCocycle2 p G
            (ω.comp ⟨fun gh : G × G => (f gh.1, f gh.2), by continuity⟩) hωG)))
      (CategoryTheory.ShortComplex.moduleCatCyclesIso_inv_iCycles (S := KG.sc 2))
    change (KG.iCycles 2).hom
        ((KG.sc 2).moduleCatCyclesIso.inv
          (eG.symm (InhomogeneousClassAPI.ofIsCocycle2 p G
            (ω.comp ⟨fun gh : G × G => (f gh.1, f gh.2), by continuity⟩) hωG))) =
      (eG.symm (InhomogeneousClassAPI.ofIsCocycle2 p G
        (ω.comp ⟨fun gh : G × G => (f gh.1, f gh.2), by continuity⟩) hωG)).1 at hi
    exact hi
  apply (ModuleCat.mono_iff_injective (KG.iCycles 2)).1 inferInstance
  have hmap :=
    congrArg (fun u => u.hom (inhomogClassCycleRep p H ω hωH))
      (HomologicalComplex.cyclesMap_i (φ := φ) (i := 2))
  have hmap' :
      (KG.iCycles 2).hom
          ((HomologicalComplex.cyclesMap φ 2).hom (inhomogClassCycleRep p H ω hωH)) =
        (φ.f 2).hom ((KH.iCycles 2).hom (inhomogClassCycleRep p H ω hωH)) := by
    change (KG.iCycles 2).hom
        ((HomologicalComplex.cyclesMap φ 2).hom
          (inhomogClassCycleRep p H ω hωH)) =
      (φ.f 2).hom ((KH.iCycles 2).hom (inhomogClassCycleRep p H ω hωH)) at hmap
    exact hmap
  rw [hmap', hH, hG]
  change inhomogCochainPullback p G H f hf 2
      (InhomogeneousClassAPI.ofProd p H ω) =
    InhomogeneousClassAPI.ofProd p G
      (ω.comp ⟨fun gh : G × G => (f gh.1, f gh.2), by continuity⟩)
  exact inhomogCochainPullback_ofProd p G H f hf ω

theorem inhomogCohomology_complexHomologyEquiv_natural_at_classMap_ofIsCocycle2
    (p : ℕ) [Fact p.Prime]
    (G H : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    (f : G →* H) (hf : Continuous f)
    (ω : C(H × H, ZMod p))
    (hωH : InhomogeneousClassAPI.IsCocycle2 p H ω)
    (hωG : InhomogeneousClassAPI.IsCocycle2 p G
      (ω.comp ⟨fun gh : G × G => (f gh.1, f gh.2), by continuity⟩)) :
    (HomologicalComplex.homologyMap (inhomogComplexMap p G H f hf) 2).hom
      ((inhomogCohomology_complexHomologyEquiv p H 2)
        (InhomogeneousClassAPI.classMap p H 2
          (InhomogeneousClassAPI.ofIsCocycle2 p H ω hωH))) =
      (inhomogCohomology_complexHomologyEquiv p G 2)
        (InhomogeneousClassAPI.classMap p G 2
          (InhomogeneousClassAPI.ofIsCocycle2 p G
            (ω.comp ⟨fun gh : G × G => (f gh.1, f gh.2), by continuity⟩) hωG)) := by
  rw [inhomogCohomology_complexHomologyEquiv_classMap_ofIsCocycle2 p H ω hωH]
  rw [inhomogCohomology_complexHomologyEquiv_classMap_ofIsCocycle2 p G
    (ω.comp ⟨fun gh : G × G => (f gh.1, f gh.2), by continuity⟩) hωG]
  rw [← inhomogClassCycleRep_natural p G H f hf ω hωH hωG]
  change
    (ModuleCat.Hom.hom
        (CategoryTheory.CategoryStruct.comp
          (HomologicalComplex.homologyπ
            (InhomogeneousCochains.complex p H) 2)
          (HomologicalComplex.homologyMap (inhomogComplexMap p G H f hf) 2)))
      (inhomogClassCycleRep p H ω hωH) =
      (ModuleCat.Hom.hom
        (CategoryTheory.CategoryStruct.comp
          (HomologicalComplex.cyclesMap (inhomogComplexMap p G H f hf) 2)
          (HomologicalComplex.homologyπ
            (InhomogeneousCochains.complex p G) 2)))
      (inhomogClassCycleRep p H ω hωH)
  exact
    LinearMap.congr_fun
      (congrArg ModuleCat.Hom.hom
        (HomologicalComplex.homologyπ_naturality (inhomogComplexMap p G H f hf) 2))
      (inhomogClassCycleRep p H ω hωH)

noncomputable def inhomogComplexHomology_cohomologyIso (p : ℕ) [Fact p.Prime]
    (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] [CompactSpace G] [TotallyDisconnectedSpace G] (n : ℕ) :
    (((InhomogeneousCochains.complex p G).homology n) : Type) ≃ₗ[ZMod p]
      (continuousCohomology n (trivialZModpRep p G) : Type) := by
  classical
  let F := (CategoryTheory.forget₂ (TopModuleCat (ZMod p)) (ModuleCat (ZMod p)))
  let Kinh : CochainComplex (ModuleCat (ZMod p)) ℕ :=
    InhomogeneousCochains.complex p G
  let KhomTop : CochainComplex (TopModuleCat (ZMod p)) ℕ :=
    TopRep.homogeneousCochains (trivialZModpRep p G)
  let Khom : CochainComplex (ModuleCat (ZMod p)) ℕ :=
    (F.mapHomologicalComplex _).obj KhomTop
  let ecomp : ∀ i, Kinh.X i ≅ Khom.X i := fun i =>
    (LinearEquiv.ofLinearMap (inhomogToHomog p G i) (homogToInhomog p G i)
      (inhomogToHomog_homogToInhomog p G i)
      (homogToInhomog_inhomogToHomog p G i)).toModuleIso
  let eK : Kinh ≅ Khom :=
    HomologicalComplex.Hom.isoOfComponents ecomp (by
      intro i j hij
      obtain rfl : i + 1 = j := by simpa using hij
      dsimp [ecomp]
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro x
      change (KhomTop.d i (i + 1)).hom.toLinearMap
          (inhomogToHomog p G i x) =
        inhomogToHomog p G (i + 1) ((Kinh.d i (i + 1)).hom x)
      have hl := LinearMap.congr_fun (homogObjDiff_eq_forgotten_d p G i)
        (inhomogToHomog p G i x)
      have hmid := LinearMap.congr_fun (inhomogToHomog_comm_d p G i) x
      change homogObjDiff p G i (inhomogToHomog p G i x) =
        inhomogToHomog p G (i + 1) (InhomogeneousCochains.d p G i x) at hmid
      have hr : (Kinh.d i (i + 1)).hom x = InhomogeneousCochains.d p G i x := by
        apply InhomogeneousCochains.Cochain.ext
        intro g
        simp only [Kinh, InhomogeneousCochains.complex, CochainComplex.of_d]
        exact Eq.refl _
      exact hl.symm.trans (hmid.trans (congrArg (inhomogToHomog p G (i + 1)) hr.symm)))
  let e₂ : (Kinh.homology n : Type) ≃ₗ[ZMod p] (Khom.homology n : Type) :=
    (HomologicalComplex.homologyMapIso (K := Kinh) (L := Khom) eK n).toLinearEquiv
  let e₃ : (Khom.homology n : Type) ≃ₗ[ZMod p]
      (continuousCohomology n (trivialZModpRep p G) : Type) :=
    (((HomologicalComplex.sc (K := KhomTop) n).mapHomologyIso F).toLinearEquiv)
  exact e₂.trans e₃

theorem cohomologyIso_eq_trans (p : ℕ) [Fact p.Prime]
    (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] [CompactSpace G] [TotallyDisconnectedSpace G] (n : ℕ)
    (c : InhomogeneousClassAPI.Cohomology p G n) :
    cohomologyIso p G n c =
      inhomogComplexHomology_cohomologyIso p G n
        (inhomogCohomology_complexHomologyEquiv p G n c) := by
  rfl

theorem inhomogComplexHomology_cohomologyIso_natural (p : ℕ) [Fact p.Prime]
    (G H : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] [CompactSpace G] [TotallyDisconnectedSpace G]
    [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [T2Space H] [CompactSpace H] [TotallyDisconnectedSpace H]
    (f : G →* H) (hf : Continuous f) (n : ℕ)
    (x : (((InhomogeneousCochains.complex p H).homology n) : Type)) :
    (ContinuousCohomology.cohomologyMapTrivial (ZMod p) f hf
        (TopModuleCat.of (ZMod p) (ZMod p)) n).hom.toLinearMap
      ((inhomogComplexHomology_cohomologyIso p H n) x) =
    (inhomogComplexHomology_cohomologyIso p G n)
      ((HomologicalComplex.homologyMap (inhomogComplexMap p G H f hf) n).hom x) := by
  classical
  let F := (CategoryTheory.forget₂ (TopModuleCat (ZMod p)) (ModuleCat (ZMod p)))
  let KinhH : CochainComplex (ModuleCat (ZMod p)) ℕ :=
    InhomogeneousCochains.complex p H
  let KinhG : CochainComplex (ModuleCat (ZMod p)) ℕ :=
    InhomogeneousCochains.complex p G
  let KhomTopH : CochainComplex (TopModuleCat (ZMod p)) ℕ :=
    TopRep.homogeneousCochains (trivialZModpRep p H)
  let KhomTopG : CochainComplex (TopModuleCat (ZMod p)) ℕ :=
    TopRep.homogeneousCochains (trivialZModpRep p G)
  let KhomH : CochainComplex (ModuleCat (ZMod p)) ℕ :=
    (F.mapHomologicalComplex _).obj KhomTopH
  let KhomG : CochainComplex (ModuleCat (ZMod p)) ℕ :=
    (F.mapHomologicalComplex _).obj KhomTopG
  let ecompH : ∀ i, KinhH.X i ≅ KhomH.X i := fun i =>
    (LinearEquiv.ofLinearMap (inhomogToHomog p H i) (homogToInhomog p H i)
      (inhomogToHomog_homogToInhomog p H i)
      (homogToInhomog_inhomogToHomog p H i)).toModuleIso
  let ecompG : ∀ i, KinhG.X i ≅ KhomG.X i := fun i =>
    (LinearEquiv.ofLinearMap (inhomogToHomog p G i) (homogToInhomog p G i)
      (inhomogToHomog_homogToInhomog p G i)
      (homogToInhomog_inhomogToHomog p G i)).toModuleIso
  let eKH : KinhH ≅ KhomH :=
    HomologicalComplex.Hom.isoOfComponents ecompH (by
      intro i j hij
      obtain rfl : i + 1 = j := by simpa using hij
      dsimp [ecompH]
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro x
      change (KhomTopH.d i (i + 1)).hom.toLinearMap
          (inhomogToHomog p H i x) =
        inhomogToHomog p H (i + 1) ((KinhH.d i (i + 1)).hom x)
      have hl := LinearMap.congr_fun (homogObjDiff_eq_forgotten_d p H i)
        (inhomogToHomog p H i x)
      have hmid := LinearMap.congr_fun (inhomogToHomog_comm_d p H i) x
      change homogObjDiff p H i (inhomogToHomog p H i x) =
        inhomogToHomog p H (i + 1) (InhomogeneousCochains.d p H i x) at hmid
      have hr : (KinhH.d i (i + 1)).hom x = InhomogeneousCochains.d p H i x := by
        apply InhomogeneousCochains.Cochain.ext
        intro g
        simp only [KinhH, InhomogeneousCochains.complex, CochainComplex.of_d]
        exact Eq.refl _
      exact hl.symm.trans (hmid.trans (congrArg (inhomogToHomog p H (i + 1)) hr.symm)))
  let eKG : KinhG ≅ KhomG :=
    HomologicalComplex.Hom.isoOfComponents ecompG (by
      intro i j hij
      obtain rfl : i + 1 = j := by simpa using hij
      dsimp [ecompG]
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro x
      change (KhomTopG.d i (i + 1)).hom.toLinearMap
          (inhomogToHomog p G i x) =
        inhomogToHomog p G (i + 1) ((KinhG.d i (i + 1)).hom x)
      have hl := LinearMap.congr_fun (homogObjDiff_eq_forgotten_d p G i)
        (inhomogToHomog p G i x)
      have hmid := LinearMap.congr_fun (inhomogToHomog_comm_d p G i) x
      change homogObjDiff p G i (inhomogToHomog p G i x) =
        inhomogToHomog p G (i + 1) (InhomogeneousCochains.d p G i x) at hmid
      have hr : (KinhG.d i (i + 1)).hom x = InhomogeneousCochains.d p G i x := by
        apply InhomogeneousCochains.Cochain.ext
        intro g
        simp only [KinhG, InhomogeneousCochains.complex, CochainComplex.of_d]
        exact Eq.refl _
      exact hl.symm.trans (hmid.trans (congrArg (inhomogToHomog p G (i + 1)) hr.symm)))
  let e₂H : (KinhH.homology n : Type) ≃ₗ[ZMod p] (KhomH.homology n : Type) :=
    (HomologicalComplex.homologyMapIso (K := KinhH) (L := KhomH) eKH n).toLinearEquiv
  let e₂G : (KinhG.homology n : Type) ≃ₗ[ZMod p] (KhomG.homology n : Type) :=
    (HomologicalComplex.homologyMapIso (K := KinhG) (L := KhomG) eKG n).toLinearEquiv
  let e₃H : (KhomH.homology n : Type) ≃ₗ[ZMod p]
      (continuousCohomology n (trivialZModpRep p H) : Type) :=
    (((HomologicalComplex.sc (K := KhomTopH) n).mapHomologyIso F).toLinearEquiv)
  let e₃G : (KhomG.homology n : Type) ≃ₗ[ZMod p]
      (continuousCohomology n (trivialZModpRep p G) : Type) :=
    (((HomologicalComplex.sc (K := KhomTopG) n).mapHomologyIso F).toLinearEquiv)
  let φTop : KhomTopH ⟶ KhomTopG :=
    ContinuousCohomology.cochainsMapTrivial (ZMod p) f hf (TopModuleCat.of (ZMod p) (ZMod p))
  let φ : KhomH ⟶ KhomG := (F.mapHomologicalComplex _).map φTop
  have hchain :
      CategoryTheory.CategoryStruct.comp eKH.hom φ =
        CategoryTheory.CategoryStruct.comp (inhomogComplexMap p G H f hf) eKG.hom := by
    apply HomologicalComplex.hom_ext
    intro i
    apply ModuleCat.hom_ext
    ext ψ
    change ((F.map (φTop.f i)).hom)
        (inhomogToHomog p H i ψ) =
      inhomogToHomog p G i (((inhomogComplexMap p G H f hf).f i).hom ψ)
    have hl := LinearMap.congr_fun (forgetTopModule_map_hom (φTop.f i))
      (inhomogToHomog p H i ψ)
    have hmid := cochainsMapTrivial_inhomogToHomog p G H f hf i ψ
    have hr : ((inhomogComplexMap p G H f hf).f i).hom ψ =
        inhomogCochainPullback p G H f hf i ψ := by
      apply InhomogeneousCochains.Cochain.ext
      intro g
      simp only [inhomogComplexMap, ModuleCat.hom_ofHom]
      exact Eq.refl _
    exact hl.trans (hmid.trans
      (congrArg (inhomogToHomog p G i) hr.symm))
  change (ContinuousCohomology.cohomologyMapTrivial (ZMod p) f hf
      (TopModuleCat.of (ZMod p) (ZMod p)) n).hom.toLinearMap (e₃H (e₂H x)) =
    e₃G (e₂G ((HomologicalComplex.homologyMap (inhomogComplexMap p G H f hf) n).hom x))
  have h₂ :
      (HomologicalComplex.homologyMap φ n).hom (e₂H x) =
        e₂G ((HomologicalComplex.homologyMap (inhomogComplexMap p G H f hf) n).hom x) := by
    have hh := congrArg (fun ψ => HomologicalComplex.homologyMap ψ n) hchain
    have hh' :
        CategoryTheory.CategoryStruct.comp (HomologicalComplex.homologyMap eKH.hom n)
          (HomologicalComplex.homologyMap φ n) =
        CategoryTheory.CategoryStruct.comp
          (HomologicalComplex.homologyMap (inhomogComplexMap p G H f hf) n)
          (HomologicalComplex.homologyMap eKG.hom n) := by
      simpa [HomologicalComplex.homologyMap_comp] using hh
    have hh'' := congrArg ModuleCat.Hom.hom hh'
    simpa [e₂H, e₂G] using LinearMap.congr_fun hh'' x
  have h₃ :
      (ContinuousCohomology.cohomologyMapTrivial (ZMod p) f hf
          (TopModuleCat.of (ZMod p) (ZMod p)) n).hom.toLinearMap (e₃H (e₂H x)) =
        e₃G ((HomologicalComplex.homologyMap φ n).hom (e₂H x)) := by
    let φsc :=
      ((HomologicalComplex.shortComplexFunctor (TopModuleCat (ZMod p)) (ComplexShape.up ℕ) n).map φTop)
    have hh :=
      CategoryTheory.ShortComplex.mapHomologyIso_hom_naturality (φ := φsc) F
    have hh' := congrArg ModuleCat.Hom.hom hh
    have hx := LinearMap.congr_fun hh' (e₂H x)
    change
      ((HomologicalComplex.sc (K := KhomTopG) n).mapHomologyIso F).hom.hom
          ((HomologicalComplex.homologyMap φ n).hom (e₂H x)) =
        (F.map (HomologicalComplex.homologyMap φTop n)).hom
          (((HomologicalComplex.sc (K := KhomTopH) n).mapHomologyIso F).hom.hom
            (e₂H x)) at hx
    change
      (F.map (HomologicalComplex.homologyMap φTop n)).hom
          (((HomologicalComplex.sc (K := KhomTopH) n).mapHomologyIso F).hom.hom
            (e₂H x)) =
        ((HomologicalComplex.sc (K := KhomTopG) n).mapHomologyIso F).hom.hom
          ((HomologicalComplex.homologyMap φ n).hom (e₂H x))
    exact hx.symm
  calc
    (ContinuousCohomology.cohomologyMapTrivial (ZMod p) f hf
        (TopModuleCat.of (ZMod p) (ZMod p)) n).hom.toLinearMap (e₃H (e₂H x))
        = e₃G ((HomologicalComplex.homologyMap φ n).hom (e₂H x)) := h₃
    _ = e₃G (e₂G ((HomologicalComplex.homologyMap (inhomogComplexMap p G H f hf) n).hom x)) := by
      rw [h₂]

theorem cohomologyIso_natural_at_classMap_ofIsCocycle2 (p : ℕ) [Fact p.Prime]
    (G H : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] [CompactSpace G] [TotallyDisconnectedSpace G]
    [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [T2Space H] [CompactSpace H] [TotallyDisconnectedSpace H]
    (f : G →* H) (hf : Continuous f)
    (ω : C(H × H, ZMod p))
    (hωH : InhomogeneousClassAPI.IsCocycle2 p H ω)
    (hωG : InhomogeneousClassAPI.IsCocycle2 p G
      (ω.comp ⟨fun gh : G × G => (f gh.1, f gh.2), by continuity⟩)) :
    (ContinuousCohomology.cohomologyMapTrivial (ZMod p) f hf
        (TopModuleCat.of (ZMod p) (ZMod p)) 2).hom.toLinearMap
      ((cohomologyIso p H 2)
        (InhomogeneousClassAPI.classMap p H 2
          (InhomogeneousClassAPI.ofIsCocycle2 p H ω hωH))) =
      (cohomologyIso p G 2)
        (InhomogeneousClassAPI.classMap p G 2
          (InhomogeneousClassAPI.ofIsCocycle2 p G
            (ω.comp ⟨fun gh : G × G => (f gh.1, f gh.2), by continuity⟩) hωG)) := by
  let classH :=
    InhomogeneousClassAPI.classMap p H 2
      (InhomogeneousClassAPI.ofIsCocycle2 p H ω hωH)
  have hmid :=
    inhomogComplexHomology_cohomologyIso_natural p G H f hf 2
      ((inhomogCohomology_complexHomologyEquiv p H 2) classH)
  have hfirst :=
    inhomogCohomology_complexHomologyEquiv_natural_at_classMap_ofIsCocycle2
      p G H f hf ω hωH hωG
  have hlast := congrArg (inhomogComplexHomology_cohomologyIso p G 2) hfirst
  simpa [classH, cohomologyIso_eq_trans] using hmid.trans hlast

end InhomogeneousHomogeneousIsoInternal
end Submission.Tower
