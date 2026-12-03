-- HS port (seed package oai_304_hilbert_smith, 2026-10-19). Source: our own LOT tree
-- hilbert_smith_padic_dimension_three, lib 73afa41051ce, obligation o001 `hs_newman` (accepted at 7a6a378dc46f),
-- file Submission/Obl/hs_newman/HomologyGerm.lean. Proved there under the same toolchain and pins (Lean v4.35.0-rc3,
-- Mathlib 5e0c4e5, lean-pool e9d53e9c). Changes: names and module paths renamed
-- Submission.Obl.* -> Submission.Seed.HSPort.*, Submission.Seed.HilbertSmith ->
-- Submission.Seed.HSPort.HilbertSmith, Submission.<obligation> ->
-- Submission.Seed.HSPort.<obligation>; nothing else. Authors: the LOT sessions of that
-- tree (<team>); license: ours.
module

public import Submission.Seed.HSPort.hs_newman.Degree
import all LeanPool.HopfProblem.Recognition.Smale11

/-!
# The homology map is determined near a singleton fiber

This is the localization step needed to normalize a local degree. We use the
Mayer--Vietoris connecting-map naturality from `LeanPool.HopfProblem`, specifically
`Recognition/Smale11.lean`. No differentiability is assumed.
-/

public section

namespace Submission.Seed.HSPort.hs_newman

open Set Filter
open scoped Topology
open Mathoverflow1973 SingularMayerVietoris

variable {X E : Type} [TopologicalSpace X] [T1Space X]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- Maps with the same singleton zero fiber and the same values in a neighborhood
of that fiber induce the same positive-dimensional homology map. -/
theorem homologyMap_eq_of_singleton_fiber_of_eqOn
    (f g : C(X, OnePoint E)) (a : X)
    (hfiber : ∀ x, f x = ((0 : E) : OnePoint E) ↔ x = a)
    (hgiber : ∀ x, g x = ((0 : E) : OnePoint E) ↔ x = a)
    (V : Set X) (hVo : IsOpen V) (ha : a ∈ V)
    (heq : EqOn f g V) (hfinite : ∀ x ∈ V, f x ≠ OnePoint.infty) (k : ℕ) :
    singularHomologyMap f (k + 1) = singularHomologyMap g (k + 1) := by
  let U : Set X := {a}ᶜ
  have hUo : IsOpen U := isClosed_singleton.isOpen_compl
  have hcover : U ∪ V = univ := by
    apply eq_univ_of_forall
    intro x
    by_cases hx : x = a
    · exact Or.inr (hx ▸ ha)
    · exact Or.inl hx
  have hfU : MapsTo f U (Smale.OnePointCover.oldPatch (N := E)) := by
    intro x hx
    change f x ≠ ((0 : E) : OnePoint E)
    intro hzero
    exact hx ((hfiber x).mp hzero)
  have hgU : MapsTo g U (Smale.OnePointCover.oldPatch (N := E)) := by
    intro x hx
    change g x ≠ ((0 : E) : OnePoint E)
    intro hzero
    exact hx ((hgiber x).mp hzero)
  have hfV : MapsTo f V (Smale.OnePointCover.finitePatch (N := E)) := hfinite
  have hgV : MapsTo g V (Smale.OnePointCover.finitePatch (N := E)) := by
    intro x hx
    change g x ≠ OnePoint.infty
    rw [← heq hx]
    exact hfinite x hx
  have hmaps :
      Smale.CoverNaturality.mapOn f (U ∩ V)
          (Smale.OnePointCover.oldPatch ∩ Smale.OnePointCover.finitePatch)
          (Smale.CoverNaturality.map_intersection U V _ _ f hfU hfV) =
        Smale.CoverNaturality.mapOn g (U ∩ V)
          (Smale.OnePointCover.oldPatch ∩ Smale.OnePointCover.finitePatch)
          (Smale.CoverNaturality.map_intersection U V _ _ g hgU hgV) := by
    ext x
    exact heq x.property.2
  apply LinearMap.ext
  intro c
  apply Smale.OnePointCover.sphereConnecting_injective (N := E) 1 zero_lt_one k
  change (Smale.OnePointCover.overlapHomologyEquiv (N := E) 1 zero_lt_one k).symm _ =
    (Smale.OnePointCover.overlapHomologyEquiv (N := E) 1 zero_lt_one k).symm _
  congr 1
  rw [← Smale.CoverNaturality.connecting_naturality_apply U V _ _ f hfU hfV hUo hVo
      hcover Smale.OnePointCover.oldPatch_open Smale.OnePointCover.finitePatch_open
      Smale.OnePointCover.cover k c,
    ← Smale.CoverNaturality.connecting_naturality_apply U V _ _ g hgU hgV hUo hVo
      hcover Smale.OnePointCover.oldPatch_open Smale.OnePointCover.finitePatch_open
      Smale.OnePointCover.cover k c,
    hmaps]

/-- The neighborhood formulation of localization at a singleton fiber. -/
theorem homologyMap_eq_of_singleton_fiber_of_eventuallyEq
    (f g : C(X, OnePoint E)) (a : X)
    (hfiber : ∀ x, f x = ((0 : E) : OnePoint E) ↔ x = a)
    (hgiber : ∀ x, g x = ((0 : E) : OnePoint E) ↔ x = a)
    (heq : f =ᶠ[𝓝 a] g) (k : ℕ) :
    singularHomologyMap f (k + 1) = singularHomologyMap g (k + 1) := by
  have hfa : f a ≠ OnePoint.infty := by
    rw [(hfiber a).mpr rfl]
    exact OnePoint.coe_ne_infty _
  have hfinite : ∀ᶠ x in 𝓝 a, f x ≠ OnePoint.infty :=
    f.continuous.continuousAt.eventually_ne hfa
  obtain ⟨V, hVsub, hVo, ha⟩ := mem_nhds_iff.mp (heq.and hfinite)
  exact homologyMap_eq_of_singleton_fiber_of_eqOn f g a hfiber hgiber V hVo ha
    (fun x hx => (hVsub hx).1) (fun x hx => (hVsub hx).2) k

/-- Localization also identifies the integer degrees in any homology coordinates. -/
theorem homologicalDegree_eq_of_singleton_fiber_of_eventuallyEq
    (f g : C(X, OnePoint E)) (a : X)
    (hfiber : ∀ x, f x = ((0 : E) : OnePoint E) ↔ x = a)
    (hgiber : ∀ x, g x = ((0 : E) : OnePoint E) ↔ x = a)
    (heq : f =ᶠ[𝓝 a] g) (k : ℕ)
    (eX : HomologyCoordinate X (k + 1)) (eY : HomologyCoordinate (OnePoint E) (k + 1)) :
    homologicalDegree eX eY f = homologicalDegree eX eY g := by
  unfold homologicalDegree
  rw [homologyMap_eq_of_singleton_fiber_of_eventuallyEq f g a hfiber hgiber heq k]

/-- A singleton fiber at which the map is the identity normalizes its degree to one. -/
theorem homologicalDegree_eq_one_of_singleton_fiber_of_eventuallyEq_id
    (f : C(OnePoint E, OnePoint E))
    (hfiber : ∀ x, f x = ((0 : E) : OnePoint E) ↔ x = ((0 : E) : OnePoint E))
    (heq : f =ᶠ[𝓝 ((0 : E) : OnePoint E)] id) (k : ℕ)
    (e : HomologyCoordinate (OnePoint E) (k + 1)) : homologicalDegree e e f = 1 := by
  rw [homologicalDegree_eq_of_singleton_fiber_of_eventuallyEq f (ContinuousMap.id _)
    ((0 : E) : OnePoint E) hfiber (fun _ => Iff.rfl) heq k e e,
    homologicalDegree_id]

omit [T1Space X] in
/-- Nonzero degree forces surjectivity onto compactified Euclidean space. -/
theorem surjective_of_homologicalDegree_ne_zero (f : C(X, OnePoint E)) (k : ℕ)
    (eX : HomologyCoordinate X (k + 1)) (eY : HomologyCoordinate (OnePoint E) (k + 1))
    (hdeg : homologicalDegree eX eY f ≠ 0) : Function.Surjective f := by
  classical
  intro y
  by_contra hy
  have havoid (x : X) : f x ≠ y := fun hx => hy ⟨x, hx⟩
  let lift : C(X, ↥({y}ᶜ : Set (OnePoint E))) :=
    ⟨fun x => ⟨f x, havoid x⟩, f.continuous.subtype_mk _⟩
  let inclusion : C(↥({y}ᶜ : Set (OnePoint E)), OnePoint E) :=
    ⟨Subtype.val, continuous_subtype_val⟩
  let : ContractibleSpace (↥({y}ᶜ : Set (OnePoint E))) :=
    (Smale.OnePointCover.punctureHomeomorph y).contractibleSpace
  let : Subsingleton (SingularHomology (↥({y}ᶜ : Set (OnePoint E))) (k + 1)) :=
    PeriodTorusHigherHomology.contractible_homology_subsingleton _ _ (Nat.succ_ne_zero k)
  exact hdeg (homologicalDegree_eq_zero_of_factor eX eY lift inclusion)

/-- Mayer--Vietoris turns an isomorphism on the overlap of two contractible
open patches into an isomorphism on homology in degrees at least two. -/
theorem bijective_homologyMap_of_contractible_covers
    {A B : Type} [TopologicalSpace A] [TopologicalSpace B]
    (U V : Set A) (U' V' : Set B)
    (hU : IsOpen U) (hV : IsOpen V) (hcover : U ∪ V = univ)
    (hU' : IsOpen U') (hV' : IsOpen V') (hcover' : U' ∪ V' = univ)
    [ContractibleSpace U] [ContractibleSpace V]
    [ContractibleSpace U'] [ContractibleSpace V']
    (f : C(A, B)) (hfU : MapsTo f U U') (hfV : MapsTo f V V')
    (e : (U ∩ V : Set A) ≃ₜ (U' ∩ V' : Set B))
    (he : ∀ x : (U ∩ V : Set A), (e x).val = f x.val) (k : ℕ) :
    Function.Bijective (singularHomologyMap f (k + 2)) := by
  let eA := CuspCentralHomology.contractibleCoverHomologyHigherEquiv U V hU hV hcover k
  let eB := CuspCentralHomology.contractibleCoverHomologyHigherEquiv U' V' hU' hV' hcover' k
  let eI := PeriodTorusHigherHomology.homeomorphHomologyEquiv e (k + 1)
  have hmap :
      Smale.CoverNaturality.mapOn f (U ∩ V) (U' ∩ V')
        (Smale.CoverNaturality.map_intersection U V U' V' f hfU hfV) =
        (e : C((U ∩ V : Set A), (U' ∩ V' : Set B))) := by
    ext x
    exact (he x).symm
  have hnat (a : SingularHomology A (k + 2)) :
      eI (eA a) = eB (singularHomologyMap f (k + 2) a) := by
    change singularHomologyMap (e : C(_, _)) (k + 1)
      (connectingHomomorphism U V hU hV hcover (k + 1) a) =
      connectingHomomorphism U' V' hU' hV' hcover' (k + 1)
        (singularHomologyMap f (k + 2) a)
    rw [← hmap]
    exact Smale.CoverNaturality.connecting_naturality_apply U V U' V' f hfU hfV
      hU hV hcover hU' hV' hcover' (k + 1) a
  constructor
  · intro a b hab
    apply eA.injective
    apply eI.injective
    rw [hnat, hnat, hab]
  · intro b
    refine ⟨eA.symm (eI.symm (eB b)), ?_⟩
    apply eB.injective
    rw [← hnat, eA.apply_symm_apply, eI.apply_symm_apply]


end Submission.Seed.HSPort.hs_newman
