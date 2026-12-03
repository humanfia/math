-- HS port (seed package oai_304_hilbert_smith, 2026-10-19). Source: our own LOT tree
-- hilbert_smith_padic_dimension_three, lib 73afa41051ce, obligation o001 `hs_newman` (accepted at 7a6a378dc46f),
-- file Submission/Obl/hs_newman/RelativeDegree.lean. Proved there under the same toolchain and pins (Lean v4.35.0-rc3,
-- Mathlib 5e0c4e5, lean-pool e9d53e9c). Changes: names and module paths renamed
-- Submission.Obl.* -> Submission.Seed.HSPort.*, Submission.Seed.HilbertSmith ->
-- Submission.Seed.HSPort.HilbertSmith, Submission.<obligation> ->
-- Submission.Seed.HSPort.<obligation>; nothing else. Authors: the LOT sessions of that
-- tree (<team>); license: ours.
module

public import Submission.Seed.HSPort.hs_newman.RelativePairMaps
public import Submission.Seed.HSPort.hs_newman.LocalDegree
import all LeanPool.HopfProblem.Recognition.Smale11

/-!
# Comparing compactification degree with relative homology

Relative homology here is the same-tree API developed on o008/x0017. These
comparison lemmas link its pushforwards to the integer degree constructed
using one-point compactifications.
-/

public section

open CategoryTheory Mathoverflow1973
open SingularMayerVietoris
open Set Function

noncomputable section

namespace Submission.Seed.HSPort.hs_newman.Relative

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

/-- Naturality of the absolute-to-relative projection on homology. -/
theorem toRelative_naturality (f : C(X, Y)) (U : Set X) (V : Set Y)
    (hf : MapsTo f U V) (n : ℕ) :
    (homologyMap f U V hf n).comp (toRelative U n) =
      (toRelative V n).comp (singularHomologyMap f n) := by
  change (HomologicalComplex.homologyMap (projection U) n ≫
    HomologicalComplex.homologyMap (map f U V hf) n).hom =
      (HomologicalComplex.homologyMap (chainMap f) n ≫
        HomologicalComplex.homologyMap (projection V) n).hom
  rw [← HomologicalComplex.homologyMap_comp, ← HomologicalComplex.homologyMap_comp,
    projection_map]

/-- Removing a contractible subspace does not change positive absolute
homology in dimensions at least two. -/
theorem toRelative_bijective (U : Set X) [ContractibleSpace U] (k : ℕ) :
    Bijective (toRelative U (k + 2)) := by
  let := PeriodTorusHigherHomology.contractible_homology_subsingleton U (k + 1)
    (Nat.succ_ne_zero k)
  let := PeriodTorusHigherHomology.contractible_homology_subsingleton U (k + 2)
    (Nat.succ_ne_zero (k + 1))
  constructor
  · rw [← LinearMap.ker_eq_bot, toRelative_ker]
    exact LinearMap.range_eq_bot.mpr (Subsingleton.elim _ _)
  · rw [← LinearMap.range_eq_top, toRelative_range U (k + 1)]
    exact LinearMap.ker_eq_top.mpr (Subsingleton.elim _ _)

/-- Factor a relative pushforward through a map defined only on an open
neighborhood of its supporting set. -/
theorem relative_pushforward_eq_of_excision {Z : Type} [TopologicalSpace Z]
    (f : C(X, Y)) (U V : Set X) (hU : IsOpen U) (hV : IsOpen V)
    (hcover : U ∪ V = univ) (T : Set Y) (hf : MapsTo f U T)
    (g : C(V, Z)) (R : Set Z) (hg : MapsTo g ((Subtype.val : V → X) ⁻¹' U) R)
    (q : C(Z, Y)) (hq : MapsTo q R T) (heq : f.comp (subtypeMap V) = q.comp g)
    (n : ℕ) (a : SingularHomology X n) :
    homologyMap f U T hf n (toRelative U n a) =
      homologyMap q R T hq n
        (homologyMap g ((Subtype.val : V → X) ⁻¹' U) R hg n
          ((excisionEquiv U V hU hV hcover n).symm (toRelative U n a))) := by
  let c := (excisionEquiv U V hU hV hcover n).symm (toRelative U n a)
  have hc : homologyMap (subtypeMap V) ((Subtype.val : V → X) ⁻¹' U) U
      (excisionMapsTo U V) n c = toRelative U n a :=
    (excisionEquiv U V hU hV hcover n).apply_symm_apply (toRelative U n a)
  refine (congrArg (homologyMap f U T hf n) hc.symm).trans ?_
  change ((homologyMap f U T hf n).comp
    (homologyMap (subtypeMap V) ((Subtype.val : V → X) ⁻¹' U) U
      (excisionMapsTo U V) n)) c =
      ((homologyMap q R T hq n).comp
        (homologyMap g ((Subtype.val : V → X) ⁻¹' U) R hg n)) c
  rw [homologyMap_comp, homologyMap_comp]
  simp only [heq]

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- The absolute homology of a compactified Euclidean space is its local
homology at any chosen point, in degree at least two. -/
def onePointAbsoluteEquiv (a : OnePoint E) (k : ℕ) :
    SingularHomology (OnePoint E) (k + 2) ≃ₗ[ℤ]
      homology ({a}ᶜ : Set (OnePoint E)) (k + 2) := by
  let : ContractibleSpace ({a}ᶜ : Set (OnePoint E)) :=
    (Smale.OnePointCover.punctureHomeomorph a).contractibleSpace
  exact LinearEquiv.ofBijective (toRelative ({a}ᶜ) (k + 2))
    (toRelative_bijective ({a}ᶜ) k)

lemma onePointAbsoluteEquiv_apply (a : OnePoint E) (k : ℕ)
    (c : SingularHomology (OnePoint E) (k + 2)) :
    onePointAbsoluteEquiv a k c = toRelative ({a}ᶜ) (k + 2) c := by rfl

/-- Coordinates on the local relative group induced by absolute coordinates. -/
@[expose] def onePointRelativeCoordinate (a : OnePoint E) (k : ℕ)
    (e : HomologyCoordinate (OnePoint E) (k + 2)) :
    homology ({a}ᶜ : Set (OnePoint E)) (k + 2) ≃ₗ[ℤ] ℤ :=
  (onePointAbsoluteEquiv a k).symm.trans e

lemma onePointRelativeCoordinate_toRelative (a : OnePoint E) (k : ℕ)
    (e : HomologyCoordinate (OnePoint E) (k + 2))
    (c : SingularHomology (OnePoint E) (k + 2)) :
    onePointRelativeCoordinate a k e (toRelative ({a}ᶜ) (k + 2) c) = e c := by
  change e ((onePointAbsoluteEquiv a k).symm (onePointAbsoluteEquiv a k c)) = e c
  rw [LinearEquiv.symm_apply_apply]

/-- The relative pushforward of the absolute generator computes degree. -/
theorem relative_coordinate_homologyMap (f : C(X, OnePoint E)) (a : OnePoint E)
    (U : Set X) (hf : MapsTo f U ({a}ᶜ : Set (OnePoint E))) (k : ℕ)
    (eX : HomologyCoordinate X (k + 2)) (eE : HomologyCoordinate (OnePoint E) (k + 2)) :
    onePointRelativeCoordinate a k eE
      (homologyMap f U ({a}ᶜ) hf (k + 2) (toRelative U (k + 2) (eX.symm 1))) =
        homologicalDegree eX eE f := by
  have hnat := congrArg (fun L => L (eX.symm 1)) (toRelative_naturality f U ({a}ᶜ) hf (k + 2))
  simp only [LinearMap.comp_apply] at hnat
  rw [hnat, onePointRelativeCoordinate_toRelative]
  rfl

/-- Divisibility of a relative pushforward implies divisibility of the
normalized local degree. No choice of relative orientation sign is needed. -/
theorem dvd_localDegree_of_relative_pushforward {W : Set E} {f : C(closure W, E)} {y : E}
    (D : CompactifiedLocalMap W f y) (U : Set (OnePoint E))
    (hDU : MapsTo D.map U ({((0 : E) : OnePoint E)}ᶜ : Set (OnePoint E)))
    (k : ℕ) (e : HomologyCoordinate (OnePoint E) (k + 2)) (p : ℤ)
    (hdiv : ∃ c : homology ({((0 : E) : OnePoint E)}ᶜ : Set (OnePoint E)) (k + 2),
      homologyMap D.map U ({((0 : E) : OnePoint E)}ᶜ) hDU (k + 2)
        (toRelative U (k + 2) (e.symm 1)) = p • c) : p ∣ D.degree e := by
  obtain ⟨c, hc⟩ := hdiv
  have heq := congrArg (onePointRelativeCoordinate ((0 : E) : OnePoint E) k e) hc
  rw [relative_coordinate_homologyMap] at heq
  simp only [map_zsmul] at heq
  refine ⟨homologicalDegree e e (compactBallCollapse (0 : E) 1 one_ne_zero) *
    onePointRelativeCoordinate ((0 : E) : OnePoint E) k e c, ?_⟩
  rw [CompactifiedLocalMap.degree, heq]
  change _ * (p * _) = p * (_ * _)
  ring

/-- The divisibility calculation may be carried out on an excised source
and then followed by a target collapse. -/
theorem dvd_localDegree_of_excision_pushforward {Z : Type} [TopologicalSpace Z]
    {W : Set E} {f : C(closure W, E)} {y : E} (D : CompactifiedLocalMap W f y)
    (U V : Set (OnePoint E)) (hU : IsOpen U) (hV : IsOpen V) (hcover : U ∪ V = univ)
    (hDU : MapsTo D.map U ({((0 : E) : OnePoint E)}ᶜ : Set (OnePoint E)))
    (g : C(V, Z)) (R : Set Z) (hg : MapsTo g ((Subtype.val : V → OnePoint E) ⁻¹' U) R)
    (q : C(Z, OnePoint E)) (hq : MapsTo q R ({((0 : E) : OnePoint E)}ᶜ : Set (OnePoint E)))
    (heq : D.map.comp (subtypeMap V) = q.comp g)
    (k : ℕ) (e : HomologyCoordinate (OnePoint E) (k + 2)) (p : ℤ)
    (hdiv : ∃ c : homology R (k + 2),
      homologyMap g ((Subtype.val : V → OnePoint E) ⁻¹' U) R hg (k + 2)
        ((excisionEquiv U V hU hV hcover (k + 2)).symm
          (toRelative U (k + 2) (e.symm 1))) = p • c) : p ∣ D.degree e := by
  obtain ⟨c, hc⟩ := hdiv
  apply dvd_localDegree_of_relative_pushforward D U hDU k e p
  refine ⟨homologyMap q R ({((0 : E) : OnePoint E)}ᶜ) hq (k + 2) c, ?_⟩
  rw [relative_pushforward_eq_of_excision D.map U V hU hV hcover _ hDU g R hg q hq heq, hc]
  exact map_zsmul _ p c

end Submission.Seed.HSPort.hs_newman.Relative
