-- HS port (seed package oai_304_hilbert_smith, 2026-10-19). Source: our own LOT tree
-- hilbert_smith_padic_dimension_three, lib 73afa41051ce, obligation o001 `hs_newman` (accepted at 7a6a378dc46f),
-- file Submission/Obl/hs_newman/Cyclic/LocalMaps.lean. Proved there under the same toolchain and pins (Lean v4.35.0-rc3,
-- Mathlib 5e0c4e5, lean-pool e9d53e9c). Changes: names and module paths renamed
-- Submission.Obl.* -> Submission.Seed.HSPort.*, Submission.Seed.HilbertSmith ->
-- Submission.Seed.HSPort.HilbertSmith, Submission.<obligation> ->
-- Submission.Seed.HSPort.<obligation>; nothing else. Authors: the LOT sessions of that
-- tree (<team>); license: ours.
module

/- Adapted from this tree’s o008 branch, commit ced747d, LocalMaps.lean.
   Namespace/import paths are changed; legacy files use public module exports. -/

public import Submission.Seed.HSPort.hs_newman.Cyclic.PairMaps

public section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false

open Set Function Topology

noncomputable section

namespace Submission.Seed.HSPort.hs_newman.Cyclic.Relative

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

/-- The map of local homology induced by restricting to a smaller open set. -/
@[expose] def openPointRestrict {U V : Set X} (h : V ⊆ U) (x : X) (hx : x ∈ V) (n : ℕ) :
    homology ({(⟨x, hx⟩ : V)}ᶜ : Set V) n →ₗ[ℤ]
      homology ({(⟨x, h hx⟩ : U)}ᶜ : Set U) n :=
  homologyMap ⟨Set.inclusion h, continuous_subtype_val.subtype_mk _⟩
    ({(⟨x, hx⟩ : V)}ᶜ) ({(⟨x, h hx⟩ : U)}ᶜ)
    (fun _ hz he => hz (Subtype.ext (congrArg (Subtype.val : U → X) he))) n

theorem openPointMap_restrict {U V : Set X} (h : V ⊆ U) (x : X) (hx : x ∈ V) (n : ℕ) :
    (openPointMap U x (h hx) n).comp (openPointRestrict h x hx n) = openPointMap V x hx n := by
  unfold openPointMap openPointRestrict
  rw [homologyMap_comp]
  rfl

/-- A map defined on a neighborhood with no other preimages of the target
induces a homomorphism from that neighborhood's local homology. -/
@[expose] def pointMapOn (f : C(X, Y)) (x : X) (y : Y) (U : Set X) (hx : x ∈ U)
    (hu : ∀ z ∈ U, f z = y → z = x) (n : ℕ) :
    homology ({(⟨x, hx⟩ : U)}ᶜ : Set U) n →ₗ[ℤ] homology ({y}ᶜ : Set Y) n :=
  homologyMap (f.comp (subtypeMap U)) ({(⟨x, hx⟩ : U)}ᶜ) ({y}ᶜ)
    (fun z hz he => hz (Subtype.ext (hu z z.property he))) n

theorem pointMapOn_restrict (f : C(X, Y)) (x : X) (y : Y) {U V : Set X}
    (h : V ⊆ U) (hx : x ∈ V) (hu : ∀ z ∈ U, f z = y → z = x) (n : ℕ) :
    (pointMapOn f x y U (h hx) hu n).comp (openPointRestrict h x hx n) =
      pointMapOn f x y V hx (fun z hz => hu z (h hz)) n := by
  unfold pointMapOn openPointRestrict
  rw [homologyMap_comp]
  rfl

/-- Pushforward on local homology through a neighborhood on which the target
fiber is a singleton. -/
@[expose] def localPushOn [T1Space X] (f : C(X, Y)) (x : X) (y : Y)
    (U : Set X) (hU : IsOpen U) (hx : x ∈ U)
    (hu : ∀ z ∈ U, f z = y → z = x) (n : ℕ) :
    homology ({x}ᶜ : Set X) n →ₗ[ℤ] homology ({y}ᶜ : Set Y) n :=
  (pointMapOn f x y U hx hu n).comp (openPointEquiv U hU x hx n).symm.toLinearMap

theorem localPushOn_openPointMap [T1Space X] (f : C(X, Y)) (x : X) (y : Y)
    (U : Set X) (hU : IsOpen U) (hx : x ∈ U)
    (hu : ∀ z ∈ U, f z = y → z = x) (n : ℕ) :
    (localPushOn f x y U hU hx hu n).comp (openPointMap U x hx n) =
      pointMapOn f x y U hx hu n := by
  ext a
  change pointMapOn f x y U hx hu n
    ((openPointEquiv U hU x hx n).symm (openPointEquiv U hU x hx n a)) = _
  rw [LinearEquiv.symm_apply_apply]

theorem localPushOn_comp_of_subspace_eq [T1Space X] (f : C(X, Y)) (x : X) (y : Y)
    (U : Set X) (hU : IsOpen U) (hx : x ∈ U)
    (hu : ∀ z ∈ U, f z = y → z = x) (n : ℕ)
    (D : Set U) (hD : D = ({(⟨x, hx⟩ : U)}ᶜ : Set U))
    (hs : MapsTo (subtypeMap U) D ({x}ᶜ))
    (ht : MapsTo (f.comp (subtypeMap U)) D ({y}ᶜ)) :
    (localPushOn f x y U hU hx hu n).comp (homologyMap (subtypeMap U) D ({x}ᶜ) hs n) =
      homologyMap (f.comp (subtypeMap U)) D ({y}ᶜ) ht n := by
  subst D
  exact localPushOn_openPointMap f x y U hU hx hu n

theorem localPushOn_openPointMap_restrict [T1Space X] (f : C(X, Y)) (x : X) (y : Y)
    {U V : Set X} (hU : IsOpen U) (h : V ⊆ U) (hx : x ∈ V)
    (hu : ∀ z ∈ U, f z = y → z = x) (n : ℕ) :
    (localPushOn f x y U hU (h hx) hu n).comp (openPointMap V x hx n) =
      pointMapOn f x y V hx (fun z hz => hu z (h hz)) n := by
  rw [← openPointMap_restrict h x hx n, ← LinearMap.comp_assoc,
    localPushOn_openPointMap, pointMapOn_restrict]

/-- The local homomorphism is unchanged by shrinking its defining neighborhood. -/
theorem localPushOn_restrict [T1Space X] (f : C(X, Y)) (x : X) (y : Y)
    {U V : Set X} (hU : IsOpen U) (hV : IsOpen V) (h : V ⊆ U) (hx : x ∈ V)
    (hu : ∀ z ∈ U, f z = y → z = x) (n : ℕ) :
    localPushOn f x y U hU (h hx) hu n =
      localPushOn f x y V hV hx (fun z hz => hu z (h hz)) n := by
  ext a
  obtain ⟨b, rfl⟩ := (openPointMap_bijective V hV x hx n).surjective a
  change (localPushOn f x y U hU (h hx) hu n).comp (openPointMap V x hx n) b =
    (localPushOn f x y V hV hx _ n).comp (openPointMap V x hx n) b
  rw [localPushOn_openPointMap_restrict, localPushOn_openPointMap]

/-- The local homomorphism is independent of the chosen isolating neighborhood. -/
theorem localPushOn_eq [T1Space X] (f : C(X, Y)) (x : X) (y : Y)
    (U V : Set X) (hU : IsOpen U) (hV : IsOpen V) (hxU : x ∈ U) (hxV : x ∈ V)
    (hu : ∀ z ∈ U, f z = y → z = x) (hv : ∀ z ∈ V, f z = y → z = x) (n : ℕ) :
    localPushOn f x y U hU hxU hu n = localPushOn f x y V hV hxV hv n := by
  rw [localPushOn_restrict f x y hU (hU.inter hV) inter_subset_left ⟨hxU, hxV⟩ hu,
    localPushOn_restrict f x y hV (hU.inter hV) inter_subset_right ⟨hxU, hxV⟩ hv]

variable {Z : Type} [TopologicalSpace Z]

/-- Local pushforward commutes with a change of source coordinates. -/
theorem localPushOn_comp_homeomorph [T1Space X] [T1Space Z]
    (f : C(X, Y)) (g : Z ≃ₜ X) (x : Z) (y : Y) (U : Set X) (hU : IsOpen U)
    (hx : g x ∈ U) (hu : ∀ z ∈ U, f z = y → z = g x) (n : ℕ) :
    (localPushOn f (g x) y U hU hx hu n).comp (homeomorphPointEquiv g x n).toLinearMap =
      localPushOn (f.comp (g : C(Z, X))) x y (g ⁻¹' U) (hU.preimage g.continuous) hx
        (fun z hz he => g.injective (hu (g z) hz he)) n := by
  let V := g ⁻¹' U
  let gr : C(V, U) := restrict (g : C(Z, X)) V U (fun _ h => h)
  have hr : MapsTo gr ({(⟨x, hx⟩ : V)}ᶜ) ({(⟨g x, hx⟩ : U)}ᶜ) := by
    intro z hz he
    exact hz (Subtype.ext (g.injective (congrArg (Subtype.val : U → X) he)))
  let H := homologyMap gr ({(⟨x, hx⟩ : V)}ᶜ) ({(⟨g x, hx⟩ : U)}ᶜ) hr n
  have hsource : (openPointMap U (g x) hx n).comp H =
      (homeomorphPointEquiv g x n).toLinearMap.comp (openPointMap V x hx n) := by
    change (homologyMap (subtypeMap U) _ _ _ n).comp (homologyMap gr _ _ hr n) =
      (homologyMap (g : C(Z, X)) _ _ _ n).comp (homologyMap (subtypeMap V) _ _ _ n)
    rw [homologyMap_comp, homologyMap_comp]
    rfl
  have htarget : (pointMapOn f (g x) y U hx hu n).comp H =
      pointMapOn (f.comp (g : C(Z, X))) x y V hx
        (fun z hz he => g.injective (hu (g z) hz he)) n := by
    change (homologyMap (f.comp (subtypeMap U)) _ _ _ n).comp
      (homologyMap gr _ _ hr n) = _
    rw [homologyMap_comp]
    rfl
  have hcomp :
      ((localPushOn f (g x) y U hU hx hu n).comp
        (homeomorphPointEquiv g x n).toLinearMap).comp (openPointMap V x hx n) =
      (localPushOn (f.comp (g : C(Z, X))) x y V (hU.preimage g.continuous) hx
        (fun z hz he => g.injective (hu (g z) hz he)) n).comp (openPointMap V x hx n) := by
    rw [LinearMap.comp_assoc, ← hsource, ← LinearMap.comp_assoc,
      localPushOn_openPointMap, htarget, localPushOn_openPointMap]
  ext a
  obtain ⟨b, rfl⟩ := (openPointMap_bijective V (hU.preimage g.continuous) x hx n).surjective a
  exact congrArg (fun k => k b) hcomp

/-- A symmetry of a map carries one local pushforward to another. -/
theorem localPushOn_invariant [T1Space X] (f : C(X, Y)) (g : X ≃ₜ X)
    (hf : ∀ x, f (g x) = f x) (x : X) (y : Y)
    (U V : Set X) (hU : IsOpen U) (hV : IsOpen V) (hxU : g x ∈ U) (hxV : x ∈ V)
    (hu : ∀ z ∈ U, f z = y → z = g x) (hv : ∀ z ∈ V, f z = y → z = x) (n : ℕ) :
    (localPushOn f (g x) y U hU hxU hu n).comp (homeomorphPointEquiv g x n).toLinearMap =
      localPushOn f x y V hV hxV hv n := by
  have hfun : f.comp (g : C(X, X)) = f := ContinuousMap.ext hf
  have h := localPushOn_comp_homeomorph f g x y U hU hxU hu n
  simp only [hfun] at h
  rw [h]
  exact localPushOn_eq f x y (g ⁻¹' U) V (hU.preimage g.continuous) hV hxU hxV _ hv n

end Submission.Seed.HSPort.hs_newman.Cyclic.Relative
