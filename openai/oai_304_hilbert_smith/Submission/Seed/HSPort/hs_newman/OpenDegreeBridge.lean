-- HS port (seed package oai_304_hilbert_smith, 2026-10-19). Source: our own LOT tree
-- hilbert_smith_padic_dimension_three, lib 73afa41051ce, obligation o001 `hs_newman` (accepted at 7a6a378dc46f),
-- file Submission/Obl/hs_newman/OpenDegreeBridge.lean. Proved there under the same toolchain and pins (Lean v4.35.0-rc3,
-- Mathlib 5e0c4e5, lean-pool e9d53e9c). Changes: names and module paths renamed
-- Submission.Obl.* -> Submission.Seed.HSPort.*, Submission.Seed.HilbertSmith ->
-- Submission.Seed.HSPort.HilbertSmith, Submission.<obligation> ->
-- Submission.Seed.HSPort.<obligation>; nothing else. Authors: the LOT sessions of that
-- tree (<team>); license: ours.
module

public import Submission.Seed.HSPort.hs_newman.OpenSupportClass

/-!
# Degree divisibility from the pushforward of an oriented compact-support class
-/

public section

set_option backward.isDefEq.respectTransparency.types false

open Set Function Mathoverflow1973 SingularMayerVietoris

noncomputable section

namespace Submission.Seed.HSPort.hs_newman.Relative

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- A compact set containing the local fiber supports the relative degree map. -/
theorem localMap_complement_mapsTo {W : Set E} {f : C(closure W, E)} {y : E}
    (D : CompactifiedLocalMap W f y) (K : Set E)
    (hK : ∀ x : closure W, x.val ∈ W → f x = y → x.val ∈ K) :
    MapsTo D.map ((OnePoint.some '' K)ᶜ) ({((0 : E) : OnePoint E)}ᶜ) := by
  intro z hz hz0
  have hzF : z ∈ D.map ⁻¹' {((0 : E) : OnePoint E)} := hz0
  rw [D.zero_fiber] at hzF
  obtain ⟨x, ⟨hxC, hxW, hfx⟩, rfl⟩ := hzF
  exact hz (mem_image_of_mem OnePoint.some (hK ⟨x, hxC⟩ hxW hfx))

/-- The relative degree map factors through the compact-support class on any
open neighborhood on which the compactified map factors. -/
theorem relative_degree_factor {Z : Type} [TopologicalSpace Z]
    {W : Set E} {f : C(closure W, E)} {y : E} (D : CompactifiedLocalMap W f y)
    (K V : Set E) (hK : IsCompact K) (hV : IsOpen V) (hKV : K ⊆ V)
    (hDU : MapsTo D.map ((OnePoint.some '' K)ᶜ) ({((0 : E) : OnePoint E)}ᶜ))
    (g : C(V, Z)) (R : Set Z) (hg : MapsTo g ((Subtype.val : V → E) ⁻¹' Kᶜ) R)
    (q : C(Z, OnePoint E)) (hq : MapsTo q R ({((0 : E) : OnePoint E)}ᶜ))
    (heq : D.map.comp (finiteOpenInclusion V) = q.comp g)
    (n : ℕ) (a : SingularHomology (OnePoint E) n) :
    homologyMap D.map ((OnePoint.some '' K)ᶜ) ({((0 : E) : OnePoint E)}ᶜ) hDU n
      (toRelative ((OnePoint.some '' K)ᶜ) n a) =
    homologyMap q R ({((0 : E) : OnePoint E)}ᶜ) hq n
      (homologyMap g ((Subtype.val : V → E) ⁻¹' Kᶜ) R hg n
        (openSupportClass K V hK hV hKV n a)) := by
  rw [← openSupportClass_push_compactification K V hK hV hKV n a]
  rw [← LinearMap.comp_apply, homologyMap_comp, ← LinearMap.comp_apply, homologyMap_comp]
  simp only [heq]

/-- Divisibility may be checked before a target collapse, on the standard
compact-support class of an open source domain. -/
theorem dvd_localDegree_of_openSupport_pushforward {Z : Type} [TopologicalSpace Z]
    {W : Set E} {f : C(closure W, E)} {y : E} (D : CompactifiedLocalMap W f y)
    (K V : Set E) (hK : IsCompact K) (hV : IsOpen V) (hKV : K ⊆ V)
    (hfiber : ∀ x : closure W, x.val ∈ W → f x = y → x.val ∈ K)
    (g : C(V, Z)) (R : Set Z) (hg : MapsTo g ((Subtype.val : V → E) ⁻¹' Kᶜ) R)
    (q : C(Z, OnePoint E)) (hq : MapsTo q R ({((0 : E) : OnePoint E)}ᶜ))
    (heq : D.map.comp (finiteOpenInclusion V) = q.comp g)
    (k : ℕ) (e : HomologyCoordinate (OnePoint E) (k + 2)) (p : ℤ)
    (hdiv : ∃ c : homology R (k + 2),
      homologyMap g ((Subtype.val : V → E) ⁻¹' Kᶜ) R hg (k + 2)
        (openSupportClass K V hK hV hKV (k + 2) (e.symm 1)) = p • c) : p ∣ D.degree e := by
  obtain ⟨c, hc⟩ := hdiv
  apply dvd_localDegree_of_relative_pushforward D ((OnePoint.some '' K)ᶜ)
    (localMap_complement_mapsTo D K hfiber) k e p
  refine ⟨homologyMap q R ({((0 : E) : OnePoint E)}ᶜ) hq (k + 2) c, ?_⟩
  rw [relative_degree_factor D K V hK hV hKV _ g R hg q hq heq, hc]
  exact map_zsmul _ p c

/-- Restrict a map on the closed source domain to an open subset of its interior. -/
@[expose] def closureMapRestriction {W V : Set E} (f : C(closure W, E)) (hVW : V ⊆ W) : C(V, E) :=
  f.comp ⟨fun x => ⟨x.val, subset_closure (hVW x.property)⟩,
    continuous_subtype_val.subtype_mk _⟩

lemma ballCollapse_mapsTo (y : E) (r : ℝ) (hr : r ≠ 0) :
    MapsTo (ballCollapse y r) ({y}ᶜ) ({((0 : E) : OnePoint E)}ᶜ) := by
  intro x hx hxy
  exact hx ((ballCollapse_eq_zero_iff y x r hr).mp hxy)

lemma localMap_factor_restriction {W V : Set E} {f : C(closure W, E)} {y : E}
    (D : CompactifiedLocalMap W f y) (hVW : V ⊆ W) :
    D.map.comp (finiteOpenInclusion V) = (ballCollapse y D.radius).comp (closureMapRestriction f hVW) := by
  ext x
  exact D.map_coe ⟨x.val, subset_closure (hVW x.property)⟩

/-- For a map on a relatively compact domain, the ordinary relative
pushforward of its oriented source class determines degree divisibility. -/
theorem dvd_localDegree_of_map_pushforward
    {W V : Set E} {f : C(closure W, E)} {y : E} (D : CompactifiedLocalMap W f y)
    (K : Set E) (hK : IsCompact K) (hV : IsOpen V) (hKV : K ⊆ V) (hVW : V ⊆ W)
    (hfiber : ∀ x : closure W, x.val ∈ W → f x = y → x.val ∈ K)
    (hg : MapsTo (closureMapRestriction f hVW) ((Subtype.val : V → E) ⁻¹' Kᶜ) ({y}ᶜ))
    (k : ℕ) (e : HomologyCoordinate (OnePoint E) (k + 2)) (p : ℤ)
    (hdiv : ∃ c : homology ({y}ᶜ : Set E) (k + 2),
      homologyMap (closureMapRestriction f hVW) ((Subtype.val : V → E) ⁻¹' Kᶜ)
        ({y}ᶜ) hg (k + 2)
        (openSupportClass K V hK hV hKV (k + 2) (e.symm 1)) = p • c) : p ∣ D.degree e :=
  dvd_localDegree_of_openSupport_pushforward D K V hK hV hKV hfiber
    (closureMapRestriction f hVW) ({y}ᶜ) hg (ballCollapse y D.radius)
    (ballCollapse_mapsTo y D.radius D.radius_pos.ne')
    (localMap_factor_restriction D hVW) k e p hdiv

end Submission.Seed.HSPort.hs_newman.Relative
