-- HS port (seed package oai_304_hilbert_smith, 2026-10-19). Source: our own LOT tree
-- hilbert_smith_padic_dimension_three, lib 73afa41051ce, obligation o001 `hs_newman` (accepted at 7a6a378dc46f),
-- file Submission/Obl/hs_newman/RelativeDegreeFormula.lean. Proved there under the same toolchain and pins (Lean v4.35.0-rc3,
-- Mathlib 5e0c4e5, lean-pool e9d53e9c). Changes: names and module paths renamed
-- Submission.Obl.* -> Submission.Seed.HSPort.*, Submission.Seed.HilbertSmith ->
-- Submission.Seed.HSPort.HilbertSmith, Submission.<obligation> ->
-- Submission.Seed.HSPort.<obligation>; nothing else. Authors: the LOT sessions of that
-- tree (<team>); license: ours.
module

public import Submission.Seed.HSPort.hs_newman.OpenDegreeBridge

/-!
# The relative local-homology formula for Brouwer degree

With the standard Euclidean orientation, the coefficient of the relative
pushforward is exactly the normalized compactification degree.
-/

public section

set_option backward.isDefEq.respectTransparency.types false

open Set Function Mathoverflow1973 SingularMayerVietoris

noncomputable section

namespace Submission.Seed.HSPort.hs_newman.Relative

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

lemma compactBallCollapse_point_mapsTo (y : E) (r : ℝ) (hr : r ≠ 0) :
    MapsTo (compactBallCollapse y r hr) ({(y : OnePoint E)}ᶜ)
      ({((0 : E) : OnePoint E)}ᶜ) := by
  intro x hx hx0
  apply hx
  have h : x ∈ (compactBallCollapse y r hr) ⁻¹' {((0 : E) : OnePoint E)} := hx0
  rw [compactBallCollapse_zero_fiber] at h
  exact h

lemma ballCollapse_finite_factor (y : E) (r : ℝ) (hr : r ≠ 0) :
    ballCollapse y r = (compactBallCollapse y r hr).comp finiteInclusion := by
  ext x
  exact (compactBallCollapse_coe y x r hr).symm

/-- The relative collapse map is the restriction of its compactified map. -/
theorem relative_ballCollapse_factor (y : E) (r : ℝ) (hr : r ≠ 0)
    (n : ℕ) (a : homology ({y}ᶜ : Set E) n) :
    homologyMap (ballCollapse y r) ({y}ᶜ) ({((0 : E) : OnePoint E)}ᶜ)
      (ballCollapse_mapsTo y r hr) n a =
    homologyMap (compactBallCollapse y r hr) ({(y : OnePoint E)}ᶜ)
      ({((0 : E) : OnePoint E)}ᶜ) (compactBallCollapse_point_mapsTo y r hr) n
      (finitePointEquiv y n a) := by
  rw [finitePointEquiv_apply, ← LinearMap.comp_apply, homologyMap_comp]
  simp only [ballCollapse_finite_factor y r hr]

/-- The collapse's relative coefficient equals its absolute degree times the
standard Euclidean local coefficient. -/
theorem relative_ballCollapse_coordinate (n : ℕ) (y : EuclideanSpace ℝ (Fin (n + 2)))
    (r : ℝ) (hr : r ≠ 0) (a : homology ({y}ᶜ : Set (EuclideanSpace ℝ (Fin (n + 2)))) (n + 2)) :
    onePointRelativeCoordinate ((0 : EuclideanSpace ℝ (Fin (n + 2))) : OnePoint _) n
      (orientedEuclideanCoordinate n)
      (homologyMap (ballCollapse y r) ({y}ᶜ) ({((0 : EuclideanSpace ℝ (Fin (n + 2))) : OnePoint _)}ᶜ)
        (ballCollapse_mapsTo y r hr) (n + 2) a) =
      homologicalDegree (orientedEuclideanCoordinate n) (orientedEuclideanCoordinate n)
        (compactBallCollapse y r hr) * pointEquiv n y a := by
  obtain ⟨b, rfl⟩ := (euclideanAbsoluteEquiv y n).surjective a
  rw [relative_ballCollapse_factor y r hr, euclideanAbsoluteEquiv_push]
  have hnat := congrArg (fun L => L b)
    (toRelative_naturality (compactBallCollapse y r hr) ({(y : OnePoint _)}ᶜ)
      ({((0 : EuclideanSpace ℝ (Fin (n + 2))) : OnePoint _)}ᶜ)
      (compactBallCollapse_point_mapsTo y r hr) (n + 2))
  simp only [LinearMap.comp_apply] at hnat
  rw [hnat, onePointRelativeCoordinate_toRelative, coordinate_homologyMap]
  rw [pointEquiv_euclideanAbsoluteEquiv]
  rfl

/-- The local-homology pushforward of the oriented compact-support class
computes the normalized degree exactly. -/
theorem localDegree_eq_pointEquiv_pushforward (n : ℕ)
    {W V : Set (EuclideanSpace ℝ (Fin (n + 2)))}
    {f : C(closure W, EuclideanSpace ℝ (Fin (n + 2)))}
    {y : EuclideanSpace ℝ (Fin (n + 2))} (D : CompactifiedLocalMap W f y)
    (K : Set (EuclideanSpace ℝ (Fin (n + 2)))) (hK : IsCompact K) (hV : IsOpen V)
    (hKV : K ⊆ V) (hVW : V ⊆ W)
    (hfiber : ∀ x : closure W, x.val ∈ W → f x = y → x.val ∈ K)
    (hg : MapsTo (closureMapRestriction f hVW) ((Subtype.val : V → _) ⁻¹' Kᶜ) ({y}ᶜ)) :
    D.degree (orientedEuclideanCoordinate n) = pointEquiv n y
      (homologyMap (closureMapRestriction f hVW) ((Subtype.val : V → _) ⁻¹' Kᶜ) ({y}ᶜ) hg (n + 2)
        (openSupportClass K V hK hV hKV (n + 2) ((orientedEuclideanCoordinate n).symm 1))) := by
  let e := orientedEuclideanCoordinate n
  have hdegree := relative_coordinate_homologyMap D.map
    (((0 : EuclideanSpace ℝ (Fin (n + 2)))) : OnePoint _)
    ((OnePoint.some '' K)ᶜ) (localMap_complement_mapsTo D K hfiber) n e e
  rw [relative_degree_factor D K V hK hV hKV _ (closureMapRestriction f hVW) ({y}ᶜ) hg
    (ballCollapse y D.radius) (ballCollapse_mapsTo y D.radius D.radius_pos.ne')
    (localMap_factor_restriction D hVW)] at hdegree
  rw [relative_ballCollapse_coordinate n y D.radius D.radius_pos.ne'] at hdegree
  change _ = homologicalDegree e e D.map at hdegree
  unfold CompactifiedLocalMap.degree
  rw [← hdegree, homologicalDegree_compactBallCollapse_eq y 0 D.radius 1
    D.radius_pos zero_lt_one (n + 2) e]
  rcases Int.isUnit_iff.mp
    (isUnit_homologicalDegree_compactBallCollapse (0 : EuclideanSpace ℝ (Fin (n + 2)))
      1 one_ne_zero n e) with h | h <;> rw [h] <;> ring

end Submission.Seed.HSPort.hs_newman.Relative
