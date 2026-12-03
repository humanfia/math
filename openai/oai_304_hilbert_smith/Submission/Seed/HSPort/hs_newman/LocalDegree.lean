-- HS port (seed package oai_304_hilbert_smith, 2026-10-19). Source: our own LOT tree
-- hilbert_smith_padic_dimension_three, lib 73afa41051ce, obligation o001 `hs_newman` (accepted at 7a6a378dc46f),
-- file Submission/Obl/hs_newman/LocalDegree.lean. Proved there under the same toolchain and pins (Lean v4.35.0-rc3,
-- Mathlib 5e0c4e5, lean-pool e9d53e9c). Changes: names and module paths renamed
-- Submission.Obl.* -> Submission.Seed.HSPort.*, Submission.Seed.HilbertSmith ->
-- Submission.Seed.HSPort.HilbertSmith, Submission.<obligation> ->
-- Submission.Seed.HSPort.<obligation>; nothing else. Authors: the LOT sessions of that
-- tree (<team>); license: ours.
module

public import Submission.Seed.HSPort.hs_newman.BallHomotopy
public import Submission.Seed.HSPort.hs_newman.DegreeAdditivity

/-!
# Degree on a relatively compact open set

An admissible target has a positive distance from the boundary image.
Collapsing a sufficiently small target ball yields a map of compactified
Euclidean spaces. Its degree is independent of the radius and is normalized
by the unit degree of the standard target-ball collapse.
-/

public section

namespace Submission.Seed.HSPort.hs_newman

open Set Metric
open scoped Topology unitInterval

noncomputable section

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
/-- A target outside a compact boundary image has a uniform positive gap. -/
theorem exists_boundary_gap (W : Set E) (hWo : IsOpen W) (hK : IsCompact (closure W))
    (f : C(closure W, E)) (y : E)
    (hy : ∀ x : closure W, (x : E) ∉ W → f x ≠ y) :
    ∃ r > 0, ∀ x : closure W, (x : E) ∉ W → r ≤ dist (f x) y := by
  let : CompactSpace (closure W) := isCompact_iff_compactSpace.mp hK
  let B : Set (closure W) := {x | x.val ∉ W}
  have hB : IsClosed B := hWo.isClosed_compl.preimage continuous_subtype_val
  have himage : IsClosed (f '' B) := (hB.isCompact.image f.continuous).isClosed
  have hy' : y ∈ (f '' B)ᶜ := by
    rintro ⟨x, hx, hxy⟩
    exact hy x hx hxy
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp himage.isOpen_compl y hy'
  refine ⟨r, hr, ?_⟩
  intro x hx
  by_contra hdist
  exact hball (by simpa only [mem_ball] using lt_of_not_ge hdist) ⟨x, hx, rfl⟩

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
/-- Boundary avoidance in a compact parameter family gives one radius that
works simultaneously for all parameters. -/
theorem exists_uniform_boundary_gap {P : Type*} [TopologicalSpace P] [CompactSpace P]
    (W : Set E) (hWo : IsOpen W) (hK : IsCompact (closure W))
    (f : C(P × closure W, E)) (y : C(P, E))
    (hy : ∀ p (x : closure W), (x : E) ∉ W → f (p, x) ≠ y p) :
    ∃ r > 0, ∀ p (x : closure W), (x : E) ∉ W → r ≤ dist (f (p, x)) (y p) := by
  let : CompactSpace (closure W) := isCompact_iff_compactSpace.mp hK
  let B : Set (P × closure W) := {z | z.2.val ∉ W}
  have hB : IsClosed B := hWo.isClosed_compl.preimage (continuous_subtype_val.comp continuous_snd)
  let F : C(P × closure W, E) := ⟨fun z => f z - y z.1, by fun_prop⟩
  have himage : IsClosed (F '' B) := (hB.isCompact.image F.continuous).isClosed
  have hy' : (0 : E) ∈ (F '' B)ᶜ := by
    rintro ⟨⟨p, x⟩, hx, hzero⟩
    exact hy p x hx (sub_eq_zero.mp hzero)
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp himage.isOpen_compl 0 hy'
  refine ⟨r, hr, ?_⟩
  intro p x hx
  by_contra hdist
  apply hball (a := F (p, x)) _ ⟨(p, x), hx, rfl⟩
  simpa only [mem_ball, dist_zero_right, F, ContinuousMap.coe_mk, dist_eq_norm, sub_zero]
    using lt_of_not_ge hdist

/-- One admissible choice of radius and compactified map. -/
structure CompactifiedLocalMap (W : Set E) (f : C(closure W, E)) (y : E) where
  radius : ℝ
  radius_pos : 0 < radius
  boundary_gap : ∀ x : closure W, (x : E) ∉ W → radius ≤ dist (f x) y
  map : C(OnePoint E, OnePoint E)
  map_coe : ∀ x : closure W,
    map ((x : E) : OnePoint E) = ballCollapse y radius (f x)
  map_off : ∀ x : OnePoint E,
    x ∉ ((↑) : E → OnePoint E) '' W → map x = OnePoint.infty

theorem nonempty_compactifiedLocalMap (W : Set E) (hWo : IsOpen W)
    (hK : IsCompact (closure W)) (f : C(closure W, E)) (y : E)
    (hy : ∀ x : closure W, (x : E) ∉ W → f x ≠ y) :
    Nonempty (CompactifiedLocalMap W f y) := by
  obtain ⟨r, hr, hgap⟩ := exists_boundary_gap W hWo hK f y hy
  obtain ⟨G, hG, hout⟩ := exists_compactified_ball_map W hWo hK f y r hr hgap
  exact ⟨⟨r, hr, hgap, G, hG, hout⟩⟩

namespace CompactifiedLocalMap

variable {W : Set E} {f : C(closure W, E)} {y : E}

/-- Different admissible radii and gluing choices give homotopic maps. -/
theorem homotopic (D₀ D₁ : CompactifiedLocalMap W f y)
    (hWo : IsOpen W) (hK : IsCompact (closure W)) : D₀.map.Homotopic D₁.map := by
  let r : C(I, ℝ) := ⟨fun t => (1 - (t : ℝ)) * D₀.radius + (t : ℝ) * D₁.radius,
    by fun_prop⟩
  have hr : ∀ t, 0 < r t := by
    intro t
    exact (convex_Ioi (𝕜 := ℝ) (0 : ℝ)) D₀.radius_pos D₁.radius_pos
      (sub_nonneg.mpr t.property.2) t.property.1 (sub_add_cancel 1 (t : ℝ))
  let F : C(I × closure W, E) := ⟨fun z => f z.2, by fun_prop⟩
  have hgap : ∀ t (x : closure W), (x : E) ∉ W → r t ≤ dist (F (t, x)) y := by
    intro t x hx
    exact (convex_Iic (𝕜 := ℝ) (dist (f x) y)) (D₀.boundary_gap x hx)
      (D₁.boundary_gap x hx) (sub_nonneg.mpr t.property.2) t.property.1
      (sub_add_cancel 1 (t : ℝ))
  apply compactified_ball_maps_homotopic W hWo hK F (ContinuousMap.const I y) r hr hgap
    D₀.map D₁.map _ _ D₀.map_off D₁.map_off
  · intro x
    simpa [r, F] using D₀.map_coe x
  · intro x
    simpa [r, F] using D₁.map_coe x

/-- Normalize by the universal unit degree of a fixed ball
collapse. The choice of homology generator therefore cancels. -/
@[expose] def degree (D : CompactifiedLocalMap W f y) {n : ℕ}
    (e : HomologyCoordinate (OnePoint E) n) : ℤ :=
  homologicalDegree e e (compactBallCollapse (0 : E) 1 one_ne_zero) *
    homologicalDegree e e D.map

theorem degree_eq (D₀ D₁ : CompactifiedLocalMap W f y)
    (hWo : IsOpen W) (hK : IsCompact (closure W)) {n : ℕ}
    (e : HomologyCoordinate (OnePoint E) n) : D₀.degree e = D₁.degree e := by
  unfold degree
  rw [homologicalDegree_homotopic e e (D₀.homotopic D₁ hWo hK)]

/-- Homotopy invariance with a moving target, for arbitrary admissible radius
choices at the two endpoints. -/
theorem degree_homotopy {f₀ f₁ : C(closure W, E)} {y₀ y₁ : E}
    (D₀ : CompactifiedLocalMap W f₀ y₀) (D₁ : CompactifiedLocalMap W f₁ y₁)
    (hWo : IsOpen W) (hK : IsCompact (closure W))
    (F : C(I × closure W, E)) (q : C(I, E))
    (hF₀ : ∀ x, F (0, x) = f₀ x) (hF₁ : ∀ x, F (1, x) = f₁ x)
    (hq₀ : q 0 = y₀) (hq₁ : q 1 = y₁)
    (havoid : ∀ t (x : closure W), (x : E) ∉ W → F (t, x) ≠ q t)
    {n : ℕ} (e : HomologyCoordinate (OnePoint E) n) : D₀.degree e = D₁.degree e := by
  obtain ⟨r, hr, hgap⟩ := exists_uniform_boundary_gap W hWo hK F q havoid
  have hgap₀ : ∀ x : closure W, (x : E) ∉ W → r ≤ dist (f₀ x) y₀ := by
    intro x hx
    simpa only [hF₀, hq₀] using hgap 0 x hx
  have hgap₁ : ∀ x : closure W, (x : E) ∉ W → r ≤ dist (f₁ x) y₁ := by
    intro x hx
    simpa only [hF₁, hq₁] using hgap 1 x hx
  obtain ⟨G₀, hG₀, hout₀⟩ := exists_compactified_ball_map W hWo hK f₀ y₀ r hr hgap₀
  obtain ⟨G₁, hG₁, hout₁⟩ := exists_compactified_ball_map W hWo hK f₁ y₁ r hr hgap₁
  let D₀' : CompactifiedLocalMap W f₀ y₀ := ⟨r, hr, hgap₀, G₀, hG₀, hout₀⟩
  let D₁' : CompactifiedLocalMap W f₁ y₁ := ⟨r, hr, hgap₁, G₁, hG₁, hout₁⟩
  rw [D₀.degree_eq D₀' hWo hK, D₁.degree_eq D₁' hWo hK]
  have hhom : G₀.Homotopic G₁ := by
    apply compactified_ball_maps_homotopic W hWo hK F q (ContinuousMap.const I r)
      (fun _ => hr) hgap G₀ G₁ _ _ hout₀ hout₁
    · intro x
      simpa only [hq₀, hF₀, ContinuousMap.const_apply] using hG₀ x
    · intro x
      simpa only [hq₁, hF₁, ContinuousMap.const_apply] using hG₁ x
  change _ * homologicalDegree e e G₀ = _ * homologicalDegree e e G₁
  rw [homologicalDegree_homotopic e e hhom]

omit [FiniteDimensional ℝ E] in
theorem zero_fiber (D : CompactifiedLocalMap W f y) :
    D.map ⁻¹' {((0 : E) : OnePoint E)} = ((↑) : E → OnePoint E) ''
      {x | ∃ hx : x ∈ closure W, x ∈ W ∧ f ⟨x, hx⟩ = y} :=
  compactified_ball_map_zero_fiber W f y D.radius D.radius_pos.ne' D.map D.map_coe D.map_off

/-- A singleton identity fiber has normalized degree one. -/
theorem degree_eq_one (D : CompactifiedLocalMap W f y)
    (U : Set E) (hU : IsOpen U) (hyU : y ∈ U) (hUW : U ⊆ W)
    (hidentity : ∀ x : closure W, (x : E) ∈ U → f x = (x : E))
    (hunique : ∀ x : closure W, (x : E) ∈ W → f x = y → (x : E) = y)
    (k : ℕ) (e : HomologyCoordinate (OnePoint E) (k + 2)) : D.degree e = 1 := by
  have hyW : y ∈ W := hUW hyU
  have hfiber : ∀ x, D.map x = ((0 : E) : OnePoint E) ↔ x = (y : OnePoint E) := by
    intro x
    change x ∈ D.map ⁻¹' {((0 : E) : OnePoint E)} ↔ x = (y : OnePoint E)
    rw [D.zero_fiber]
    constructor
    · rintro ⟨z, ⟨hz, hzW, hfz⟩, rfl⟩
      exact congrArg OnePoint.some (hunique ⟨z, hz⟩ hzW hfz)
    · rintro rfl
      exact ⟨y, ⟨subset_closure hyW, hyW, hidentity ⟨y, subset_closure hyW⟩ hyU⟩, rfl⟩
  have hcmp : ∀ x, compactBallCollapse y D.radius D.radius_pos.ne' x =
      ((0 : E) : OnePoint E) ↔ x = (y : OnePoint E) := by
    intro x
    change x ∈ compactBallCollapse y D.radius D.radius_pos.ne' ⁻¹'
      {((0 : E) : OnePoint E)} ↔ x ∈ ({(y : OnePoint E)} : Set (OnePoint E))
    rw [compactBallCollapse_zero_fiber]
  have heq : D.map =ᶠ[𝓝 (y : OnePoint E)] compactBallCollapse y D.radius D.radius_pos.ne' := by
    apply Filter.eventually_of_mem ((OnePoint.isOpen_image_coe.mpr hU).mem_nhds ⟨y, hyU, rfl⟩)
    rintro x ⟨z, hz, rfl⟩
    rw [D.map_coe ⟨z, subset_closure (hUW hz)⟩, compactBallCollapse_coe,
      hidentity ⟨z, subset_closure (hUW hz)⟩ hz]
  have hdeg := homologicalDegree_eq_of_singleton_fiber_of_eventuallyEq
    D.map (compactBallCollapse y D.radius D.radius_pos.ne') (y : OnePoint E)
    hfiber hcmp heq (k + 1) e e
  unfold degree
  rw [hdeg, homologicalDegree_compactBallCollapse_eq y 0 D.radius 1 D.radius_pos zero_lt_one]
  rcases Int.isUnit_iff.mp
    (isUnit_homologicalDegree_compactBallCollapse (0 : E) 1 one_ne_zero k e) with h | h <;>
    rw [h] <;> norm_num

/-- An empty admissible fiber has degree zero. -/
theorem degree_eq_zero (D : CompactifiedLocalMap W f y)
    (hempty : ∀ x : closure W, (x : E) ∈ W → f x ≠ y)
    (k : ℕ) (e : HomologyCoordinate (OnePoint E) (k + 1)) : D.degree e = 0 := by
  have hzero : homologicalDegree e e D.map = 0 := by
    by_contra hne
    obtain ⟨x, hx⟩ := surjective_of_homologicalDegree_ne_zero D.map k e e hne ((0 : E) : OnePoint E)
    have hx' : x ∈ D.map ⁻¹' {((0 : E) : OnePoint E)} := hx
    rw [D.zero_fiber] at hx'
    obtain ⟨z, ⟨hz, hzW, hfz⟩, _⟩ := hx'
    exact hempty ⟨z, hz⟩ hzW hfz
  simp only [degree, hzero, mul_zero]

end CompactifiedLocalMap

end

end Submission.Seed.HSPort.hs_newman
