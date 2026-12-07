-- Adapted from this LOT tree, o093/x0192 at 34cb04e, Submission/Obl/Piccirillo__boundaryProductOfIncompressibleTorus/BicollarMap.lean.
import Submission.Obl.Piccirillo__extendProperDiskAcrossCutBall.Filling.CollapseMap

/-! Collapse the two ends of a sphere bicollar to the poles of the three-sphere. -/

noncomputable section

namespace Submission.Obl.Piccirillo__extendProperDiskAcrossCutBall.Filling.Bicollar

open Set Metric Topology

section
variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_newman.openSetCollapse, obligation o001, Submission/Obl/hs_newman/OpenCollapse.lean:45-50, lib 73afa41051ce.
--   where it stands there: section | namespace Submission.Obl.hs_newman | open Set | open Mathoverflow1973 SingularMayerVietoris | section | variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
/-- Collapse the complement of a coordinate patch and use its coordinates on the patch. -/
def openSetCollapse [T2Space X] (V : Set X) (hV : IsOpen V) (e : V ≃ₜ Y) :
    C(X, OnePoint Y) := by
  let e' : ↥(Vᶜ)ᶜ ≃ₜ Y := (Homeomorph.setCongr (compl_compl V)).trans e
  exact (e'.onePointCongr : C(_, _)).comp (collapseClosed Vᶜ hV.isClosed_compl)

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_newman.openSetCollapse_apply, obligation o001, Submission/Obl/hs_newman/OpenCollapse.lean:52-56, lib 73afa41051ce.
--   where it stands there: section | namespace Submission.Obl.hs_newman | open Set | open Mathoverflow1973 SingularMayerVietoris | section | variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
lemma openSetCollapse_apply [T2Space X] (V : Set X) (hV : IsOpen V) (e : V ≃ₜ Y)
    (x : V) : openSetCollapse V hV e x.val = ((e x : Y) : OnePoint Y) := by
  let z : ↥(Vᶜ)ᶜ := ⟨x,not_not.mpr x.property⟩
  let e' := (Homeomorph.setCongr (compl_compl V)).trans e
  change e'.onePointCongr (collapseClosed Vᶜ hV.isClosed_compl z.val) = _
  rw [collapse_closed_coe hV.isClosed_compl z]
  rfl

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_newman.openSetCollapse_of_notMem, obligation o001, Submission/Obl/hs_newman/OpenCollapse.lean:58-62, lib 73afa41051ce.
--   where it stands there: section | namespace Submission.Obl.hs_newman | open Set | open Mathoverflow1973 SingularMayerVietoris | section | variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
lemma openSetCollapse_of_notMem [T2Space X] (V : Set X) (hV : IsOpen V) (e : V ≃ₜ Y)
    (x : X) (hx : x ∉ V) : openSetCollapse V hV e x = OnePoint.infty := by
  let e' := (Homeomorph.setCongr (compl_compl V)).trans e
  change e'.onePointCongr (collapseClosed Vᶜ hV.isClosed_compl x) = _
  rw [(collapse_closed_infty hV.isClosed_compl x).mpr hx]
  rfl

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_newman.openSetCollapse_fiber, obligation o001, Submission/Obl/hs_newman/OpenCollapse.lean:64-76, lib 73afa41051ce.
--   where it stands there: section | namespace Submission.Obl.hs_newman | open Set | open Mathoverflow1973 SingularMayerVietoris | section | variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
lemma openSetCollapse_fiber [T2Space X] (V : Set X) (hV : IsOpen V) (e : V ≃ₜ Y)
    (x : X) (y : Y) : openSetCollapse V hV e x = (y : OnePoint Y) ↔ x = (e.symm y).val := by
  by_cases hx : x ∈ V
  · rw [show openSetCollapse V hV e x = ((e ⟨x, hx⟩ : Y) : OnePoint Y) from
      openSetCollapse_apply V hV e ⟨x, hx⟩, OnePoint.coe_eq_coe]
    constructor
    · intro he
      exact congrArg Subtype.val (e.injective (he.trans (e.apply_symm_apply y).symm))
    · intro he
      have hx' : (⟨x, hx⟩ : V) = e.symm y := Subtype.ext he
      rw [hx', e.apply_symm_apply]
  · rw [openSetCollapse_of_notMem V hV e x hx]
    exact iff_of_false (OnePoint.infty_ne_coe _) (fun h => hx (h ▸ (e.symm y).property))

end

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_newman.unitBallCollapse, obligation o001, Submission/Obl/hs_newman/BallCollapse.lean:23-26, lib 73afa41051ce.
--   where it stands there: section | namespace Submission.Obl.hs_newman | open Set Metric | section | variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
/-- Radially identify the unit ball with the whole space and collapse its
complement to infinity. -/
def unitBallCollapse : C(E, OnePoint E) :=
  openSetCollapse (ball (0 : E) 1) isOpen_ball Homeomorph.unitBall.symm

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_newman.unitBallCollapse_of_one_le_norm, obligation o001, Submission/Obl/hs_newman/BallCollapse.lean:35-38, lib 73afa41051ce.
--   where it stands there: section | namespace Submission.Obl.hs_newman | open Set Metric | section | variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
lemma unitBallCollapse_of_one_le_norm (x : E) (hx : 1 ≤ ‖x‖) :
    unitBallCollapse x = OnePoint.infty := by
  apply openSetCollapse_of_notMem
  simpa only [mem_ball, dist_zero_right, not_lt] using hx

end

section
variable {E : Type*} [TopologicalSpace E]

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_nested_separator_region_geometry.not_mem_of_mem_frontier, obligation o260, Submission/Obl/hs_nested_separator_region_geometry/Collar.lean:23-27, lib 73afa41051ce.
--   where it stands there: open Set Topology | namespace Submission.Obl.hs_nested_separator_region_geometry | variable {E : Type*} [TopologicalSpace E]
/-- A point of the frontier of an open set is not in the set. -/
theorem not_mem_of_mem_frontier {D : Set E} (hD : IsOpen D) {y : E} (hy : y ∈ frontier D) :
    y ∉ D := by
  rw [hD.frontier_eq] at hy
  exact hy.2

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_nested_separator_region_geometry.mem_frontier_of_mem_closure, obligation o260, Submission/Obl/hs_nested_separator_region_geometry/Collar.lean:29-33, lib 73afa41051ce.
--   where it stands there: open Set Topology | namespace Submission.Obl.hs_nested_separator_region_geometry | variable {E : Type*} [TopologicalSpace E]
/-- A point of the closure of an open set `D` outside `D` is on its frontier. -/
theorem mem_frontier_of_mem_closure {D : Set E} (hD : IsOpen D) {y : E} (hy : y ∈ closure D)
    (hyD : y ∉ D) : y ∈ frontier D := by
  rw [hD.frontier_eq]
  exact ⟨hy, hyD⟩

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_nested_separator_region_geometry.collar_piece_subset_or_subset, obligation o260, Submission/Obl/hs_nested_separator_region_geometry/Collar.lean:35-56, lib 73afa41051ce.
--   where it stands there: open Set Topology | namespace Submission.Obl.hs_nested_separator_region_geometry | variable {E : Type*} [TopologicalSpace E]
/-- A preconnected piece of a bicollar of the frontier of an open set `D`, missing height `0`,
lies in `D` or outside `closure D`. -/
theorem collar_piece_subset_or_subset {D F : Set E} (hD : IsOpen D) (hFD : frontier D = F)
    (hF : IsPreconnected F) (c : C(F × ℝ, E)) (hc : Function.Injective c)
    (hc0 : ∀ x : F, c (x, 0) = x) {T : Set ℝ} (hT : IsPreconnected T) (hT0 : (0 : ℝ) ∉ T) :
    c '' (univ ×ˢ T) ⊆ D ∨ c '' (univ ×ˢ T) ⊆ (closure D)ᶜ := by
  subst hFD
  have := Subtype.preconnectedSpace hF
  have hpre : IsPreconnected (c '' (univ ×ˢ T)) :=
    (isPreconnected_univ.prod hT).image _ c.continuous.continuousOn
  refine hpre.subset_or_subset hD isClosed_closure.isOpen_compl
    (disjoint_compl_right_iff_subset.mpr subset_closure) ?_
  rintro _ ⟨⟨x, t⟩, ⟨-, ht⟩, rfl⟩
  by_cases hmem : c (x, t) ∈ D
  · exact Or.inl hmem
  · right
    intro hcl
    have hfr : c (x, t) ∈ frontier D := mem_frontier_of_mem_closure hD hcl hmem
    have heq : (x, t) = ((⟨c (x, t), hfr⟩ : frontier D), (0 : ℝ)) :=
      hc (hc0 ⟨c (x, t), hfr⟩).symm
    have ht0 : t = 0 := congrArg Prod.snd heq
    exact hT0 (ht0 ▸ ht)

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_nested_separator_region_geometry.isOpen_closure_of_collar, obligation o260, Submission/Obl/hs_nested_separator_region_geometry/Collar.lean:58-81, lib 73afa41051ce.
--   where it stands there: open Set Topology | namespace Submission.Obl.hs_nested_separator_region_geometry | variable {E : Type*} [TopologicalSpace E]
/-- If both halves of a bicollar of the frontier of an open set `D` lie in `D`, then
`closure D` is open. -/
theorem isOpen_closure_of_collar {D F : Set E} (hD : IsOpen D) (hFD : frontier D = F)
    (c : C(F × ℝ, E)) (hc : IsOpenEmbedding c) (hc0 : ∀ x : F, c (x, 0) = x)
    (hpos : c '' (univ ×ˢ Ioi 0) ⊆ D) (hneg : c '' (univ ×ˢ Iio 0) ⊆ D) :
    IsOpen (closure D) := by
  subst hFD
  have hrange : range c ⊆ closure D := by
    rintro _ ⟨⟨x, t⟩, rfl⟩
    rcases lt_trichotomy t 0 with ht | rfl | ht
    · exact subset_closure (hneg ⟨(x, t), ⟨mem_univ _, ht⟩, rfl⟩)
    · rw [hc0]
      exact frontier_subset_closure x.2
    · exact subset_closure (hpos ⟨(x, t), ⟨mem_univ _, ht⟩, rfl⟩)
  have hcl : closure D = D ∪ range c := by
    apply Subset.antisymm
    · intro y hy
      by_cases hyD : y ∈ D
      · exact Or.inl hyD
      · right
        exact ⟨((⟨y, mem_frontier_of_mem_closure hD hy hyD⟩ : frontier D), 0), hc0 _⟩
    · exact union_subset subset_closure hrange
  rw [hcl]
  exact hD.union hc.isOpen_range

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_nested_separator_region_geometry.exists_oriented_collar, obligation o260, Submission/Obl/hs_nested_separator_region_geometry/Collar.lean:83-136, lib 73afa41051ce.
--   where it stands there: open Set Topology | namespace Submission.Obl.hs_nested_separator_region_geometry | variable {E : Type*} [TopologicalSpace E]
/-- A bicollar of the connected frontier of an open set `D` whose closure is not the whole
preconnected space can be oriented so that its positive half lies in `D` and its negative half
outside `closure D`. -/
theorem exists_oriented_collar [PreconnectedSpace E] {D F : Set E} (hD : IsOpen D)
    (hFD : frontier D = F) (hF : IsConnected F) (hne : closure D ≠ univ)
    (c : C(F × ℝ, E)) (hc : IsOpenEmbedding c) (hc0 : ∀ x : F, c (x, 0) = x) :
    ∃ c' : C(F × ℝ, E), IsOpenEmbedding c' ∧ (∀ x : F, c' (x, 0) = x) ∧
      (∀ x : F, ∀ t : ℝ, 0 < t → c' (x, t) ∈ D) ∧
      (∀ x : F, ∀ t : ℝ, t < 0 → c' (x, t) ∉ closure D) := by
  subst hFD
  have hpos := collar_piece_subset_or_subset hD rfl hF.isPreconnected c hc.injective hc0
    (T := Ioi 0) isPreconnected_Ioi (by simp)
  have hneg := collar_piece_subset_or_subset hD rfl hF.isPreconnected c hc.injective hc0
    (T := Iio 0) isPreconnected_Iio (by simp)
  obtain ⟨x₀, hx₀⟩ := hF.nonempty
  have hx₀cl : x₀ ∈ closure D := frontier_subset_closure hx₀
  have hnotin : ¬ (c '' (univ ×ˢ Ioi 0) ⊆ D ∧ c '' (univ ×ˢ Iio 0) ⊆ D) := by
    rintro ⟨h1, h2⟩
    rcases isClopen_iff.mp ⟨isClosed_closure, isOpen_closure_of_collar hD rfl c hc hc0 h1 h2⟩
      with h | h
    · rw [h] at hx₀cl
      exact hx₀cl
    · exact hne h
  have hnotout :
      ¬ (c '' (univ ×ˢ Ioi 0) ⊆ (closure D)ᶜ ∧ c '' (univ ×ˢ Iio 0) ⊆ (closure D)ᶜ) := by
    rintro ⟨h1, h2⟩
    obtain ⟨y, hyc, hyD⟩ := mem_closure_iff.mp hx₀cl (range c) hc.isOpen_range
      ⟨((⟨x₀, hx₀⟩ : frontier D), 0), hc0 _⟩
    obtain ⟨⟨x, t⟩, rfl⟩ := hyc
    rcases lt_trichotomy t 0 with ht | rfl | ht
    · exact h2 ⟨(x, t), ⟨mem_univ _, ht⟩, rfl⟩ (subset_closure hyD)
    · rw [hc0] at hyD
      exact not_mem_of_mem_frontier hD x.2 hyD
    · exact h1 ⟨(x, t), ⟨mem_univ _, ht⟩, rfl⟩ (subset_closure hyD)
  rcases hpos with hp | hp <;> rcases hneg with hn | hn
  · exact absurd ⟨hp, hn⟩ hnotin
  · exact ⟨c, hc, hc0, fun x t ht => hp ⟨(x, t), ⟨mem_univ _, ht⟩, rfl⟩,
      fun x t ht => hn ⟨(x, t), ⟨mem_univ _, ht⟩, rfl⟩⟩
  · let σ : frontier D × ℝ ≃ₜ frontier D × ℝ :=
      (Homeomorph.refl (frontier D)).prodCongr (Homeomorph.neg ℝ)
    have hσ : ∀ x : frontier D, ∀ t : ℝ,
        (c.comp (σ : C(frontier D × ℝ, frontier D × ℝ))) (x, t) = c (x, -t) :=
      fun _ _ => rfl
    refine ⟨c.comp (σ : C(frontier D × ℝ, frontier D × ℝ)), hc.comp σ.isOpenEmbedding, ?_, ?_,
      ?_⟩
    · intro x
      rw [hσ, neg_zero, hc0]
    · intro x t ht
      rw [hσ]
      exact hn ⟨(x, -t), ⟨mem_univ _, neg_neg_iff_pos.mpr ht⟩, rfl⟩
    · intro x t ht
      rw [hσ]
      exact hp ⟨(x, -t), ⟨mem_univ _, neg_pos.mpr ht⟩, rfl⟩
  · exact absurd ⟨hp, hn⟩ hnotout

end

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_bicollar_two_fiber_collapse.UnitSphere, obligation o204, Submission/Obl/hs_bicollar_two_fiber_collapse/Radial.lean:13-13, lib 73afa41051ce.
--   where it stands there: open Set Metric Topology | namespace Submission.Obl.hs_bicollar_two_fiber_collapse | section | variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
abbrev UnitSphere (E : Type) [NormedAddCommGroup E] := sphere (0 : E) 1

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_bicollar_two_fiber_collapse.BandInterval, obligation o204, Submission/Obl/hs_bicollar_two_fiber_collapse/Radial.lean:14-14, lib 73afa41051ce.
--   where it stands there: open Set Metric Topology | namespace Submission.Obl.hs_bicollar_two_fiber_collapse | section | variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
abbrev BandInterval := Icc (-1 : ℝ) 1

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_bicollar_two_fiber_collapse.bandVector, obligation o204, Submission/Obl/hs_bicollar_two_fiber_collapse/Radial.lean:16-18, lib 73afa41051ce.
--   where it stands there: open Set Metric Topology | namespace Submission.Obl.hs_bicollar_two_fiber_collapse | section | variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
/-- Polar coordinates on the closed unit ball, with the center at height one. -/
def bandVector (p : UnitSphere E × BandInterval) : E :=
  Real.sqrt ((1 - (p.2 : ℝ)) / 2) • (p.1 : E)

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_bicollar_two_fiber_collapse.continuous_bandVector, obligation o204, Submission/Obl/hs_bicollar_two_fiber_collapse/Radial.lean:20-22, lib 73afa41051ce.
--   where it stands there: open Set Metric Topology | namespace Submission.Obl.hs_bicollar_two_fiber_collapse | section | variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
lemma continuous_bandVector : Continuous (bandVector (E := E)) := by
  unfold bandVector
  fun_prop

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_bicollar_two_fiber_collapse.norm_bandVector, obligation o204, Submission/Obl/hs_bicollar_two_fiber_collapse/Radial.lean:24-27, lib 73afa41051ce.
--   where it stands there: open Set Metric Topology | namespace Submission.Obl.hs_bicollar_two_fiber_collapse | section | variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
lemma norm_bandVector (p : UnitSphere E × BandInterval) :
    ‖bandVector p‖ = Real.sqrt ((1 - (p.2 : ℝ)) / 2) := by
  rw [bandVector, norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
    mem_sphere_zero_iff_norm.mp p.1.property, mul_one]

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_bicollar_two_fiber_collapse.sq_norm_bandVector, obligation o204, Submission/Obl/hs_bicollar_two_fiber_collapse/Radial.lean:29-32, lib 73afa41051ce.
--   where it stands there: open Set Metric Topology | namespace Submission.Obl.hs_bicollar_two_fiber_collapse | section | variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
lemma sq_norm_bandVector (p : UnitSphere E × BandInterval) :
    ‖bandVector p‖ ^ 2 = (1 - (p.2 : ℝ)) / 2 := by
  rw [norm_bandVector, Real.sq_sqrt]
  linarith [p.2.property.2]

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_bicollar_two_fiber_collapse.bandVector_injective_away_zero, obligation o204, Submission/Obl/hs_bicollar_two_fiber_collapse/Radial.lean:34-49, lib 73afa41051ce.
--   where it stands there: open Set Metric Topology | namespace Submission.Obl.hs_bicollar_two_fiber_collapse | section | variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
lemma bandVector_injective_away_zero (p q : UnitSphere E × BandInterval)
    (hp : bandVector p ≠ 0) (h : bandVector p = bandVector q) : p = q := by
  have ht : p.2 = q.2 := by
    apply Subtype.ext
    have hn := congrArg (fun v : E => ‖v‖ ^ 2) h
    rw [sq_norm_bandVector, sq_norm_bandVector] at hn
    linarith
  have hr : Real.sqrt ((1 - (p.2 : ℝ)) / 2) ≠ 0 := by
    intro hr
    apply hp
    simp [bandVector, hr]
  apply Prod.ext _ ht
  apply Subtype.ext
  dsimp only [bandVector] at h
  rw [← ht] at h
  exact (smul_right_injective E hr) h

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_bicollar_two_fiber_collapse.sq_norm_unitBall, obligation o204, Submission/Obl/hs_bicollar_two_fiber_collapse/Radial.lean:51-55, lib 73afa41051ce.
--   where it stands there: open Set Metric Topology | namespace Submission.Obl.hs_bicollar_two_fiber_collapse | section | variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
lemma sq_norm_unitBall (y : E) :
    ‖(Homeomorph.unitBall y : E)‖ ^ 2 = ‖y‖ ^ 2 / (1 + ‖y‖ ^ 2) := by
  rw [Homeomorph.unitBall_apply_coe, OpenPartialHomeomorph.univUnitBall_apply, norm_smul, Real.norm_eq_abs, abs_inv,
    abs_of_nonneg (Real.sqrt_nonneg _), mul_pow, inv_pow, Real.sq_sqrt (by positivity)]
  ring

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_bicollar_two_fiber_collapse.sq_norm_unitBall_le_half, obligation o204, Submission/Obl/hs_bicollar_two_fiber_collapse/Radial.lean:57-60, lib 73afa41051ce.
--   where it stands there: open Set Metric Topology | namespace Submission.Obl.hs_bicollar_two_fiber_collapse | section | variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
lemma sq_norm_unitBall_le_half (y : E) :
    ‖(Homeomorph.unitBall y : E)‖ ^ 2 ≤ 1 / 2 ↔ ‖y‖ ≤ 1 := by
  rw [sq_norm_unitBall, div_le_iff₀ (by positivity)]
  constructor <;> intro h <;> nlinarith [norm_nonneg y]

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_bicollar_two_fiber_collapse.unitBallCollapse_finite, obligation o204, Submission/Obl/hs_bicollar_two_fiber_collapse/Radial.lean:63-65, lib 73afa41051ce.
--   where it stands there: open Set Metric Topology | namespace Submission.Obl.hs_bicollar_two_fiber_collapse | section | variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
lemma unitBallCollapse_finite (v y : E) :
    unitBallCollapse v = OnePoint.some y ↔ v = (Homeomorph.unitBall y : E) :=
  openSetCollapse_fiber _ _ _ v y

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_bicollar_two_fiber_collapse.unitBallCollapse_mem_closedBall, obligation o204, Submission/Obl/hs_bicollar_two_fiber_collapse/Radial.lean:68-84, lib 73afa41051ce.
--   where it stands there: open Set Metric Topology | namespace Submission.Obl.hs_bicollar_two_fiber_collapse | section | variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
lemma unitBallCollapse_mem_closedBall (v : E) :
    unitBallCollapse v ∈ OnePoint.some '' closedBall (0 : E) 1 ↔ ‖v‖ ^ 2 ≤ 1 / 2 := by
  constructor
  · rintro ⟨y, hy, heq⟩
    rw [(unitBallCollapse_finite v y).mp heq.symm]
    exact (sq_norm_unitBall_le_half y).mpr (mem_closedBall_zero_iff.mp hy)
  · intro hv
    have hvb : v ∈ ball (0 : E) 1 := by
      rw [mem_ball_zero_iff]
      nlinarith [norm_nonneg v]
    let y : E := Homeomorph.unitBall.symm ⟨v, hvb⟩
    have hy : (Homeomorph.unitBall y : E) = v :=
      congrArg Subtype.val (Homeomorph.unitBall.apply_symm_apply ⟨v, hvb⟩)
    refine ⟨y, mem_closedBall_zero_iff.mpr ?_, ?_⟩
    · apply (sq_norm_unitBall_le_half y).mp
      rwa [hy]
    · exact ((unitBallCollapse_finite v y).mpr hy.symm).symm

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_bicollar_two_fiber_collapse.bandMap, obligation o204, Submission/Obl/hs_bicollar_two_fiber_collapse/Radial.lean:86-88, lib 73afa41051ce.
--   where it stands there: open Set Metric Topology | namespace Submission.Obl.hs_bicollar_two_fiber_collapse | section | variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
/-- Both boundary spheres of the cylinder are collapsed to its two poles. -/
def bandMap : C(UnitSphere E × BandInterval, OnePoint E) :=
  unitBallCollapse.comp ⟨bandVector, continuous_bandVector⟩

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_bicollar_two_fiber_collapse.bandMap_apply, obligation o204, Submission/Obl/hs_bicollar_two_fiber_collapse/Radial.lean:90-91, lib 73afa41051ce.
--   where it stands there: open Set Metric Topology | namespace Submission.Obl.hs_bicollar_two_fiber_collapse | section | variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
lemma bandMap_apply (p : UnitSphere E × BandInterval) :
    bandMap p = unitBallCollapse (bandVector p) := rfl

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_bicollar_two_fiber_collapse.bandMap_top, obligation o204, Submission/Obl/hs_bicollar_two_fiber_collapse/Radial.lean:93-96, lib 73afa41051ce.
--   where it stands there: open Set Metric Topology | namespace Submission.Obl.hs_bicollar_two_fiber_collapse | section | variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
lemma bandMap_top (x : UnitSphere E) :
    bandMap (x, ⟨1, by constructor <;> norm_num⟩) = OnePoint.some (0 : E) := by
  rw [bandMap_apply, unitBallCollapse_finite]
  simp [bandVector]

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_bicollar_two_fiber_collapse.bandMap_bottom, obligation o204, Submission/Obl/hs_bicollar_two_fiber_collapse/Radial.lean:98-103, lib 73afa41051ce.
--   where it stands there: open Set Metric Topology | namespace Submission.Obl.hs_bicollar_two_fiber_collapse | section | variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
lemma bandMap_bottom (x : UnitSphere E) :
    bandMap (x, ⟨-1, by constructor <;> norm_num⟩) = OnePoint.infty := by
  rw [bandMap_apply]
  apply unitBallCollapse_of_one_le_norm
  rw [norm_bandVector]
  norm_num

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_bicollar_two_fiber_collapse.bandMap_mem_closedBall, obligation o204, Submission/Obl/hs_bicollar_two_fiber_collapse/Radial.lean:105-109, lib 73afa41051ce.
--   where it stands there: open Set Metric Topology | namespace Submission.Obl.hs_bicollar_two_fiber_collapse | section | variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
lemma bandMap_mem_closedBall (p : UnitSphere E × BandInterval) :
    bandMap p ∈ OnePoint.some '' closedBall (0 : E) 1 ↔ 0 ≤ (p.2 : ℝ) := by
  change unitBallCollapse (bandVector p) ∈ _ ↔ _
  rw [unitBallCollapse_mem_closedBall, sq_norm_bandVector]
  constructor <;> intro h <;> linarith

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_bicollar_two_fiber_collapse.bandMap_fibers, obligation o204, Submission/Obl/hs_bicollar_two_fiber_collapse/Radial.lean:111-127, lib 73afa41051ce.
--   where it stands there: open Set Metric Topology | namespace Submission.Obl.hs_bicollar_two_fiber_collapse | section | variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
lemma bandMap_fibers (p q : UnitSphere E × BandInterval) (h : bandMap p = bandMap q) :
    bandMap p = OnePoint.some (0 : E) ∨ bandMap p = OnePoint.infty ∨ p = q := by
  by_cases hi : bandMap p = OnePoint.infty
  · exact Or.inr (Or.inl hi)
  by_cases hz : bandMap p = OnePoint.some (0 : E)
  · exact Or.inl hz
  right; right
  obtain ⟨y, hy⟩ := OnePoint.ne_infty_iff_exists.mp hi
  have hp : bandVector p = (Homeomorph.unitBall y : E) :=
    (unitBallCollapse_finite _ _).mp hy.symm
  have hq : bandVector q = (Homeomorph.unitBall y : E) :=
    (unitBallCollapse_finite _ _).mp (h.symm.trans hy.symm)
  apply bandVector_injective_away_zero p q _ (hp.trans hq.symm)
  intro hp0
  apply hz
  rw [bandMap_apply, unitBallCollapse_finite]
  simpa using hp0

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_bicollar_two_fiber_collapse.bandMap_surjective, obligation o204, Submission/Obl/hs_bicollar_two_fiber_collapse/Radial.lean:129-159, lib 73afa41051ce.
--   where it stands there: open Set Metric Topology | namespace Submission.Obl.hs_bicollar_two_fiber_collapse | section | variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
lemma bandMap_surjective [Nonempty (UnitSphere E)] :
    Function.Surjective (bandMap (E := E)) := by
  intro y
  induction y using OnePoint.rec with
  | infty =>
    obtain ⟨x⟩ := ‹Nonempty (UnitSphere E)›
    exact ⟨(x, ⟨-1, by constructor <;> norm_num⟩), bandMap_bottom x⟩
  | coe y =>
    by_cases hy : y = 0
    · subst y
      obtain ⟨x⟩ := ‹Nonempty (UnitSphere E)›
      exact ⟨(x, ⟨1, by constructor <;> norm_num⟩), bandMap_top x⟩
    let v : E := Homeomorph.unitBall y
    have hv : v ≠ 0 := by
      intro hv
      apply hy
      apply Homeomorph.unitBall.injective
      apply Subtype.ext
      simpa [v] using hv
    have hn : 0 < ‖v‖ := norm_pos_iff.mpr hv
    have hn1 : ‖v‖ < 1 := mem_ball_zero_iff.mp (Homeomorph.unitBall y).property
    let x : UnitSphere E := ⟨‖v‖⁻¹ • v, by
      rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_inv,
        abs_of_pos hn, inv_mul_cancel₀ hn.ne']⟩
    let t : BandInterval := ⟨1 - 2 * ‖v‖ ^ 2, by
      constructor <;> nlinarith [sq_nonneg ‖v‖]⟩
    refine ⟨(x, t), ?_⟩
    rw [bandMap_apply, unitBallCollapse_finite]
    change Real.sqrt ((1 - (1 - 2 * ‖v‖ ^ 2)) / 2) • (‖v‖⁻¹ • v) = v
    rw [show (1 - (1 - 2 * ‖v‖ ^ 2)) / 2 = ‖v‖ ^ 2 by ring,
      Real.sqrt_sq (norm_nonneg v), smul_smul, mul_inv_cancel₀ hn.ne', one_smul]

end

section
variable {E : Type*} [TopologicalSpace E] [T2Space E] [LocallyCompactSpace E] {K B : Set E}

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_bicollar_two_fiber_collapse.collarBandEmbedding, obligation o204, Submission/Obl/hs_bicollar_two_fiber_collapse/Collar.lean:13-17, lib 73afa41051ce.
--   where it stands there: open Set Topology | namespace Submission.Obl.hs_bicollar_two_fiber_collapse | variable {E : Type*} [TopologicalSpace E] [T2Space E] [LocallyCompactSpace E] {K B : Set E}
/-- The compact collar band, viewed in the one-point compactification. -/
def collarBandEmbedding (c : C(K × ℝ, E)) : C(K × Icc (-1 : ℝ) 1, OnePoint E) :=
  ⟨fun p => OnePoint.some (c (p.1, p.2)),
    OnePoint.continuous_coe.comp (c.continuous.comp
      (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)))⟩

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_bicollar_two_fiber_collapse.openCollarBand, obligation o204, Submission/Obl/hs_bicollar_two_fiber_collapse/Collar.lean:19-20, lib 73afa41051ce.
--   where it stands there: open Set Topology | namespace Submission.Obl.hs_bicollar_two_fiber_collapse | variable {E : Type*} [TopologicalSpace E] [T2Space E] [LocallyCompactSpace E] {K B : Set E}
def openCollarBand (c : C(K × ℝ, E)) : Set (OnePoint E) :=
  (fun p => OnePoint.some (c p)) '' (univ ×ˢ Ioo (-1 : ℝ) 1)

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_bicollar_two_fiber_collapse.closedCollarBand, obligation o204, Submission/Obl/hs_bicollar_two_fiber_collapse/Collar.lean:22-23, lib 73afa41051ce.
--   where it stands there: open Set Topology | namespace Submission.Obl.hs_bicollar_two_fiber_collapse | variable {E : Type*} [TopologicalSpace E] [T2Space E] [LocallyCompactSpace E] {K B : Set E}
def closedCollarBand (c : C(K × ℝ, E)) : Set (OnePoint E) :=
  range (collarBandEmbedding c)

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_bicollar_two_fiber_collapse.innerRemnant, obligation o204, Submission/Obl/hs_bicollar_two_fiber_collapse/Collar.lean:25-26, lib 73afa41051ce.
--   where it stands there: open Set Topology | namespace Submission.Obl.hs_bicollar_two_fiber_collapse | variable {E : Type*} [TopologicalSpace E] [T2Space E] [LocallyCompactSpace E] {K B : Set E}
def innerRemnant (B : Set E) (c : C(K × ℝ, E)) : Set (OnePoint E) :=
  (OnePoint.some '' closure B) \ openCollarBand c

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_bicollar_two_fiber_collapse.outerRemnant, obligation o204, Submission/Obl/hs_bicollar_two_fiber_collapse/Collar.lean:28-29, lib 73afa41051ce.
--   where it stands there: open Set Topology | namespace Submission.Obl.hs_bicollar_two_fiber_collapse | variable {E : Type*} [TopologicalSpace E] [T2Space E] [LocallyCompactSpace E] {K B : Set E}
def outerRemnant (B : Set E) (c : C(K × ℝ, E)) : Set (OnePoint E) :=
  (OnePoint.some '' B)ᶜ \ openCollarBand c

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_bicollar_two_fiber_collapse.collarBandEmbedding_injective, obligation o204, Submission/Obl/hs_bicollar_two_fiber_collapse/Collar.lean:31-37, lib 73afa41051ce.
--   where it stands there: open Set Topology | namespace Submission.Obl.hs_bicollar_two_fiber_collapse | variable {E : Type*} [TopologicalSpace E] [T2Space E] [LocallyCompactSpace E] {K B : Set E}
omit [T2Space E] [LocallyCompactSpace E] in
lemma collarBandEmbedding_injective (c : C(K × ℝ, E)) (hc : Function.Injective c) :
    Function.Injective (collarBandEmbedding c) := by
  intro p q hpq
  have h := hc (OnePoint.coe_injective hpq)
  apply Prod.ext
  · exact congrArg (fun z : K × ℝ => z.1) h
  · exact Subtype.ext (congrArg (fun z : K × ℝ => z.2) h)

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_bicollar_two_fiber_collapse.isOpen_openCollarBand, obligation o204, Submission/Obl/hs_bicollar_two_fiber_collapse/Collar.lean:39-41, lib 73afa41051ce.
--   where it stands there: open Set Topology | namespace Submission.Obl.hs_bicollar_two_fiber_collapse | variable {E : Type*} [TopologicalSpace E] [T2Space E] [LocallyCompactSpace E] {K B : Set E}
omit [T2Space E] [LocallyCompactSpace E] in
lemma isOpen_openCollarBand (c : C(K × ℝ, E)) (hc : IsOpenEmbedding c) :
    IsOpen (openCollarBand c) :=
  (OnePoint.isOpenEmbedding_coe.comp hc).isOpenMap _ (isOpen_univ.prod isOpen_Ioo)

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_bicollar_two_fiber_collapse.isClosed_closedCollarBand, obligation o204, Submission/Obl/hs_bicollar_two_fiber_collapse/Collar.lean:43-45, lib 73afa41051ce.
--   where it stands there: open Set Topology | namespace Submission.Obl.hs_bicollar_two_fiber_collapse | variable {E : Type*} [TopologicalSpace E] [T2Space E] [LocallyCompactSpace E] {K B : Set E}
lemma isClosed_closedCollarBand [CompactSpace K] (c : C(K × ℝ, E)) :
    IsClosed (closedCollarBand c) :=
  (isCompact_range (collarBandEmbedding c).continuous).isClosed

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_bicollar_two_fiber_collapse.collarBandHomeomorph, obligation o204, Submission/Obl/hs_bicollar_two_fiber_collapse/Collar.lean:47-51, lib 73afa41051ce.
--   where it stands there: open Set Topology | namespace Submission.Obl.hs_bicollar_two_fiber_collapse | variable {E : Type*} [TopologicalSpace E] [T2Space E] [LocallyCompactSpace E] {K B : Set E}
noncomputable def collarBandHomeomorph [CompactSpace K]
    (c : C(K × ℝ, E)) (hc : Function.Injective c) :
    K × Icc (-1 : ℝ) 1 ≃ₜ closedCollarBand c :=
  ((collarBandEmbedding c).continuous.isClosedEmbedding
    (collarBandEmbedding_injective c hc)).isEmbedding.toHomeomorph

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_bicollar_two_fiber_collapse.openCollarBand_subset, obligation o204, Submission/Obl/hs_bicollar_two_fiber_collapse/Collar.lean:57-60, lib 73afa41051ce.
--   where it stands there: open Set Topology | namespace Submission.Obl.hs_bicollar_two_fiber_collapse | variable {E : Type*} [TopologicalSpace E] [T2Space E] [LocallyCompactSpace E] {K B : Set E}
omit [T2Space E] [LocallyCompactSpace E] in
lemma openCollarBand_subset (c : C(K × ℝ, E)) :
    openCollarBand c ⊆ closedCollarBand c := by
  rintro _ ⟨⟨x, t⟩, ⟨-, ht⟩, rfl⟩
  exact ⟨(x, ⟨t, ht.1.le, ht.2.le⟩), rfl⟩

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_bicollar_two_fiber_collapse.collarBand_mem_open_iff, obligation o204, Submission/Obl/hs_bicollar_two_fiber_collapse/Collar.lean:62-70, lib 73afa41051ce.
--   where it stands there: open Set Topology | namespace Submission.Obl.hs_bicollar_two_fiber_collapse | variable {E : Type*} [TopologicalSpace E] [T2Space E] [LocallyCompactSpace E] {K B : Set E}
omit [T2Space E] [LocallyCompactSpace E] in
lemma collarBand_mem_open_iff (c : C(K × ℝ, E)) (hc : Function.Injective c)
    (p : K × Icc (-1 : ℝ) 1) :
    collarBandEmbedding c p ∈ openCollarBand c ↔ -1 < (p.2 : ℝ) ∧ (p.2 : ℝ) < 1 := by
  constructor
  · rintro ⟨q, ⟨-, hq⟩, heq⟩
    have he := hc (OnePoint.coe_injective heq)
    simpa only [congrArg Prod.snd he, mem_Ioo] using hq
  · intro hp
    exact ⟨(p.1, (p.2 : ℝ)), ⟨mem_univ _, hp⟩, rfl⟩

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_bicollar_two_fiber_collapse.isClosed_innerRemnant, obligation o204, Submission/Obl/hs_bicollar_two_fiber_collapse/Collar.lean:72-74, lib 73afa41051ce.
--   where it stands there: open Set Topology | namespace Submission.Obl.hs_bicollar_two_fiber_collapse | variable {E : Type*} [TopologicalSpace E] [T2Space E] [LocallyCompactSpace E] {K B : Set E}
lemma isClosed_innerRemnant (hB : IsCompact (closure B))
    (c : C(K × ℝ, E)) (hc : IsOpenEmbedding c) : IsClosed (innerRemnant B c) :=
  (hB.image OnePoint.continuous_coe).isClosed.sdiff (isOpen_openCollarBand c hc)

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_bicollar_two_fiber_collapse.isClosed_outerRemnant, obligation o204, Submission/Obl/hs_bicollar_two_fiber_collapse/Collar.lean:76-78, lib 73afa41051ce.
--   where it stands there: open Set Topology | namespace Submission.Obl.hs_bicollar_two_fiber_collapse | variable {E : Type*} [TopologicalSpace E] [T2Space E] [LocallyCompactSpace E] {K B : Set E}
omit [T2Space E] [LocallyCompactSpace E] in
lemma isClosed_outerRemnant (hB : IsOpen B)
    (c : C(K × ℝ, E)) (hc : IsOpenEmbedding c) : IsClosed (outerRemnant B c) :=
  (OnePoint.isOpen_image_coe.mpr hB).isClosed_compl.sdiff (isOpen_openCollarBand c hc)

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_bicollar_two_fiber_collapse.collarPieces_cover, obligation o204, Submission/Obl/hs_bicollar_two_fiber_collapse/Collar.lean:80-88, lib 73afa41051ce.
--   where it stands there: open Set Topology | namespace Submission.Obl.hs_bicollar_two_fiber_collapse | variable {E : Type*} [TopologicalSpace E] [T2Space E] [LocallyCompactSpace E] {K B : Set E}
omit [T2Space E] [LocallyCompactSpace E] in
lemma collarPieces_cover (c : C(K × ℝ, E)) :
    closedCollarBand c ∪ innerRemnant B c ∪ outerRemnant B c = univ := by
  apply eq_univ_of_forall
  intro z
  by_cases hz : z ∈ openCollarBand c
  · exact Or.inl (Or.inl (openCollarBand_subset c hz))
  by_cases hB : z ∈ OnePoint.some '' closure B
  · exact Or.inl (Or.inr ⟨hB, hz⟩)
  · exact Or.inr ⟨fun h => hB (image_mono subset_closure h), hz⟩

end

section
variable {E : Type*} [TopologicalSpace E] [T2Space E] [LocallyCompactSpace E] {K B : Set E}
variable (hB : IsOpen B) (hK : frontier B = K) (c : C(K × ℝ, E)) (hc : Function.Injective c) (hc0 : ∀ x : K, c (x, 0) = x) (hpos : ∀ x : K, ∀ t : ℝ, 0 < t → c (x, t) ∈ B) (hneg : ∀ x : K, ∀ t : ℝ, t < 0 → c (x, t) ∉ closure B)
include hB hK c hc hc0 hpos hneg

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_bicollar_two_fiber_collapse.collar_mem_closure_iff, obligation o204, Submission/Obl/hs_bicollar_two_fiber_collapse/Collar.lean:100-109, lib 73afa41051ce.
--   where it stands there: open Set Topology | namespace Submission.Obl.hs_bicollar_two_fiber_collapse | variable {E : Type*} [TopologicalSpace E] [T2Space E] [LocallyCompactSpace E] {K B : Set E} | section Oriented | variable (hB : IsOpen B) (hK : frontier B = K) (c : C(K × ℝ, E)) (hc : Function.Injective c) (hc0 : ∀ x : K, c (x, 0) = x) (hpos : ∀ x : K, ∀ t : ℝ, 0 < t → c (x, t) ∈ B) (hneg : ∀ x : K, ∀ t : ℝ, t < 0 → c (x, t) ∉ closure B)
omit [T2Space E] [LocallyCompactSpace E] hB hc in
lemma collar_mem_closure_iff (x : K) (t : ℝ) : c (x, t) ∈ closure B ↔ 0 ≤ t := by
  constructor
  · intro ht
    by_contra h
    exact hneg x t (lt_of_not_ge h) ht
  · intro ht
    rcases ht.eq_or_lt with rfl | ht
    · rw [hc0]
      exact frontier_subset_closure (hK.symm ▸ x.property)
    · exact subset_closure (hpos x t ht)

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_bicollar_two_fiber_collapse.collar_mem_region_iff, obligation o204, Submission/Obl/hs_bicollar_two_fiber_collapse/Collar.lean:111-120, lib 73afa41051ce.
--   where it stands there: open Set Topology | namespace Submission.Obl.hs_bicollar_two_fiber_collapse | variable {E : Type*} [TopologicalSpace E] [T2Space E] [LocallyCompactSpace E] {K B : Set E} | section Oriented | variable (hB : IsOpen B) (hK : frontier B = K) (c : C(K × ℝ, E)) (hc : Function.Injective c) (hc0 : ∀ x : K, c (x, 0) = x) (hpos : ∀ x : K, ∀ t : ℝ, 0 < t → c (x, t) ∈ B) (hneg : ∀ x : K, ∀ t : ℝ, t < 0 → c (x, t) ∉ closure B)
omit [T2Space E] [LocallyCompactSpace E] hc in
lemma collar_mem_region_iff (x : K) (t : ℝ) : c (x, t) ∈ B ↔ 0 < t := by
  constructor
  · intro ht
    have ht0 := (collar_mem_closure_iff hK c hc0 hpos hneg x t).mp (subset_closure ht)
    rcases ht0.eq_or_lt with he | he
    · rw [← he, hc0] at ht
      exact False.elim ((not_mem_of_mem_frontier
        hB (hK.symm ▸ x.property)) ht)
    · exact he
  · exact hpos x t

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_bicollar_two_fiber_collapse.collarBand_mem_closure_iff, obligation o204, Submission/Obl/hs_bicollar_two_fiber_collapse/Collar.lean:122-126, lib 73afa41051ce.
--   where it stands there: open Set Topology | namespace Submission.Obl.hs_bicollar_two_fiber_collapse | variable {E : Type*} [TopologicalSpace E] [T2Space E] [LocallyCompactSpace E] {K B : Set E} | section Oriented | variable (hB : IsOpen B) (hK : frontier B = K) (c : C(K × ℝ, E)) (hc : Function.Injective c) (hc0 : ∀ x : K, c (x, 0) = x) (hpos : ∀ x : K, ∀ t : ℝ, 0 < t → c (x, t) ∈ B) (hneg : ∀ x : K, ∀ t : ℝ, t < 0 → c (x, t) ∉ closure B)
omit [T2Space E] [LocallyCompactSpace E] hB hc in
lemma collarBand_mem_closure_iff (p : K × Icc (-1 : ℝ) 1) :
    collarBandEmbedding c p ∈ OnePoint.some '' closure B ↔ 0 ≤ (p.2 : ℝ) := by
  change OnePoint.some (c (p.1, (p.2 : ℝ))) ∈ _ ↔ _
  rw [OnePoint.coe_injective.mem_set_image]
  exact collar_mem_closure_iff hK c hc0 hpos hneg p.1 p.2

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_bicollar_two_fiber_collapse.collarBand_mem_inner_iff, obligation o204, Submission/Obl/hs_bicollar_two_fiber_collapse/Collar.lean:128-138, lib 73afa41051ce.
--   where it stands there: open Set Topology | namespace Submission.Obl.hs_bicollar_two_fiber_collapse | variable {E : Type*} [TopologicalSpace E] [T2Space E] [LocallyCompactSpace E] {K B : Set E} | section Oriented | variable (hB : IsOpen B) (hK : frontier B = K) (c : C(K × ℝ, E)) (hc : Function.Injective c) (hc0 : ∀ x : K, c (x, 0) = x) (hpos : ∀ x : K, ∀ t : ℝ, 0 < t → c (x, t) ∈ B) (hneg : ∀ x : K, ∀ t : ℝ, t < 0 → c (x, t) ∉ closure B)
omit [T2Space E] [LocallyCompactSpace E] hB in
lemma collarBand_mem_inner_iff (p : K × Icc (-1 : ℝ) 1) :
    collarBandEmbedding c p ∈ innerRemnant B c ↔ (p.2 : ℝ) = 1 := by
  change (_ ∈ OnePoint.some '' closure B ∧ _ ∉ openCollarBand c) ↔ _
  rw [collarBand_mem_closure_iff hK c hc0 hpos hneg,
    collarBand_mem_open_iff c hc]
  constructor
  · rintro ⟨ht0, ht⟩
    by_contra hne
    exact ht ⟨by linarith, lt_of_le_of_ne p.2.property.2 hne⟩
  · intro ht
    simp [ht]

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_bicollar_two_fiber_collapse.collarBand_mem_outer_iff, obligation o204, Submission/Obl/hs_bicollar_two_fiber_collapse/Collar.lean:140-151, lib 73afa41051ce.
--   where it stands there: open Set Topology | namespace Submission.Obl.hs_bicollar_two_fiber_collapse | variable {E : Type*} [TopologicalSpace E] [T2Space E] [LocallyCompactSpace E] {K B : Set E} | section Oriented | variable (hB : IsOpen B) (hK : frontier B = K) (c : C(K × ℝ, E)) (hc : Function.Injective c) (hc0 : ∀ x : K, c (x, 0) = x) (hpos : ∀ x : K, ∀ t : ℝ, 0 < t → c (x, t) ∈ B) (hneg : ∀ x : K, ∀ t : ℝ, t < 0 → c (x, t) ∉ closure B)
omit [T2Space E] [LocallyCompactSpace E] in
lemma collarBand_mem_outer_iff (p : K × Icc (-1 : ℝ) 1) :
    collarBandEmbedding c p ∈ outerRemnant B c ↔ (p.2 : ℝ) = -1 := by
  change (_ ∉ OnePoint.some '' B ∧ _ ∉ openCollarBand c) ↔ _
  rw [collarBand_mem_open_iff c hc]
  change (OnePoint.some (c (p.1, (p.2 : ℝ))) ∉ OnePoint.some '' B ∧ _) ↔ _
  rw [OnePoint.coe_injective.mem_set_image, collar_mem_region_iff hB hK c hc0 hpos hneg]
  constructor
  · rintro ⟨ht0, ht⟩
    by_contra hne
    exact ht ⟨lt_of_le_of_ne p.2.property.1 (Ne.symm hne), by linarith⟩
  · intro ht
    simp [ht]

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_bicollar_two_fiber_collapse.disjoint_remnants, obligation o204, Submission/Obl/hs_bicollar_two_fiber_collapse/Collar.lean:153-161, lib 73afa41051ce.
--   where it stands there: open Set Topology | namespace Submission.Obl.hs_bicollar_two_fiber_collapse | variable {E : Type*} [TopologicalSpace E] [T2Space E] [LocallyCompactSpace E] {K B : Set E} | section Oriented | variable (hB : IsOpen B) (hK : frontier B = K) (c : C(K × ℝ, E)) (hc : Function.Injective c) (hc0 : ∀ x : K, c (x, 0) = x) (hpos : ∀ x : K, ∀ t : ℝ, 0 < t → c (x, t) ∈ B) (hneg : ∀ x : K, ∀ t : ℝ, t < 0 → c (x, t) ∉ closure B)
omit [T2Space E] [LocallyCompactSpace E] hc hpos hneg in
lemma disjoint_remnants : Disjoint (innerRemnant B c) (outerRemnant B c) := by
  rw [Set.disjoint_left]
  rintro z ⟨⟨x, hx, rfl⟩, hout⟩ ⟨hnotB, -⟩
  have hxB : x ∉ B := fun h => hnotB ⟨x, h, rfl⟩
  have hxK : x ∈ K := hK ▸
    mem_frontier_of_mem_closure hB hx hxB
  apply hout
  refine ⟨(⟨x, hxK⟩, 0), ⟨mem_univ _, by norm_num⟩, ?_⟩
  exact congrArg OnePoint.some (hc0 _)

end

section
variable {E Y : Type*} [TopologicalSpace E] [T2Space E] [LocallyCompactSpace E] [TopologicalSpace Y] {K B : Set E} [CompactSpace K]

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_bicollar_two_fiber_collapse.exists_pasted_map, obligation o204, Submission/Obl/hs_bicollar_two_fiber_collapse/Pasting.lean:12-81, lib 73afa41051ce.
--   where it stands there: open Set Topology | namespace Submission.Obl.hs_bicollar_two_fiber_collapse | variable {E Y : Type*} [TopologicalSpace E] [T2Space E] [LocallyCompactSpace E] [TopologicalSpace Y] {K B : Set E} [CompactSpace K]
/-- Closed pasting on the collar band and its two complementary remnants. -/
theorem exists_pasted_map (hB : IsOpen B) (hBc : IsCompact (closure B))
    (hK : frontier B = K) (c : C(K × ℝ, E)) (hc : IsOpenEmbedding c)
    (hc0 : ∀ x : K, c (x, 0) = x)
    (hpos : ∀ x : K, ∀ t : ℝ, 0 < t → c (x, t) ∈ B)
    (hneg : ∀ x : K, ∀ t : ℝ, t < 0 → c (x, t) ∉ closure B)
    (g : C(K × Icc (-1 : ℝ) 1, Y)) (a b : Y)
    (gtop : ∀ x : K, g (x, ⟨1, by constructor <;> norm_num⟩) = a)
    (gbottom : ∀ x : K, g (x, ⟨-1, by constructor <;> norm_num⟩) = b) :
    ∃ f : C(OnePoint E, Y),
      (∀ p : K × Icc (-1 : ℝ) 1, f (collarBandEmbedding c p) = g p) ∧
      (∀ z ∈ innerRemnant B c, f z = a) ∧
      (∀ z ∈ outerRemnant B c, f z = b) := by
  classical
  let e := collarBandHomeomorph c hc.injective
  let G : C(closedCollarBand c, Y) := g.comp (e.symm : C(_, _))
  have hG : ∀ p : K × Icc (-1 : ℝ) 1,
      G ⟨collarBandEmbedding c p, mem_range_self p⟩ = g p := by
    intro p
    change g (e.symm (e p)) = g p
    rw [e.symm_apply_apply]
  have hGinner : ∀ z : closedCollarBand c, (z : OnePoint E) ∈ innerRemnant B c → G z = a := by
    rintro ⟨z, p, rfl⟩ hz
    rw [hG]
    have ht := (collarBand_mem_inner_iff hK c hc.injective hc0 hpos hneg p).mp hz
    have ht' : p.2 = ⟨1, by constructor <;> norm_num⟩ := Subtype.ext ht
    simpa only [← ht'] using gtop p.1
  have hGouter : ∀ z : closedCollarBand c, (z : OnePoint E) ∈ outerRemnant B c → G z = b := by
    rintro ⟨z, p, rfl⟩ hz
    rw [hG]
    have ht := (collarBand_mem_outer_iff hB hK c hc.injective hc0 hpos hneg p).mp hz
    have ht' : p.2 = ⟨-1, by constructor <;> norm_num⟩ := Subtype.ext ht
    simpa only [← ht'] using gbottom p.1
  have houter : ∀ z ∈ outerRemnant B c, z ∉ OnePoint.some '' closure B := by
    intro z hz hcl
    exact Set.disjoint_left.mp (disjoint_remnants hB hK c hc0)
      ⟨hcl, hz.2⟩ hz
  let F : OnePoint E → Y := fun z =>
    if hz : z ∈ closedCollarBand c then G ⟨z, hz⟩
    else if z ∈ OnePoint.some '' closure B then a else b
  have hFband : ∀ z : closedCollarBand c, F z = G z := by
    intro z
    simp only [F, dite_eq_left z.property]
  have hFinner : ∀ z ∈ innerRemnant B c, F z = a := by
    intro z hz
    by_cases hzA : z ∈ closedCollarBand c
    · rw [show F z = G ⟨z, hzA⟩ from hFband ⟨z, hzA⟩]
      exact hGinner ⟨z, hzA⟩ hz
    · simp only [F, dite_eq_right hzA, ite_eq_left hz.1]
  have hFouter : ∀ z ∈ outerRemnant B c, F z = b := by
    intro z hz
    by_cases hzA : z ∈ closedCollarBand c
    · rw [show F z = G ⟨z, hzA⟩ from hFband ⟨z, hzA⟩]
      exact hGouter ⟨z, hzA⟩ hz
    · simp only [F, dite_eq_right hzA, ite_eq_right (houter z hz)]
  have hFA : ContinuousOn F (closedCollarBand c) := by
    rw [continuousOn_iff_continuous_domRestrict]
    change Continuous (fun z : closedCollarBand c => F z)
    rw [show (fun z : closedCollarBand c => F z) = G from funext hFband]
    exact G.continuous
  have hFI : ContinuousOn F (innerRemnant B c) := continuousOn_const.congr hFinner
  have hFO : ContinuousOn F (outerRemnant B c) := continuousOn_const.congr hFouter
  have hA := isClosed_closedCollarBand c
  have hI := isClosed_innerRemnant hBc c hc
  have hO := isClosed_outerRemnant hB c hc
  have hF := (hFA.union_of_isClosed hFI hA hI).union_of_isClosed hFO (hA.union hI) hO
  rw [collarPieces_cover] at hF
  refine ⟨⟨F, continuousOn_univ.mp hF⟩, ?_, hFinner, hFouter⟩
  intro p
  exact (hFband ⟨collarBandEmbedding c p, mem_range_self p⟩).trans (hG p)

end

section

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.hs_bicollar_two_fiber_collapse, obligation o204, Submission/Obl/hs_bicollar_two_fiber_collapse.lean:11-101, lib 73afa41051ce.
--   where it stands there: open Set Metric Topology | open Submission.Obl.hs_bicollar_two_fiber_collapse
theorem sphere_map : ∀ K B : Set (EuclideanSpace ℝ (Fin 3)), IsOpen B → IsCompact (closure B) → frontier B = K → Nonempty (↥K ≃ₜ ↥(Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) → (∃ e : ContinuousMap (↥K × ℝ) (EuclideanSpace ℝ (Fin 3)), Topology.IsOpenEmbedding e ∧ ∀ x : ↥K, e (x, 0) = (x : EuclideanSpace ℝ (Fin 3))) → ∃ f : ContinuousMap (OnePoint (EuclideanSpace ℝ (Fin 3))) (OnePoint (EuclideanSpace ℝ (Fin 3))), Function.Surjective f ∧ (∀ x y : OnePoint (EuclideanSpace ℝ (Fin 3)), f x = f y → f x = OnePoint.some (0 : EuclideanSpace ℝ (Fin 3)) ∨ f x = OnePoint.infty ∨ x = y) ∧ f ⁻¹' (OnePoint.some '' (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1)) = OnePoint.some '' closure B := by
  intro K B hB hBc hK ⟨u⟩ ⟨c, hc, hc0⟩
  have hdim : 1 < Module.rank ℝ (EuclideanSpace ℝ (Fin 3)) := by
    rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
    norm_num
  have hS := isConnected_sphere hdim (0 : EuclideanSpace ℝ (Fin 3))
    (show (0 : ℝ) ≤ 1 by norm_num)
  have : ConnectedSpace (UnitSphere (EuclideanSpace ℝ (Fin 3))) :=
    isConnected_iff_connectedSpace.mp hS
  have hKr : range (fun x : UnitSphere (EuclideanSpace ℝ (Fin 3)) =>
      (u.symm x : EuclideanSpace ℝ (Fin 3))) = K := by
    ext x
    constructor
    · rintro ⟨y, rfl⟩
      exact (u.symm y).property
    · intro hx
      exact ⟨u ⟨x, hx⟩, congrArg Subtype.val (u.symm_apply_apply ⟨x, hx⟩)⟩
  have hKconn : IsConnected K := by
    rw [← hKr]
    exact isConnected_range (continuous_subtype_val.comp u.symm.continuous)
  have hKc : IsCompact K := hBc.of_isClosed_subset
    (hK ▸ isClosed_frontier) (hK ▸ frontier_subset_closure)
  have : CompactSpace K := isCompact_iff_compactSpace.mp hKc
  obtain ⟨c, hc, hc0, hpos, hneg⟩ :=
    exists_oriented_collar
      hB hK hKconn hBc.ne_univ c hc hc0
  let v : K × BandInterval ≃ₜ UnitSphere (EuclideanSpace ℝ (Fin 3)) × BandInterval :=
    u.prodCongr (Homeomorph.refl _)
  let g : C(K × BandInterval, OnePoint (EuclideanSpace ℝ (Fin 3))) :=
    bandMap.comp (v : C(_, _))
  have hg : ∀ p : K × BandInterval, g p = bandMap (u p.1, p.2) := fun _ => rfl
  obtain ⟨f, hf, hinner, houter⟩ := exists_pasted_map hB hBc hK c hc hc0 hpos hneg g
    (OnePoint.some (0 : EuclideanSpace ℝ (Fin 3))) OnePoint.infty
    (fun x => (hg _).trans (bandMap_top (u x)))
    (fun x => (hg _).trans (bandMap_bottom (u x)))
  have hband : ∀ p : K × BandInterval,
      f (collarBandEmbedding c p) = bandMap (u p.1, p.2) :=
    fun p => (hf p).trans (hg p)
  have hregular : ∀ z, f z ≠ OnePoint.some (0 : EuclideanSpace ℝ (Fin 3)) →
      f z ≠ OnePoint.infty → ∃ p : K × BandInterval, collarBandEmbedding c p = z := by
    intro z hz0 hzi
    have hz : z ∈ closedCollarBand c ∪ innerRemnant B c ∪ outerRemnant B c := by
      rw [collarPieces_cover]
      exact mem_univ z
    rcases hz with (hz | hz) | hz
    · exact hz
    · exact False.elim (hz0 (hinner z hz))
    · exact False.elim (hzi (houter z hz))
  refine ⟨f, ?_, ?_, ?_⟩
  · intro y
    obtain ⟨⟨x, t⟩, hp⟩ := bandMap_surjective (E := EuclideanSpace ℝ (Fin 3)) y
    refine ⟨collarBandEmbedding c (u.symm x, t), ?_⟩
    rw [hband, u.apply_symm_apply]
    exact hp
  · intro x y hxy
    by_cases hx0 : f x = OnePoint.some (0 : EuclideanSpace ℝ (Fin 3))
    · exact Or.inl hx0
    by_cases hxi : f x = OnePoint.infty
    · exact Or.inr (Or.inl hxi)
    obtain ⟨p, rfl⟩ := hregular x hx0 hxi
    obtain ⟨q, rfl⟩ := hregular y (fun h => hx0 (hxy.trans h)) (fun h => hxi (hxy.trans h))
    have heq : bandMap (u p.1, p.2) = bandMap (u q.1, q.2) :=
      (hband p).symm.trans (hxy.trans (hband q))
    rcases bandMap_fibers _ _ heq with hz | hi | he
    · exact False.elim (hx0 ((hband p).trans hz))
    · exact False.elim (hxi ((hband p).trans hi))
    · right; right
      apply congrArg (collarBandEmbedding c)
      apply Prod.ext
      · exact u.injective (congrArg Prod.fst he)
      · exact congrArg
          (fun z : UnitSphere (EuclideanSpace ℝ (Fin 3)) × BandInterval => z.2) he
  · ext z
    change f z ∈ OnePoint.some '' closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 ↔
      z ∈ OnePoint.some '' closure B
    by_cases hzA : z ∈ closedCollarBand c
    · obtain ⟨p, rfl⟩ := hzA
      rw [hband, bandMap_mem_closedBall,
        collarBand_mem_closure_iff hK c hc0 hpos hneg]
    · have hzM : z ∉ openCollarBand c := fun h => hzA (openCollarBand_subset c h)
      by_cases hzB : z ∈ OnePoint.some '' closure B
      · constructor
        · intro _
          exact hzB
        · intro _
          rw [hinner z ⟨hzB, hzM⟩]
          exact ⟨0, mem_closedBall_self (by norm_num), rfl⟩
      · have hzO : z ∈ outerRemnant B c :=
          ⟨fun h => hzB (image_mono subset_closure h), hzM⟩
        rw [houter z hzO]
        exact iff_of_false OnePoint.infty_notMem_image_coe hzB

end

end Submission.Obl.Piccirillo__extendProperDiskAcrossCutBall.Filling.Bicollar
