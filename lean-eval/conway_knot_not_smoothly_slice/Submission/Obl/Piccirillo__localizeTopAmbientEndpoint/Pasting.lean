import Mathlib
import ChallengeDeps

noncomputable section

namespace Submission.Obl.Piccirillo__localizeTopAmbientEndpoint

open Function Set Metric LeanEval.KnotTheory

abbrev S := sphere (0 : R3) 1

theorem unit_norm (u : S) : ‖(u : R3)‖ = 1 := mem_sphere_zero_iff_norm.mp u.property

theorem norm_radial {s : ℝ} (hs : 0 ≤ s) (u : S) : ‖s • (u : R3)‖ = s := by
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hs, unit_norm, mul_one]

/-- Write a point on a positive-radius sphere as a multiple of a unit vector. -/
theorem exists_direction {x : R3} {s : ℝ} (hs : 0 < s) (hx : ‖x‖ = s) :
    ∃ u : S, s • (u : R3) = x := by
  have hne : x ≠ 0 := norm_pos_iff.mp (hx ▸ hs)
  refine ⟨⟨NormedSpace.normalize x, mem_sphere_zero_iff_norm.mpr
    (NormedSpace.norm_normalize hne)⟩, ?_⟩
  rw [← hx]
  exact NormedSpace.norm_smul_normalize x

/-- Coordinates for three-space made of an inner ball, a parameterized shell, and
the closed exterior of a round ball. The angular marking at the outer end is `b`. -/
structure ShellChart (r R : ℝ) (b : S ≃ₜ S) where
  inner : R3 ≃ₜ R3
  nested : inner '' closedBall 0 r ⊆ ball 0 R
  shell : unitInterval × S → R3
  continuous_shell : Continuous shell
  injective_shell : Injective shell
  range_shell : range shell = closedBall 0 R \ (inner '' ball 0 r)
  at_inner : ∀ u : S, shell (0, u) = inner (r • (u : R3))
  at_outer : ∀ u : S, shell (1, u) = R • (b u : R3)

namespace ShellChart

variable {r R : ℝ} {b : S ≃ₜ S} (J : ShellChart r R b)

abbrev Pieces (r R : ℝ) := ↥(closedBall (0 : R3) r) ⊕
  ((unitInterval × S) ⊕ ↥((ball (0 : R3) R)ᶜ))

def projection : C(Pieces r R, R3) where
  toFun := Sum.elim (fun x => J.inner x) (Sum.elim J.shell Subtype.val)
  continuous_toFun := (J.inner.continuous.comp continuous_subtype_val).sumElim
    (J.continuous_shell.sumElim continuous_subtype_val)

theorem quotient_projection : Topology.IsQuotientMap J.projection := by
  have hclosed : IsClosedMap J.projection :=
    (J.inner.isClosedMap.comp isClosed_closedBall.isClosedMap_subtype_val).sumElim
      (J.continuous_shell.isClosedMap.sumElim isOpen_ball.isClosed_compl.isClosedMap_subtype_val)
  apply hclosed.isQuotientMap J.projection.continuous
  intro y
  by_cases hR : y ∈ ball 0 R
  · by_cases hr : y ∈ J.inner '' ball 0 r
    · obtain ⟨x, hx, rfl⟩ := hr
      exact ⟨.inl ⟨x, ball_subset_closedBall hx⟩, rfl⟩
    · obtain ⟨z, hz⟩ := J.range_shell.symm.subset ⟨ball_subset_closedBall hR, hr⟩
      exact ⟨.inr (.inl z), hz⟩
  · exact ⟨.inr (.inr ⟨y, hR⟩), rfl⟩

/-- The fibres of the projection on overlaps depend just on the boundary markings. -/
private theorem inner_eq_shell (hr : 0 < r) (x : closedBall (0 : R3) r)
    (z : unitInterval × S) :
    J.inner x = J.shell z ↔ z.1 = 0 ∧ (x : R3) = r • (z.2 : R3) := by
  constructor
  · intro h
    have hx : ‖(x : R3)‖ = r := by
      apply le_antisymm (mem_closedBall_zero_iff.mp x.property)
      apply le_of_not_gt
      intro hlt
      apply (J.range_shell.subset (mem_range_self z)).2
      exact ⟨x, mem_ball_zero_iff.mpr hlt, h⟩
    obtain ⟨u, hu⟩ := exists_direction hr hx
    have hzu : z = (0, u) := J.injective_shell (by rw [J.at_inner, hu, h])
    exact hzu ▸ ⟨rfl, hu.symm⟩
  · rintro ⟨ht, hx⟩
    change J.inner x = J.shell (z.1, z.2)
    rw [ht, J.at_inner, hx]

private theorem shell_eq_exterior (hR : 0 < R) (z : unitInterval × S)
    (y : ↥((ball (0 : R3) R)ᶜ)) :
    J.shell z = y ↔ z.1 = 1 ∧ R • (b z.2 : R3) = (y : R3) := by
  constructor
  · intro h
    have hle := (J.range_shell.subset (mem_range_self z)).1
    rw [h, mem_closedBall_zero_iff] at hle
    have hge : R ≤ ‖(y : R3)‖ := le_of_not_gt (fun hlt => y.property (mem_ball_zero_iff.mpr hlt))
    obtain ⟨v, hv⟩ := exists_direction hR (le_antisymm hle hge)
    have hz : z = (1, b.symm v) := J.injective_shell (by rw [J.at_outer, b.apply_symm_apply, hv, h])
    simpa [hz] using hv
  · rintro ⟨ht, hy⟩
    change J.shell (z.1, z.2) = y
    rw [ht, J.at_outer]
    exact hy

private theorem inner_ne_exterior (x : closedBall (0 : R3) r) (y : ↥((ball (0 : R3) R)ᶜ)) :
    J.inner x ≠ y := fun h => y.property (h ▸ J.nested (mem_image_of_mem _ x.property))

private theorem compare_fibres (J' : ShellChart r R b) (hr : 0 < r) (hR : 0 < R) :
    FactorsThrough J'.projection J.projection := by
  rintro (x | (x | x)) (y | (y | y)) h
  · change J.inner x = J.inner y at h
    rw [Subtype.ext (J.inner.injective h)]
  · exact (J'.inner_eq_shell hr x y).mpr ((J.inner_eq_shell hr x y).mp h)
  · exact (J.inner_ne_exterior x y h).elim
  · exact ((J'.inner_eq_shell hr y x).mpr ((J.inner_eq_shell hr y x).mp h.symm)).symm
  · change J.shell x = J.shell y at h
    rw [J.injective_shell h]
  · exact (J'.shell_eq_exterior hR x y).mpr ((J.shell_eq_exterior hR x y).mp h)
  · exact (J.inner_ne_exterior y x h.symm).elim
  · exact ((J'.shell_eq_exterior hR y x).mpr ((J.shell_eq_exterior hR y x).mp h.symm)).symm
  · exact h

/-- Glue the changes of coordinates by descending the projections in both directions. -/
theorem changeCharts (J' : ShellChart r R b) (hr : 0 < r) (hR : 0 < R) :
    ∃ h : R3 ≃ₜ R3, ∀ a, h (J.projection a) = J'.projection a := by
  let f := J.quotient_projection.lift J'.projection (J.compare_fibres J' hr hR)
  let g := J'.quotient_projection.lift J.projection (J'.compare_fibres J hr hR)
  have hf (a) : f (J.projection a) = J'.projection a :=
    DFunLike.congr_fun (J.quotient_projection.lift_comp J'.projection (J.compare_fibres J' hr hR)) a
  have hg (a) : g (J'.projection a) = J.projection a :=
    DFunLike.congr_fun (J'.quotient_projection.lift_comp J.projection (J'.compare_fibres J hr hR)) a
  refine ⟨{ toFun := f, invFun := g, continuous_toFun := f.continuous,
            continuous_invFun := g.continuous, left_inv := ?_, right_inv := ?_ }, hf⟩
  · intro x
    obtain ⟨a, rfl⟩ := J.quotient_projection.surjective x
    rw [hf, hg]
  · intro x
    obtain ⟨a, rfl⟩ := J'.quotient_projection.surjective x
    rw [hg, hf]

end ShellChart

end Submission.Obl.Piccirillo__localizeTopAmbientEndpoint
