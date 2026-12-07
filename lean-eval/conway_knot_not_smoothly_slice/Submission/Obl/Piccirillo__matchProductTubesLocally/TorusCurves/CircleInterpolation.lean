-- Adapted from this LOT tree, o093/x0334-offer-o063 at 94d8b5d, Submission/Obl/Piccirillo__matchCollaredSolidTori/TorusCurves/CircleInterpolation.lean.
import Submission.Obl.Piccirillo__fillModelSolidTorusBoundary.Characters

/-! Interpolate circle homeomorphisms with a continuous choice of angular displacement. -/

noncomputable section

namespace Submission.Obl.Piccirillo__matchProductTubesLocally.TorusCurves.CircleInterpolation

open Function unitInterval
variable {X : Type*} [TopologicalSpace X]


-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_sphere_graph_isotopy.Isotopic, obligation o091, Submission/Obl/hs_sphere_graph_isotopy/Isotopy.lean:23-25, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     Adapted from same-tree o024/x0049, Submission/Obl/hs_surface_homotopy_to_isotopy/Isotopy.lean.
--   where it stands there: namespace Submission.Obl.hs_sphere_graph_isotopy | open ContinuousMap unitInterval | section | variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
/-- `f` is isotopic to `g`: some homotopy from `f` to `g` has bijective time slices. -/
def Isotopic (f g : C(X, X)) : Prop :=
  ∃ H : f.Homotopy g, ∀ t : I, Function.Bijective fun x => H (t, x)

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_sphere_graph_isotopy.exists_angle_of_homotopic_id, obligation o091, Submission/Obl/hs_sphere_graph_isotopy/CircleIsotopy.lean:19-39, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     The angle-lift and injectivity lemmas are adapted from same-tree o089/x0216, Submission/Obl/hs_surface_essential_circle_isotopy/Reparametrization.lean.
--   where it stands there: section | namespace Submission.Obl.hs_sphere_graph_isotopy | open Function
/-- A circle map homotopic to the identity differs from it by a continuous
real-valued angle. -/
theorem exists_angle_of_homotopic_id (f : C(Circle, Circle))
    (hf : ContinuousMap.Homotopic (ContinuousMap.id Circle) f) :
    ∃ g : C(Circle, ℝ), ∀ z, f z = z * Circle.exp (g z) := by
  obtain ⟨H⟩ := hf
  let q : C(Circle, Circle) := ⟨fun z => f z / z, by fun_prop⟩
  have hq : ContinuousMap.Homotopic (.const Circle 1) q := by
    refine ⟨{ toFun := fun p => H p / p.2
              continuous_toFun := by fun_prop
              map_zero_left := ?_
              map_one_left := ?_ }⟩
    · intro z
      simp
    · intro z
      simp [q]
  obtain ⟨g, hg⟩ :=
    Submission.Obl.Piccirillo__fillModelSolidTorusBoundary.exists_log_of_nullhomotopic q hq
  refine ⟨g, fun z => ?_⟩
  rw [hg]
  simp [q, mul_div_cancel]

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_sphere_graph_isotopy.strictMono_angle_lift, obligation o091, Submission/Obl/hs_sphere_graph_isotopy/CircleIsotopy.lean:41-63, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     The angle-lift and injectivity lemmas are adapted from same-tree o089/x0216, Submission/Obl/hs_surface_essential_circle_isotopy/Reparametrization.lean.
--   where it stands there: section | namespace Submission.Obl.hs_sphere_graph_isotopy | open Function
/-- The lift defined by a periodic angle is strictly increasing when the
associated circle map is injective. -/
theorem strictMono_angle_lift (f : C(Circle, Circle)) (hf : Injective f)
    (g : C(Circle, ℝ)) (hg : ∀ z, f z = z * Circle.exp (g z)) :
    StrictMono (fun x : ℝ => x + g (Circle.exp x)) := by
  let F : ℝ → ℝ := fun x => x + g (Circle.exp x)
  have hF : ∀ x, Circle.exp (F x) = f (Circle.exp x) := by
    intro x
    simp [F, Circle.exp_add, hg]
  have hFc : Continuous F := by fun_prop
  have hFi : Injective F := by
    intro x y hxy
    have he : Circle.exp x = Circle.exp y :=
      hf ((hF x).symm.trans ((congrArg Circle.exp hxy).trans (hF y)))
    change x + g (Circle.exp x) = y + g (Circle.exp y) at hxy
    rw [he] at hxy
    exact add_right_cancel hxy
  rcases hFc.strictMono_of_inj hFi with hm | ha
  · exact hm
  · have hp : (0 : ℝ) < 2 * Real.pi := by positivity
    have := ha hp
    simp only [F, Circle.exp_two_pi, Circle.exp_zero, zero_add] at this
    linarith

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_sphere_graph_isotopy.strictMono_interpolated_angle, obligation o091, Submission/Obl/hs_sphere_graph_isotopy/CircleIsotopy.lean:65-78, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     The angle-lift and injectivity lemmas are adapted from same-tree o089/x0216, Submission/Obl/hs_surface_essential_circle_isotopy/Reparametrization.lean.
--   where it stands there: section | namespace Submission.Obl.hs_sphere_graph_isotopy | open Function
/-- Linear interpolation of an increasing degree-one lift stays increasing. -/
theorem strictMono_interpolated_angle (g : C(Circle, ℝ))
    (hg : StrictMono (fun x : ℝ => x + g (Circle.exp x))) (t : unitInterval) :
    StrictMono (fun x : ℝ => x + (t : ℝ) * g (Circle.exp x)) := by
  intro x y hxy
  have hF := hg hxy
  have ht0 := t.property.1
  have ht1 := t.property.2
  by_cases ht : (t : ℝ) < 1
  · have hpos := mul_pos (sub_pos.mpr ht) (sub_pos.mpr hxy)
    have hnonneg := mul_nonneg ht0 (sub_nonneg.mpr hF.le)
    nlinarith
  · have ht : (t : ℝ) = 1 := le_antisymm ht1 (not_lt.mp ht)
    simpa [ht] using hF

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_sphere_graph_isotopy.injective_interpolated_angle, obligation o091, Submission/Obl/hs_sphere_graph_isotopy/CircleIsotopy.lean:80-96, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     The angle-lift and injectivity lemmas are adapted from same-tree o089/x0216, Submission/Obl/hs_surface_essential_circle_isotopy/Reparametrization.lean.
--   where it stands there: section | namespace Submission.Obl.hs_sphere_graph_isotopy | open Function
/-- An angle interpolation descends to an injective map on the circle. -/
theorem injective_interpolated_angle (g : C(Circle, ℝ))
    (hg : StrictMono (fun x : ℝ => x + g (Circle.exp x))) (t : unitInterval) :
    Injective (fun z : Circle => z * Circle.exp ((t : ℝ) * g z)) := by
  intro z w hzw
  obtain ⟨x, rfl⟩ := Circle.exp_surjective z
  obtain ⟨y, rfl⟩ := Circle.exp_surjective w
  have he : Circle.exp (x + (t : ℝ) * g (Circle.exp x)) =
      Circle.exp (y + (t : ℝ) * g (Circle.exp y)) := by
    simpa only [Circle.exp_add] using hzw
  obtain ⟨n, hn⟩ := Circle.exp_eq_exp.mp he
  have hi := (strictMono_interpolated_angle g hg t).injective
  have hxy : x = y + n * (2 * Real.pi) := by
    apply hi
    simpa only [Circle.exp_add, Circle.exp_int_mul_two_pi, mul_one,
      add_assoc, add_left_comm, add_comm] using hn
  exact Circle.exp_eq_exp.mpr ⟨n, hxy⟩

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_sphere_graph_isotopy.surjective_interpolated_angle, obligation o091, Submission/Obl/hs_sphere_graph_isotopy/CircleIsotopy.lean:98-128, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     The angle-lift and injectivity lemmas are adapted from same-tree o089/x0216, Submission/Obl/hs_surface_essential_circle_isotopy/Reparametrization.lean.
--   where it stands there: section | namespace Submission.Obl.hs_sphere_graph_isotopy | open Function
/-- Every periodic-angle interpolation is onto the circle. Its real lift has
bounded displacement from the identity, so the intermediate value theorem applies. -/
theorem surjective_interpolated_angle (g : C(Circle, ℝ)) (t : unitInterval) :
    Surjective (fun z : Circle => z * Circle.exp ((t : ℝ) * g z)) := by
  obtain ⟨M, hM, hbound⟩ := (isCompact_range g.continuous).isBounded.exists_pos_norm_lt
  have hb (z : Circle) : |(t : ℝ) * g z| ≤ M := by
    calc
      |(t : ℝ) * g z| = (t : ℝ) * |g z| := by
        rw [abs_mul, abs_of_nonneg t.property.1]
      _ ≤ 1 * |g z| := mul_le_mul_of_nonneg_right t.property.2 (abs_nonneg _)
      _ ≤ M := by simpa only [one_mul, Real.norm_eq_abs] using
        (hbound (g z) (Set.mem_range_self z)).le
  intro z
  obtain ⟨θ, rfl⟩ := Circle.exp_surjective z
  let F : ℝ → ℝ := fun x => x + (t : ℝ) * g (Circle.exp x)
  let a := θ - M - 1
  let b := θ + M + 1
  have hFc : Continuous F := by fun_prop
  have hab : a ≤ b := by dsimp [a, b]; linarith
  have ha : F a ≤ θ := by
    have h := (abs_le.mp (hb (Circle.exp a))).2
    dsimp only [F]
    dsimp [a] at *
    linarith
  have hb' : θ ≤ F b := by
    have h := (abs_le.mp (hb (Circle.exp b))).1
    dsimp only [F]
    dsimp [b] at *
    linarith
  obtain ⟨x, _, hx⟩ := intermediate_value_Icc hab hFc.continuousOn ⟨ha, hb'⟩
  exact ⟨Circle.exp x, by simpa only [F, Circle.exp_add] using congrArg Circle.exp hx⟩

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_sphere_graph_isotopy.circle_isotopy_of_homotopic_id, obligation o091, Submission/Obl/hs_sphere_graph_isotopy/CircleIsotopy.lean:130-142, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     The angle-lift and injectivity lemmas are adapted from same-tree o089/x0216, Submission/Obl/hs_surface_essential_circle_isotopy/Reparametrization.lean.
--   where it stands there: section | namespace Submission.Obl.hs_sphere_graph_isotopy | open Function
/-- A circle homeomorphism homotopic to the identity has an isotopy with bijective slices. -/
theorem circle_isotopy_of_homotopic_id (f : C(Circle, Circle)) (hi : Injective f)
    (hf : ContinuousMap.Homotopic (ContinuousMap.id Circle) f) :
    Isotopic (ContinuousMap.id Circle) f := by
  obtain ⟨g, hg⟩ := exists_angle_of_homotopic_id f hf
  let H : (ContinuousMap.id Circle).Homotopy f :=
    { toFun := fun p => p.2 * Circle.exp ((p.1 : ℝ) * g p.2)
      continuous_toFun := by fun_prop
      map_zero_left := by intro z; simp
      map_one_left := by intro z; simpa using (hg z).symm }
  exact ⟨H, fun t =>
    ⟨injective_interpolated_angle g (strictMono_angle_lift f hi g hg) t,
      surjective_interpolated_angle g t⟩⟩

end Submission.Obl.Piccirillo__matchProductTubesLocally.TorusCurves.CircleInterpolation
