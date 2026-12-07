-- Adapted from this LOT tree, o022/x0272 at 891cb6e, Submission/Lib/TriangulatedSurfaceSpheres/BoundaryArcs.lean.
-- Adapted from: here:o022
import Submission.Obl.Piccirillo__commonFusionOfSliceBraid.Markov.Dehn.SphereLibrary.TriangulatedSurfaceSpheres.PlaneFacts
import Mathlib

open Submission.Lib.LiftedPolyhedra Submission.Lib.LiftedPolyhedra.MarkedWeights

open Set Function Topology Submodule
open scoped OnePoint unitInterval

open Submission.Lib
namespace Submission.Obl.Piccirillo__commonFusionOfSliceBraid.Markov.Dehn.SphereLibrary.TriangulatedSurfaceSpheres

private theorem extend_increasing_arc (u : unitInterval → ℝ) (cu : Continuous u) (mu : StrictMono u) :
    ∃ H : ℝ ≃ₜ ℝ, ∀ t : unitInterval, H (t : ℝ) = u t := by
  let c := projIcc (0 : ℝ) 1 zero_le_one
  let r (x : ℝ) := min x 0 + max (x-1) 0
  let f (x : ℝ) := u (c x) + r x
  have split_coord (x : ℝ) : (c x : ℝ) + r x = x := by
    by_cases hx : x ≤ 0
    · simp [c,projIcc_of_le_left zero_le_one hx,r,min_eq_left hx,max_eq_right (by linarith : x-1 ≤ 0)]
    · by_cases h : 1 ≤ x
      · simp [c,projIcc_of_right_le zero_le_one h,r,min_eq_right (by linarith : 0 ≤ x),
          max_eq_left (by linarith : 0 ≤ x-1)]
      · simp [c,projIcc_of_mem zero_le_one (show x ∈ Icc 0 1 from ⟨by linarith,by linarith⟩),
          r,min_eq_right (by linarith : 0 ≤ x),max_eq_right (by linarith : x-1 ≤ 0)]
  have mr : Monotone r := fun x y h => add_le_add (min_le_min_right 0 h)
    (max_le_max_right 0 (sub_le_sub_right h 1))
  have fm : StrictMono f := by
    intro x y h
    have cm := monotone_projIcc (a := (0 : ℝ)) (b := 1) zero_le_one h.le
    rcases lt_or_eq_of_le cm with hlt | heq
    · exact add_lt_add_of_lt_of_le (mu hlt) (mr h.le)
    · change c x = c y at heq
      have l := split_coord x
      rw [heq] at l
      have h' : r x < r y := by linarith [split_coord y]
      exact add_lt_add_of_le_of_lt (le_of_eq (congrArg u heq)) h'
  have inside (t : unitInterval) : f t = u t := by
    simp [f,c,projIcc_val,r,min_eq_right t.property.1,max_eq_right (sub_nonpos.mpr t.property.2)]
  have fs : Surjective f := by
    intro y
    by_cases hlo : y ≤ u 0
    · refine ⟨y-u 0,?_⟩
      have hp : c (y-u 0) = 0 := projIcc_of_le_left zero_le_one (sub_nonpos.mpr hlo)
      have l := split_coord (y-u 0)
      rw [hp] at l
      change 0 + r (y-u 0) = _ at l
      rw [zero_add] at l
      simp [f,hp,l]
    · by_cases hhi : u 1 ≤ y
      · refine ⟨1+(y-u 1),?_⟩
        have hp : c (1+(y-u 1)) = 1 := projIcc_of_right_le zero_le_one (by linarith)
        have l := split_coord (1+(y-u 1))
        rw [hp] at l
        change 1 + r (1+(y-u 1)) = _ at l
        change u (c _) + _ = _
        rw [hp]
        linarith
      · obtain ⟨t,ht⟩ := intermediate_value_univ (0 : unitInterval) 1 cu
          (show y ∈ Icc (u 0) (u 1) from ⟨le_of_not_ge hlo,le_of_not_ge hhi⟩)
        exact ⟨t,(inside t).trans ht⟩
  exact ⟨(fm.orderIsoOfSurjective f fs).toHomeomorph,inside⟩

/-- A parametrized embedded interval in the line extends to a homeomorphism
of the entire line, with either orientation. -/
theorem extend_real_arc (u : unitInterval → ℝ) (cu : Continuous u) (iu : Injective u) :
    ∃ H : ℝ ≃ₜ ℝ, ∀ t : unitInterval, H (t : ℝ) = u t := by
  rcases cu.strictMono_of_inj iu with hm | ha
  · exact extend_increasing_arc u cu hm
  · obtain ⟨e,he⟩ := extend_increasing_arc (fun t => -u t) cu.neg (fun a b h => neg_lt_neg (ha h))
    refine ⟨e.trans (Homeomorph.neg ℝ), fun t => ?_⟩
    change -e (t : ℝ) = _
    rw [he,neg_neg]

private theorem pointed_circle (p : Circle) : ∃ e : OnePoint ℝ ≃ₜ Circle, e ∞ = p := by
  have : Fact (Module.finrank ℝ ℂ = 1 + 1) := ⟨by simp⟩
  let h : Module.finrank ℝ ℝ = Module.finrank ℝ (ℝ ∙ (1 : ℂ))ᗮ := by
    rw [finrank_orthogonal_span_singleton (n := 1) one_ne_zero,Module.finrank_self]
  let a := (FiniteDimensional.nonempty_continuousLinearEquiv_of_finrank_eq h).some
  let b : OnePoint ℝ ≃ₜ Circle := a.toHomeomorph.onePointCongr.trans
    (onePointHyperplaneHomeoUnitSphere (v := (1 : ℂ)) norm_one)
  exact ⟨b.trans (Homeomorph.mulLeft (p / b ∞)),div_mul_cancel p _⟩

private theorem circle_arc_omits {f : unitInterval → Circle} (cf : Continuous f) (jf : Injective f) :
    ∃ p, p ∉ range f := by
  by_contra! h
  let g := cf.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f ⟨jf,h⟩)
  let m : unitInterval := ⟨1/2,by constructor <;> norm_num⟩
  obtain ⟨e,he⟩ := pointed_circle (g m)
  have ex (t : unitInterval) (ht : t ≠ m) : ∃ x : ℝ, e x = g t := by
    have ne : e.symm (g t) ≠ ∞ := fun eq => ht (g.injective ((e.symm_apply_eq.mp eq).trans he))
    obtain ⟨x,hx⟩ := OnePoint.ne_infty_iff_exists.mp ne
    exact ⟨x,e.eq_symm_apply.mp hx⟩
  obtain ⟨x,hx⟩ := ex 0 (by intro h'; have := congrArg Subtype.val h'; norm_num [m] at this)
  obtain ⟨y,hy⟩ := ex 1 (by intro h'; have := congrArg Subtype.val h'; norm_num [m] at this)
  let u (z : ℝ) : unitInterval := g.symm (e z)
  have cu : Continuous u := g.symm.continuous.comp (e.continuous.comp OnePoint.continuous_coe)
  have mem : m ∈ Icc (u x) (u y) := by
    change g.symm (e x) ≤ m ∧ m ≤ g.symm (e y)
    rw [hx,hy,g.symm_apply_apply,g.symm_apply_apply]
    exact m.property
  obtain ⟨z,hz⟩ := intermediate_value_univ x y cu mem
  have hze : e (z : OnePoint ℝ) = g m := g.symm_apply_eq.mp hz
  exact OnePoint.coe_ne_infty z (e.injective (hze.trans he.symm))

private theorem unroll_circle_arc {f : unitInterval → Circle} (cf : Continuous f) (jf : Injective f) :
    ∃ (e : OnePoint ℝ ≃ₜ Circle) (b : ℝ ≃ₜ ℝ), ∀ t : unitInterval,
      e ((b (t : ℝ) : ℝ) : OnePoint ℝ) = f t := by
  obtain ⟨p,hp⟩ := circle_arc_omits cf jf
  obtain ⟨e,he⟩ := pointed_circle p
  have ex (t : unitInterval) : ∃ x : ℝ, (x : OnePoint ℝ) = e.symm (f t) :=
    OnePoint.ne_infty_iff_exists.mp (fun h => hp ⟨t,(e.symm_apply_eq.mp h).trans he⟩)
  choose u hu using ex
  have cu : Continuous u := OnePoint.isOpenEmbedding_coe.isInducing.continuous_iff.mpr
    (by simpa only [Function.comp_def,hu] using e.symm.continuous.comp cf)
  have ju : Injective u := fun x y h => jf (e.symm.injective (by rw [← hu,← hu,h]))
  obtain ⟨b,hb⟩ := extend_real_arc u cu ju
  exact ⟨e,b, fun t => by rw [hb,hu,e.apply_symm_apply]⟩

/-- A circle homeomorphism can match any two embedded boundary arcs
pointwise in their given interval parameters. -/
theorem match_circle_arcs {f g : unitInterval → Circle} (cf : Continuous f) (jf : Injective f)
    (cg : Continuous g) (jg : Injective g) : ∃ e : Circle ≃ₜ Circle, ∀ t, e (f t) = g t := by
  obtain ⟨a,b,h⟩ := unroll_circle_arc cf jf
  obtain ⟨a',b',h'⟩ := unroll_circle_arc cg jg
  let u := b.onePointCongr.trans a
  let v := b'.onePointCongr.trans a'
  have hu (t : unitInterval) : u ((t:ℝ) : OnePoint ℝ) = f t := h t
  have hv (t : unitInterval) : v ((t:ℝ) : OnePoint ℝ) = g t := h' t
  exact ⟨u.symm.trans v,fun t => by rw [← hu,← hv]; simp⟩

end Submission.Obl.Piccirillo__commonFusionOfSliceBraid.Markov.Dehn.SphereLibrary.TriangulatedSurfaceSpheres
