-- Reflection of the disk with round holes from o030/x0078, MovieCoordinates.lean, 21b395e.
import Submission.Lib.BandedUnlink
import Submission.Lib.RibbonBoundary
import Submission.Obl.Piccirillo__crossSaddleWithRibbonImmersion.MorseChart

namespace Submission.Obl.Piccirillo__commonFusionOfSliceBraid.MovieCoordinates

open LeanEval.KnotTheory Set Function
open Submission.Lib.RibbonSurface Submission.Lib.RibbonBoundary Submission.Lib.BraidedSurface
open scoped ContDiff

/-- Reflection in the line of hole centers reverses all the boundary orientations. -/
def reflect : Plane ≃L[ℝ] Plane :=
  (ContinuousLinearEquiv.refl ℝ ℝ).prodCongr (ContinuousLinearEquiv.neg ℝ)

private theorem reflect_apply (x : Plane) : reflect x = (x.1, -x.2) := rfl

private theorem reflect_twice (x : Plane) : reflect (reflect x) = x := by
  simp [reflect_apply]

private theorem reflect_hole {d : ℕ} (i : Fin d) (x : Plane) :
    reflect (hole i x) = hole i (reflect x) := by
  simp [reflect_apply, hole, neg_div]

private theorem reflect_disk {x : Plane} : reflect x ∈ disk2 ↔ x ∈ disk2 := by
  change x.1 ^ 2 + (-x.2) ^ 2 ≤ 1 ↔ _
  rw [neg_sq]
  rfl

private theorem reflect_circle {x : Plane} : reflect x ∈ circle1 ↔ x ∈ circle1 := by
  change x.1 ^ 2 + (-x.2) ^ 2 = 1 ↔ _
  rw [neg_sq]
  rfl

private theorem reflect_hole_image {d : ℕ} (i : Fin d) {S : Set Plane}
    (hs : ∀ x, reflect x ∈ S ↔ x ∈ S) {p : Plane} :
    reflect p ∈ hole i '' S ↔ p ∈ hole i '' S := by
  have hm {u : Plane} : u ∈ hole i '' S → reflect u ∈ hole i '' S := by
    rintro ⟨v, hv, rfl⟩
    exact ⟨reflect v, (hs v).mpr hv, (reflect_hole i v).symm⟩
  exact ⟨fun h => reflect_twice p ▸ hm h, hm⟩

theorem reflect_domain {d : ℕ} {x : Plane} : reflect x ∈ domain d ↔ x ∈ domain d := by
  simp only [domain, Set.mem_sdiff, reflect_disk, mem_iUnion]
  congr! 4 with i
  exact reflect_hole_image i (fun _ => by simp only [Set.mem_sdiff, reflect_disk, reflect_circle])

theorem reflect_rim {d : ℕ} {x : Plane} : reflect x ∈ rim d ↔ x ∈ rim d := by
  simp only [rim, mem_union, mem_iUnion, reflect_circle]
  exact or_congr_right (exists_congr fun i => reflect_hole_image i (fun _ => reflect_circle))

private noncomputable def pullCovector : (Plane →L[ℝ] ℝ) ≃L[ℝ] (Plane →L[ℝ] ℝ) :=
  reflect.symm.arrowCongr (ContinuousLinearEquiv.refl ℝ ℝ)

private theorem reflected_derivative (h : Plane → ℝ) :
    fderiv ℝ (h ∘ reflect) = pullCovector ∘ fderiv ℝ h ∘ reflect := by
  funext x
  rw [reflect.comp_right_fderiv]
  rfl

theorem ribbonHeight_reflect {d : ℕ} {h : Plane → ℝ} (H : RibbonHeight d h) :
    RibbonHeight d (h ∘ reflect) := by
  obtain ⟨floor, regular, finite, distinct, morse⟩ := H
  have crit (x : Plane) : fderiv ℝ (h ∘ reflect) x = 0 ↔ fderiv ℝ h (reflect x) = 0 := by
    rw [reflected_derivative]
    exact pullCovector.map_eq_zero_iff
  have maps : MapsTo reflect {x ∈ domain d | fderiv ℝ (h ∘ reflect) x = 0}
      {x ∈ domain d | fderiv ℝ h x = 0} :=
    fun x hx => ⟨reflect_domain.mpr hx.1, (crit x).mp hx.2⟩
  refine ⟨fun x hx => ⟨(floor _ (reflect_domain.mpr hx)).1,
      (floor _ (reflect_domain.mpr hx)).2.trans reflect_rim⟩,
    fun x hx => (regular _ (reflect_rim.mpr hx)).comp (crit x).mp,
    finite.of_injOn maps reflect.injective.injOn, distinct.comp reflect.injective.injOn maps, ?_⟩
  intro x hx
  obtain ⟨hinj, v, hv⟩ := morse _ (maps hx)
  rw [reflected_derivative, pullCovector.comp_fderiv, reflect.comp_right_fderiv]
  refine ⟨pullCovector.injective.comp (hinj.comp reflect.injective), reflect.symm v, ?_⟩
  change fderiv ℝ (fderiv ℝ h) (reflect x) (reflect (reflect.symm v)) (reflect (reflect.symm v)) < 0
  simpa using hv

private theorem reflect_clock (t : ℝ) : reflect (unitCircle t) = unitCircle (-t) := by
  simp [reflect_apply, unitCircle]

theorem rims_reflect (d : ℕ) (f : Plane → R3) :
    rims d (f ∘ reflect) false = rims d f true := by
  funext i t
  cases i <;> simp [rims, reflect_clock, reflect_hole]

/-- Choose an oriented parametrization of the input movie and produce the signed
Morse charts needed at its critical values. -/
theorem oriented_movie {d : ℕ} (F : Plane → R3 × ℝ) (hs : ContDiff ℝ ∞ F)
    (hi : InjOn F (domain d)) (hd : ∀ x ∈ domain d, Injective (fderiv ℝ F x))
    (hh : RibbonHeight d (Prod.snd ∘ F)) (rev : Bool) :
    ∃ A : Plane → R3 × ℝ, ContDiff ℝ ∞ A ∧ InjOn A (domain d) ∧
      (∀ x ∈ domain d, Injective (fderiv ℝ A x)) ∧
      Submission.Lib.BandedUnlink.HasMovieCharts d (Prod.snd ∘ A) ∧
      rims d (Prod.fst ∘ F) rev = rims d (Prod.fst ∘ A) false := by
  have charts {h : Plane → ℝ} (smooth : ContDiff ℝ ∞ h) (H : RibbonHeight d h) :
      Submission.Lib.BandedUnlink.HasMovieCharts d h :=
    ⟨H.1, H.2.1, H.2.2.1, H.2.2.2.1, fun a ha =>
      Submission.Obl.Piccirillo__crossSaddleWithRibbonImmersion.morse_chart smooth ha.2 (H.2.2.2.2 a ha).1 (H.2.2.2.2 a ha).2⟩
  cases rev with
  | false => exact ⟨F, hs, hi, hd, charts hs.snd hh, rfl⟩
  | true =>
    refine ⟨F ∘ reflect, hs.comp reflect.contDiff,
      hi.comp reflect.injective.injOn (fun _ hx => reflect_domain.mpr hx), ?_,
      charts (hs.snd.comp reflect.contDiff) (ribbonHeight_reflect hh), (rims_reflect d _).symm⟩
    intro x hx
    rw [reflect.comp_right_fderiv]
    exact (hd _ (reflect_domain.mpr hx)).comp reflect.injective

end Submission.Obl.Piccirillo__commonFusionOfSliceBraid.MovieCoordinates
