import Submission.Obl.SphereFlow__Geodesic__minimizing_curve_exists.ReverseLength

open Set
open scoped ContDiff

namespace Submission.Obl.SphereFlow__Geodesic__minimizing_curve_exists
namespace CoordinateLength

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A coordinate competitor with its interval and endpoint data. -/
structure Competitor (U : Set E) (x y : E) where
  curve : ℝ → E
  a : ℝ
  b : ℝ
  ordered : a ≤ b
  smooth : ContDiffOn ℝ 1 curve (Icc a b)
  image : MapsTo curve (Icc a b) U
  initial : curve a = x
  terminal : curve b = y

namespace Competitor

variable {U : Set E} {x y : E}

noncomputable def length (C : Competitor U x y) (g : E → E →L[ℝ] E →L[ℝ] ℝ) : ℝ :=
  ∫ t in C.a..C.b, Real.sqrt (g (C.curve t) (deriv C.curve t) (deriv C.curve t))

noncomputable def reverse (C : Competitor U x y) : Competitor U y x where
  curve t := C.curve (C.a + C.b - t)
  a := C.a
  b := C.b
  ordered := C.ordered
  smooth := reverse_contDiffOn C.smooth
  image := reverse_mapsTo C.image
  initial := by simpa only [add_sub_cancel_left] using C.terminal
  terminal := by simpa only [add_sub_cancel_right] using C.initial

theorem length_reverse (C : Competitor U x y) (g : E → E →L[ℝ] E →L[ℝ] ℝ) :
    C.reverse.length g = C.length g := reverse_length g C.curve C.a C.b

noncomputable def constant (x : E) (hx : x ∈ U) : Competitor U x x where
  curve _ := x
  a := 0
  b := 1
  ordered := zero_le_one
  smooth := contDiffOn_const
  image := fun _ _ => hx
  initial := rfl
  terminal := rfl

theorem length_constant (x : E) (hx : x ∈ U) (g : E → E →L[ℝ] E →L[ℝ] ℝ) :
    (constant x hx).length g = 0 := by simp [length, constant]

theorem length_nonneg (C : Competitor U x y) (g : E → E →L[ℝ] E →L[ℝ] ℝ) :
    0 ≤ C.length g := intervalIntegral.integral_nonneg C.ordered (fun _ _ => Real.sqrt_nonneg _)

theorem initial_mem (C : Competitor U x y) : x ∈ U := by
  simpa only [C.initial] using C.image ⟨le_rfl, C.ordered⟩

theorem terminal_mem (C : Competitor U x y) : y ∈ U := by
  simpa only [C.terminal] using C.image ⟨C.ordered, le_rfl⟩

end Competitor

/-- A continuous segment whose parameter differences are the infima of competitor lengths. -/
structure IsSegment (g : E → E →L[ℝ] E →L[ℝ] ℝ) (U : Set E) (γ : ℝ → E) (L : ℝ) : Prop where
  continuous : ContinuousOn γ (Icc 0 L)
  lower : ∀ s t, 0 ≤ s → s ≤ t → t ≤ L → ∀ C : Competitor U (γ s) (γ t),
    t - s ≤ C.length g
  upper : ∀ s t, 0 ≤ s → s ≤ t → t ≤ L → ∀ δ > 0,
    ∃ C : Competitor U (γ s) (γ t), C.length g < t - s + δ

namespace IsSegment

variable {g : E → E →L[ℝ] E →L[ℝ] ℝ} {U : Set E} {γ : ℝ → E} {L : ℝ}
  (H : IsSegment g U γ L)

include H

theorem mem_domain {t : ℝ} (ht : t ∈ Icc 0 L) : γ t ∈ U := by
  obtain ⟨C, _⟩ := H.upper t t ht.1 le_rfl ht.2 1 zero_lt_one
  exact C.initial_mem

theorem lower_abs {s t : ℝ} (hs : s ∈ Icc 0 L) (ht : t ∈ Icc 0 L)
    (C : Competitor U (γ s) (γ t)) : |t - s| ≤ C.length g := by
  rcases le_total s t with hst | hts
  · rw [abs_of_nonneg (sub_nonneg.mpr hst)]
    exact H.lower s t hs.1 hst ht.2 C
  · rw [abs_of_nonpos (sub_nonpos.mpr hts)]
    have h := H.lower t s ht.1 hts hs.2 C.reverse
    rw [C.length_reverse g] at h
    linarith

theorem upper_abs {s t : ℝ} (hs : s ∈ Icc 0 L) (ht : t ∈ Icc 0 L)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : Competitor U (γ s) (γ t), C.length g < |t - s| + δ := by
  rcases le_total s t with hst | hts
  · rw [abs_of_nonneg (sub_nonneg.mpr hst)]
    exact H.upper s t hs.1 hst ht.2 δ hδ
  · obtain ⟨C, hC⟩ := H.upper t s ht.1 hts hs.2 δ hδ
    refine ⟨C.reverse, ?_⟩
    rw [C.length_reverse g, abs_of_nonpos (sub_nonpos.mpr hts)]
    linarith

theorem injectiveOn : InjOn γ (Icc 0 L) := by
  intro s hs t ht heq
  let C : Competitor U (γ s) (γ t) :=
    { Competitor.constant (γ s) (H.mem_domain hs) with terminal := heq }
  have h := H.lower_abs hs ht C
  have hzero : C.length g = 0 := by simp [Competitor.length, C, Competitor.constant]
  rw [hzero] at h
  exact (sub_eq_zero.mp (abs_nonpos_iff.mp h)).symm

end IsSegment
end CoordinateLength
end Submission.Obl.SphereFlow__Geodesic__minimizing_curve_exists
