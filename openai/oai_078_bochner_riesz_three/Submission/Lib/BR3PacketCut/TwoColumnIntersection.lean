/-
Adapted from: here:o044
Source: Submission/Obl/br3_endpoint_packet_moment_of_positive_transport/TwoColumnIntersection.lean
o044 branch x0225, revision 8e910c9. Earlier attributions are retained below.
-/

import Submission.Lib.BR3PacketCut.IntersectionEntropy

/-!
Turn the two transverse strip intersections into the actual conditional
entropy of the four coarse grid coordinates. The reference point in each
query fiber is chosen from the current positive support, rather than supplied
as extra data. The known time label need not be encoded in the grid index.
-/

namespace Submission.Lib.BR3PacketCut

open scoped BigOperators Classical
open MeasureTheory Submission.Lib.BR3PacketFinite.Information

/-- A diameter bound on each used query fiber is enough for the grid entropy
estimate. Unused query labels may be filled from any point of the good part. -/
theorem conditional_grid_entropy_of_fiber_diameter
    {Ω S Q ι A : Type*} [Fintype Ω] [Fintype S] [Fintype Q] [Fintype ι] [Nonempty S]
    [MeasurableSpace Ω] [MeasurableSpace S] [MeasurableSpace Q]
    [MeasurableSingletonClass Ω] [MeasurableSingletonClass S] [MeasurableSingletonClass Q]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : Ω → S) (Y : Ω → Q) (index : S → ι → ℤ)
    (known : S → A) (recover : Q → A)
    (hinj : Function.Injective (fun s => (known s, index s)))
    (good : Ω → Prop) (hgood : ∀ᵐ ω ∂μ, good ω)
    (hknown : ∀ ω, good ω → known (X ω) = recover (Y ω))
    (coordinate : Ω → ι → ℝ)
    {e a d C : ℝ} (he : 0 < e) (he1 : e ≤ 1) (hd : 0 ≤ d) (hC : 0 ≤ C)
    (hindex : ∀ ω j, index (X ω) j = ⌊coordinate ω j / e ^ a⌋)
    (hdiameter : ∀ ω ω', good ω → good ω' → Y ω = Y ω' → ∀ j,
      |coordinate ω j - coordinate ω' j| ≤ C * e ^ (a - d)) :
    conditional μ X Y ≤ (Fintype.card ι : ℝ) *
      (d * Real.log (1 / e) + Real.log (2 * C + 5)) := by
  obtain ⟨ω₀, _hω₀⟩ := hgood.exists
  let anchor (q : Q) : Ω :=
    if h : ∃ ω, good ω ∧ Y ω = q then Classical.choose h else ω₀
  have hanchor (ω : Ω) (hω : good ω) :
      good (anchor (Y ω)) ∧ Y (anchor (Y ω)) = Y ω := by
    have h : ∃ ω', good ω' ∧ Y ω' = Y ω := ⟨ω, hω, rfl⟩
    simp only [anchor, dite_eq_left h]
    exact Classical.choose_spec h
  apply Information.conditional_grid_entropy_of_known_label μ X Y index known recover hinj
    (hgood.mono hknown) coordinate (fun q => coordinate (anchor q)) he he1 hd hC hindex
  filter_upwards [hgood] with ω hω
  exact hdiameter ω (anchor (Y ω)) hω (hanchor ω hω).1 (hanchor ω hω).2.symm

/-- The two planar columns are recorded by four real grid coordinates. -/
def twoColumnCoordinates (v x : ℂ) : Fin 4 → ℝ := ![v.re, v.im, x.re, x.im]

/-- Transverse apertures constrain both columns. At their narrow mesh, their
coarse grid label has at most `4*d` depth of conditional entropy, plus the
explicit rounding constant `4*log 17`. No supplied intersection center is
needed, and a known time component is retained in the coarse label. -/
theorem two_column_strip_intersection_entropy
    {Ω S Q A : Type*} [Fintype Ω] [Fintype S] [Fintype Q] [Nonempty S]
    [MeasurableSpace Ω] [MeasurableSpace S] [MeasurableSpace Q]
    [MeasurableSingletonClass Ω] [MeasurableSingletonClass S] [MeasurableSingletonClass Q]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (coarse : Ω → S) (query : Ω → Q) (index : S → Fin 4 → ℤ)
    (known : S → A) (recover : Q → A)
    (hinj : Function.Injective (fun s => (known s, index s)))
    (good : Ω → Prop) (hgood : ∀ᵐ ω ∂μ, good ω)
    (hknown : ∀ ω, good ω → known (coarse ω) = recover (query ω))
    (velocity position : Ω → ℂ) (r₁ r₂ z₁ z₂ w₁ w₂ : Q → ℂ)
    {e b eccentricity d : ℝ} (he : 0 < e) (he1 : e ≤ 1) (hd : 0 ≤ d)
    (hr₁ : ∀ q, ‖r₁ q‖ = 1) (hr₂ : ∀ q, ‖r₂ q‖ = 1)
    (hangle : ∀ ω, good ω → e ^ d ≤ |(r₂ (query ω) / r₁ (query ω)).im|)
    (hindex : ∀ ω j, index (coarse ω) j =
      ⌊twoColumnCoordinates (velocity ω) (position ω) j / e ^ (b + eccentricity)⌋)
    (hv₁ : ∀ ω, good ω → Submission.Lib.BR3Transport.InRectangle
      (velocity ω) (z₁ (query ω)) (r₁ (query ω)) (e ^ b) (e ^ (b + eccentricity)))
    (hv₂ : ∀ ω, good ω → Submission.Lib.BR3Transport.InRectangle
      (velocity ω) (z₂ (query ω)) (r₂ (query ω)) (e ^ b) (e ^ (b + eccentricity)))
    (hx₁ : ∀ ω, good ω → Submission.Lib.BR3Transport.InRectangle
      (position ω) (w₁ (query ω)) (r₁ (query ω)) (e ^ b) (e ^ (b + eccentricity)))
    (hx₂ : ∀ ω, good ω → Submission.Lib.BR3Transport.InRectangle
      (position ω) (w₂ (query ω)) (r₂ (query ω)) (e ^ b) (e ^ (b + eccentricity))) :
    conditional μ coarse query ≤ 4 * (d * Real.log (1 / e) + Real.log 17) := by
  apply (conditional_grid_entropy_of_fiber_diameter μ coarse query index known recover hinj
    good hgood hknown (fun ω => twoColumnCoordinates (velocity ω) (position ω))
    he he1 hd (by norm_num : (0 : ℝ) ≤ 6) hindex ?_).trans
      (by norm_num)
  intro ω ω' hω hω' hquery j
  have hv : ‖velocity ω - velocity ω'‖ ≤ 6 * e ^ (b + eccentricity - d) :=
    rectangle_intersection_norm_le he he1 hd (hr₁ _) (hr₂ _) (hangle ω hω)
      (hv₁ ω hω) (by simpa only [hquery] using hv₁ ω' hω')
      (hv₂ ω hω) (by simpa only [hquery] using hv₂ ω' hω')
  have hx : ‖position ω - position ω'‖ ≤ 6 * e ^ (b + eccentricity - d) :=
    rectangle_intersection_norm_le he he1 hd (hr₁ _) (hr₂ _) (hangle ω hω)
      (hx₁ ω hω) (by simpa only [hquery] using hx₁ ω' hω')
      (hx₂ ω hω) (by simpa only [hquery] using hx₂ ω' hω')
  fin_cases j
  · simpa [twoColumnCoordinates, Complex.sub_re] using
      (Complex.abs_re_le_norm (velocity ω - velocity ω')).trans hv
  · simpa [twoColumnCoordinates, Complex.sub_im] using
      (Complex.abs_im_le_norm (velocity ω - velocity ω')).trans hv
  · simpa [twoColumnCoordinates, Complex.sub_re] using
      (Complex.abs_re_le_norm (position ω - position ω')).trans hx
  · simpa [twoColumnCoordinates, Complex.sub_im] using
      (Complex.abs_im_le_norm (position ω - position ω')).trans hx

end Submission.Lib.BR3PacketCut
