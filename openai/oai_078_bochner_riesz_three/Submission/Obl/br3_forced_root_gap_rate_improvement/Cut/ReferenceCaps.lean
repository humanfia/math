-- Adapted from this LOT tree, obligation o150, session x0544, commit bae7eebb882e23c386e57fcf6615d29e5c91a9c4
-- Source: Submission/Obl/br3_critical_packet_forced_root_reduction/Cut/ReferenceCaps.lean
-- Earlier attributions retained. Existing owned modules are imported unchanged.

/-
Adapted from this LOT tree, obligation o084, session x0308, branch x0308,
commit 162ca00bc3fea4eadfd3db04bc2998dc5f33a53a, file Submission/Obl/br3_gevrey_unit_population_moment/Packet/ReferenceCaps.lean.
Earlier source attributions are preserved below; the packet model is imported
from accepted o110 through aliases, without copying its structures.
-/

import Submission.Obl.br3_forced_root_gap_rate_improvement.Cut.ComplexCoordinates
import Submission.Lib.BR3Transport

/-! Moving an earlier anchor to its dyadic box center: the same-shape
position caps need only four translates. The cover is fixed before the
particle family, using the accepted finite transport geometry. -/

namespace Submission.Obl.br3_forced_root_gap_rate_improvement.Cut

/-- A real-frame version of the accepted four-rectangle cover. Its centers
are chosen before the point to be covered. -/
theorem inRect_four_cover (U : E2 →ₗᵢ[ℝ] E2) (z : E2) (B A : ℝ) :
    ∃ centers : Bool × Bool → E2, ∀ v : E2,
      InRect U z (2 * B) (2 * A) v → ∃ tag, InRect U (centers tag) B A v := by
  obtain ⟨r, hr, hrect⟩ := exists_complex_rectangle_frame U
  have hrne : r ≠ 0 := by intro hz; simpa [hz] using hr
  let centers : Bool × Bool → E2 := fun tag => planeComplex.symm
    (planeComplex z + Complex.mk (if tag.1 then B else -B) (if tag.2 then A else -A) / r)
  refine ⟨centers, ?_⟩
  intro v hv
  obtain ⟨tag, ht⟩ := Submission.Lib.BR3Transport.rectangle_four_cover hrne
    ((hrect v z (2 * B) (2 * A)).mp hv)
  refine ⟨tag, (hrect v (centers tag) B A).mpr ?_⟩
  simpa only [centers, LinearIsometryEquiv.apply_symm_apply] using ht

/-- Exact real-frame anchor change, with the position uncertainty doubled.
The velocity rectangle itself keeps its original widths. -/
theorem inRect_shift_time (U : E2 →ₗᵢ[ℝ] E2)
    {c c' B A P : ℝ} (V X z w : E2) (hshift : |c' - c| ≤ P)
    (hv : InRect U z B A V) (hp : InRect U w (B * P) (A * P) (X + c • V)) :
    InRect U (w + (c' - c) • z) (2 * (B * P)) (2 * (A * P)) (X + c' • V) := by
  obtain ⟨r, hr, hrect⟩ := exists_complex_rectangle_frame U
  apply (hrect _ _ _ _).mpr
  have hv' := (hrect V z B A).mp hv
  have hp' := (hrect (X + c • V) w (B * P) (A * P)).mp hp
  simp only [map_add, map_smul] at hp' ⊢
  exact Submission.Lib.BR3Transport.rectangle_shift_time hshift hv' hp'

/-- One fixed four-valued refinement makes every transported position
compatible with an aperture of the ORIGINAL shape. This remains valid for
any later particle subset or stochastic aperture assignment. -/
theorem reference_cap_four_cover (U : E2 →ₗᵢ[ℝ] E2) (z w : E2)
    {d B A P : ℝ} (hshift : |d| ≤ P) :
    ∃ centers : Bool × Bool → E2, ∀ V X : E2,
      InRect U z B A V → InRect U w (B * P) (A * P) X →
      ∃ tag, InRect U (centers tag) (B * P) (A * P) (X + d • V) := by
  obtain ⟨centers, hcover⟩ := inRect_four_cover U (w + d • z) (B * P) (A * P)
  refine ⟨centers, ?_⟩
  intro V X hv hp
  apply hcover
  simpa only [sub_zero, zero_smul, add_zero] using
    inRect_shift_time U (c := 0) (c' := d) V X z w (by simpa using hshift)
      hv (by simpa using hp)

end Submission.Obl.br3_forced_root_gap_rate_improvement.Cut
