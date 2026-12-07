import Mathlib
import ChallengeDeps
import Submission.Obl.Mazur__no_stable_cyclic_subgroup.Level20
import Submission.Obl.Mazur__no_stable_cyclic_subgroup.Level24
import Submission.Obl.Mazur__no_stable_cyclic_subgroup.SevenLines
import Submission.Obl.Mazur__no_stable_cyclic_subgroup.EvenPoints
import Submission.Obl.Mazur__no_stable_cyclic_subgroup.Level35
import Submission.Obl.Mazur__no_stable_cyclic_subgroup.Middle
import Submission.Obl.Mazur__no_stable_cyclic_subgroup.SevenCollision
import Submission.Obl.Mazur__no_stable_cyclic_subgroup.Points49
import Submission.Obl.Mazur__conductor_thirtyfive_quotient_points
import Submission.Obl.Mazur__geometric_seven_torsion_card
import Submission.Obl.Mazur__quotient_by_stable_seven
open Submission.Obl.Mazur__no_stable_cyclic_subgroup
open Submission.Obl.Mazur__no_stable_cyclic_subgroup.OddCoordinates
theorem Submission.Mazur.no_stable_cyclic_subgroup : ∀ (E : WeierstrassCurve ℚ) [E.IsElliptic] [DecidableEq (AlgebraicClosure ℚ)] (P : WeierstrassCurve.Affine.Point (E.baseChange (AlgebraicClosure ℚ))), addOrderOf P ∈ ({20, 24, 35, 49} : Finset ℕ) → ¬ (∀ σ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ, WeierstrassCurve.Affine.Point.map σ.toAlgHom P ∈ AddSubgroup.zmultiples P) := by
  intro E _ _ P hN hs
  change Stable P at hs
  simp only [Finset.mem_insert, Finset.mem_singleton] at hN
  rcases hN with h20 | h24 | h35 | h49
  · obtain ⟨x, y, h, hx⟩ := level20_point h20 hs
    exact hx (level20_rational_points x y h)
  · obtain ⟨x, y, h, hx⟩ := level24_point h24 hs
    exact hx (level24_rational_points x y h)
  · have h5 : addOrderOf (7 • P) = 5 := by
      rw [addOrderOf_nsmul_of_dvd (by decide) (by rw [h35]; decide), h35]
    have h7 : addOrderOf (5 • P) = 7 := by
      rw [addOrderOf_nsmul_of_dvd (by decide) (by rw [h35]; decide), h35]
    obtain ⟨s, _, hjs⟩ := param_five h5 (hs.nsmul 7)
    obtain ⟨t, ht₀, _, hjt⟩ := param_seven h7 (hs.nsmul 5)
    obtain ⟨x, y, hx, he⟩ := Level35.quotient_point (s := s) ht₀ (by rw [← hjs, ← hjt]; ring)
    exact hx (Submission.Mazur.conductor_thirtyfive_quotient_points x y he)
  · have hR : addOrderOf (7 • P) = 7 := by
      rw [addOrderOf_nsmul_of_dvd (by decide) (by rw [h49]; decide), h49]
    obtain ⟨W, hW, φ, hφ, hequiv⟩ := Submission.Mazur.quotient_by_stable_seven E (7 • P) hR (hs.nsmul 7)
    obtain ⟨U, V, hU, hV, hUV, hsU, hsV⟩ :=
      middle_lines h49 hs (Submission.Mazur.geometric_seven_torsion_card E) φ hφ hequiv
    obtain ⟨s, _, hs', hjs⟩ := param_seven hU hsU
    obtain ⟨t, _, ht', hjt⟩ := param_seven hV hsV
    have he : s = t := by
      by_contra hne
      obtain ⟨x, y, hx, hy⟩ := SevenCollision.point hne (by rw [← hjs, ← hjt]; ring)
      exact hx (rational_points_49 x y hy)
    exact hUV (same_line_of_trace hU hV hjt (by rw [← hs', ← ht', he]))
