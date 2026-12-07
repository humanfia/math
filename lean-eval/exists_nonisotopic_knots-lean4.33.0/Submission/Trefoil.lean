import Submission.UnknotCompact

open LeanEval.KnotTheory
open Submission.Helpers Submission.Invariant Submission.CompactInvariant

namespace Submission.Trefoil

noncomputable section

def scaledRoundBasepoint : KnotComplement scaledRoundKnot :=
  ⟨0, by
    rintro ⟨t, ht⟩
    have h := congrArg norm ht
    change ‖scaledRoundCurve t‖ = ‖(0 : R3)‖ at h
    rw [norm_zero, Submission.UnknotCompact.scaledRoundCurve_norm] at h
    norm_num at h⟩

def torusBasepoint : KnotComplement torusKnot :=
  ⟨r3 0 0 2, by
    rintro ⟨t, ht⟩
    have h2 := congrArg (fun p : R3 => p.ofLp 2) ht
    simp only [torusKnot, torusCurve, r3_apply_two] at h2
    have hs := Real.sin_le_one (3 * t)
    linarith⟩

theorem ambientRepCount_torus_at_finite
    (x : KnotComplement torusKnot)
    (hbase : ambientRepCount torusKnot (ambientCoe torusKnot torusBasepoint) = 12) :
    ambientRepCount torusKnot (ambientCoe torusKnot x) = 12 := by
  rw [ambientRepCount_finite_basepoint_independent torusKnot x torusBasepoint]
  exact hbase

theorem ambientComplementHomeomorph_ambientCoe {K₁ K₂ : Knot}
    (Φ : AmbientIsotopy) (σ : CircleReparam)
    (hcurve : ∀ t, Φ.H 1 (K₁.curve t) = K₂.curve (σ.f t))
    (x : KnotComplement K₁) :
    ambientComplementHomeomorph Φ σ hcurve (ambientCoe K₁ x) =
      ambientCoe K₂ (complementHomeomorph Φ σ hcurve x) := by
  rfl

theorem exists_nonisotopic_of_torus_count
    (hbase : ambientRepCount torusKnot (ambientCoe torusKnot torusBasepoint) = 12) :
    ∃ K₁ K₂ : Knot, ¬K₁.Isotopic K₂ := by
  refine ⟨scaledRoundKnot, torusKnot, ?_⟩
  rintro ⟨Φ, σ, hcurve⟩
  have hcount := ambientRepCount_eq_of_isotopy_at Φ σ hcurve
    (ambientCoe scaledRoundKnot scaledRoundBasepoint)
  rw [ambientComplementHomeomorph_ambientCoe] at hcount
  have hround := Submission.UnknotCompact.ambientScaledRoundRepCount_eq_six
    (ambientCoe scaledRoundKnot scaledRoundBasepoint)
  have htorus := ambientRepCount_torus_at_finite
    (complementHomeomorph Φ σ hcurve scaledRoundBasepoint) hbase
  omega

end

end Submission.Trefoil
