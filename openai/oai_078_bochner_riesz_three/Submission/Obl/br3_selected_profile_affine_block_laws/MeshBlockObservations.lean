/-
Adapted from this LOT tree, obligation o134, branch x0483, commit 921bfed240d12d589ba770fc0ea8c1a92265b9a6.
Source: Submission/Obl/br3_selected_critical_information_profile/MeshBlockObservations.lean.
Relocated to o210 by x0837; all earlier attributions are retained below.
-/

/-
Adapted from this LOT tree, obligation o080, branch x0559, commit 44781dd801917d7d1233f2296a05ba0caaf5b12e.
Source: Submission/Obl/br3_positive_least_critical_aspect_exclusion/MeshBlockObservations.lean. All previous attributions retained below.
Relocated to o134 by x0483.
-/

import Submission.Obl.br3_selected_profile_affine_block_laws.MeshOriginalProcess
import Submission.Obl.br3_selected_profile_affine_block_laws.MatchedBlockGridRecovery
import Submission.Obl.br3_selected_profile_affine_block_laws.RawObservationSurprise

namespace Submission.Obl.br3_selected_profile_affine_block_laws

open PhysicalProfile
open scoped Classical FiniteApertureMesh

namespace DyadicShapeTimeLimits

variable {γ β m : ℝ} {F : CriticalInput γ β m} {S : CriticalDyadicMeshes F}
    (R : DyadicShapeTimeLimits S)

noncomputable abbrev blockParentAt (i v w : ℝ) (l : ℕ) (ω : (R.meshAt l).Ω) :=
  (finiteGridTag (dataDepthGrid (R.precisionAt l) (matchedApertureDepths m i v)
    (matchedPrefixData (R.precisionAt l) m v (R.timeAt l) (R.normalAt l)
      (R.VAt l ∘ R.particleAt l) (R.AAt l ∘ R.particleAt l))) ω,
    finiteGridTag (matchedLabelGrid (R.precisionAt l) m w (R.timeAt l) (R.normalAt l)) ω)

noncomputable abbrev blockDataAt (i v w h : ℝ) (l : ℕ) :=
  matchedBlockCanonicalData (R.precisionAt l) ((R.precisionAt l) ^ h) m i v w
    (R.timeAt l) (R.normalAt l) (R.VAt l ∘ R.particleAt l) (R.AAt l ∘ R.particleAt l)

/- Added from this LOT tree, o080/x0559 commit63969d82,
   MeshBlockObservations.lean: original scalar block parameters. -/
noncomputable abbrev blockTimeParameterAt (v w : ℝ) (l : ℕ) (ω : (R.meshAt l).Ω) : ℝ :=
  matchedPrefixTimeStep (R.precisionAt l) v w
    (matchedLabelGrid (R.precisionAt l) m w (R.timeAt l) (R.normalAt l) ω) /
      (4 * (R.precisionAt l) ^ v)

noncomputable abbrev blockNormalParameterAt (v w : ℝ) (l : ℕ) (ω : (R.meshAt l).Ω) : ℝ :=
  matchedPrefixSlopeStep (R.precisionAt l) m v w
    (matchedLabelGrid (R.precisionAt l) m w (R.timeAt l) (R.normalAt l) ω) /
      (4 * (R.precisionAt l) ^ (m * v))

noncomputable abbrev blockPreCodeAt (i v h : ℝ) (l : ℕ) :=
  matchedBlockPreCode (R.precisionAt l) ((R.precisionAt l) ^ h) m i v
    (R.timeAt l) (R.normalAt l) (R.VAt l ∘ R.particleAt l) (R.AAt l ∘ R.particleAt l)

noncomputable abbrev blockPrefixAt (i v w h : ℝ) (depth : Fin 4 → ℝ) (l : ℕ) :=
  finiteGridTag (matchedCanonicalPrefix (R.precisionAt l) ((R.precisionAt l) ^ h) m i v w h
    (R.timeAt l) (R.normalAt l) (R.VAt l ∘ R.particleAt l) (R.AAt l ∘ R.particleAt l) id depth)

noncomputable abbrev blockScalarPrefixAt (i v w h a : ℝ) (j : Fin 4) (l : ℕ) :=
  rawObservationCode (fun ω => (⌊R.blockDataAt i v w h l ω j / (R.precisionAt l) ^ (h * a)⌋ : ℤ))

end DyadicShapeTimeLimits

end Submission.Obl.br3_selected_profile_affine_block_laws
