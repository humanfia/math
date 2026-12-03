/-
Adapted from this LOT tree, obligation o134, branch x0483, commit 816af6ce246dc5efa8c94c79dbfa5a54fcc08539.
Source: Submission/Obl/br3_selected_critical_information_profile/DenseCriticalSelection.lean.
Relocated to o210 by x0837; all earlier attributions are retained below.
-/

import Submission.Obl.br3_selected_profile_affine_block_laws.DensePhysicalTests
import Submission.Obl.br3_selected_profile_affine_block_laws.HomogeneousMeshInput

namespace Submission.Obl.br3_selected_profile_affine_block_laws.PhysicalProfile

open Finset Filter Topology
open Submission.Lib.BR3RateModel Submission.Lib.BR3DepthProfiles
open scoped Classical

variable {γ β m : ℝ} (S : CriticalSequence γ β m)
    (normal : ∀ l, Fin (S.data l).m → ℝ)
    (D : ℕ → {z : Fin 5 → ℝ // z ∈ matchedProfileDomain m})

noncomputable abbrev denseChildSize (j : ℕ) : ℕ := (densePhysicalTest j).childSize

noncomputable abbrev denseChildTime (j : ℕ) (i : Fin (denseChildSize j)) : ℝ :=
  testPoint D (densePhysicalTest j).child i (Fin.last 4)

noncomputable abbrev denseChildDepth (j : ℕ) (i : Fin (denseChildSize j)) (c : Fin 4) : ℝ :=
  testPoint D (densePhysicalTest j).child i c.castSucc

noncomputable abbrev denseParentSize (j : ℕ) : ℕ := (densePhysicalTest j).parentSize

noncomputable abbrev denseParentTime (j : ℕ) (i : Fin (denseParentSize j)) : ℝ :=
  testPoint D (densePhysicalTest j).parent i (Fin.last 4)

noncomputable abbrev denseParentDepth (j : ℕ) (i : Fin (denseParentSize j)) (c : Fin 4) : ℝ :=
  testPoint D (densePhysicalTest j).parent i c.castSucc

abbrev DenseParentAlphabet (l j : ℕ) :=
  Option (Fin (S.data l).n) ×
    CriticalTupleAlphabet S normal denseParentSize (denseParentTime D) (denseParentDepth D) l j

noncomputable abbrev denseParentObservation (l j : ℕ)
    (ω : Fin (S.data l).n × Fin (S.data l).m) : DenseParentAlphabet S normal D l j :=
  (if (densePhysicalTest j).particle then some ω.1 else none,
    criticalTupleObservation S normal denseParentSize (denseParentTime D) (denseParentDepth D) l j ω)

noncomputable def denseTestCapacity (j : ℕ) : ℝ :=
  (denseChildSize j : ℝ) * (6 * testCap D (densePhysicalTest j).child + 1)

/-- One initially selected critical sequence is homogeneous for EVERY
finite test from the dense configuration family, both with and without
the exact particle in its parent. No later profile is selected here. -/
theorem exists_denseCriticalSelection (hm : 0 ≤ m) (Hbase : FiniteBound γ β m)
    (hnormal : ∀ l j, |normal l j| ≤ 1) :
    Nonempty (HomogeneousCriticalSelection S (denseTestCapacity D)
      (denseParentObservation S normal D)
      (criticalTupleObservation S normal denseChildSize (denseChildTime D) (denseChildDepth D))) := by
  exact exists_homogeneousCriticalPhysicalSelection S Hbase normal hnormal
    denseChildSize (denseChildTime D) (denseChildDepth D)
    (fun j => testCap D (densePhysicalTest j).child)
    (fun j => (testCap_bounds D hm _).1)
    (fun j i c => ((testCap_bounds D hm _).2 i).1 c)
    (fun j i => ((testCap_bounds D hm _).2 i).2.1)
    (fun j i => ((testCap_bounds D hm _).2 i).2.2)
    (denseParentObservation S normal D)

end Submission.Obl.br3_selected_profile_affine_block_laws.PhysicalProfile
