import Submission.Obl.hs304_closed_ball_constant_positive_acyclic.BallGeometry
import Submission.Obl.hs304_closed_ball_constant_positive_acyclic.GlobalSections
import Submission.Obl.hs304_closed_ball_constant_positive_acyclic.SliceAcyclic
import Submission.Obl.hs304_compact_source_bounded.LocalExactness

set_option autoImplicit false

namespace Submission.Obl.hs304_closed_ball_constant_positive_acyclic

open CategoryTheory TopologicalSpace Opposite
open Submission.Lib.HS304SheafWitt
open Submission.Obl.hs304_compact_source_bounded

noncomputable section

/-- Compact convex acyclicity on the whole literal ball gives global primitives. -/
theorem closed_ball_global_primitives (n : ℕ)
    (R : InjectiveResolution (realConstant (TestSpace.closedBall n).top))
    (h0 : ZeroCocyclesNearConnected R.cochainComplex)
    (q : ℤ) (hq : 0 < q)
    (s : (R.cochainComplex.X q).obj.obj (op ⊤))
    (hs : (R.cochainComplex.d q (q + 1)).hom.app (op ⊤) s = 0) :
    ∃ u : (R.cochainComplex.X (q - 1)).obj.obj (op ⊤),
      (R.cochainComplex.d (q - 1) q).hom.app (op ⊤) u = s := by
  have hs' : IsCocycle R.cochainComplex s := by
    intro q'
    by_cases hq' : q + 1 = q'
    · subst q'; exact hs
    · exact d_shape hq' s
  obtain ⟨W, hW, hcover, u, hu⟩ := coboundary_near_compact_convex
    (ballCoordinates n) (ballCoordinates_isEmbedding n)
    (fun r => injective_moduleSheaf_isFlasque (R.cochainComplex.X r))
    (fun p r hpr hr U v hv z hz => cochain_local_lifting_of_exactAt R.cochainComplex
      p r hpr (CochainComplex.exactAt_of_isLE R.cochainComplex 0 r (by omega))
      U v (hv (r + 1)) z hz)
    h0 Set.univ (closedBall_univ_isCompact n) (ballCoordinates_image_univ_convex n)
    (q - 1) q (by omega) (by omega) ⊤ (Set.subset_univ _) s hs'
  have hWtop : W = ⊤ := top_unique (fun x _ => hcover (Set.mem_univ x))
  subst W
  refine ⟨u, ?_⟩
  simpa using hu

local instance ballApplicationDerivedChoice (X : TopCat.{0}) :
    HasDerivedCategory (RealSheaf X) := derivedChoice X

/-- The only extra resolution input needed to apply the compact convex argument. -/
theorem closed_ball_constant_positive_acyclic_of_zeroCocycles (n : ℕ)
    (R : InjectiveResolution (realConstant (TestSpace.closedBall n).top))
    (h0 : ZeroCocyclesNearConnected R.cochainComplex) (t : ℤ) (ht : 0 < t) :
    Subsingleton (realConstantComplex (TestSpace.closedBall n).top ⟶
      (realConstantComplex (TestSpace.closedBall n).top)⟦t⟧) := by
  obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le (le_of_lt ht)
  apply (constant_derived_subsingleton_iff_global_primitives
    (TestSpace.closedBall n).top (realConstant (TestSpace.closedBall n).top) R k).mpr
  exact closed_ball_global_primitives n R h0 k ht

end
end Submission.Obl.hs304_closed_ball_constant_positive_acyclic
