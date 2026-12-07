import Mathlib

noncomputable section

section
open Set Function Topology
namespace Submission.Obl.Piccirillo__commonFusionOfSliceBraid.HilbertSmith.hs_collared_shell_homotopic_ends_pi1_bijective
variable {X Y Z W : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z] [TopologicalSpace W]

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_collared_shell_homotopic_ends_pi1_bijective.MapPullback, obligation o286, Submission/Obl/hs_collared_shell_homotopic_ends_pi1_bijective/Pullback.lean:21-22, lib 73afa41051ce.
--   where it stands there: open Set Function Topology | open Submission.Obl.hs_newman.Cyclic.Relative (subtypeMap) | section | namespace Submission.Obl.hs_collared_shell_homotopic_ends_pi1_bijective | variable {X Y Z W : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z] [TopologicalSpace W]
/-- The topological pullback, with its induced product topology. -/
abbrev MapPullback (f : C(X, Y)) (p : C(Z, Y)) := {a : X × Z // f a.1 = p a.2}

end Submission.Obl.Piccirillo__commonFusionOfSliceBraid.HilbertSmith.hs_collared_shell_homotopic_ends_pi1_bijective
end

section
open Set Function Topology
namespace Submission.Obl.Piccirillo__commonFusionOfSliceBraid.HilbertSmith.hs_collared_shell_homotopic_ends_pi1_bijective
variable {X Y Z W : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z] [TopologicalSpace W]

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_collared_shell_homotopic_ends_pi1_bijective.pullbackFst, obligation o286, Submission/Obl/hs_collared_shell_homotopic_ends_pi1_bijective/Pullback.lean:24-25, lib 73afa41051ce.
--   where it stands there: open Set Function Topology | open Submission.Obl.hs_newman.Cyclic.Relative (subtypeMap) | section | namespace Submission.Obl.hs_collared_shell_homotopic_ends_pi1_bijective | variable {X Y Z W : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z] [TopologicalSpace W]
def pullbackFst (f : C(X, Y)) (p : C(Z, Y)) : C(MapPullback f p, X) :=
  ⟨fun a => a.val.1, continuous_fst.comp continuous_subtype_val⟩

end Submission.Obl.Piccirillo__commonFusionOfSliceBraid.HilbertSmith.hs_collared_shell_homotopic_ends_pi1_bijective
end

end
