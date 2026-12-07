/-
Core pro-`p` rank definitions, aligned definitionally with the checked finite
Golod--Shafarevich development in `Submission.FiniteGS`.
-/

import Submission.FiniteGS.Defs

namespace Submission.Tower

open CategoryTheory

noncomputable abbrev generatorRank := Submission.FiniteGS.Defs.generatorRank

noncomputable abbrev trivialZModpRep :=
  Submission.FiniteGS.Defs.trivialZModpRep

noncomputable abbrev relationRank := Submission.FiniteGS.Defs.relationRank

def H2Finite (p : ℕ) [Fact p.Prime] (G : Type)
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] : Prop :=
  FiniteDimensional (ZMod p)
    (continuousCohomology 2 (trivialZModpRep p G))

end Submission.Tower
