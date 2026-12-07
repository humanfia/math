import ChallengeDeps

/-!
Definitions used by the finite Golod--Shafarevich proof.  These are the exact
trusted definitions from the separate `golod_shafarevich_inequality` benchmark,
relocated into this submission's namespace.
-/

namespace Submission.FiniteGS.Defs

open CategoryTheory

/-- The generator rank: the minimal cardinality of a topological generating set. -/
noncomputable def generatorRank
    (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] : ℕ :=
  sInf {k : ℕ | ∃ S : Finset G, S.card = k ∧
    (Subgroup.closure (S : Set G)).topologicalClosure = ⊤}

/-- The trivial continuous `ZMod p` representation. -/
noncomputable abbrev trivialZModpRep
    (p : ℕ) (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] :
    TopRep (ZMod p) G :=
  TopRep.of (ContRepresentation.trivial (ZMod p) G (ZMod p))

/-- The relation rank, as the dimension of continuous second cohomology. -/
noncomputable def relationRank
    (p : ℕ) [Fact p.Prime] (G : Type)
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] : ℕ :=
  Module.finrank (ZMod p)
    (continuousCohomology 2 (trivialZModpRep p G))

end Submission.FiniteGS.Defs
