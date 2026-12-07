/-
Adapted from `logical-intelligence/erdos-unit-distance`, commit
`b6493074dd103ca32ea4f5e9b0bc9cb3a0379f2e` (Apache-2.0),
`Defs/MaxUnramifiedProPGaloisGroup.lean`.
-/

import Submission.Tower.IsEverywhereUnramified
import Mathlib.NumberTheory.NumberField.ClassNumber
import Mathlib.FieldTheory.KrullTopology
import Mathlib.FieldTheory.Galois.Profinite
import Mathlib.FieldTheory.AlgebraicClosure
import Mathlib.NumberTheory.RamificationInertia.Galois
import Mathlib.NumberTheory.RamificationInertia.Unramified
import Mathlib.RingTheory.Unramified.Locus
import Mathlib.FieldTheory.Galois.GaloisClosure

namespace Submission.Tower

open NumberField

noncomputable def maximalUnramifiedProPF
    (F : Type) [Field F] [NumberField F]
    (p : ℕ) [Fact p.Prime] :
    IntermediateField F (AlgebraicClosure F) :=
  ⨆ (M : IntermediateField F (AlgebraicClosure F))
      (_ : FiniteDimensional F M)
      (_ : IsGalois F M)
      (_ : IsPGroup p (M ≃ₐ[F] M))
      (_ : NumberField M)
      (_ : IsEverywhereUnramified F M),
    M

noncomputable abbrev MaxUnramifiedProPGaloisGroup
    (F : Type) [Field F] [NumberField F] (p : ℕ) [Fact p.Prime] : Type :=
  (maximalUnramifiedProPF F p) ≃ₐ[F] (maximalUnramifiedProPF F p)

noncomputable instance MaxUnramifiedProPGaloisGroup.instGroup
    (F : Type) [Field F] [NumberField F] (p : ℕ) [Fact p.Prime] :
    Group (MaxUnramifiedProPGaloisGroup F p) :=
  inferInstanceAs (Group ((maximalUnramifiedProPF F p) ≃ₐ[F] _))

noncomputable instance MaxUnramifiedProPGaloisGroup.instTopologicalSpace
    (F : Type) [Field F] [NumberField F] (p : ℕ) [Fact p.Prime] :
    TopologicalSpace (MaxUnramifiedProPGaloisGroup F p) :=
  krullTopology F (maximalUnramifiedProPF F p)

instance MaxUnramifiedProPGaloisGroup.instIsTopologicalGroup
    (F : Type) [Field F] [NumberField F] (p : ℕ) [Fact p.Prime] :
    IsTopologicalGroup (MaxUnramifiedProPGaloisGroup F p) :=
  inferInstanceAs (IsTopologicalGroup ((maximalUnramifiedProPF F p) ≃ₐ[F] _))

end Submission.Tower
