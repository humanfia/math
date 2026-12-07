module

public import Mathlib
import all LeanPool.HopfProblem.HomologyTheory.SphereHomology2

/-! # Top-dimensional integral homology of the three-sphere -/

open CategoryTheory
public noncomputable section
namespace Submission.Obl.Sphere__finiteSixthHomotopyThreeSphere

abbrev ThreeSphere := Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1
abbrev sphereSingularSet := TopCat.toSSet.obj (TopCat.of ThreeSphere)
abbrev sphereSingularChains := sphereSingularSet.chainComplex (ModuleCat.of ℤ ℤ)

/-- Integral top homology, from the suspension computation in the pinned Hopf project. -/
theorem topHomologyIso : Nonempty (sphereSingularChains.homology 3 ≅ ModuleCat.of ℤ ℤ) :=
  ⟨(Mathoverflow1973.SphereHomology.unitSphereHomologyTopEquiv 2).toModuleIso⟩

end Submission.Obl.Sphere__finiteSixthHomotopyThreeSphere
