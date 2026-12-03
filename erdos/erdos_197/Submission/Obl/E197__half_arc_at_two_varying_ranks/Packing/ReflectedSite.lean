module
public import Mathlib.Algebra.Group.Defs

public section
namespace Submission.Obl.E197__half_arc_at_two_varying_ranks

/-- The reflected third site of an additive progression. -/
@[expose]
def progressionReflection {A : Type*} [AddGroup A] (a b : A) : A := b + b - a

end Submission.Obl.E197__half_arc_at_two_varying_ranks
