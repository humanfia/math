import Submission.Lib.CliffordStencil.Boxes

/-!
# Finite interior tests for positive-scale collocation with linear tolerance

The theorem `boxes` reduces the simultaneous sign condition to inequalities
on prescribed finite sets. For arbitrary signed polynomials with a common
Hessian bound, `linear_mesh` supplies off-level rows at distance at most r
and value at least a fixed positive multiple of r.
-/
