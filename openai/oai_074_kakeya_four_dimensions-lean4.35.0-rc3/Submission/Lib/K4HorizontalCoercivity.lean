import Submission.Lib.K4HorizontalCoercivity.AffineAbsorption
import Submission.Lib.K4HorizontalCoercivity.DirectionalHessian
import Submission.Lib.K4HorizontalCoercivity.OrdinaryJets
import Submission.Lib.K4HorizontalCoercivity.LocalHorizontal
import Submission.Lib.K4HorizontalCoercivity.HorizontalInterpolation
import Submission.Lib.K4HorizontalCoercivity.VelocityWitnesses

/-!
# Smooth horizontal Hessian coercivity and affine approximation

Adapted from: here:o107

The horizontal Heisenberg fields recover the ordinary Hessian from eleven
horizontal jet bounds. On an open convex domain this gives an affine
approximation with error at most `72 * K^2 * E * norm(y-x)^2`.
No bound on the function or its affine part is assumed.
The three-velocity interpolation lemma has coefficient loss `32 * K^4`.
Interval mass ceilings select actual separated velocity witnesses for this estimate.
Directional tests can be transferred between nearby points and directions using
only the Hessian norm. Ordinary C2 bounds on the three horizontal Hessian
functions give ordinary Hessian entries bounded by `16 * K^4 * E`.
The absorption theorem closes a self-dependent jet estimate with no quantitative
bound on the initial affine remainder.
-/
