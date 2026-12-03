-- Adapted from: here:o004
import Submission.Lib.HS304CategoricalForms.EndpointForms
import Submission.Lib.HS304CategoricalForms.TriangularComposition
import Submission.Lib.HS304CategoricalForms.ScalarForms
import Submission.Lib.HS304CategoricalForms.SymmetricTriangle
import Submission.Lib.HS304CategoricalForms.DualityFunctor
import Submission.Lib.HS304CategoricalForms.SpectralMeasure
import Submission.Lib.HS304CategoricalForms.TriangularFunctor
import Submission.Lib.HS304CategoricalForms.NeutralForms

import Submission.Lib.HS304CategoricalForms.RestrictedDuality

import Submission.Lib.HS304CategoricalForms.CategoricalOrthogonality
import Submission.Lib.HS304CategoricalForms.ReflexiveOrthogonality
import Submission.Lib.HS304CategoricalForms.ReflexiveDuality
import Submission.Lib.HS304CategoricalForms.FullSubcategoryCoproducts

/-!
# Categorical symmetric forms and integral projector classes

Coherent contravariant duality, nonsingular symmetric forms, categorical
isometries, orthogonal sums, and integral finite projector-class sums.
The module constructs the group of forms, duality-preserving functors,
integral spectral measures, and the quotient by actual distinguished
lagrangian triangles with the connecting square retained. It supplies no
sheaf realization or localization theorem. Ambient evaluation maps restrict to
coherent duality on the full reflexive subcategory; reflexivity passes to
actual retracts. Self-dual distinguished triangles have actual symmetric
completions over rational-linear hom groups, and nonzero real endpoint
rescalings cancel in the integral Witt quotient. Exact duality functors compose
with their connecting squares, and neutral endpoint forms identify their
induced integral Witt homomorphisms.
-/

/-! Reusable instances are scoped. Clients using exact duality functors should open
`Submission.Lib.HS304CategoricalForms.Duality` and
`Submission.Lib.HS304CategoricalForms.DualityFunctor` with `open scoped`.
The reflexive-duality instances use `Submission.Lib.HS304CategoricalForms.Biduality`. -/
