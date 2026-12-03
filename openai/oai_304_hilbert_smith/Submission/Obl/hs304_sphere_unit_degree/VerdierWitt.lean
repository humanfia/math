-- Reused from this LOT tree, o176, session x0641, commit f7086f16;
-- original source credits are retained below.
-- Adapted from session x0614 of this LOT tree (obligation o166, branch x0614, commit 0f25791,
-- `Submission/Lib/HS304VerdierWitt.lean`), renamed into this obligation's namespace.
import Submission.Obl.hs304_sphere_unit_degree.VerdierWitt.DualMor
import Submission.Obl.hs304_sphere_unit_degree.VerdierWitt.QuotientDuality

/-!
# Verdier quotients with duality and the localization map on Witt groups

`Submission.Obl.hs304_sphere_unit_degree.VerdierWitt.quotDuality J D hJ` is the exact duality induced on
Mathlib's Verdier quotient `J.trW.Localization` of a triangulated category `C` with an
exact `HS304CategoricalForms.Duality` `D`, for a triangulated subcategory `J` stable under
`D`. `quotFunctor J D hJ` is the quotient functor as an exact duality functor, and
`locMap J D hJ : WittGroup D →+ WittGroup (quotDuality J D hJ)` the induced map on the
triangular Witt groups. `dualMor₃` and `BidualAt` describe the connecting morphism of a
dual triangle for any duality. Instances are scoped:
`open scoped Submission.Obl.hs304_sphere_unit_degree.VerdierWitt`.
-/
