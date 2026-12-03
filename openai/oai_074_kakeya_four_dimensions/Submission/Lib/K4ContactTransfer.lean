import Mathlib
import Submission.Lib.K4ContactTransfer.NarrowBack
import Submission.Lib.K4ContactTransfer.ModelBridge

/-!
# `Submission.Lib.K4ContactTransfer`: the contact end of a prepared-parent model

Adapted from: here:o222 (session x0776; `PreparedModel`/`Interface` by session x0774).

For a valid prepared-parent model (`PreparedModel.Valid`), frequent row parents at
a fixed depth give the frozen candidate conclusion (`PreparedModel.Result`) under
the contact principle (`ContactModelPrinciple`), given the accepted mesh
calibration (o242, as the hypothesis `∃ C₂, 1 ≤ C₂ ∧ CalibrationBound C₂`) and a
sheet producer for the contact branch:

* `result_of_rowParents_narrow` (NarrowBack): skew dichotomy, strip branch
  (`result_of_rowParents_gap`), contact branch (`result_of_rowParents_affine`);
* `result_of_rowParents_affine` (RowCalibration): row parents with non-small skew
  and a parent affine hidden sheet; `P(base, L(base))` calibrated from the native
  caps; then `result_of_contact_parents` (ContactParents);
* `result_of_contact_parents`: one-index contact parents; the zoomed instance
  (ContactInstance/…/ContactValid) is valid and in contact form, the contact
  principle applies and its candidates pull back (ContactPullback/ContactTransfer);
* `rowParent_of_rowFit` (RowFit): the row-fit conclusion as a row parent;
* `ModelBridge`: the raw frozen principles (`GeneralPrinciple`, `ContactPrinciple`
  of `Interface`) are equivalent to the model principles.
-/
