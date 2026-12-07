import Submission.Obl.SphereFlow__NearRound__uniform_metric_jet_bounds.NormalizedRing

namespace Submission.Obl.SphereFlow__NearRound__uniform_metric_jet_bounds

open Submission.Obl.SphereFlow__ThreeD__positive_ricci_finite_lifetime

variable {R : Type*} [CommRing R] [Algebra ℝ R] {n : ℕ}

/-- The scalar Laplacian is linear over real constants. -/
lemma normalized_laplacian_linear (A : NormalizedRFData R n) (a b : ℝ) (u v : R) :
    A.lap0 (a • u + b • v) = a • A.lap0 u + b • A.lap0 v := by
  unfold NormalizedRFData.lap0 lap
  have hd (i : Fin n) (r : ℝ) (f : R) : A.d i (r • f) = r • A.d i f :=
    (A.d i).map_smul r f
  simp only [map_add, hd, mul_add, mul_smul_comm, Finset.sum_add_distrib,
    ← Finset.smul_sum, add_sub_add_comm, ← smul_sub]

end Submission.Obl.SphereFlow__NearRound__uniform_metric_jet_bounds
