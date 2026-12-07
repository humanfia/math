import Submission.Obl.SphereFlow__NearRound__uniform_metric_jet_bounds.Rescaling
import Submission.Obl.SphereFlow__NearRound__uniform_metric_jet_bounds.Dissipation

namespace Submission.Obl.SphereFlow__NearRound__uniform_metric_jet_bounds

open Submission.Obl.SphereFlow__ThreeD__positive_ricci_finite_lifetime
open Submission.Obl.SphereFlow__Ricci__bounded_curvature_coordinate_jets.Shi

/-- Differential-ring data for the normalized Ricci equation. -/
structure NormalizedRFData (R : Type*) [CommRing R] [Algebra ℝ R] (n : ℕ) where
  d : Fin n → Derivation ℝ R R
  dt : Derivation ℝ R R
  g : Fin n → Fin n → R
  P : Fin n → Fin n → R
  ρ : R
  hd : ∀ i j f, d i (d j f) = d j (d i f)
  hdt : ∀ i f, dt (d i f) = d i (dt f)
  hg : ∀ i j, g i j = g j i
  hP : ∀ i j, P i j = P j i
  hgP : ∀ i k, ∑ j, g i j*P j k = if i=k then 1 else 0
  hPg : ∀ i k, ∑ j, P i j*g j k = if i=k then 1 else 0
  hflow : ∀ i j, dt (g i j) =
    -(ricci (fun k => ⇑(d k)) g P i j + ricci (fun k => ⇑(d k)) g P j i) + 2*ρ*g i j

namespace NormalizedRFData

variable {R : Type*} [CommRing R] [Algebra ℝ R] {n : ℕ} (A : NormalizedRFData R n)

/-- The connection of the normalized metric. -/
noncomputable def Γ := christ (fun i => ⇑(A.d i)) A.g A.P
/-- Its iterated covariant curvature derivatives. -/
noncomputable def N (m : ℕ) := nab (fun i => ⇑(A.d i)) A.g A.P m
/-- Its covariant derivative. -/
noncomputable def cv {k : ℕ} (S : Ten R n k) := cov (fun i => ⇑(A.d i)) A.Γ S
/-- Its rough tensor Laplacian. -/
noncomputable def lp {k : ℕ} (S : Ten R n k) := lapT (fun i => ⇑(A.d i)) A.Γ A.P S
/-- Its scalar Laplacian. -/
noncomputable def lap0 (f : R) := lap (fun i => ⇑(A.d i)) A.g A.P f
/-- Its tensor heat operator. -/
noncomputable def heat {k : ℕ} (S : Ten R n k) : Ten R n k :=
  fun J => A.dt (S J) - A.lp S J

/-- An integrating factor gives ordinary Ricci-flow data. -/
noncomputable def rescale (q r : R) (hqr : r*q = 1)
    (hq : ∀ i, A.d i q = 0) (hqt : A.dt q = -2*A.ρ*q) : RFData R n :=
  ricciFlowDataOfNormalized A.d A.dt A.g A.P A.ρ q r A.hd A.hdt
    A.hg A.hP A.hgP A.hPg A.hflow hqr hq hqt

variable (q r : R) (hqr : r*q = 1) (hq : ∀ i, A.d i q = 0) (hqt : A.dt q = -2*A.ρ*q)

lemma rescale_Γ : (A.rescale q r hqr hq hqt).Γ = A.Γ := by
  funext i j k
  exact christ_rescale A.d A.g A.P q r hqr hq _ _ _

lemma rescale_N (m : ℕ) : (A.rescale q r hqr hq hqt).N m = fun J => q*A.N m J :=
  nab_rescale A.d A.g A.P q r hqr hq m

lemma rescale_cv {k : ℕ} (S : Ten R n k) :
    (A.rescale q r hqr hq hqt).cv S = A.cv S := by
  simp only [RFData.cv, rescale_Γ]
  rfl

lemma rescale_lp {k : ℕ} (S : Ten R n k) :
    (A.rescale q r hqr hq hqt).lp S = fun J => r*A.lp S J :=
  lapT_rescale A.d A.g A.P q r hqr hq S

lemma rescale_lap0 (f : R) :
    (A.rescale q r hqr hq hqt).lap0 f = r*A.lap0 f :=
  lap_rescale A.d A.g A.P q r hqr hq f

/-- The heat operator of the rescaled tensor has the normalized zeroth-order
correction, and no scalar factor remains. -/
lemma rescale_heat_N (m : ℕ) (J : Fin (m+4) → Fin n) :
    (A.rescale q r hqr hq hqt).heat ((A.rescale q r hqr hq hqt).N m) J =
      A.heat (A.N m) J - 2*A.ρ*A.N m J := by
  rw [RFData.heat, rescale_N, rescale_lp]
  change r*A.dt (q*A.N m J) - r*A.lp (fun J => q*A.N m J) J = _
  have hlp : A.lp (fun J => q*A.N m J) = fun J => q*A.lp (A.N m) J :=
    lapT_const_mul A.d A.Γ A.P q hq _
  rw [hlp, Derivation.leibniz, smul_eq_mul, smul_eq_mul, hqt]
  change _ = (A.dt (A.N m J) - A.lp (A.N m) J) - 2*A.ρ*A.N m J
  calc _ = (r*q)*(A.dt (A.N m J) - A.lp (A.N m) J - 2*A.ρ*A.N m J) := by ring
    _ = _ := by rw [hqr, one_mul]

include hqr in
lemma eval_inverse (ev : R →ₐ[ℝ] ℝ) (hqev : ev q = 1) : ev r = 1 := by
  have h := congrArg ev hqr
  simpa only [map_mul, map_one, hqev, mul_one] using h

include hqr hq hqt in
/-- Centering the integrating factor at the evaluation point transfers the
ordinary Ricci-flow heat estimate without any time-dependent constants. -/
theorem heat_bound (m : ℕ) :
    ∃ C : ℝ → ℝ, ∀ (ev : R →ₐ[ℝ] ℝ) (B : ℝ) (Nb : ℕ → ℝ),
      ev q = 1 → 0 ≤ B → (∀ i j, |ev (A.P i j)| ≤ B) →
      (∀ j, 0 ≤ Nb j) → (∀ j ≤ m, ∀ J, |ev (A.N j J)| ≤ Nb j) →
      ∀ J, |ev (A.heat (A.N m) J - 2*A.ρ*A.N m J)| ≤
        C B * ∑ i ∈ Finset.range (m+1), Nb i*Nb (m-i) := by
  obtain ⟨C, hC⟩ := heat_N_bound n m
  refine ⟨C, fun ev B Nb heq hB hP hNb hN J => ?_⟩
  have her : ev r = 1 := eval_inverse q r hqr ev heq
  have hN' : ∀ j ≤ m, ∀ J, |ev ((A.rescale q r hqr hq hqt).N j J)| ≤ Nb j := by
    intro j hj J
    rw [A.rescale_N]
    simpa only [map_mul, heq, one_mul] using hN j hj J
  have hP' : ∀ i j, |ev ((A.rescale q r hqr hq hqt).P i j)| ≤ B := by
    intro i j
    change |ev (r*A.P i j)| ≤ B
    simpa only [map_mul, her, one_mul] using hP i j
  have hb := hC R (A.rescale q r hqr hq hqt) ev B Nb hB hP' hNb hN' J
  rwa [A.rescale_heat_N] at hb

end NormalizedRFData
end Submission.Obl.SphereFlow__NearRound__uniform_metric_jet_bounds
