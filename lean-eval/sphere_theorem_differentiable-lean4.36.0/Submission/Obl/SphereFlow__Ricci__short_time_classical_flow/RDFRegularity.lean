import Submission.Obl.SphereFlow__Ricci__short_time_classical_flow.RDF.Jet
import Submission.Obl.SphereFlow__ThreeD__positive_ricci_finite_lifetime.Germ

/-! Smoothness of the coordinate Ricci-DeTurck jet expression. -/

open Set
open scoped ContDiff

set_option maxHeartbeats 1000000

namespace Submission.Obl.SphereFlow__Ricci__short_time_classical_flow
namespace RDFRegularity

open Submission.Obl.SphereFlow__ThreeD__positive_ricci_finite_lifetime

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {U : Set X} {d : ℕ}

lemma inv_contDiffOn (H : X → Fin d → Fin d → ℝ)
    (hH : ∀ i j, ContDiffOn ℝ ∞ (fun x => H x i j) U)
    (hdet : ∀ x ∈ U, (Matrix.of (H x)).det ≠ 0) (i j : Fin d) :
    ContDiffOn ℝ ∞ (fun x => RDF.inv (H x) i j) U :=
  LocAlg.invMat_contDiffOn_of hH hdet i j

lemma chrK_contDiffOn (H1 : X → Fin d → Fin d → Fin d → ℝ)
    (hH1 : ∀ a i j, ContDiffOn ℝ ∞ (fun x => H1 x a i j) U) (i j k : Fin d) :
    ContDiffOn ℝ ∞ (fun x => RDF.chrK (H1 x) i j k) U := by
  unfold RDF.chrK
  fun_prop

lemma chr2_contDiffOn (H0 : X → Fin d → Fin d → ℝ)
    (H1 : X → Fin d → Fin d → Fin d → ℝ)
    (hH0 : ∀ i j, ContDiffOn ℝ ∞ (fun x => H0 x i j) U)
    (hH1 : ∀ a i j, ContDiffOn ℝ ∞ (fun x => H1 x a i j) U)
    (hdetH : ∀ x ∈ U, (Matrix.of (H0 x)).det ≠ 0) (k i j : Fin d) :
    ContDiffOn ℝ ∞ (fun x => RDF.chr2 (RDF.inv (H0 x)) (H1 x) k i j) U := by
  have hP := inv_contDiffOn H0 hH0 hdetH
  have hK := chrK_contDiffOn H1 hH1
  unfold RDF.chr2
  fun_prop

lemma deT_contDiffOn
    (H0 B0 : X → Fin d → Fin d → ℝ)
    (H1 B1 : X → Fin d → Fin d → Fin d → ℝ)
    (hH0 : ∀ i j, ContDiffOn ℝ ∞ (fun x => H0 x i j) U)
    (hB0 : ∀ i j, ContDiffOn ℝ ∞ (fun x => B0 x i j) U)
    (hH1 : ∀ a i j, ContDiffOn ℝ ∞ (fun x => H1 x a i j) U)
    (hB1 : ∀ a i j, ContDiffOn ℝ ∞ (fun x => B1 x a i j) U)
    (hdetH : ∀ x ∈ U, (Matrix.of (H0 x)).det ≠ 0)
    (hdetB : ∀ x ∈ U, (Matrix.of (B0 x)).det ≠ 0) (k : Fin d) :
    ContDiffOn ℝ ∞ (fun x => RDF.deT (RDF.inv (H0 x)) (H1 x)
      (RDF.inv (B0 x)) (B1 x) k) U := by
  have hPH := inv_contDiffOn H0 hH0 hdetH
  have hPB := inv_contDiffOn B0 hB0 hdetB
  unfold RDF.deT RDF.chr2 RDF.chrK
  fun_prop

/-- The full jet formula is smooth on any parameter domain where the metric
and background metric matrices are nonsingular. -/
lemma rdfJ_contDiffOn
    (H0 B0 : X → Fin d → Fin d → ℝ)
    (H1 B1 : X → Fin d → Fin d → Fin d → ℝ)
    (H2 B2 : X → Fin d → Fin d → Fin d → Fin d → ℝ)
    (hH0 : ∀ i j, ContDiffOn ℝ ∞ (fun x => H0 x i j) U)
    (hB0 : ∀ i j, ContDiffOn ℝ ∞ (fun x => B0 x i j) U)
    (hH1 : ∀ a i j, ContDiffOn ℝ ∞ (fun x => H1 x a i j) U)
    (hB1 : ∀ a i j, ContDiffOn ℝ ∞ (fun x => B1 x a i j) U)
    (hH2 : ∀ a b i j, ContDiffOn ℝ ∞ (fun x => H2 x a b i j) U)
    (hB2 : ∀ a b i j, ContDiffOn ℝ ∞ (fun x => B2 x a b i j) U)
    (hdetH : ∀ x ∈ U, (Matrix.of (H0 x)).det ≠ 0)
    (hdetB : ∀ x ∈ U, (Matrix.of (B0 x)).det ≠ 0) (i j : Fin d) :
    ContDiffOn ℝ ∞ (fun x => RDF.rdfJ (H0 x) (H1 x) (H2 x) (B0 x) (B1 x) (B2 x) i j) U := by
  have hPH := inv_contDiffOn H0 hH0 hdetH
  have hPB := inv_contDiffOn B0 hB0 hdetB
  unfold RDF.rdfJ RDF.ricJ RDF.riemJ RDF.lieJ RDF.deT RDF.ddeT
    RDF.dchr2 RDF.dinv RDF.chr2 RDF.chrK RDF.dchrK
  fun_prop

end RDFRegularity
end Submission.Obl.SphereFlow__Ricci__short_time_classical_flow
