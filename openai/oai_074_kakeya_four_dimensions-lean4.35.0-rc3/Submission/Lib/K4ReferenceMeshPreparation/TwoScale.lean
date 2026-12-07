/-
Adapted from: here:o107 (session x0735), original-reference cap and
two-scale record helpers in Submission/Obl/k4_finite_narrowness_path_improvement/.
Accepted history-floor and mesh-cover proofs are imported.
-/
import Submission.Lib.K4ReferenceMeshPreparation.ReferenceFloors

/-! Refine a deep original history by an intermediate stable graph.
The graph error is made small at the intermediate level; its base
Lipschitz term is controlled by the later history. -/

namespace Submission.Lib.K4ReferenceMeshPreparation

noncomputable section

open MeasureTheory Set MvPolynomial
open scoped ENNReal

/-- Two-scale graph localization and original history numerators produce
all native mesh caps after one common measurable restriction. Appending
the graph index costs only `J` copies of the original reference budget. -/
theorem native_caps_after_two_scale_graph_refinement
    {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    (N K C d S R L δ err lip diam : ℝ)
    (hN : 1 < N) (hK : 0 ≤ K) (hC : 1 ≤ C) (hL : 0 ≤ L)
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hlip : 0 ≤ lip)
    (hsmall : err+lip*diam ≤ L*N^(-R))
    (ν μ : Measure Ω) (hμ : μ ≤ ν) (π : Measure ℝ)
    (x : Ω → Fin 4 → ℝ) (hx : Measurable x) (P : MvPolynomial (Fin 4) ℝ)
    (velocity : Ω → ℝ)
    (H : ι → Set Ω) (hH : ∀ i, MeasurableSet (H i))
    (hdisj : Pairwise (fun i j => AEDisjoint ν (H i) (H j)))
    (w : ι → ℝ≥0∞) (hcover : ∀ᵐ p ∂μ, ∃ i, p ∈ H i)
    (J : ℕ) (graph : ι → Fin J → Set Ω)
    (hgraph : ∀ i j, MeasurableSet (graph i j))
    (hgraphdisj : ∀ i j j', j ≠ j' → Disjoint (graph i j) (graph i j'))
    (hgraphcover : ∀ i, ∀ᵐ p ∂μ, p ∈ H i → ∃ j, p ∈ graph i j)
    (base : ι → Ω → EuclideanSpace ℝ (Fin 3))
    (hbase : ∀ i p, p ∈ H i → ∀ p', p' ∈ H i →
      (∀ e : Fin 3, |x p e.castSucc-x p' e.castSucc| ≤ L*N^(-R)) ∧
        ‖base i p-base i p'‖ ≤ diam)
    (hosc : ∀ i j p, p ∈ graph i j → ∀ p', p' ∈ graph i j →
      |eval (x p) P-eval (x p') P| ≤ err+lip*‖base i p-base i p'‖)
    (hpure : ∀ r s, R⁻¹ ≤ r → r ≤ R → 0 ≤ s → s ≤ R →
      ∀ q, ν {p | nativeSignalCell N r s x P p = q} ≤ ENNReal.ofReal (K*N^(-3*r-d*s)))
    (hpalette : ∀ v, R⁻¹ ≤ v → v ≤ R → ∀ z : ℤ,
      π {t | ⌊t/N^(-v)⌋ = z} ≤ ENNReal.ofReal (K*N^(-S*v)))
    (hrecord : ∀ v, R⁻¹ ≤ v → v ≤ R → ∀ i z,
      μ (H i ∩ {p | ⌊velocity p/N^(-v)⌋ = z}) ≤
        ENNReal.ofReal C*w i*π {t | ⌊t/N^(-v)⌋ = z}) :
    ∃ G : Set Ω, MeasurableSet G ∧
      μ Gᶜ ≤ ENNReal.ofReal δ*(J : ℝ≥0∞)*∑ i, w i ∧
      NativeCellCaps N ((C/δ)*(Nat.ceil ((4*L+6)^4) : ℝ)*K) d S R
        (μ.restrict G) π x P velocity := by
  classical
  let record : ι × Fin J → Set Ω := fun a => H a.1 ∩ graph a.1 a.2
  have hrecordm (a : ι × Fin J) : MeasurableSet (record a) :=
    (hH a.1).inter (hgraph a.1 a.2)
  have hrecorddisj : Pairwise (fun a b => AEDisjoint ν (record a) (record b)) := by
    intro a b hab
    by_cases hi : a.1 = b.1
    · have hj : a.2 ≠ b.2 := fun hj => hab (Prod.ext hi hj)
      have hd : Disjoint (graph a.1 a.2) (graph b.1 b.2) := by
        simpa only [hi] using hgraphdisj b.1 a.2 b.2 hj
      exact hd.aedisjoint.mono inter_subset_right inter_subset_right
    · exact (hdisj hi).mono inter_subset_left inter_subset_left
  have hgc : ∀ᵐ p ∂μ, ∀ i, p ∈ H i → ∃ j, p ∈ graph i j :=
    ae_all_iff.mpr hgraphcover
  have hrc : ∀ᵐ p ∂μ, ∃ a, p ∈ record a := by
    filter_upwards [hcover,hgc] with p hp hg
    obtain ⟨i,hi⟩ := hp
    obtain ⟨j,hj⟩ := hg i hi
    exact ⟨(i,j),hi,hj⟩
  have hdiam : ∀ a p, p ∈ record a → ∀ p', p' ∈ record a →
      (∀ e : Fin 3, |x p e.castSucc-x p' e.castSucc| ≤ L*N^(-R)) ∧
        |eval (x p) P-eval (x p') P| ≤ L*N^(-R) := by
    intro a p hp p' hp'
    obtain ⟨hb,hd⟩ := hbase a.1 p hp.1 p' hp'.1
    refine ⟨hb,?_⟩
    exact (hosc a.1 a.2 p hp.2 p' hp'.2).trans
      ((add_le_add le_rfl (mul_le_mul_of_nonneg_left hd hlip)).trans hsmall)
  have hnum : ∀ v, R⁻¹ ≤ v → v ≤ R → ∀ a z,
      μ (record a ∩ {p | ⌊velocity p/N^(-v)⌋ = z}) ≤
        ENNReal.ofReal C*w a.1*π {t | ⌊t/N^(-v)⌋ = z} := by
    intro v hvl hvh a z
    exact (measure_mono (inter_subset_inter_left _ inter_subset_left)).trans
      (hrecord v hvl hvh a.1 z)
  obtain ⟨G,hG,hloss,hcap⟩ := native_caps_after_record_reference_pruning
    N K C d S R L δ hN hK hC hL hδ hδ1 ν μ hμ π x hx P velocity
    record hrecordm hrecorddisj (fun a => w a.1) hrc hdiam hpure hpalette hnum
  refine ⟨G,hG,?_,hcap⟩
  have hbudget : (∑ a : ι × Fin J, w a.1) = (J : ℝ≥0∞)*∑ i, w i := by
    simp only [Fintype.sum_prod_type,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
      nsmul_eq_mul,Finset.mul_sum]
  simpa only [hbudget,mul_assoc] using hloss

end

end Submission.Lib.K4ReferenceMeshPreparation
