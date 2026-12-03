import Submission.Obl.hs304_as_padic_orbit_injective.OrbitCarriers
import Submission.Obl.hs304_as_padic_orbit_injective.ChainDescent
import Submission.Obl.hs304_as_padic_orbit_injective.Reduction
import Submission.Obl.hs304_as_padic_orbit_injective.InvariantMetric

/-! Finite-group rational orbit injectivity from controlled chain transfers.
The proof averages vertices and edges, fills higher boundaries in small lift
clusters, and pairs the resulting transfer and carried homotopy with cochains. -/

namespace Submission.Obl.hs304_as_padic_orbit_injective

open Set Topology

noncomputable section

theorem finite_orbit_injective_isometric (G : Type*) [AddGroup G] [Fintype G]
    (E : Type*) [MetricSpace E] [CompactSpace E] [AddAction G E] [IsIsometricVAdd G E]
    (n : ℕ) (c : (Fin (n + 1) → Quotient (AddAction.orbitRel G E)) → ℚ)
    (hc : IsCocycle n c) (he : LocallyExactAlong n (Quotient.mk'' : E → _) c) :
    LocallyExactAlong n id c := by
  classical
  obtain ⟨u, hu⟩ := he
  choose U hU hxU hu using hu
  obtain ⟨δ, hδ, hcover⟩ := lebesgue_number_lemma_of_metric
    (s := (Set.univ : Set E)) isCompact_univ hU
    (fun x _ => Set.mem_iUnion.mpr ⟨x, hxU x⟩)
  let B : ℕ := Fintype.card G * (n + 1)
  let ε : ℝ := δ / (B + 1)
  have hden : (0 : ℝ) < B + 1 := by positivity
  have hε : 0 < ε := div_pos hδ hden
  have hbound : (B : ℝ) * ε < δ := by
    have heq : ((B : ℝ) + 1) * ε = δ := by
      dsimp [ε]
      rw [mul_div_cancel₀ _ (ne_of_gt hden)]
    nlinarith
  let D := finiteOrbitCarrier G (E := E) ε
  obtain ⟨T, hT⟩ := exists_controlledMap D (n + 1)
  let q : E → Quotient (AddAction.orbitRel G E) := Quotient.mk''
  let F := (pushChain q).comp T
  have hF0 : F (simplex []) = simplex [] := by
    change pushChain q (T (simplex [])) = simplex []
    rw [hT.1, pushChain_simplex, List.map_nil]
  have hFs (v : List (Quotient (AddAction.orbitRel G E)))
      (hv : smallOrbitTuple G ε v) (hlen : v.length ≤ n + 1) :
      F (simplex v) ∈ vertexChains v v.length := by
    exact orbitCarrier_project G (hT.2.1 v hv hlen)
  have hFd (v : List (Quotient (AddAction.orbitRel G E)))
      (hv : smallOrbitTuple G ε v) (hlen : v.length ≤ n + 1) :
      boundary (F (simplex v)) = F (boundary (simplex v)) := by
    cases v with
    | nil => simp only [hF0, boundary_simplex, boundaryOn, map_zero]
    | cons y v =>
      change boundary (pushChain q (T (simplex (y :: v)))) =
        pushChain q (T (boundary (simplex (y :: v))))
      rw [boundary_pushChain, hT.2.2 _ hv (by simp) hlen]
  obtain ⟨H, hH⟩ := exists_carriedHomotopy (smallOrbitTuple G ε)
    (smallOrbitTuple_sublist G) (n + 1) F hF0 hFs hFd
  apply locallyExact_of_chain_transfer n q c u T H
  intro y
  obtain ⟨W, hW, hyW, hcW⟩ := hc y
  obtain ⟨V, hV, hyV, hnear⟩ := smallOrbitNeighborhood G hε y
  refine ⟨W ∩ V, hW.inter hV, ⟨hyW, hyV⟩, fun v hv => ?_⟩
  have hsmall : smallOrbitTuple G ε (List.ofFn v) := by
    intro a ha b hb
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp ha
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hb
    exact hnear _ (hv i).2 _ (hv j).2
  have hlen : (List.ofFn v).length ≤ n + 1 := by simp
  have htmem : T (simplex (List.ofFn v)) ∈ orbitCarrier G ε (List.ofFn v) (n + 1) := by
    change T (simplex (List.ofFn v)) ∈ D.carrier (List.ofFn v) (n + 1)
    simpa only [List.length_ofFn] using hT.2.1 _ hsmall hlen
  have hhmem : H (simplex (List.ofFn v)) ∈ vertexChains (List.ofFn v) (n + 2) := by
    simpa only [List.length_ofFn] using (hH.2 _ hsmall hlen).1
  refine ⟨hT.2.2 _ hsmall (by simp) hlen, (hH.2 _ hsmall hlen).2, ?_, ?_⟩
  · intro s hs
    have hm := (mem_chainsWith _ _).mp htmem s hs
    refine ⟨hm.1, ?_⟩
    have hne : s ≠ [] := by intro heq; simp only [heq, List.length_nil] at hm; omega
    let z := s.head hne
    have hz : z ∈ s := List.head_mem hne
    obtain ⟨x, hx⟩ := hcover z (Set.mem_univ z)
    have hcard : Nat.card (tupleLifts G (List.ofFn v)) ≤ B := by
      simpa only [List.length_ofFn] using card_tupleLifts_le G (List.ofFn v)
    have hpts : ∀ w ∈ s, w ∈ U x := by
      intro w hw
      apply hx
      change dist w z < δ
      calc
        dist w z ≤ (Nat.card (tupleLifts G (List.ofFn v)) : ℝ) * ε :=
          SameCluster.dist_le hε.le (hm.2.2 w hw z hz)
        _ ≤ (B : ℝ) * ε :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) hε.le
        _ < δ := hbound
    have heq := hu x (tupleOfList s hm.1) (fun i => hpts _ (List.get_mem _ _))
    exact (sub_eq_zero.mp heq).symm
  · intro s hs
    have hm := (mem_chainsWith _ _).mp hhmem s hs
    refine ⟨hm.1, hcW (tupleOfList s hm.1) (fun i => ?_)⟩
    have himem := hm.2 _ (List.get_mem s (Fin.cast hm.1.symm i))
    obtain ⟨j, hj⟩ := List.mem_ofFn.mp himem
    change s.get (Fin.cast hm.1.symm i) ∈ W
    rw [← hj]
    exact (hv j).1

theorem finiteOrbitInjectivity : FiniteOrbitInjectivity := by
  intro G E _ _ _ _ _ _ _ n hn c hc he
  classical
  letI : Fintype G := Fintype.ofFinite G
  letI : TopologicalSpace G := ⊥
  letI : DiscreteTopology G := ⟨rfl⟩
  letI : ContinuousVAdd G E :=
    ⟨continuous_prod_of_discrete_left.mpr fun g => continuous_const_vadd g⟩
  letI : MetricSpace E := invariantMetric G E
  letI : IsIsometricVAdd G E := ⟨invariantMetric_isometry G E⟩
  exact finite_orbit_injective_isometric G E n c hc he

end

end Submission.Obl.hs304_as_padic_orbit_injective
