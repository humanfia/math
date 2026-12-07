import Mathlib

open Set Real EuclideanGeometry

private abbrev Putnam1978A6Plane := EuclideanSpace ℝ (Fin 2)

private lemma putnam_1978_a6_edgeSet_ncard_eq_edgeFinset_card {α : Type*} (G : SimpleGraph α)
    [Fintype G.edgeSet] : G.edgeSet.ncard = G.edgeFinset.card := by
  rw [Set.ncard_eq_toFinset_card']
  rfl

private lemma putnam_1978_a6_nat_sq_decomp (d : ℕ) :
    ((d : ℝ) ^ 2) = ((d * d - d : ℕ) : ℝ) + d := by
  have hd : d ≤ d * d := by
    cases d with
    | zero => simp
    | succ d =>
        nlinarith [Nat.succ_pos d]
  rw [Nat.cast_sub hd]
  norm_num [pow_two]

private lemma putnam_1978_a6_graph_bound {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hVpos : 0 < Fintype.card V)
    (hcommon : ∀ u v : V, u ≠ v → Fintype.card (G.commonNeighbors u v) ≤ 2) :
    (G.edgeFinset.card : ℝ) < 2 * (Fintype.card V : ℝ) ^ ((3 : ℝ) / 2) := by
  classical
  let N : ℕ := Fintype.card V
  let M : ℕ := G.edgeFinset.card
  let C : Finset (Σ _v : V, V × V) :=
    Finset.univ.sigma fun v => (G.neighborFinset v).offDiag
  have hCcard :
      C.card = ∑ v : V, (G.degree v * G.degree v - G.degree v) := by
    simp [C, Finset.offDiag_card, SimpleGraph.card_neighborFinset_eq_degree]
  have hmaps :
      (C : Set (Σ _v : V, V × V)).MapsTo (fun x => x.2)
        ((Finset.univ : Finset V).offDiag : Set (V × V)) := by
    intro x hx
    rcases Finset.mem_sigma.mp hx with ⟨-, hxpair⟩
    rcases Finset.mem_offDiag.mp hxpair with ⟨_, _, hne⟩
    exact Finset.mem_offDiag.mpr ⟨Finset.mem_univ _, Finset.mem_univ _, hne⟩
  have hfiber_le (p : V × V) (hp : p ∈ (Finset.univ : Finset V).offDiag) :
      ((C.filter fun x => x.2 = p).card ≤ 2) := by
    have hpne : p.1 ≠ p.2 := (Finset.mem_offDiag.mp hp).2.2
    let f :
        (C.filter fun x => x.2 = p) →
          (Finset.univ : Finset (G.commonNeighbors p.1 p.2)) := fun x =>
      ⟨⟨x.1.1, by
          have hxmem := (Finset.mem_filter.mp x.2).1
          have hxeq := (Finset.mem_filter.mp x.2).2
          rcases Finset.mem_sigma.mp hxmem with ⟨-, hxpair⟩
          rcases Finset.mem_offDiag.mp hxpair with ⟨hxleft, hxright, -⟩
          have hleft : G.Adj x.1.1 p.1 := by
            have : G.Adj x.1.1 x.1.2.1 := (G.mem_neighborFinset _ _).mp hxleft
            simpa [hxeq] using this
          have hright : G.Adj x.1.1 p.2 := by
            have : G.Adj x.1.1 x.1.2.2 := (G.mem_neighborFinset _ _).mp hxright
            simpa [hxeq] using this
          exact ⟨hleft.symm, hright.symm⟩⟩, Finset.mem_univ _⟩
    have hfinj : Function.Injective f := by
      intro x y hxy
      apply Subtype.ext
      apply Sigma.ext
      · exact congr_arg (fun z : (Finset.univ : Finset (G.commonNeighbors p.1 p.2)) => (z.1 : V)) hxy
      · simp only [heq_eq_eq]
        have hxeq := (Finset.mem_filter.mp x.2).2
        have hyeq := (Finset.mem_filter.mp y.2).2
        exact hxeq.trans hyeq.symm
    calc
      (C.filter fun x => x.2 = p).card
          ≤ (Finset.univ : Finset (G.commonNeighbors p.1 p.2)).card :=
        Finset.card_le_card_of_injective hfinj
      _ = Fintype.card (G.commonNeighbors p.1 p.2) := by simp
      _ ≤ 2 := hcommon p.1 p.2 hpne
  have hC_le : C.card ≤ 2 * (N * N) := by
    calc
      C.card =
          ∑ p ∈ (Finset.univ : Finset V).offDiag,
            (C.filter fun x => x.2 = p).card := by
        exact Finset.card_eq_sum_card_fiberwise hmaps
      _ ≤ ∑ _p ∈ (Finset.univ : Finset V).offDiag, 2 := by
        exact Finset.sum_le_sum fun p hp => hfiber_le p hp
      _ = ((Finset.univ : Finset V).offDiag.card) * 2 := by
        exact Finset.sum_const_nat fun _ _ => rfl
      _ ≤ 2 * (N * N) := by
        have hoff :
            ((Finset.univ : Finset V).offDiag.card) ≤ N * N := by
          rw [Finset.offDiag_card]
          dsimp [N]
          exact Nat.sub_le _ _
        nlinarith
  have hsum_degree_le : ∑ v : V, G.degree v ≤ N * N := by
    calc
      ∑ v : V, G.degree v ≤ ∑ _v : V, N := by
        exact Finset.sum_le_sum fun v _ => (G.degree_lt_card_verts v).le
      _ = N * N := by simp [N]
  have hsum_sq_decomp :
      ∑ v : V, (G.degree v : ℝ) ^ 2 =
        (C.card : ℝ) + ∑ v : V, (G.degree v : ℝ) := by
    rw [hCcard]
    simp_rw [putnam_1978_a6_nat_sq_decomp]
    rw [Finset.sum_add_distrib]
    norm_num
  have hsum_sq_le : ∑ v : V, (G.degree v : ℝ) ^ 2 ≤ 3 * (N : ℝ) ^ 2 := by
    have hC_le_real : (C.card : ℝ) ≤ 2 * (N : ℝ) ^ 2 := by
      have hC_le_real' : (C.card : ℝ) ≤ (2 * (N * N) : ℝ) := by
        exact_mod_cast hC_le
      simpa [pow_two, Nat.cast_mul, mul_assoc] using hC_le_real'
    have hsum_degree_le_real : (∑ v : V, (G.degree v : ℝ)) ≤ (N : ℝ) ^ 2 := by
      have hsum_degree_le_real' : (∑ v : V, (G.degree v : ℝ)) ≤ (N * N : ℝ) := by
        exact_mod_cast hsum_degree_le
      simpa [pow_two, Nat.cast_mul] using hsum_degree_le_real'
    rw [hsum_sq_decomp]
    nlinarith
  have hsum_degree :
      ∑ v : V, (G.degree v : ℝ) = 2 * (M : ℝ) := by
    exact_mod_cast G.sum_degrees_eq_twice_card_edges
  have hcauchy :
      (∑ v : V, (G.degree v : ℝ)) ^ 2 ≤
        (N : ℝ) * ∑ v : V, (G.degree v : ℝ) ^ 2 := by
    simpa [N] using
      (sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset V))
        (f := fun v : V => (G.degree v : ℝ)))
  have hfourM : (2 * (M : ℝ)) ^ 2 ≤ 3 * (N : ℝ) ^ 3 := by
    rw [← hsum_degree]
    calc
      (∑ v : V, (G.degree v : ℝ)) ^ 2
          ≤ (N : ℝ) * ∑ v : V, (G.degree v : ℝ) ^ 2 := hcauchy
      _ ≤ (N : ℝ) * (3 * (N : ℝ) ^ 2) := by
        gcongr
      _ = 3 * (N : ℝ) ^ 3 := by ring
  have hNpos : 0 < (N : ℝ) := by exact_mod_cast hVpos
  have hpow :
      ((N : ℝ) ^ ((3 : ℝ) / 2)) ^ 2 = (N : ℝ) ^ 3 := by
    rw [← Real.rpow_mul_natCast hNpos.le ((3 : ℝ) / 2) 2]
    norm_num [Real.rpow_natCast]
  have htarget_sq :
      (2 * (N : ℝ) ^ ((3 : ℝ) / 2)) ^ 2 = 4 * (N : ℝ) ^ 3 := by
    rw [mul_pow, hpow]
    ring
  have hsq_lt : (M : ℝ) ^ 2 < (2 * (N : ℝ) ^ ((3 : ℝ) / 2)) ^ 2 := by
    have hleft : (M : ℝ) ^ 2 ≤ (3 / 4 : ℝ) * (N : ℝ) ^ 3 := by
      nlinarith
    have hN3pos : 0 < (N : ℝ) ^ 3 := pow_pos hNpos _
    calc
      (M : ℝ) ^ 2 ≤ (3 / 4 : ℝ) * (N : ℝ) ^ 3 := hleft
      _ < 4 * (N : ℝ) ^ 3 := by nlinarith
      _ = (2 * (N : ℝ) ^ ((3 : ℝ) / 2)) ^ 2 := htarget_sq.symm
  simpa [M, N] using
    (sq_lt_sq₀ (by positivity : 0 ≤ (M : ℝ))
      (by positivity : 0 ≤ 2 * (N : ℝ) ^ ((3 : ℝ) / 2))).mp hsq_lt

private lemma putnam_1978_a6_unit_common_neighbors_le_two
    {S : Finset Putnam1978A6Plane}
    (G : SimpleGraph S)
    [DecidableRel G.Adj]
    (hG : ∀ P Q : S, G.Adj P Q ↔ dist (P : Putnam1978A6Plane) (Q : Putnam1978A6Plane) = 1)
    {A B : S} (hAB : A ≠ B) :
    Fintype.card (G.commonNeighbors A B) ≤ 2 := by
  classical
  by_contra hle
  have hgt : 2 < Fintype.card (G.commonNeighbors A B) := Nat.lt_of_not_ge hle
  rcases Fintype.two_lt_card_iff.mp hgt with ⟨X, Y, Z, hXY, hXZ, hYZ⟩
  have hABplane : (A : Putnam1978A6Plane) ≠ (B : Putnam1978A6Plane) := by
    intro h
    exact hAB (Subtype.ext h)
  have hXYplane : ((X : S) : Putnam1978A6Plane) ≠ ((Y : S) : Putnam1978A6Plane) := by
    intro h
    exact hXY (Subtype.ext (Subtype.ext h))
  have hdistA (T : G.commonNeighbors A B) :
      dist ((T : S) : Putnam1978A6Plane) (A : Putnam1978A6Plane) = 1 := by
    simpa [hG, dist_comm] using (hG A (T : S)).mp T.property.1
  have hdistB (T : G.commonNeighbors A B) :
      dist ((T : S) : Putnam1978A6Plane) (B : Putnam1978A6Plane) = 1 := by
    simpa [hG, dist_comm] using (hG B (T : S)).mp T.property.2
  have hzxy :
      ((Z : S) : Putnam1978A6Plane) = ((X : S) : Putnam1978A6Plane) ∨
        ((Z : S) : Putnam1978A6Plane) = ((Y : S) : Putnam1978A6Plane) :=
    EuclideanGeometry.eq_of_dist_eq_of_dist_eq_of_finrank_eq_two
      (V := Putnam1978A6Plane) (P := Putnam1978A6Plane)
      (hd := by simp) hABplane hXYplane (hdistA X) (hdistA Y) (hdistA Z)
      (hdistB X) (hdistB Y) (hdistB Z)
  rcases hzxy with hZX | hZY
  · exact hXZ ((Subtype.ext (Subtype.ext hZX)).symm)
  · exact hYZ ((Subtype.ext (Subtype.ext hZY)).symm)

/--
Given $n$ distinct points in the plane, prove that fewer than $2n^{3/2}$ pairs of these points are a distance of $1$ apart.
-/
theorem putnam_1978_a6
(S : Finset (EuclideanSpace ℝ (Fin 2)))
(n : ℕ)
(hn : n = S.card)
(npos : n > 0)
  : ({pair : Set (EuclideanSpace ℝ (Fin 2)) | ∃ P ∈ S, ∃ Q ∈ S, pair = {P, Q} ∧ dist P Q = 1}.ncard < 2 * (n : ℝ) ^ ((3 : ℝ) / 2)) :=
by
  classical
  let G : SimpleGraph S := {
    Adj := fun P Q => dist (P : Putnam1978A6Plane) (Q : Putnam1978A6Plane) = 1
    symm := by
      intro P Q h
      simpa [dist_comm] using h
    loopless := by
      intro P h
      simp at h
  }
  have hG : ∀ P Q : S, G.Adj P Q ↔ dist (P : Putnam1978A6Plane) (Q : Putnam1978A6Plane) = 1 := by
    intro P Q
    rfl
  let unitPairs : Set (Set Putnam1978A6Plane) :=
    {pair | ∃ P ∈ S, ∃ Q ∈ S, pair = {P, Q} ∧ dist P Q = 1}
  let edgePair : Sym2 S → Set Putnam1978A6Plane :=
    fun e => ((e.map fun P : S => (P : Putnam1978A6Plane)).toFinset : Set Putnam1978A6Plane)
  have hsubset : unitPairs ⊆ edgePair '' G.edgeSet := by
    intro pair hpair
    rcases hpair with ⟨P, hP, Q, hQ, rfl, hdist⟩
    let p : S := ⟨P, hP⟩
    let q : S := ⟨Q, hQ⟩
    have hpq : G.Adj p q := by
      simpa [G, p, q] using hdist
    refine ⟨s(p, q), (SimpleGraph.mem_edgeSet G).2 hpq, ?_⟩
    simp [edgePair, p, q, Sym2.toFinset_mk_eq]
  have hunit_le_edge : unitPairs.ncard ≤ G.edgeFinset.card := by
    calc
      unitPairs.ncard ≤ (edgePair '' G.edgeSet).ncard :=
        Set.ncard_le_ncard hsubset (by toFinite_tac)
      _ ≤ G.edgeSet.ncard := Set.ncard_image_le
      _ = G.edgeFinset.card := putnam_1978_a6_edgeSet_ncard_eq_edgeFinset_card G
  have hcommon : ∀ A B : S, A ≠ B → Fintype.card (G.commonNeighbors A B) ≤ 2 := by
    intro A B hAB
    exact putnam_1978_a6_unit_common_neighbors_le_two G hG hAB
  have hVpos : 0 < Fintype.card S := by
    simpa [Fintype.card_coe, hn] using npos
  have hgraph :
      (G.edgeFinset.card : ℝ) < 2 * (Fintype.card S : ℝ) ^ ((3 : ℝ) / 2) :=
    putnam_1978_a6_graph_bound G hVpos hcommon
  have hgraph_n :
      (G.edgeFinset.card : ℝ) < 2 * (n : ℝ) ^ ((3 : ℝ) / 2) := by
    simpa [Fintype.card_coe, hn] using hgraph
  exact lt_of_le_of_lt (by exact_mod_cast hunit_le_edge) hgraph_n
