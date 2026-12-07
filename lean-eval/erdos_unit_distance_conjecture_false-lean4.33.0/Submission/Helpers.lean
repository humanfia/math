import ChallengeDeps

namespace Submission.Helpers

open LeanEval.Combinatorics

open scoped Classical

/-- The simple graph on `P` whose edges are its unit-distance pairs. -/
noncomputable def unitDistanceGraph
    (P : Finset (EuclideanSpace ℝ (Fin 2))) : SimpleGraph P where
  Adj x y := dist (x : EuclideanSpace ℝ (Fin 2)) y = 1
  symm := ⟨fun x y h => by simpa [dist_comm] using h⟩
  loopless := ⟨fun x h => (zero_ne_one : (0 : ℝ) ≠ 1) (by
    simpa only [dist_self] using h)⟩

private def subtypeProdEmbedding {X : Type*} (P : Finset X) : P × P ↪ X × X where
  toFun xy := (xy.1, xy.2)
  inj' _ _ h := by
    apply Prod.ext <;> apply Subtype.ext
    · exact congr_arg Prod.fst h
    · exact congr_arg Prod.snd h

/-- `unitDist` agrees with the edge count of the corresponding simple graph.

This discharges the factor of two in the challenge definition: the filtered
`offDiag` contains both orientations of every graph edge. -/
theorem unitDist_eq_card_edgeFinset
    (P : Finset (EuclideanSpace ℝ (Fin 2))) :
    unitDist P = (unitDistanceGraph P).edgeFinset.card := by
  classical
  let T : Finset (P × P) :=
    Finset.univ.filter fun xy =>
      dist (xy.1 : EuclideanSpace ℝ (Fin 2)) xy.2 = 1
  let S : Finset ((EuclideanSpace ℝ (Fin 2)) × (EuclideanSpace ℝ (Fin 2))) :=
    P.offDiag.filter fun xy => dist xy.1 xy.2 = 1
  have hmap : T.map (subtypeProdEmbedding P) = S := by
    ext xy
    simp only [T, S, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_offDiag]
    constructor
    · rintro ⟨xy', hdist, rfl⟩
      refine ⟨⟨xy'.1.property, xy'.2.property, ?_⟩, hdist⟩
      intro hxy
      change (xy'.1 : EuclideanSpace ℝ (Fin 2)) = xy'.2 at hxy
      rw [hxy, dist_self] at hdist
      exact (zero_ne_one : (0 : ℝ) ≠ 1) hdist
    · rintro ⟨⟨hx, hy, _⟩, hdist⟩
      exact ⟨(⟨xy.1, hx⟩, ⟨xy.2, hy⟩), hdist, rfl⟩
  have hcard : T.card = S.card := by
    rw [← hmap, Finset.card_map]
  have htwice : 2 * (unitDistanceGraph P).edgeFinset.card = S.card := by
    rw [SimpleGraph.two_mul_card_edgeFinset]
    rw [← hcard]
    apply congrArg Finset.card
    ext xy
    change
      (xy ∈ Finset.univ.filter fun xy : P × P =>
        dist (xy.1 : EuclideanSpace ℝ (Fin 2)) xy.2 = 1) ↔ _
    simp only [T, Finset.mem_filter, Finset.mem_univ, true_and]
  unfold unitDist
  change S.card / 2 = _
  rw [← htwice]
  omega

/-- The canonical real-linear isometry identifying the complex plane with the
two-dimensional Euclidean space used in the challenge statement. -/
noncomputable def complexPlaneEquiv :
    ℂ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) :=
  Complex.orthonormalBasisOneI.repr

/-- The complex-plane identification preserves distances. -/
@[simp]
theorem complexPlaneEquiv_dist (z w : ℂ) :
    dist (complexPlaneEquiv z) (complexPlaneEquiv w) = dist z w :=
  complexPlaneEquiv.dist_map z w

/-- The underlying embedding of `complexPlaneEquiv`, for use with
`Finset.map`. -/
noncomputable def complexPlaneEmbedding :
    ℂ ↪ EuclideanSpace ℝ (Fin 2) :=
  complexPlaneEquiv.toLinearEquiv.toEquiv.toEmbedding

@[simp]
theorem card_map_complexPlaneEmbedding (P : Finset ℂ) :
    (P.map complexPlaneEmbedding).card = P.card := by
  classical
  exact Finset.card_map complexPlaneEmbedding

private noncomputable def finsetMapSubtypeEmbedding {X Y : Type*}
    (e : X ↪ Y) (P : Finset X) : P ↪ (P.map e) where
  toFun x := ⟨e x, Finset.mem_map.mpr ⟨x, x.property, rfl⟩⟩
  inj' _x _y h := Subtype.ext (e.injective (congr_arg Subtype.val h))

/-- Any finite collection of directed unit-distance pairs in `P` gives this
lower bound for the unordered count `unitDist P`.  The witnesses already have
endpoints in the subtype `P`, so no separate endpoint-membership hypotheses
are needed. -/
theorem directedWitness_card_div_two_le_unitDist
    (P : Finset (EuclideanSpace ℝ (Fin 2))) (W : Finset (P × P))
    (hW : W ⊆ Finset.univ.filter fun xy ↦ (unitDistanceGraph P).Adj xy.1 xy.2) :
    (W.card : ℝ) / 2 ≤ (unitDist P : ℝ) := by
  have hcard : W.card ≤ 2 * (unitDistanceGraph P).edgeFinset.card := by
    rw [SimpleGraph.two_mul_card_edgeFinset]
    exact Finset.card_le_card hW
  have hcard' :
      (W.card : ℝ) ≤ 2 * ((unitDistanceGraph P).edgeFinset.card : ℝ) := by
    exact_mod_cast hcard
  rw [unitDist_eq_card_edgeFinset]
  linarith

/-- A complex directed-witness count can be transported verbatim to the exact
Euclidean-plane type appearing in the challenge. -/
theorem complex_directedWitness_card_div_two_le_unitDist
    (P : Finset ℂ) (W : Finset (P × P))
    (hW : ∀ xy ∈ W, dist (xy.1 : ℂ) (xy.2 : ℂ) = 1) :
    (W.card : ℝ) / 2 ≤ (unitDist (P.map complexPlaneEmbedding) : ℝ) := by
  classical
  let eP : P ↪ (P.map complexPlaneEmbedding) :=
    finsetMapSubtypeEmbedding complexPlaneEmbedding P
  let ePP : P × P ↪ (P.map complexPlaneEmbedding) ×
      (P.map complexPlaneEmbedding) := Function.Embedding.prodMap eP eP
  let W' := W.map ePP
  have hW' : W' ⊆ Finset.univ.filter fun xy ↦
      (unitDistanceGraph (P.map complexPlaneEmbedding)).Adj xy.1 xy.2 := by
    intro xy hxy
    simp only [W', Finset.mem_map] at hxy
    obtain ⟨zw, hzw, rfl⟩ := hxy
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    change dist (complexPlaneEquiv (zw.1 : ℂ)) (complexPlaneEquiv (zw.2 : ℂ)) = 1
    simpa using hW zw hzw
  have hbound := directedWitness_card_div_two_le_unitDist _ W' hW'
  simpa only [W', Finset.card_map] using hbound

/-- A finite supply of distinct primes in the congruence class `1 mod k`.
This generic helper is retained for independent use; the final tower route
uses the stronger Kummer--Dedekind complete-splitting construction. -/
theorem exists_primes_modEq_one_finset (k t : ℕ) (hk : k ≠ 0) :
    ∃ Q : Finset ℕ, Q.card = t ∧
      ∀ q ∈ Q, q.Prime ∧ q ≡ 1 [MOD k] := by
  obtain ⟨Q, hQ, hcard⟩ :=
    (Nat.infinite_setOfPred_prime_modEq_one hk).exists_subset_card_eq t
  refine ⟨Q, hcard, ?_⟩
  intro q hq
  exact hQ hq

/-- The elementary exponent-extraction step in the geometric construction.

`n ≤ exp (B f)` converts the exponential gain in `f` into a power gain in
`n`.  The extra hypothesis `2 ≤ exp (γ f / 4)` absorbs the factor `1 / 2`
from passing from directed to unordered pairs. -/
theorem rpow_gain_of_exponential_bounds
    {n u γ B f : ℝ}
    (hγ : 0 < γ) (hB : 0 < B) (hn : 0 < n)
    (hupper : n ≤ Real.exp (B * f))
    (habsorb : 2 ≤ Real.exp (γ * f / 4))
    (hlower : n * Real.exp (γ * f / 2) / 2 ≤ u) :
    n ^ (1 + γ / (4 * B)) ≤ u := by
  have hδ : 0 ≤ γ / (4 * B) := (div_pos hγ (mul_pos (by norm_num) hB)).le
  have hpow : n ^ (γ / (4 * B)) ≤ Real.exp (γ * f / 4) := by
    calc
      n ^ (γ / (4 * B)) ≤
          (Real.exp (B * f)) ^ (γ / (4 * B)) :=
        Real.rpow_le_rpow hn.le hupper hδ
      _ = Real.exp ((B * f) * (γ / (4 * B))) := (Real.exp_mul _ _).symm
      _ = Real.exp (γ * f / 4) := by
        congr 1
        field_simp
  have hhalf : Real.exp (γ * f / 4) ≤ Real.exp (γ * f / 2) / 2 := by
    rw [show γ * f / 2 = γ * f / 4 + γ * f / 4 by ring, Real.exp_add]
    nlinarith [Real.exp_pos (γ * f / 4)]
  calc
    n ^ (1 + γ / (4 * B)) = n * n ^ (γ / (4 * B)) := by
      rw [Real.rpow_add hn 1, Real.rpow_one]
    _ ≤ n * Real.exp (γ * f / 4) := by gcongr
    _ ≤ n * (Real.exp (γ * f / 2) / 2) := by gcongr
    _ = n * Real.exp (γ * f / 2) / 2 := by ring
    _ ≤ u := hlower

/-- A formal interface between the arithmetic--geometric construction and the
exact challenge statement.  All choices of constants have already been made
when `hdata` is invoked; only the field/window parameter `f` and point set vary.
-/
theorem erdos_unit_distance_of_exponential_data
    {γ B : ℝ} (hγ : 0 < γ) (hB : 0 < B)
    (hdata : ∀ N : ℕ,
      ∃ (f : ℝ) (n : ℕ) (P : Finset (EuclideanSpace ℝ (Fin 2))),
        N ≤ n ∧ P.card = n ∧ 0 < n ∧
        (n : ℝ) ≤ Real.exp (B * f) ∧
        2 ≤ Real.exp (γ * f / 4) ∧
        (n : ℝ) * Real.exp (γ * f / 2) / 2 ≤ (unitDist P : ℝ)) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ N : ℕ, ∃ (n : ℕ) (P : Finset (EuclideanSpace ℝ (Fin 2))),
        N ≤ n ∧ P.card = n ∧ (n : ℝ) ^ (1 + δ) ≤ (unitDist P : ℝ) := by
  refine ⟨γ / (4 * B), div_pos hγ (mul_pos (by norm_num) hB), ?_⟩
  intro N
  obtain ⟨f, n, P, hN, hcard, hn, hupper, habsorb, hlower⟩ := hdata N
  refine ⟨n, P, hN, hcard, ?_⟩
  exact rpow_gain_of_exponential_bounds hγ hB (by exact_mod_cast hn) hupper habsorb hlower

/-- The final interface in the natural coordinates of the construction.

Here `P` is a finite complex point set and `W` is a finset of directed pairs
of points of `P`.  The hypotheses say that every witness is a unit pair, that
there are exponentially many witnesses per point, and that the point set has
at most exponential size.  The theorem performs all remaining transport,
factor-of-two, cardinal-cast, and `Real.rpow` work required by the challenge.
-/
theorem erdos_unit_distance_of_complex_witness_data
    {γ B : ℝ} (hγ : 0 < γ) (hB : 0 < B)
    (hdata : ∀ N : ℕ,
      ∃ (f : ℝ) (P : Finset ℂ) (W : Finset (P × P)),
        N ≤ P.card ∧ 0 < P.card ∧
        (P.card : ℝ) ≤ Real.exp (B * f) ∧
        2 ≤ Real.exp (γ * f / 4) ∧
        (P.card : ℝ) * Real.exp (γ * f / 2) ≤ (W.card : ℝ) ∧
        ∀ xy ∈ W, dist (xy.1 : ℂ) (xy.2 : ℂ) = 1) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ N : ℕ, ∃ (n : ℕ) (P : Finset (EuclideanSpace ℝ (Fin 2))),
        N ≤ n ∧ P.card = n ∧ (n : ℝ) ^ (1 + δ) ≤ (unitDist P : ℝ) := by
  apply erdos_unit_distance_of_exponential_data hγ hB
  intro N
  obtain ⟨f, P, W, hN, hPpos, hPupper, habsorb, hWcard, hWunit⟩ := hdata N
  refine ⟨f, P.card, P.map complexPlaneEmbedding, hN,
    card_map_complexPlaneEmbedding P, hPpos, hPupper, habsorb, ?_⟩
  calc
    (P.card : ℝ) * Real.exp (γ * f / 2) / 2 ≤ (W.card : ℝ) / 2 := by
      gcongr
    _ ≤ (unitDist (P.map complexPlaneEmbedding) : ℝ) :=
      complex_directedWitness_card_div_two_le_unitDist P W hWunit

end Submission.Helpers
