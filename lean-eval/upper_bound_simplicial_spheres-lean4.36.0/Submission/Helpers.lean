import ChallengeDeps
import Submission.Arithmetic

open LeanEval.Combinatorics.UpperBoundSimplicialSpheresProblem
open BigOperators

namespace Submission.Helpers

noncomputable section

/-- A finite simplicial complex has only finitely many vertices. -/
lemma vertices_finite {d : ℕ} (X : FiniteSimplicialSphere d) :
    X.K.vertices.Finite := by
  rw [Geometry.SimplicialComplex.vertices_eq]
  exact X.finite_faces.biUnion fun s _ => s.finite_toSet

/-- Every vertex of a face is a vertex of the ambient simplicial complex. -/
lemma coe_face_subset_vertices {d : ℕ} (X : FiniteSimplicialSphere d)
    {s : Finset (E d)} (hs : s ∈ X.K.faces) :
    (s : Set (E d)) ⊆ X.K.vertices := by
  rw [Geometry.SimplicialComplex.vertices_eq]
  exact Set.subset_biUnion_of_mem hs

/-- The definition by singleton faces agrees with the cardinality of the
vertex set. -/
lemma faceCount_zero_eq_vertices_ncard {d : ℕ} (X : FiniteSimplicialSphere d) :
    faceCount X 0 = X.K.vertices.ncard := by
  rw [faceCount]
  symm
  apply Set.ncard_congr
      (s := X.K.vertices)
      (t := {s : Finset (E d) | s ∈ X.K.faces ∧ s.card = 0 + 1})
      (fun x _ => {x})
  · intro x hx
    exact ⟨hx, by simp⟩
  · intro x y _ _ hxy
    simpa using hxy
  · intro s hs
    obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp (by simpa using hs.2)
    exact ⟨x, hs.1, rfl⟩

/-- The `k`-faces inject into the `(k+1)`-subsets of the vertex set. -/
lemma faceCount_le_vertices_choose {d k : ℕ} (X : FiniteSimplicialSphere d) :
    faceCount X k ≤ X.K.vertices.ncard.choose (k + 1) := by
  let F : Set (Finset (E d)) :=
    {s : Finset (E d) | s ∈ X.K.faces ∧ s.card = k + 1}
  have hV : X.K.vertices.Finite := vertices_finite X
  let V : Finset (E d) := hV.toFinset
  have hsub : F ⊆ (V.powersetCard (k + 1) : Set (Finset (E d))) := by
    intro s hs
    change s ∈ X.K.faces ∧ s.card = k + 1 at hs
    change s ∈ V.powersetCard (k + 1)
    rw [Finset.mem_powersetCard]
    refine ⟨?_, hs.2⟩
    intro x hxs
    change x ∈ hV.toFinset
    rw [hV.mem_toFinset]
    exact coe_face_subset_vertices X hs.1 hxs
  calc
    faceCount X k = F.ncard := rfl
    _ ≤ (V.powersetCard (k + 1) : Set (Finset (E d))).ncard :=
      Set.ncard_le_ncard hsub (Finset.finite_toSet _)
    _ = V.card.choose (k + 1) := by simp
    _ = X.K.vertices.ncard.choose (k + 1) := by
      rw [Set.ncard_eq_toFinset_card X.K.vertices hV]

/-- Face counts are bounded by all subsets of the specified vertex count. -/
lemma faceCount_le_choose_of_faceCount_zero_eq {d n k : ℕ}
    (X : FiniteSimplicialSphere d) (hn : faceCount X 0 = n) :
    faceCount X k ≤ n.choose (k + 1) := by
  calc
    faceCount X k ≤ X.K.vertices.ncard.choose (k + 1) :=
      faceCount_le_vertices_choose X
    _ = n.choose (k + 1) := by rw [← hn, faceCount_zero_eq_vertices_ncard]

/-- The zeroth summand alone bounds the cyclic face count when the supplied
vertex parameter is no larger than the ambient dimension. -/
lemma choose_le_cyclicPolytopeFaceCount_of_le {n d k : ℕ} (hnd : n ≤ d) :
    n.choose (k + 1) ≤ cyclicPolytopeFaceCount n d k := by
  calc
    n.choose (k + 1) ≤ d.choose (k + 1) :=
      Nat.choose_le_choose (k + 1) hnd
    _ = d.choose (k + 1) * cyclicH n d 0 := by simp [cyclicH]
    _ ≤ cyclicPolytopeFaceCount n d k := by
      rw [cyclicPolytopeFaceCount]
      simpa using
        (Finset.single_le_sum
          (s := Finset.range (k + 2))
          (f := fun j =>
            Nat.choose (d - j) (k + 1 - j) * cyclicH n d j)
          (a := 0) (fun _ _ => Nat.zero_le _)
          (Finset.mem_range.mpr (by omega)))

/-- At the simplex boundary's vertex count, the cyclic formula counts all
subsets of the requested size. -/
lemma cyclicPolytopeFaceCount_eq_choose_of_eq_succ {n d k : ℕ}
    (hn : n = d + 1) (hk : k < d) :
    cyclicPolytopeFaceCount n d k = n.choose (k + 1) := by
  subst n
  let r := k + 1
  have hrd : r ≤ d := by
    dsimp [r]
    omega
  calc
    cyclicPolytopeFaceCount (d + 1) d k =
        ∑ j ∈ Finset.range (r + 1),
          (d - r + 1).multichoose (r - j) := by
      rw [cyclicPolytopeFaceCount]
      apply Finset.sum_congr
      · simp [r]
      intro j hj
      have hjr : j ≤ r := by
        rw [Finset.mem_range] at hj
        omega
      have hcyclic : cyclicH (d + 1) d j = 1 := by
        simp [cyclicH]
      rw [hcyclic, mul_one, Nat.multichoose_eq]
      congr 1
      omega
    _ = ∑ i ∈ Finset.range (r + 1),
          (d - r + 1).multichoose i := by
      simpa using
        (Finset.sum_range_reflect
          (fun i => (d - r + 1).multichoose i) (r + 1))
    _ = (r + (d - r + 1)).choose (d - r + 1) := by
      exact Nat.sum_range_multichoose r (d - r + 1)
    _ = (d + 1).choose r := by
      have hsum : r + (d - r + 1) = d + 1 := by omega
      rw [hsum]
      exact Nat.choose_symm_of_eq_add (by omega)
    _ = (d + 1).choose (k + 1) := by simp [r]

/-- The all-subsets bound proves every face degree at or below the simplex
boundary's vertex count. -/
lemma faceCount_le_cyclicPolytopeFaceCount_of_vertices_le_succ {d n k : ℕ}
    (X : FiniteSimplicialSphere d) (hn : faceCount X 0 = n)
    (hnd : n ≤ d + 1) (hk : k < d) :
    faceCount X k ≤ cyclicPolytopeFaceCount n d k := by
  by_cases hnle : n ≤ d
  · exact (faceCount_le_choose_of_faceCount_zero_eq X hn).trans
      (choose_le_cyclicPolytopeFaceCount_of_le hnle)
  have hne : n = d + 1 := by omega
  rw [cyclicPolytopeFaceCount_eq_choose_of_eq_succ hne hk]
  exact faceCount_le_choose_of_faceCount_zero_eq X hn

/-- In the neighborly range the closed cyclic-polytope formula is simply the
number of all subsets of the appropriate size. -/
lemma cyclicPolytopeFaceCount_eq_choose_of_neighborly {n d k : ℕ}
    (hdn : d < n) (hk : 2 * (k + 1) ≤ d) :
    cyclicPolytopeFaceCount n d k = n.choose (k + 1) := by
  let r := k + 1
  let q := n - d - 1
  calc
    cyclicPolytopeFaceCount n d k =
        ∑ j ∈ Finset.range (r + 1),
          (q + 1).multichoose j * (d - r + 1).multichoose (r - j) := by
      rw [cyclicPolytopeFaceCount]
      apply Finset.sum_congr
      · simp [r]
      intro j hj
      have hjr : j ≤ r := by
        rw [Finset.mem_range] at hj
        omega
      have hjd : j ≤ d - j := by
        omega
      have hmin : min j (d - j) = j := min_eq_left hjd
      have hleft :
          (d - r + 1).multichoose (r - j) =
            (d - j).choose (r - j) := by
        rw [Nat.multichoose_eq]
        congr 1
        omega
      have hright :
          (q + 1).multichoose j = cyclicH n d j := by
        rw [Nat.multichoose_eq, cyclicH, hmin]
        congr 1
        dsimp [q]
        omega
      rw [← hleft, ← hright, mul_comm]
    _ = ((q + 1) + (d - r + 1)).multichoose r :=
      Arithmetic.sum_range_multichoose_mul _ _ _
    _ = n.choose (k + 1) := by
      rw [Nat.multichoose_eq]
      congr 1
      · dsimp [q, r]
        omega

/-- The elementary subset bound proves the upper-bound theorem throughout
the neighborly range. -/
lemma faceCount_le_cyclicPolytopeFaceCount_of_neighborly {d n k : ℕ}
    (X : FiniteSimplicialSphere d) (hn : faceCount X 0 = n)
    (hk : 2 * (k + 1) ≤ d) :
    faceCount X k ≤ cyclicPolytopeFaceCount n d k := by
  by_cases hnd : n ≤ d
  · exact (faceCount_le_choose_of_faceCount_zero_eq X hn).trans
      (choose_le_cyclicPolytopeFaceCount_of_le hnd)
  · rw [cyclicPolytopeFaceCount_eq_choose_of_neighborly (Nat.lt_of_not_ge hnd) hk]
    exact faceCount_le_choose_of_faceCount_zero_eq X hn

/-- A geometric zero-sphere has at most two vertices.  Only the underlying
equivalence of the supplied homeomorphism is needed for this cardinal bound. -/
lemma vertices_ncard_le_two_of_dim_one (X : FiniteSimplicialSphere 1) :
    X.K.vertices.ncard ≤ 2 := by
  classical
  let e := Classical.choice X.sphere_homeomorph
  let f : E 1 → ℝ := fun x =>
    if hx : x ∈ X.K.vertices then
      (e ⟨x, Geometry.SimplicialComplex.vertices_subset_space hx⟩ : E 1) 0
    else 0
  have hf :
      ∀ x ∈ X.K.vertices, f x ∈ ({(1 : ℝ), -1} : Set ℝ) := by
    intro x hx
    let y : E 1 :=
      e ⟨x, Geometry.SimplicialComplex.vertices_subset_space hx⟩
    have hy : y ∈ Metric.sphere (0 : E 1) 1 := by
      dsimp [y]
      exact
        (e ⟨x, Geometry.SimplicialComplex.vertices_subset_space hx⟩).property
    rw [EuclideanSpace.sphere_zero_eq 1 zero_le_one] at hy
    have hsq :
        y 0 ^ 2 = 1 := by
      simpa using hy
    change (if hx' : x ∈ X.K.vertices then
      (e ⟨x, Geometry.SimplicialComplex.vertices_subset_space hx'⟩ : E 1) 0
      else 0) ∈ ({(1 : ℝ), -1} : Set ℝ)
    rw [dif_pos hx]
    change y 0 ∈ ({(1 : ℝ), -1} : Set ℝ)
    simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using sq_eq_one_iff.mp hsq
  have hf_inj : Set.InjOn f X.K.vertices := by
    intro x hx y hy hxy
    have hcoord :
        (e ⟨x, Geometry.SimplicialComplex.vertices_subset_space hx⟩ : E 1) 0 =
          (e ⟨y, Geometry.SimplicialComplex.vertices_subset_space hy⟩ : E 1) 0 := by
      simpa only [f, dif_pos hx, dif_pos hy] using hxy
    have hvalue :
        (e ⟨x, Geometry.SimplicialComplex.vertices_subset_space hx⟩ : E 1) =
          (e ⟨y, Geometry.SimplicialComplex.vertices_subset_space hy⟩ : E 1) := by
      ext i
      fin_cases i
      exact hcoord
    have htarget :
        e ⟨x, Geometry.SimplicialComplex.vertices_subset_space hx⟩ =
          e ⟨y, Geometry.SimplicialComplex.vertices_subset_space hy⟩ :=
      Subtype.ext hvalue
    exact congrArg Subtype.val (e.injective htarget)
  calc
    X.K.vertices.ncard ≤ ({(1 : ℝ), -1} : Set ℝ).ncard :=
      Set.ncard_le_ncard_of_injOn f hf hf_inj
        ((Set.finite_singleton (-1 : ℝ)).insert 1)
    _ = 2 := Set.ncard_pair (by norm_num)

/-- The upper-bound inequality for vertices. -/
lemma faceCount_zero_le_cyclicPolytopeFaceCount {d n : ℕ}
    (X : FiniteSimplicialSphere d) (hn : faceCount X 0 = n) (hd : 0 < d) :
    faceCount X 0 ≤ cyclicPolytopeFaceCount n d 0 := by
  cases d with
  | zero => omega
  | succ d =>
      cases d with
      | zero =>
          simpa [cyclicPolytopeFaceCount, cyclicH,
            Finset.sum_range_succ, faceCount_zero_eq_vertices_ncard] using
            vertices_ncard_le_two_of_dim_one X
      | succ d =>
          rw [hn]
          simp [cyclicPolytopeFaceCount, cyclicH,
            Finset.sum_range_succ]
          all_goals omega

end
end Submission.Helpers
