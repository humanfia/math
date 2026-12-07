import Mathlib

open Topology Filter Polynomial

private def segmentStep {d : ℕ} (A : Set (Fin d → ℝ)) : Set (Fin d → ℝ) :=
  ⋃ p ∈ A, ⋃ q ∈ A, segment ℝ p q

private lemma segmentStep_subset_convexHull {d : ℕ} (A : Set (Fin d → ℝ)) :
    segmentStep A ⊆ convexHull ℝ A := by
  intro x hx
  simp [segmentStep] at hx
  obtain ⟨p, hp, q, hq, hxseg⟩ := hx
  exact segment_subset_convexHull hp hq hxseg

private lemma subset_segmentStep {d : ℕ} (A : Set (Fin d → ℝ)) :
    A ⊆ segmentStep A := by
  intro x hx
  simp [segmentStep]
  exact ⟨x, hx, x, hx, left_mem_segment ℝ x x⟩

private lemma exists_four_points_cover {E : Type*} [DecidableEq E] {A : Set E}
    {t : Finset E} (a0 : E) (ha0 : a0 ∈ A) (htA : (t : Set E) ⊆ A)
    (ht : t.card ≤ 4) :
    ∃ a ∈ A, ∃ b ∈ A, ∃ c ∈ A, ∃ e ∈ A,
      (t : Set E) ⊆ ({a, b, c, e} : Set E) := by
  interval_cases hcard : t.card
  · refine ⟨a0, ha0, a0, ha0, a0, ha0, a0, ha0, ?_⟩
    rw [Finset.card_eq_zero.mp hcard]
    simp
  · obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp hcard
    have ha : a ∈ A := htA (by simp)
    refine ⟨a, ha, a, ha, a, ha, a, ha, ?_⟩
    simp
  · obtain ⟨a, b, _hab, rfl⟩ := Finset.card_eq_two.mp hcard
    have ha : a ∈ A := htA (by simp)
    have hb : b ∈ A := htA (by simp)
    refine ⟨a, ha, b, hb, a, ha, b, hb, ?_⟩
    intro x hx
    simpa using hx
  · obtain ⟨a, b, c, _hab, _hac, _hbc, rfl⟩ := Finset.card_eq_three.mp hcard
    have ha : a ∈ A := htA (by simp)
    have hb : b ∈ A := htA (by simp)
    have hc : c ∈ A := htA (by simp)
    refine ⟨a, ha, b, hb, c, hc, c, hc, ?_⟩
    intro x hx
    simpa using hx
  · obtain ⟨a, b, c, e, _hab, _hac, _hae, _hbc, _hbe, _hce, rfl⟩ :=
      Finset.card_eq_four.mp hcard
    have ha : a ∈ A := htA (by simp)
    have hb : b ∈ A := htA (by simp)
    have hc : c ∈ A := htA (by simp)
    have he : e ∈ A := htA (by simp)
    refine ⟨a, ha, b, hb, c, hc, e, he, ?_⟩
    intro x hx
    simpa using hx

private lemma convexHull_subset_segmentStep_segmentStep {d : ℕ} {A : Set (Fin d → ℝ)}
    (hdim : d ≤ 3) (hA : A.Nonempty) :
    convexHull ℝ A ⊆ segmentStep (segmentStep A) := by
  classical
  rcases hA with ⟨a0, ha0⟩
  intro x hx
  rw [convexHull_eq_union] at hx
  simp only [Set.mem_iUnion, exists_prop] at hx
  obtain ⟨t, htA, htind, hxt⟩ := hx
  have hcard0 := htind.card_le_finrank_succ
  have hcard1 :
      t.card ≤ Module.finrank ℝ
        (vectorSpan ℝ (Set.range ((↑) : t → (Fin d → ℝ)))) + 1 := by
    simpa using hcard0
  have hfin :
      Module.finrank ℝ (vectorSpan ℝ (Set.range ((↑) : t → (Fin d → ℝ)))) ≤ d := by
    calc
      Module.finrank ℝ (vectorSpan ℝ (Set.range ((↑) : t → (Fin d → ℝ)))) ≤
          Module.finrank ℝ (Fin d → ℝ) := Submodule.finrank_le _
      _ = d := Module.finrank_fin_fun ℝ
  have hcard : t.card ≤ 4 := by omega
  obtain ⟨a, ha, b, hb, c, hc, e, he, htcover⟩ :=
    exists_four_points_cover a0 ha0 htA hcard
  have hx4 : x ∈ convexHull ℝ ({a, b, c, e} : Set (Fin d → ℝ)) :=
    convexHull_mono htcover hxt
  rw [← convexJoin_segments (𝕜 := ℝ) a b c e] at hx4
  rw [mem_convexJoin] at hx4
  obtain ⟨p, hp, q, hq, hxseg⟩ := hx4
  have hpstep : p ∈ segmentStep A := by
    simp [segmentStep]
    exact ⟨a, ha, b, hb, hp⟩
  have hqstep : q ∈ segmentStep A := by
    simp [segmentStep]
    exact ⟨c, hc, e, he, hq⟩
  change x ∈ (⋃ p ∈ segmentStep A, ⋃ q ∈ segmentStep A, segment ℝ p q)
  simp only [Set.mem_iUnion]
  exact ⟨p, hpstep, q, hqstep, hxseg⟩

private lemma segmentStep_segmentStep_eq_convexHull {d : ℕ} {A : Set (Fin d → ℝ)}
    (hdim : d ≤ 3) (hA : A.Nonempty) :
    segmentStep (segmentStep A) = convexHull ℝ A := by
  apply Set.Subset.antisymm
  · calc
      segmentStep (segmentStep A) ⊆ convexHull ℝ (segmentStep A) :=
        segmentStep_subset_convexHull (segmentStep A)
      _ ⊆ convexHull ℝ (convexHull ℝ A) := convexHull_mono (segmentStep_subset_convexHull A)
      _ = convexHull ℝ A := by rw [(convex_convexHull ℝ A).convexHull_eq]
  · exact convexHull_subset_segmentStep_segmentStep hdim hA

private lemma segmentStep_three_eq_two {d : ℕ} {A : Set (Fin d → ℝ)}
    (hdim : d ≤ 3) (hA : A.Nonempty) :
    segmentStep (segmentStep (segmentStep A)) = segmentStep (segmentStep A) := by
  have hStepA : (segmentStep A).Nonempty := hA.mono (subset_segmentStep A)
  have hHullStep : convexHull ℝ (segmentStep A) = convexHull ℝ A := by
    apply Set.Subset.antisymm
    · exact convexHull_min (segmentStep_subset_convexHull A) (convex_convexHull ℝ A)
    · exact convexHull_mono (subset_segmentStep A)
  rw [segmentStep_segmentStep_eq_convexHull hdim hStepA,
    segmentStep_segmentStep_eq_convexHull hdim hA, hHullStep]

/--
Let $E$ be a Euclidean space of at most three dimensions. If $A$ is a nonempty subset of $E$, define $S(A)$ to be the set of all points that lie on closed segments joining pairs of points of $A$. For a given nonempty set $A_0$, define $A_n=S(A_{n-1})$ for $n=1,2,\dots$. Prove that $A_2=A_3=\cdots$. (A one-point set should be considered to be a special case of a closed segment.)
-/
theorem putnam_1963_b6
(d : ℕ)
(S : Set (Fin d → ℝ) → Set (Fin d → ℝ))
(hS : S = fun A : Set (Fin d → ℝ) => ⋃ p ∈ A, ⋃ q ∈ A, segment ℝ p q)
(A : ℕ → Set (Fin d → ℝ))
(ddim : 1 ≤ d ∧ d ≤ 3)
(hA0 : Nonempty (A 0))
(hAn : ∀ n ≥ 1, A n = S (A (n - 1)))
: ∀ n ≥ 2, A n = A (n + 1) :=
by
  classical
  rcases hA0 with ⟨a0⟩
  have hA0ne : (A 0).Nonempty := ⟨a0, a0.property⟩
  have hsucc (m : ℕ) : A (m + 1) = segmentStep (A m) := by
    have hm := hAn (m + 1) (by omega)
    rw [hS] at hm
    simpa [segmentStep] using hm
  have hA1 : A 1 = segmentStep (A 0) := by simpa using hsucc 0
  have hA2 : A 2 = segmentStep (segmentStep (A 0)) := by
    simpa [hA1] using hsucc 1
  have hA3 : A 3 = segmentStep (segmentStep (segmentStep (A 0))) := by
    simpa [hA2] using hsucc 2
  have h23 : A 2 = A 3 := by
    rw [hA2, hA3]
    exact (segmentStep_three_eq_two ddim.2 hA0ne).symm
  intro n hn
  exact Nat.le_induction h23 (fun m _hm ih => by
    calc
      A (m + 1) = segmentStep (A m) := hsucc m
      _ = segmentStep (A (m + 1)) := by rw [ih]
      _ = A ((m + 1) + 1) := (hsucc (m + 1)).symm) n hn
