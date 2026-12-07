import Submission.Obl.RankCyclicSegment.Interfaces
import Submission.Obl.RankCyclicSegment.RowWords

namespace Submission.Obl.RankCyclicSegment

theorem exterior_coeff_empty {n : ℕ} (A : Finset (Fin n))
    (w : List (Fin n × Bool)) (h : ∀ d ∈ w, d.1 ∈ A) :
    exterior A w = [] := by
  apply List.filter_eq_nil_iff.mpr
  intro d hd
  simp [h d hd]

theorem blocks_exterior_length {n : ℕ} (A : Finset (Fin n))
    (B : List ((Fin n × Bool) × List (Fin n × Bool)))
    (h : ∀ e ∈ B, e.1.1 ∉ A ∧ ∀ d ∈ e.2, d.1 ∈ A) :
    (exterior A (blockWord B)).length = B.length := by
  induction B with
  | nil => rfl
  | cons e B ih =>
    have he := h e (by simp)
    have ht : ∀ a ∈ B, a.1.1 ∉ A ∧ ∀ d ∈ a.2, d.1 ∈ A := by
      intro a ha
      exact h a (by simp [ha])
    have hw : blockWord (e :: B) = [e.1] ++ e.2 ++ blockWord B := by
      simp [blockWord]
    rw [hw, exterior_append, exterior_append,
      exterior_coeff_empty A e.2 he.2]
    have hsingle : exterior A [e.1] = [e.1] := by simp [exterior, he.1]
    simp only [hsingle, List.length_append, List.length_cons, List.length_nil,
      List.length_nil, List.length_cons, Nat.add_zero, ih ht]
    omega

theorem ports_exterior_length {n N d : ℕ}
    (A : Finset (Fin n)) (ports : Option (Fin N) → List (Fin d))
    (letter : Fin d → Fin n × Bool) (gap : Fin d → List (Fin n × Bool))
    (hp : properGaps A letter gap) (v : Option (Fin N)) :
    (exterior A (portWord ports letter gap v)).length = (ports v).length := by
  have he : portWord ports letter gap v =
      blockWord ((ports v).map (fun i => (letter i, gap i))) := by
    simp [portWord, blockWord, List.flatMap_def, List.map_map, Function.comp_def]
  rw [he, blocks_exterior_length]
  · simp
  · intro e he
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp he
    exact hp i

theorem inner_degree_large {n N d : ℕ}
    (c : Fin n → Fin 100 → Fin n) (A : Finset (Fin n))
    (W : List (Fin n × Bool)) (r : Fin N → Fin n) (s : Fin N → Bool)
    (shift : Option (Fin N) → ℕ) (src : Fin d → Option (Fin N))
    (ports : Option (Fin N) → List (Fin d))
    (letter : Fin d → Fin n × Bool) (gap : Fin d → List (Fin n × Bool))
    (ρ : Equiv.Perm (Fin d))
    (hr : portRealize c A W r s shift src ports letter gap ρ)
    (hl : rowLarge c A) (v : Fin N) :
    91 ≤ (ports (some v)).length := by
  have hm := hr.2.2.1 v
  have hrow := hr.2.2.2.2 v
  have hi := (hl (r v) hm).1
  have hcount := exterior_orientedRow_length c A (r v) hi (s v) (shift (some v))
  have heq : portWord ports letter gap (some v) =
      orientedRow c (r v) (s v) (shift (some v)) := hrow
  rw [← heq, ports_exterior_length A ports letter gap hr.2.1] at hcount
  rw [hcount]
  exact (hl (r v) hm).2

/-- The five interfaces compose to the frozen word theorem. -/
theorem compose (fill : Filling) (reduce : Reduction) (count : FaceCount)
    (matchBigons : BigonMatching) (cut : CutExtraction) :
    ∀ (n : ℕ) (c : Fin n → Fin 100 → Fin n) (A : Finset (Fin n))
      (x : Fin n → PresentedGroup (Set.range (fun v : Fin n =>
        (List.ofFn (fun i : Fin 100 => FreeGroup.of (c v i))).prod))),
      x = (PresentedGroup.of : Fin n → PresentedGroup (Set.range (fun v : Fin n =>
        (List.ofFn (fun i : Fin 100 => FreeGroup.of (c v i))).prod))) →
      ((∀ t : Fin n, ¬ (Finset.univ.image (c t)) ⊆ A →
          Function.Injective (c t) ∧ 91 ≤ ((Finset.univ.image (c t)) \ A).card) ∧
        (∀ t u : Fin n, t ≠ u → ¬ (Finset.univ.image (c t)) ⊆ A →
          ¬ (Finset.univ.image (c u)) ⊆ A →
          ((Finset.univ.image (c t)) ∩ (Finset.univ.image (c u))).card ≤ 1)) →
      ∀ P tail : List (Fin n × Bool),
        wordEval x (P ++ tail) = 1 → cyclicReduced x A (P ++ tail) →
        0 < ((P ++ tail).filter (fun d => decide (d.1 ∉ A))).length →
        (tail.filter (fun d => decide (d.1 ∉ A))).length ≤ 1 → shortSegment x A P := by
  intro n c A x hx hrows P tail hnull hred hpos htail
  classical
  obtain ⟨L, instL, y, hlift, N, d, E, r, s, shift, src, ports, letter, gap,
      ρ, α, φ, hmin, hreal, hpair, hsphere, hfaces⟩ :=
    fill n c A x hx (P ++ tail) hnull hpos
  have hinj : rowInjective c A := fun t ht => (hrows.1 t ht).1
  obtain ⟨hconnected, hsimple, hmono, heuler⟩ :=
    reduce n c A _ L inferInstance instL x y (P ++ tail)
      N d E r s shift src ports letter gap ρ α φ
      hinj hrows.2 hred hlift hmin hreal hpair hsphere hfaces
  have hcard : Fintype.card (Fin d) = 2 * E := by
    simpa only [Fintype.card_fin] using hsphere.2.1
  have hc : curvatureFin src φ :=
    count (Fin d) inferInstance inferInstance N src φ E hcard heuler hmono
  have hlarge : ∀ v : Fin N, 7 ≤ (ports (some v)).length := by
    intro v
    have := inner_degree_large c A (P ++ tail) r s shift src ports letter gap ρ
      hreal hrows.1 v
    omega
  have hm := matchBigons n _ inferInstance x A N d src ports letter gap ρ α φ
    hreal.1 hreal.2.1 hpair hsphere.1 hfaces hconnected hsimple hmono hlarge hc
  have hrel : ∀ t, wordEval x (positiveRowWord c t) = 1 := by
    subst x
    intro t
    exact value_rowWord c t
  exact cut n c A _ inferInstance x P tail N d r s shift src ports letter gap ρ
    hrel hrows.1 hreal hm htail

end Submission.Obl.RankCyclicSegment
