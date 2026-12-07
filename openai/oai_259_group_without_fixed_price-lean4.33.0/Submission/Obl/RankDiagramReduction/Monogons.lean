import Submission.Obl.RankDiagramReduction.Local

namespace Submission.Obl.RankDiagramReduction

variable {n N d : ℕ}

/-- A cyclic list can be based at any of its members. -/
theorem exists_rotate_start {D : Type*} {P : List D} {i : D} (hi : i ∈ P) :
    ∃ k Q, P.rotate k = i :: Q := by
  obtain ⟨P, Q, rfl⟩ := List.mem_iff_append.mp hi
  exact ⟨P.length, Q ++ P, by rw [List.rotate_append_length_eq]; rfl⟩

/-- Equivariance of the cyclic successor holds at every starting position. -/
theorem rotates_one_map {D : Type*} {P : List D} {ρ : D → D}
    (hr : P.rotate 1 = P.map ρ) (k : ℕ) :
    (P.rotate k).rotate 1 = (P.rotate k).map ρ := by
  rw [List.map_rotate, ← hr, List.rotate_rotate, List.rotate_rotate, Nat.add_comm]

/-- Consecutive distinct ports can be exposed together at a cyclic cut. -/
theorem exists_rotate_pair {D : Type*} {P : List D} {ρ : D → D}
    (hr : P.rotate 1 = P.map ρ)
    {i : D} (hi : i ∈ P) (hne : ρ i ≠ i) :
    ∃ k Q, P.rotate k = i :: ρ i :: Q := by
  obtain ⟨k, Q, hk⟩ := exists_rotate_start hi
  have hstep := rotates_one_map hr k
  rw [hk] at hstep
  cases Q with
  | nil =>
    have he : i = ρ i := by
      simpa only [List.rotate_singleton, List.map_singleton, List.cons.injEq, and_true] using hstep
    exact (hne he.symm).elim
  | cons j Q =>
    have hj : j = ρ i := by simpa using congrArg List.head? hstep
    exact ⟨k, Q, hj ▸ hk⟩

/-- Moving the port cut rotates the complete spelling by the prefix's length. -/
theorem portWord_rotate {D : Type*} (l : D → Fin n × Bool)
    (g : D → List (Fin n × Bool)) (P : List D) (k : ℕ) :
    portWord l g (P.rotate k) =
      (portWord l g P).rotate (portWord l g (P.take (k % P.length))).length := by
  have he : portWord l g P = portWord l g (P.take (k % P.length)) ++
      portWord l g (P.drop (k % P.length)) := by
    rw [← portWord_append, List.take_append_drop]
  rw [List.rotate_eq_drop_append_take_mod, portWord_append, he, List.rotate_append_length_eq]

/-- Every rotation of a cyclically reduced word is linearly reduced. -/
theorem reduced_rotate {G : Type*} [Group G] {x : Fin n → G}
    {A : Finset (Fin n)} {W : List (Fin n × Bool)}
    (hcyc : Submission.Obl.RankLinearSegment.Cyclic x A W) (k : ℕ) :
    Submission.Obl.RankLinearSegment.Reduced x A (W.rotate k) := by
  rw [List.rotate_eq_drop_append_take_mod]
  exact hcyc _ _ (List.take_append_drop _ W).symm

/-- Opposite labels make the edge involution fixed-point-free. -/
theorem alpha_ne_self {l : Fin d → Fin n × Bool} {α : Equiv.Perm (Fin d)}
    (hal : ∀ i, l (α i) = ((l i).1, !(l i).2)) (i : Fin d) : α i ≠ i := by
  intro he
  have hs := congrArg Prod.snd (hal i)
  rw [he] at hs
  cases hb : (l i).2 <;> simp [hb] at hs

/-- A monogon based at the outer disk contradicts cyclic coefficient reduction. -/
theorem no_outer_monogon {G : Type*} [Group G] {x : Fin n → G}
    {A : Finset (Fin n)} {W : List (Fin n × Bool)}
    {h : Option (Fin N) → ℕ}
    {q : Fin d → Option (Fin N)} {p : Option (Fin N) → List (Fin d)}
    {l : Fin d → Fin n × Bool} {g : Fin d → List (Fin n × Bool)}
    {ρ α φ : Equiv.Perm (Fin d)}
    (hp : PortCycles q p ρ)
    (hl : ∀ i, (l i).1 ∉ A ∧ ∀ u ∈ g i, u.1 ∈ A)
    (houter : portWord l g (p none) = W.rotate (h none))
    (halpha : ∀ i, α (α i) = i)
    (hal : ∀ i, l (α i) = ((l i).1, !(l i).2))
    (hφ : φ = α * ρ)
    (hface : ∀ i : Fin d,
      ((List.range (Function.minimalPeriod φ i)).map
        (fun j => Submission.Obl.RankLinearSegment.value x (g ((φ ^ j) i)))).prod = 1)
    (hcyc : Submission.Obl.RankLinearSegment.Cyclic x A W)
    {i : Fin d} (hi : q i = none) : φ i ≠ i := by
  intro hfixed
  have hnext : ρ i = α i := by
    have he := congrArg α hfixed
    simpa only [hφ, Equiv.Perm.mul_apply, halpha] using he
  have hn : ρ i ≠ i := by rw [hnext]; exact alpha_ne_self hal i
  obtain ⟨k, Q, hcut⟩ := exists_rotate_pair (hp none).2.2.1
    ((hp none).2.2.2 i |>.mpr hi) hn
  have hspell : portWord l g ((p none).rotate k) =
      W.rotate (h none + (portWord l g ((p none).take (k % (p none).length))).length) := by
    rw [portWord_rotate, houter, List.rotate_rotate]
  have hr := reduced_rotate hcyc
    (h none + (portWord l g ((p none).take (k % (p none).length))).length)
  have hv : Submission.Obl.RankLinearSegment.value x (g i) = 1 := by
    have hperiod : Function.minimalPeriod φ i = 1 :=
      Function.minimalPeriod_eq_one_iff_isFixedPt.mpr hfixed
    simpa only [hperiod, List.range_one, List.map_singleton, pow_zero,
      Equiv.Perm.one_apply, List.prod_singleton] using hface i
  apply hr [] (g i) (g (ρ i) ++ portWord l g Q) (l i).1 (l i).2 _
    (hl i).1 (hl i).2 hv
  rw [← hspell, hcut, portWord_cons, portWord_cons, hnext, hal]
  simp only [List.nil_append, List.append_assoc, Prod.eta]

/-- Face fixed points are excluded at every disk. -/
theorem no_monogons {G : Type*} [Group G] {x : Fin n → G}
    {A : Finset (Fin n)} {W : List (Fin n × Bool)}
    {c : Fin n → Fin 100 → Fin n} {r : Fin N → Fin n} {s : Fin N → Bool}
    {h : Option (Fin N) → ℕ}
    {q : Fin d → Option (Fin N)} {p : Option (Fin N) → List (Fin d)}
    {l : Fin d → Fin n × Bool} {g : Fin d → List (Fin n × Bool)}
    {ρ α φ : Equiv.Perm (Fin d)}
    (hp : PortCycles q p ρ)
    (hl : ∀ i, (l i).1 ∉ A ∧ ∀ u ∈ g i, u.1 ∈ A)
    (hrow : ∀ v, portWord l g (p (some v)) = (signedRow c (r v) (s v)).rotate (h (some v)))
    (houter : portWord l g (p none) = W.rotate (h none))
    (halpha : ∀ i, α (α i) = i)
    (hal : ∀ i, l (α i) = ((l i).1, !(l i).2))
    (hφ : φ = α * ρ)
    (hface : ∀ i : Fin d,
      ((List.range (Function.minimalPeriod φ i)).map
        (fun j => Submission.Obl.RankLinearSegment.value x (g ((φ ^ j) i)))).prod = 1)
    (hcyc : Submission.Obl.RankLinearSegment.Cyclic x A W) : ∀ i, φ i ≠ i := by
  intro i
  cases hi : q i with
  | none => exact no_outer_monogon hp hl houter halpha hal hφ hface hcyc hi
  | some v =>
    intro hfixed
    have hnext : ρ i = α i := by
      have he := congrArg α hfixed
      simpa only [hφ, Equiv.Perm.mul_apply, halpha] using he
    apply no_inner_loop hp hrow hal v i hi
    rw [← hnext, hp.source_rotate, hi]

end Submission.Obl.RankDiagramReduction
