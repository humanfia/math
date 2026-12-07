import Submission.Obl.RankBigonMatching.Interfaces
import Submission.Lib.PlanarCurvature

namespace Submission.Obl.RankBigonMatching

noncomputable section

lemma source_inv_pow {N d : ℕ} (q : Fin d → Option (Fin N))
    (ρ : Equiv.Perm (Fin d)) (hs : ∀ i, q (ρ i) = q i) (i : Fin d) (j : ℕ) :
    q ((ρ⁻¹ ^ j) i) = q i := by
  have hi : ∀ a, q (ρ⁻¹ a) = q a := by
    intro a
    simpa using (hs (ρ⁻¹ a)).symm
  induction j with
  | zero => rfl
  | succ j ih =>
    simpa only [pow_succ', Equiv.Perm.mul_apply] using (hi ((ρ⁻¹ ^ j) i)).trans ih

/-- The three local stages, together with accepted curvature arithmetic,
produce the frozen matching alternative. -/
theorem matching_of_children (cycle : CyclicRuns) (model : CornerModel)
    (readRuns : MatchReading) {n N d : ℕ} {G : Type} [Group G]
    (q : Fin d → Option (Fin N)) (p : Option (Fin N) → List (Fin d))
    (l : Fin d → Fin n × Bool) (h : Fin d → G) (ρ α φ : Equiv.Perm (Fin d))
    (hp : ports q p ρ) (hpair : pairing l α) (hφ : φ = α * ρ)
    (hfaces : faceEquations h φ) (hsimple : innerSimple q α)
    (hmono : ∀ i, φ i ≠ i) (hlarge : ∀ v : Fin N, 7 ≤ (p (some v)).length)
    (hcurv : (2 : ℝ) ≤ Finset.univ.sum (fun v : Fin N =>
      2 - Finset.univ.sum (fun i : Fin d =>
        if q i = some v then cornerWeight q φ i else 0))) :
    (∃ (v : Fin N) (a b : Fin d), fullMatch q p l h ρ v a b) ∨
      ∃ (v w : Fin N) (a b a₂ b₂ : Fin d) (k z : ℕ),
        v ≠ w ∧ longMatch q p l h ρ v a b k ∧ longMatch q p l h ρ w a₂ b₂ z ∧
          ∀ i j : ℕ, i < k → j < z → (ρ ^ i) a ≠ (ρ ^ j) a₂ := by
  classical
  obtain ⟨hs, hperiod, hvmodel⟩ := model N d q p ρ α φ hp hpair.1 hφ hsimple hlarge
  have hread := readRuns n N d G inferInstance q p l h ρ α φ
    hp hs hperiod hpair hφ hfaces hmono
  let cost : Fin N → ℝ := fun v => Finset.univ.sum (fun i : Fin d =>
    if q i = some v then cornerWeight q φ i else 0)
  let O : Fin d → Bool := fun i => decide (q (α i) = none)
  let B : Fin d → Bool := fun i => decide (φ (φ i) = i)
  have hw : flagWeight ρ O B = localWeight q ρ α φ := by
    funext i
    simp [flagWeight, localWeight, O, B]
  have hlocal (v : Fin N) (hv : cost v < 2) :
      (∀ i, q i = some v → φ (φ i) = i) ∨
        (1 ≤ cost v ∧ ∃ (b : Fin d) (k : ℕ), q b = some v ∧ 0 < k ∧
          k ≤ (p (some v)).length ∧ (p (some v)).length ≤ k + 3 ∧
          (∀ j : ℕ, j < k → q (α ((ρ⁻¹ ^ j) b)) = none) ∧
          ∀ j : ℕ, j + 1 < k →
            φ (φ ((ρ⁻¹ ^ (j + 1)) b)) = (ρ⁻¹ ^ (j + 1)) b) := by
    have hsum : cost v = ((p (some v)).map (flagWeight ρ O B)).sum := by
      rw [hw]
      exact (hvmodel v).2
    have hflags : ∀ i, i ∈ p (some v) → B i = true →
        O i = true ∧ O (ρ i) = true := by
      intro i hi hb
      have hq : q i = some v := (hp (some v)).2.2.2 i |>.mp hi
      have hbig : φ (φ i) = i := by simpa [B] using hb
      simpa [O] using (hvmodel v).1 i hq hbig
    have hc := cycle d (p (some v)) ρ O B (hp (some v)).1 (hlarge v)
      (hp (some v)).2.2.1 hflags (by rwa [← hsum])
    rcases hc with hall | ⟨hone, b, k, hb, hk, hki, hnear, ho, hbig⟩
    · left
      intro i hi
      have hmem : i ∈ p (some v) := ((hp (some v)).2.2.2 i).mpr hi
      simpa [B] using hall i hmem
    · right
      refine ⟨?_, b, k, ?_, hk, hki, hnear, ?_, ?_⟩
      · rwa [hsum]
      · exact ((hp (some v)).2.2.2 b).mp hb
      · simpa [O] using ho
      · simpa [B] using hbig
  by_cases hf : ∃ v : Fin N, ∀ i, q i = some v → φ (φ i) = i
  · obtain ⟨v, hv⟩ := hf
    obtain ⟨b, hb⟩ := List.length_pos_iff_exists_mem.mp (hp (some v)).2.1
    have hqb : q b = some v := ((hp (some v)).2.2.2 b).mp hb
    have hf' : ∀ i, q i = some v → q (α i) = none ∧ φ (φ i) = i := by
      intro i hi
      exact ⟨((hvmodel v).1 i hi (hv i hi)).1, hv i hi⟩
    exact Or.inl ⟨v, α b, b, (hread v b hqb).1 hf'⟩
  · have hlong (v : Fin N) (hv : cost v < 2) :
        1 ≤ cost v ∧ ∃ (b : Fin d) (k : ℕ), q b = some v ∧ 0 < k ∧
          k ≤ (p (some v)).length ∧ (p (some v)).length ≤ k + 3 ∧
          (∀ j : ℕ, j < k → q (α ((ρ⁻¹ ^ j) b)) = none) ∧
          ∀ j : ℕ, j + 1 < k →
            φ (φ ((ρ⁻¹ ^ (j + 1)) b)) = (ρ⁻¹ ^ (j + 1)) b := by
      exact (hlocal v hv).resolve_left (fun hall => hf ⟨v, hall⟩)
    obtain ⟨v, w, hvw, hv, hw⟩ :=
      Submission.Lib.PlanarCurvature.two_positive_vertices cost hcurv
        (fun v hv => (hlong v hv).1)
    obtain ⟨_, b, k, hqb, hk, hki, hnear, ho, hbig⟩ := hlong v hv
    obtain ⟨_, b₂, z, hqb₂, hz, hzi, hnear₂, ho₂, hbig₂⟩ := hlong w hw
    obtain ⟨hm, hcert⟩ := (hread v b hqb).2 k hk hki hnear ho hbig
    obtain ⟨hm₂, hcert₂⟩ := (hread w b₂ hqb₂).2 z hz hzi hnear₂ ho₂ hbig₂
    refine Or.inr ⟨v, w, α b, b, α b₂, b₂, k, z, hvw, hm, hm₂, ?_⟩
    intro i j hi hj he
    have halpha := congrArg α he
    rw [hcert i hi, hcert₂ j hj] at halpha
    have hqv : q ((ρ⁻¹ ^ i) b) = some v := (source_inv_pow q ρ hs b i).trans hqb
    have hqw : q ((ρ⁻¹ ^ j) b₂) = some w := (source_inv_pow q ρ hs b₂ j).trans hqb₂
    exact hvw (Option.some.inj (hqv.symm.trans ((congrArg q halpha).trans hqw)))

end

end Submission.Obl.RankBigonMatching
