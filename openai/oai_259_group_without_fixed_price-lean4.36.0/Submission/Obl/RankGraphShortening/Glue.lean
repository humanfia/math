import Submission.Obl.RankGraphShortening.Interface
import Mathlib.Tactic

set_option autoImplicit false

namespace Submission.Obl.RankGraphShortening

theorem exists_exterior {n : ℕ} (A : Finset (Fin n)) (h : A.card < n) :
    ∃ j : Fin n, j ∉ A := by
  classical
  by_contra he
  have hA : A = Finset.univ := by
    ext j
    simp only [Finset.mem_univ, iff_true]
    by_contra hj
    exact he ⟨j, hj⟩
  have hc : A.card = n := by simp [hA]
  omega

theorem from_contracts (hsubdivision : subdivisionContract)
    (hfold : foldReductionContract) (hsegment : privateSegmentContract)
    (hsurgery : privateSurgeryContract) :
    ∀ (n : ℕ) (G : Type) (_ : Group G) (x : Fin n → G) (k v m : ℕ)
      (s t : Fin m → Fin v) (w : Fin m → Word n) (p : Fin v) (A : Finset (Fin n)),
      (∀ e : Fin m, w e ≠ []) → admissible x k s t w p → minimumGraph x k w →
      A.card < n → saturated A w → shortSegmentProperty x A → False := by
  intro n G inst x k v m s t w p A hnonempty hadmissible hminimum hproper hsaturated hwords
  obtain ⟨v₁, m₁, s₁, t₁, l, i, arcs, hadmissible₁, hcost, hcertificate⟩ :=
    hsubdivision n G inst x k v m s t w p hnonempty hadmissible
  have hminimum₁ : minimumCost x k m₁ := by
    intro v₂ m₂ s₂ t₂ w₂ p₂ hadmissible₂
    have h := hminimum v₂ m₂ s₂ t₂ w₂ p₂ hadmissible₂
    simpa only [hcost] using h
  obtain ⟨j, hj⟩ := exists_exterior A hproper
  obtain ⟨P, hwalk, hvalue, hnonbacktracking, hreduced⟩ :=
    hfold n G inst x k v₁ m₁ s₁ t₁ l (i p) A (x j) hadmissible₁ hminimum₁
  obtain ⟨hcount, hlocate⟩ :=
    hsegment n v m v₁ m₁ s t w s₁ t₁ l i arcs p A hnonempty hcertificate hsaturated
      P hwalk hnonbacktracking
  obtain ⟨pre, Q, post, z, hword, hlong, hdistinct, hfirst, hlast, hzpos, hzshort, hzeq⟩ :=
    hwords j hj (readLetters l P) hvalue hreduced hcount
  obtain ⟨a, b, q₀, q₁, R₁, I, R₂, hwalk₁, hprivate, hwalk₂, hlength, havoid, hread⟩ :=
    hlocate pre Q post hword hlong hdistinct hfirst hlast
  have hshorter : z.length < I.length := by omega
  have hreplacement : evaluate x z = evaluate x (readLetters l (R₁ ++ I ++ R₂)) := by
    rw [hread]
    exact hzeq
  obtain ⟨v₂, m₂, s₂, t₂, w₂, p₂, hadmissible₂, hless, _⟩ :=
    hsurgery n G inst x k v₁ m₁ s₁ t₁ l (i p) hadmissible₁ q₀ a b q₁ R₁ I R₂ z
      hwalk₁ hprivate hwalk₂ havoid hzpos hshorter hreplacement
  have hle := hminimum₁ v₂ m₂ s₂ t₂ w₂ p₂ hadmissible₂
  omega

end Submission.Obl.RankGraphShortening
