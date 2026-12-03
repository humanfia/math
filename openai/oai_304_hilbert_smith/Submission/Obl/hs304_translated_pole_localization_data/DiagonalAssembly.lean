-- From session x1074 on o242 (branch x1074, commit a5bd405b, owned DiagonalAssembly.lean);
-- the reduced-diagonal strategy is session x1085's observation on o242.
import Submission.Lib.HS304CharacterLattice

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true

namespace Submission.Obl.hs304_translated_pole_localization_data

open Submission.Lib.HS304CharacterLattice Submission.Lib.HS304FiniteAlgebra

noncomputable section

/-- The trivial integral comparison. -/
def zeroComparison : Comparison.{1} where
  source := AddCommGrpCat.of PUnit.{2}
  target := AddCommGrpCat.of PUnit.{2}
  map := 0

local instance : Subsingleton zeroComparison.source := by
  change Subsingleton PUnit.{2}
  infer_instance

local instance : Subsingleton zeroComparison.target := by
  change Subsingleton PUnit.{2}
  infer_instance

theorem zeroComparison_bound (q : ℕ) : HasExponentBound zeroComparison.map q :=
  ⟨fun _ _ => Subsingleton.elim _ _, fun _ => ⟨0, Subsingleton.elim _ _⟩⟩

/-- An unchanged comparison gives a dense square, with the prescribed
exponent-two bounds on its two identity maps. -/
def identityDenseSquare (c : Comparison.{1}) : DenseSquare c c where
  sourceMap := AddMonoidHom.id _
  targetMap := AddMonoidHom.id _
  comm _ := rfl
  sourceBound := ⟨fun x hx => by change x = 0 at hx; simp [hx],
    fun y => ⟨2 • y, rfl⟩⟩
  targetBound := ⟨fun x hx => by change x = 0 at hx; simp [hx],
    fun y => ⟨2 • y, rfl⟩⟩

/-- The canonical exact diagram A → 0 → B → B → 0, on both integral
presentations. -/
def zeroIdentityFiveTerm (a b : Comparison.{1}) :
    FiveTerm a zeroComparison b b zeroComparison where
  a₁ := 0
  a₂ := 0
  a₃ := AddMonoidHom.id _
  a₄ := 0
  b₁ := 0
  b₂ := 0
  b₃ := AddMonoidHom.id _
  b₄ := 0
  comm₁ _ := Subsingleton.elim _ _
  comm₂ _ := by
    change (0 : b.target) = b.map 0
    exact (map_zero b.map).symm
  comm₃ _ := rfl
  comm₄ _ := Subsingleton.elim _ _
  exactA₁ y := ⟨fun _ => ⟨0, Subsingleton.elim _ _⟩, fun _ => rfl⟩
  exactA₂ y := by
    constructor
    · intro hy
      exact ⟨0, by simpa using hy.symm⟩
    · rintro ⟨x, hx⟩
      simpa using hx.symm
  exactA₃ y := ⟨fun _ => ⟨y, rfl⟩, fun _ => rfl⟩
  exactB₁ y := ⟨fun _ => ⟨0, Subsingleton.elim _ _⟩, fun _ => rfl⟩
  exactB₂ y := by
    constructor
    · intro hy
      exact ⟨0, by simpa using hy.symm⟩
    · rintro ⟨x, hx⟩
      simpa using hx.symm
  exactB₃ y := ⟨fun _ => ⟨y, rfl⟩, fun _ => rfl⟩

/-- Place a finite comparison chain on the diagonal r=n-d. After its
endpoint, continue the same comparison with identity dense squares. -/
def diagonalEntry (E : ℕ → Comparison.{1}) (d n : ℕ) (r : ℤ) : Comparison.{1} :=
  if r = (n : ℤ) - (d : ℤ) then E (min n d) else zeroComparison

def diagonalPoint (_n : ℕ) (_r : ℤ) : Comparison.{1} := zeroComparison

def diagonalPunctured (E : ℕ → Comparison.{1}) (d n : ℕ) (r : ℤ) : Comparison.{1} :=
  diagonalEntry E d n (r - 1)

def diagonalRelative (E : ℕ → Comparison.{1}) (d n : ℕ) (r : ℤ) : Comparison.{1} :=
  diagonalEntry E d (n + 1) r

theorem diagonalEntry_base (E : ℕ → Comparison.{1}) (d : ℕ)
    (h : HasExponentBound (E 0).map 1) (r : ℤ) :
    HasExponentBound (diagonalEntry E d 0 r).map 1 := by
  by_cases hr : r = (0 : ℤ) - (d : ℤ)
  · have he : diagonalEntry E d 0 r = E 0 := by
      change (if r = (0 : ℤ) - (d : ℤ) then E (min 0 d) else zeroComparison) = E 0
      rw [ite_eq_left hr, Nat.zero_min]
    rw [he]
    exact h
  · have he : diagonalEntry E d 0 r = zeroComparison := by
      change (if r = (0 : ℤ) - (d : ℤ) then E (min 0 d) else zeroComparison) = zeroComparison
      rw [ite_eq_right hr]
    rw [he]
    exact zeroComparison_bound 1

theorem diagonalPoint_bound (n : ℕ) (r : ℤ) :
    HasExponentBound (diagonalPoint n r).map 1 := zeroComparison_bound 1

def diagonalFirst (E : ℕ → Comparison.{1}) (d n : ℕ) (r : ℤ) :
    FiveTerm (diagonalEntry E d n r) (diagonalPoint n r) (diagonalPunctured E d n r)
      (diagonalEntry E d n (r - 1)) (diagonalPoint n (r - 1)) :=
  zeroIdentityFiveTerm _ _

def diagonalLast (E : ℕ → Comparison.{1}) (d n : ℕ) (r : ℤ) :
    FiveTerm (diagonalRelative E d n (r + 1)) (diagonalPoint n r)
      (diagonalEntry E d (n + 1) r) (diagonalRelative E d n r) (diagonalPoint n (r - 1)) :=
  zeroIdentityFiveTerm _ _

/-- Only the first d dense steps require geometric input. Both entries
vanish away from the same diagonal, and the tail is constant. -/
def diagonalMiddle (E : ℕ → Comparison.{1}) (d : ℕ)
    (step : ∀ n, n < d → DenseSquare (E n) (E (n + 1))) (n : ℕ) (r : ℤ) :
    DenseSquare (diagonalPunctured E d n r) (diagonalRelative E d n r) := by
  by_cases hr : r = ((n + 1 : ℕ) : ℤ) - (d : ℤ)
  · have hp : r - 1 = (n : ℤ) - (d : ℤ) := by omega
    simp only [diagonalPunctured, diagonalRelative, diagonalEntry, ite_eq_left hp, ite_eq_left hr]
    by_cases hn : n < d
    · simpa only [Nat.min_eq_left (Nat.le_of_lt hn),
        Nat.min_eq_left (Nat.succ_le_of_lt hn)] using step n hn
    · simpa only [Nat.min_eq_right (by omega : d ≤ n),
        Nat.min_eq_right (by omega : d ≤ n + 1)] using identityDenseSquare (E d)
  · have hp : r - 1 ≠ (n : ℤ) - (d : ℤ) := by omega
    simpa only [diagonalPunctured, diagonalRelative, diagonalEntry, ite_eq_right hp, ite_eq_right hr]
      using identityDenseSquare zeroComparison

theorem diagonalEntry_endpoint (E : ℕ → Comparison.{1}) (d : ℕ) :
    diagonalEntry E d d 0 = E d := by simp [diagonalEntry]

/-- Assemble all four frozen families from a finite dense chain, keeping
the chain and its endpoint independent of the supplied conditional proof. -/
theorem diagonalFamilies {H : Prop} (E : ℕ → Comparison.{1}) (d : ℕ)
    (base : HasExponentBound (E 0).map 1)
    (step : H → Nonempty (∀ n, n < d → DenseSquare (E n) (E (n + 1)))) :
    ∃ entry point punctured relative : ℕ → ℤ → Comparison.{1},
      (∀ r, HasExponentBound (entry 0 r).map 1) ∧
      (∀ n r, HasExponentBound (point n r).map 1) ∧
      Nonempty (∀ n r, FiveTerm (entry n r) (point n r) (punctured n r)
        (entry n (r - 1)) (point n (r - 1))) ∧
      Nonempty (∀ n r, FiveTerm (relative n (r + 1)) (point n r) (entry (n + 1) r)
        (relative n r) (point n (r - 1))) ∧
      (H → Nonempty (∀ n r, DenseSquare (punctured n r) (relative n r))) ∧
      entry d 0 = E d := by
  refine ⟨diagonalEntry E d, diagonalPoint, diagonalPunctured E d, diagonalRelative E d,
    diagonalEntry_base E d base, diagonalPoint_bound, ⟨diagonalFirst E d⟩,
    ⟨diagonalLast E d⟩, ?_, diagonalEntry_endpoint E d⟩
  intro h
  obtain ⟨s⟩ := step h
  exact ⟨diagonalMiddle E d s⟩

/-- The finite-chain reduction retains the exact prescribed comparison
and its integral endpoint equivalences. -/
theorem diagonalFamiliesWithEndpoint {H : Prop}
    {A B : Type 1} [AddCommGroup A] [AddCommGroup B] (f : A →+ B)
    (E : ℕ → Comparison.{1}) (d : ℕ) (base : HasExponentBound (E 0).map 1)
    (step : H → Nonempty (∀ n, n < d → DenseSquare (E n) (E (n + 1))))
    (a : (E d).source ≃+ A) (b : (E d).target ≃+ B)
    (comm : ∀ x, f (a x) = b ((E d).map x)) :
    ∃ entry point punctured relative : ℕ → ℤ → Comparison.{1},
      (∀ r, HasExponentBound (entry 0 r).map 1) ∧
      (∀ n r, HasExponentBound (point n r).map 1) ∧
      Nonempty (∀ n r, FiveTerm (entry n r) (point n r) (punctured n r)
        (entry n (r - 1)) (point n (r - 1))) ∧
      Nonempty (∀ n r, FiveTerm (relative n (r + 1)) (point n r) (entry (n + 1) r)
        (relative n r) (point n (r - 1))) ∧
      (H → Nonempty (∀ n r, DenseSquare (punctured n r) (relative n r))) ∧
      ∃ (a' : (entry d 0).source ≃+ A) (b' : (entry d 0).target ≃+ B),
        ∀ x, f (a' x) = b' ((entry d 0).map x) := by
  obtain ⟨entry, point, punctured, relative, hb, hp, hf, hl, hm, he⟩ :=
    diagonalFamilies E d base step
  refine ⟨entry, point, punctured, relative, hb, hp, hf, hl, hm, ?_⟩
  rw [he]
  exact ⟨a, b, comm⟩

end
end Submission.Obl.hs304_translated_pole_localization_data
