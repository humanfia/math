import Mathlib
import Submission.AmbientFiniteComponentSchedule
import Submission.CanonicalRoundOrbitAdjacentSlotSwap

/-!
# Arbitrary permutations of canonical round-orbit slots

The concrete adjacent half-turn is promoted here to a finite word of ambient
isotopies.  Mathlib's adjacent-transposition generation theorem then supplies
such a word for every permutation of `Fin N`.  The transported endpoint fold
therefore realizes any prescribed finite relabelling of canonical numerical
slots while preserving the circle parameter.
-/

set_option autoImplicit false

noncomputable section

open Set Function
open scoped Topology ContDiff RealInnerProductSpace

namespace Submission
namespace CanonicalRoundOrbitSlotPermutation

open CanonicalRoundOrbitAdjacentSlotSwap

abbrev Ambient (m : ℕ) := EuclideanSpace ℝ (Fin (m + 3))

/-! ## Adjacent generators and their action on slot points -/

/-- An adjacent pair of indices in `Fin N`, recorded by its left endpoint. -/
structure AdjacentSlot (N : ℕ) where
  left : Fin N
  right_mem : left.val + 1 < N

namespace AdjacentSlot

/-- The right endpoint of an adjacent pair. -/
def right {N : ℕ} (A : AdjacentSlot N) : Fin N :=
  ⟨A.left.val + 1, A.right_mem⟩

@[simp] theorem right_val {N : ℕ} (A : AdjacentSlot N) :
    A.right.val = A.left.val + 1 := rfl

theorem left_ne_right {N : ℕ} (A : AdjacentSlot N) :
    A.left ≠ A.right := by
  intro h
  have hv := congrArg Fin.val h
  simp [right] at hv

/-- The transposition associated to an adjacent pair. -/
def perm {N : ℕ} (A : AdjacentSlot N) : Equiv.Perm (Fin N) :=
  Equiv.swap A.left A.right

@[simp] theorem perm_left {N : ℕ} (A : AdjacentSlot N) :
    A.perm A.left = A.right := by
  simp [perm]

@[simp] theorem perm_right {N : ℕ} (A : AdjacentSlot N) :
    A.perm A.right = A.left := by
  simp [perm]

end AdjacentSlot

variable {m N : ℕ} {X : FramedLevelSet (m + 2)}

/-- The concrete local ambient move associated to one adjacent generator. -/
def generatorMove (X : FramedLevelSet (m + 2)) (hm : 0 < m)
    {N : ℕ} (A : AdjacentSlot N) : SmoothAmbientIsotopy (m + 2) :=
  adjacentMove X hm A.left.val

/-- One adjacent generator acts on every valid numerical slot exactly as its
finite transposition, and leaves the circle coordinates unchanged. -/
theorem generatorMove_slotPoint (X : FramedLevelSet (m + 2)) (hm : 0 < m)
    (A : AdjacentSlot N) (i : Fin N) (c s : ℝ)
    (hunit : c ^ 2 + s ^ 2 = 1) :
    (generatorMove X hm A).forward 1 (slotPoint X i.val c s) =
      slotPoint X (A.perm i).val c s := by
  by_cases hiL : i = A.left
  · subst i
    rw [AdjacentSlot.perm_left, AdjacentSlot.right_val]
    exact adjacentMove_slotPoint_left X hm A.left.val c s hunit
  by_cases hiR : i = A.right
  · subst i
    rw [AdjacentSlot.perm_right]
    exact adjacentMove_slotPoint_right X hm A.left.val c s hunit
  have hperm : A.perm i = i := by
    exact Equiv.swap_apply_of_ne_of_ne hiL hiR
  rw [hperm]
  have hcases : i.val + 1 ≤ A.left.val ∨ A.left.val + 2 ≤ i.val := by
    have hneL : i.val ≠ A.left.val := by
      intro h
      exact hiL (Fin.ext h)
    have hneR : i.val ≠ A.left.val + 1 := by
      intro h
      exact hiR (Fin.ext h)
    omega
  rcases hcases with hleft | hright
  · exact adjacentMove_slotPoint_fixed_of_left X hm A.left.val i.val hleft
      c s hunit 1 ⟨zero_le_one, le_rfl⟩
  · exact adjacentMove_slotPoint_fixed_of_right X hm A.left.val i.val hright
      c s hunit 1 ⟨zero_le_one, le_rfl⟩

/-! ## Words and the transported endpoint fold -/

/-- The permutation represented by an adjacent-generator word.  The head is
applied after the tail, matching `SmoothAmbientIsotopy.endpointAction`. -/
def wordPerm {N : ℕ} (word : List (AdjacentSlot N)) : Equiv.Perm (Fin N) :=
  (word.map AdjacentSlot.perm).prod

@[simp] theorem wordPerm_nil {N : ℕ} :
    wordPerm ([] : List (AdjacentSlot N)) = 1 := rfl

@[simp] theorem wordPerm_cons {N : ℕ} (A : AdjacentSlot N)
    (tail : List (AdjacentSlot N)) :
    wordPerm (A :: tail) = A.perm * wordPerm tail := by
  rfl

theorem wordPerm_append {N : ℕ} (u v : List (AdjacentSlot N)) :
    wordPerm (u ++ v) = wordPerm u * wordPerm v := by
  simp [wordPerm, List.prod_append]

/-- Every permutation of a finite slot set is represented by an adjacent
word. -/
theorem exists_wordPerm_eq {N : ℕ} (σ : Equiv.Perm (Fin N)) :
    ∃ word : List (AdjacentSlot N), wordPerm word = σ := by
  cases N with
  | zero =>
      exact ⟨[], Subsingleton.elim _ _⟩
  | succ n =>
      have hmem : σ ∈ Submonoid.closure
          (Set.range fun i : Fin n => Equiv.swap i.castSucc i.succ) := by
        rw [Equiv.Perm.mclosure_swap_castSucc_succ]
        exact Submonoid.mem_top σ
      refine Submonoid.closure_induction
        (motive := fun τ _ =>
          ∃ word : List (AdjacentSlot (n + 1)), wordPerm word = τ)
        ?_ ?_ ?_ hmem
      · intro τ hτ
        obtain ⟨i, rfl⟩ := hτ
        let A : AdjacentSlot (n + 1) :=
          { left := i.castSucc
            right_mem := by simpa using i.isLt }
        refine ⟨[A], ?_⟩
        change Equiv.swap A.left A.right =
          Equiv.swap i.castSucc i.succ
        rw [show A.left = i.castSucc by rfl,
          show A.right = i.succ by
            apply Fin.ext
            rfl]
      · exact ⟨[], rfl⟩
      · intro τ υ _ _ hτ hυ
        obtain ⟨u, hu⟩ := hτ
        obtain ⟨v, hv⟩ := hυ
        refine ⟨u ++ v, ?_⟩
        rw [wordPerm_append, hu, hv]

/-- The original-coordinate ambient move list represented by a word. -/
def wordMoves (X : FramedLevelSet (m + 2)) (hm : 0 < m)
    (word : List (AdjacentSlot N)) : List (SmoothAmbientIsotopy (m + 2)) :=
  word.map (generatorMove X hm)

/-- The nested endpoint action of a word realizes its represented
permutation on all canonical slot points. -/
theorem endpointAction_wordMoves_slotPoint
    (X : FramedLevelSet (m + 2)) (hm : 0 < m)
    (word : List (AdjacentSlot N)) (i : Fin N) (c s : ℝ)
    (hunit : c ^ 2 + s ^ 2 = 1) :
    SmoothAmbientIsotopy.endpointAction (wordMoves X hm word)
        (slotPoint X i.val c s) =
      slotPoint X (wordPerm word i).val c s := by
  induction word with
  | nil => rfl
  | cons A tail ih =>
      rw [wordMoves, List.map_cons,
        SmoothAmbientIsotopy.endpointAction_cons]
      rw [show SmoothAmbientIsotopy.endpointAction
          (tail.map (generatorMove X hm)) (slotPoint X i.val c s) =
            slotPoint X (wordPerm tail i).val c s by
        simpa [wordMoves] using ih]
      rw [generatorMove_slotPoint X hm A (wordPerm tail i) c s hunit]
      rfl

/-- The single ambient isotopy obtained by the transported finite endpoint
fold of all adjacent moves in a word. -/
def wordAmbient (X : FramedLevelSet (m + 2)) (hm : 0 < m)
    (word : List (AdjacentSlot N)) : SmoothAmbientIsotopy (m + 2) :=
  SmoothAmbientIsotopy.endpointFold (wordMoves X hm word)

/-- Endpoint-fold assembly theorem for an adjacent word. -/
theorem wordAmbient_slotPoint
    (X : FramedLevelSet (m + 2)) (hm : 0 < m)
    (word : List (AdjacentSlot N)) (i : Fin N) (c s : ℝ)
    (hunit : c ^ 2 + s ^ 2 = 1) :
    (wordAmbient X hm word).forward 1 (slotPoint X i.val c s) =
      slotPoint X (wordPerm word i).val c s := by
  rw [wordAmbient, SmoothAmbientIsotopy.endpointFold_forward_one]
  exact endpointAction_wordMoves_slotPoint X hm word i c s hunit

/-! ## A concrete ambient realization for an arbitrary permutation -/

/-- A chosen adjacent-transposition word for a finite permutation. -/
def wordFor {N : ℕ} (σ : Equiv.Perm (Fin N)) :
    List (AdjacentSlot N) :=
  Classical.choose (exists_wordPerm_eq σ)

@[simp] theorem wordPerm_wordFor {N : ℕ} (σ : Equiv.Perm (Fin N)) :
    wordPerm (wordFor σ) = σ :=
  Classical.choose_spec (exists_wordPerm_eq σ)

/-- The endpoint-fold ambient isotopy realizing an arbitrary finite slot
permutation. -/
def permutationAmbient (X : FramedLevelSet (m + 2)) (hm : 0 < m)
    (σ : Equiv.Perm (Fin N)) : SmoothAmbientIsotopy (m + 2) :=
  wordAmbient X hm (wordFor σ)

/-- Every prescribed finite permutation is realized exactly on canonical slot
points, with no change to the circle parameter. -/
theorem permutationAmbient_slotPoint
    (X : FramedLevelSet (m + 2)) (hm : 0 < m)
    (σ : Equiv.Perm (Fin N)) (i : Fin N) (c s : ℝ)
    (hunit : c ^ 2 + s ^ 2 = 1) :
    (permutationAmbient X hm σ).forward 1 (slotPoint X i.val c s) =
      slotPoint X (σ i).val c s := by
  calc
    _ = slotPoint X (wordPerm (wordFor σ) i).val c s :=
      wordAmbient_slotPoint X hm (wordFor σ) i c s hunit
    _ = slotPoint X (σ i).val c s := by rw [wordPerm_wordFor]

/-- The geometric unit circle occupying numerical slot `k`. -/
def slotCircle (X : FramedLevelSet (m + 2)) (k : ℕ) : Set (Ambient m) :=
  {x | ∃ c s : ℝ, c ^ 2 + s ^ 2 = 1 ∧ x = slotPoint X k c s}

/-- Set-level version of arbitrary slot realization. -/
theorem permutationAmbient_slotCircle
    (X : FramedLevelSet (m + 2)) (hm : 0 < m)
    (σ : Equiv.Perm (Fin N)) (i : Fin N) :
    (permutationAmbient X hm σ).forward 1 '' slotCircle X i.val =
      slotCircle X (σ i).val := by
  ext x
  constructor
  · rintro ⟨_, ⟨c, s, hunit, rfl⟩, rfl⟩
    exact ⟨c, s, hunit, permutationAmbient_slotPoint X hm σ i c s hunit⟩
  · rintro ⟨c, s, hunit, rfl⟩
    exact ⟨slotPoint X i.val c s, ⟨c, s, hunit, rfl⟩,
      permutationAmbient_slotPoint X hm σ i c s hunit⟩

private theorem addCircleCartesian_sq (a : AddCircle (1 : ℝ)) :
    (addCircleCartesian a).1 ^ 2 + (addCircleCartesian a).2 ^ 2 = 1 := by
  let z : ℂ := (AddCircle.homeomorphCircle one_ne_zero a : Circle)
  have hz : ‖z‖ = 1 := by
    simpa [z, Submonoid.unitSphere] using
      (AddCircle.homeomorphCircle one_ne_zero a : Circle).property
  have hs := Complex.sq_norm z
  rw [hz, one_pow, Complex.normSq_apply] at hs
  simp [addCircleCartesian, z, pow_two, hs]

/-- Conjugate a numerical slot permutation by the canonical enumeration of
the orbit components. -/
def orbitPerm (V : TamedField X)
    (σ : Equiv.Perm (Fin (Fintype.card V.OrbitIndex))) :
    Equiv.Perm V.OrbitIndex :=
  (Fintype.equivFin V.OrbitIndex).trans
    (σ.trans (Fintype.equivFin V.OrbitIndex).symm)

@[simp] theorem orbitSlot_orbitPerm (V : TamedField X)
    (σ : Equiv.Perm (Fin (Fintype.card V.OrbitIndex)))
    (O : V.OrbitIndex) :
    V.orbitSlot (orbitPerm V σ O) = σ (V.orbitSlot O) := by
  simp [orbitPerm, TamedField.orbitSlot]

/-- Orbit-indexed form: the ambient realization carries each canonical round
circle to the component selected by the conjugate orbit permutation. -/
theorem permutationAmbient_circlePoint
    (V : TamedField X) (hm : 0 < m)
    (σ : Equiv.Perm (Fin (Fintype.card V.OrbitIndex)))
    (O : V.OrbitIndex) (a : AddCircle (1 : ℝ)) :
    (permutationAmbient X hm σ).forward 1
        (CanonicalRoundOrbit.circlePoint V (by omega) O a) =
      CanonicalRoundOrbit.circlePoint V (by omega) (orbitPerm V σ O) a := by
  rw [circlePoint_eq_slotPoint, circlePoint_eq_slotPoint,
    orbitSlot_orbitPerm]
  exact permutationAmbient_slotPoint X hm σ (V.orbitSlot O)
    _ _ (addCircleCartesian_sq a)

/-- Set-level orbit form of arbitrary finite canonical relabelling. -/
theorem permutationAmbient_target
    (V : TamedField X) (hm : 0 < m)
    (σ : Equiv.Perm (Fin (Fintype.card V.OrbitIndex)))
    (O : V.OrbitIndex) :
    (permutationAmbient X hm σ).forward 1 ''
        CanonicalRoundOrbit.target V (by omega) O =
      CanonicalRoundOrbit.target V (by omega) (orbitPerm V σ O) := by
  ext x
  constructor
  · rintro ⟨_, ⟨a, rfl⟩, rfl⟩
    exact ⟨a, (permutationAmbient_circlePoint V hm σ O a).symm⟩
  · rintro ⟨a, rfl⟩
    exact ⟨CanonicalRoundOrbit.circlePoint V (by omega) O a,
      ⟨a, rfl⟩, permutationAmbient_circlePoint V hm σ O a⟩

/-- Relabelling the finite canonical family preserves its total target union
as a set. -/
theorem permutationAmbient_targetUnion
    (V : TamedField X) (hm : 0 < m)
    (σ : Equiv.Perm (Fin (Fintype.card V.OrbitIndex))) :
    (permutationAmbient X hm σ).forward 1 ''
        CanonicalRoundOrbit.targetUnion V (by omega) =
      CanonicalRoundOrbit.targetUnion V (by omega) := by
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    rw [CanonicalRoundOrbit.targetUnion] at hy ⊢
    obtain ⟨O, hyO⟩ := Set.mem_iUnion.mp hy
    apply Set.mem_iUnion.mpr
    refine ⟨orbitPerm V σ O, ?_⟩
    have himage : (permutationAmbient X hm σ).forward 1 y ∈
        (permutationAmbient X hm σ).forward 1 ''
          CanonicalRoundOrbit.target V (by omega) O :=
      ⟨y, hyO, rfl⟩
    rwa [permutationAmbient_target V hm σ O] at himage
  · intro hx
    rw [CanonicalRoundOrbit.targetUnion] at hx
    obtain ⟨P, hxP⟩ := Set.mem_iUnion.mp hx
    let O : V.OrbitIndex := (orbitPerm V σ).symm P
    have hxP' : x ∈ CanonicalRoundOrbit.target V (by omega)
        (orbitPerm V σ O) := by
      simpa [O] using hxP
    rw [← permutationAmbient_target V hm σ O] at hxP'
    obtain ⟨y, hy, hyx⟩ := hxP'
    refine ⟨y, ?_, hyx⟩
    rw [CanonicalRoundOrbit.targetUnion]
    exact Set.mem_iUnion.mpr ⟨O, hy⟩

end CanonicalRoundOrbitSlotPermutation
end Submission
