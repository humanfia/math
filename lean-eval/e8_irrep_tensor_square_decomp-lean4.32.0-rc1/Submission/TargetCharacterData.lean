import Mathlib.Tactic

namespace Submission.TargetCharacterData

structure OrbitDatum where
  rootOffset : Array Nat
  labels : Array Int
  multiplicity : Nat
  orbitSize : Nat
deriving DecidableEq, Repr

def computedLabels (q : Array Nat) : Array Int :=
  let q0 : Int := q[0]!
  let q1 : Int := q[1]!
  let q2 : Int := q[2]!
  let q3 : Int := q[3]!
  let q4 : Int := q[4]!
  let q5 : Int := q[5]!
  let q6 : Int := q[6]!
  let q7 : Int := q[7]!
  #[1 - (2 * q0 - q2),
    -(2 * q1 - q3),
    -(-q0 + 2 * q2 - q3),
    -(-q1 - q2 + 2 * q3 - q4),
    -(-q3 + 2 * q4 - q5),
    -(-q4 + 2 * q5 - q6),
    -(-q5 + 2 * q6 - q7),
    1 - (-q6 + 2 * q7)]

/-- The seven dominant Weyl-orbit representatives in the target character.
The root offset records `highestWeight - weight` in the simple-root basis. -/
def dominantOrbits : List OrbitDatum :=
  [⟨#[0, 0, 0, 0, 0, 0, 0, 0], #[1, 0, 0, 0, 0, 0, 0, 1], 1, 30240⟩,
    ⟨#[1, 0, 1, 1, 1, 1, 1, 1], #[0, 1, 0, 0, 0, 0, 0, 0], 7, 17280⟩,
    ⟨#[2, 2, 3, 4, 3, 2, 1, 0], #[0, 0, 0, 0, 0, 0, 0, 2], 7, 240⟩,
    ⟨#[2, 2, 3, 4, 3, 2, 1, 1], #[0, 0, 0, 0, 0, 0, 1, 0], 34, 6720⟩,
    ⟨#[2, 3, 4, 6, 5, 4, 3, 2], #[1, 0, 0, 0, 0, 0, 0, 0], 133, 2160⟩,
    ⟨#[4, 5, 7, 10, 8, 6, 4, 2], #[0, 0, 0, 0, 0, 0, 0, 1], 455, 240⟩,
    ⟨#[6, 8, 11, 16, 13, 10, 7, 4], #[0, 0, 0, 0, 0, 0, 0, 0], 1407, 1⟩]

def weightCount : Nat :=
  (dominantOrbits.map OrbitDatum.orbitSize).sum

def dimension : Nat :=
  (dominantOrbits.map fun d => d.multiplicity * d.orbitSize).sum

theorem dominantOrbits_length : dominantOrbits.length = 7 := by
  decide

theorem coordinates_have_rank_eight :
    ∀ d ∈ dominantOrbits, d.rootOffset.size = 8 ∧ d.labels.size = 8 := by
  decide

theorem labels_match_root_offsets :
    ∀ d ∈ dominantOrbits, computedLabels d.rootOffset = d.labels := by
  decide

theorem labels_dominant :
    ∀ d ∈ dominantOrbits, ∀ x ∈ d.labels, 0 ≤ x := by
  decide

theorem multiplicities_positive :
    ∀ d ∈ dominantOrbits, 0 < d.multiplicity := by
  decide

theorem orbit_sizes_positive :
    ∀ d ∈ dominantOrbits, 0 < d.orbitSize := by
  decide

theorem weightCount_eq : weightCount = 56881 := by
  decide

theorem dimension_eq : dimension = 779247 := by
  decide

/-- The six nontrivial Freudenthal equations after grouping weights into the
seven dominant Weyl orbits, ordered as in `dominantOrbits`. -/
theorem freudenthal_equations :
    16 * 7 = 112 * 1 ∧
    36 * 7 = 252 * 1 ∧
    40 * 34 = 324 * 1 + 144 * 7 + 4 * 7 ∧
    64 * 133 = 112 * 1 + 384 * 7 + 168 * 34 ∧
    100 * 455 = 504 * 1 + 8 * 7 + 336 * 34 + 252 * 133 ∧
    160 * 1407 = 960 * 7 + 480 * 455 := by
  norm_num

/-- The grouped Freudenthal recurrence uniquely determines the seven orbit
multiplicities once the highest-weight multiplicity is one. -/
theorem multiplicities_of_freudenthal
    (m0 m1 m2 m3 m4 m5 m6 : Nat)
    (h0 : m0 = 1)
    (h1 : 16 * m1 = 112 * m0)
    (h2 : 36 * m2 = 252 * m0)
    (h3 : 40 * m3 = 324 * m0 + 144 * m1 + 4 * m2)
    (h4 : 64 * m4 = 112 * m0 + 384 * m1 + 168 * m3)
    (h5 : 100 * m5 = 504 * m0 + 8 * m2 + 336 * m3 + 252 * m4)
    (h6 : 160 * m6 = 960 * m2 + 480 * m5) :
    m0 = 1 ∧ m1 = 7 ∧ m2 = 7 ∧ m3 = 34 ∧ m4 = 133 ∧
      m5 = 455 ∧ m6 = 1407 := by
  omega

/-- Dominant Weyl-orbit representatives occurring in the ambient third tensor
power of the adjoint module, in lexicographic Dynkin-label order. -/
def ambientDominantLabels : List (Array Nat) :=
  [#[0, 0, 0, 0, 0, 0, 0, 0],
    #[0, 0, 0, 0, 0, 0, 0, 1],
    #[0, 0, 0, 0, 0, 0, 0, 2],
    #[0, 0, 0, 0, 0, 0, 0, 3],
    #[0, 0, 0, 0, 0, 0, 1, 0],
    #[0, 0, 0, 0, 0, 0, 1, 1],
    #[0, 0, 0, 0, 0, 1, 0, 0],
    #[0, 1, 0, 0, 0, 0, 0, 0],
    #[1, 0, 0, 0, 0, 0, 0, 0],
    #[1, 0, 0, 0, 0, 0, 0, 1]]

def ambientExpectedMultiplicities : List Nat :=
  [1407, 455, 7, 0, 34, 0, 0, 7, 133, 1]

theorem ambient_data_lengths :
    ambientDominantLabels.length = 10 ∧ ambientExpectedMultiplicities.length = 10 := by
  decide

/-- The ambient-support Freudenthal system uniquely forces the three extra
ambient orbits to vanish and recovers the seven target-character values. -/
theorem ambient_multiplicities_of_freudenthal
    (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 : Nat)
    (highest : a9 = 1)
    (h0 : 160 * a0 = 480 * a1 + 960 * a2 + 1440 * a3)
    (h1 : 100 * a1 =
      8 * a2 + 12 * a3 + 336 * a4 + 560 * a5 + 252 * a8 + 504 * a9)
    (h2 : 36 * a2 = 12 * a3 + 448 * a5 + 252 * a9)
    (h3 : 32 * a3 = 0)
    (h4 : 40 * a4 = 4 * a2 + 28 * a5 + 216 * a6 + 144 * a7 + 324 * a9)
    (h5 : 26 * a5 + 6 * a3 = 0)
    (h6 : 20 * a6 + 12 * a5 = 0)
    (h7 : 16 * a7 = 336 * a6 + 112 * a9)
    (h8 : 64 * a8 = 168 * a4 + 336 * a6 + 384 * a7 + 112 * a9)
    (h9 : 72 * a5 + 120 * a6 = 0) :
    a0 = 1407 ∧ a1 = 455 ∧ a2 = 7 ∧ a3 = 0 ∧ a4 = 34 ∧
      a5 = 0 ∧ a6 = 0 ∧ a7 = 7 ∧ a8 = 133 ∧ a9 = 1 := by
  subst a9
  have ha3 : a3 = 0 := by omega
  subst a3
  have ha5 : a5 = 0 := by omega
  subst a5
  have ha6 : a6 = 0 := by omega
  subst a6
  have ha7 : a7 = 7 := by omega
  subst a7
  have ha2 : a2 = 7 := by omega
  subst a2
  have ha4 : a4 = 34 := by omega
  subst a4
  have ha8 : a8 = 133 := by omega
  subst a8
  have ha1 : a1 = 455 := by omega
  subst a1
  omega

end Submission.TargetCharacterData
