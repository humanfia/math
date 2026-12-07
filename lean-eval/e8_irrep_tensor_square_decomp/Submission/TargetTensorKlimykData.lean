import Submission.TargetCharacterData
import Submission.TensorSquareData

namespace Submission.TargetTensorKlimykData

structure KlimykDatum where
  labels : Array Nat
  coefficients : Array Int
  multiplicity : Nat
deriving DecidableEq, Repr

def characterMultiplicities : Array Int :=
  #[1, 7, 7, 34, 133, 455, 1407]

def evaluate (d : KlimykDatum) : Int :=
  (d.coefficients.zipWith (fun c m => c * m) characterMultiplicities).foldl
    (fun total x => total + x) 0

/-- Signed Brauer-Klimyk contributions of the seven target-character orbits.
The coefficients are ordered as `TargetCharacterData.dominantOrbits`. -/
def rows : List KlimykDatum :=
  [⟨#[0, 0, 0, 0, 0, 0, 0, 0], #[1, 0, 0, 0, 0, 0, 0], 1⟩,
    ⟨#[0, 0, 0, 0, 0, 0, 0, 1], #[10, 8, 1, -6, 1, 0, 0], 2⟩,
    ⟨#[0, 0, 0, 0, 0, 0, 0, 2], #[-29, 11, -1, 9, -6, 1, 0], 4⟩,
    ⟨#[0, 0, 0, 0, 0, 0, 0, 3], #[10, 8, 1, -6, 1, 0, 0], 2⟩,
    ⟨#[0, 0, 0, 0, 0, 0, 0, 4], #[1, 0, 0, 0, 0, 0, 0], 1⟩,
    ⟨#[0, 0, 0, 0, 0, 0, 1, 0], #[-20, 19, 0, 3, -5, 1, 0], 5⟩,
    ⟨#[0, 0, 0, 0, 0, 0, 1, 1], #[-16, 14, 0, 4, -5, 1, 0], 8⟩,
    ⟨#[0, 0, 0, 0, 0, 0, 1, 2], #[4, -5, 0, 1, 0, 0, 0], 3⟩,
    ⟨#[0, 0, 0, 0, 0, 0, 2, 0], #[4, -5, 0, 1, 0, 0, 0], 3⟩,
    ⟨#[0, 0, 0, 0, 0, 1, 0, 0], #[-9, 14, -1, 4, -5, 1, 0], 8⟩,
    ⟨#[0, 0, 0, 0, 0, 1, 0, 1], #[9, 4, 1, -5, 1, 0, 0], 7⟩,
    ⟨#[0, 0, 0, 0, 0, 1, 0, 2], #[1, 0, 0, 0, 0, 0, 0], 1⟩,
    ⟨#[0, 0, 0, 0, 0, 1, 1, 0], #[1, 0, 0, 0, 0, 0, 0], 1⟩,
    ⟨#[0, 0, 0, 0, 1, 0, 0, 0], #[15, 4, 0, -5, 1, 0, 0], 6⟩,
    ⟨#[0, 0, 0, 0, 1, 0, 0, 1], #[-5, 1, 0, 0, 0, 0, 0], 2⟩,
    ⟨#[0, 0, 0, 1, 0, 0, 0, 0], #[-5, 1, 0, 0, 0, 0, 0], 2⟩,
    ⟨#[0, 0, 1, 0, 0, 0, 0, 0], #[-25, 20, 0, 3, -5, 1, 0], 7⟩,
    ⟨#[0, 0, 1, 0, 0, 0, 0, 1], #[16, 4, 0, -5, 1, 0, 0], 7⟩,
    ⟨#[0, 0, 1, 0, 0, 0, 0, 2], #[1, 0, 0, 0, 0, 0, 0], 1⟩,
    ⟨#[0, 0, 1, 0, 0, 0, 1, 0], #[1, 0, 0, 0, 0, 0, 0], 1⟩,
    ⟨#[0, 1, 0, 0, 0, 0, 0, 0], #[-20, 19, 0, 3, -5, 1, 0], 5⟩,
    ⟨#[0, 1, 0, 0, 0, 0, 0, 1], #[-21, 15, 0, 4, -5, 1, 0], 10⟩,
    ⟨#[0, 1, 0, 0, 0, 0, 0, 2], #[4, -5, 0, 1, 0, 0, 0], 3⟩,
    ⟨#[0, 1, 0, 0, 0, 0, 1, 0], #[-1, -4, 0, 1, 0, 0, 0], 5⟩,
    ⟨#[0, 2, 0, 0, 0, 0, 0, 0], #[1, 0, 0, 0, 0, 0, 0], 1⟩,
    ⟨#[1, 0, 0, 0, 0, 0, 0, 0], #[-30, 11, -1, 9, -6, 1, 0], 3⟩,
    ⟨#[1, 0, 0, 0, 0, 0, 0, 1], #[14, -19, -7, 5, 10, -6, 1], 9⟩,
    ⟨#[1, 0, 0, 0, 0, 0, 0, 2], #[-25, 6, -1, 10, -6, 1, 0], 7⟩,
    ⟨#[1, 0, 0, 0, 0, 0, 0, 3], #[-6, 0, 1, 0, 0, 0, 0], 1⟩,
    ⟨#[1, 0, 0, 0, 0, 0, 1, 0], #[-21, 15, 0, 4, -5, 1, 0], 10⟩,
    ⟨#[1, 0, 0, 0, 0, 0, 1, 1], #[5, -5, 0, 1, 0, 0, 0], 4⟩,
    ⟨#[1, 0, 0, 0, 0, 1, 0, 0], #[5, -4, -1, 1, 0, 0, 0], 4⟩,
    ⟨#[1, 0, 1, 0, 0, 0, 0, 0], #[-5, 1, 0, 0, 0, 0, 0], 2⟩,
    ⟨#[1, 1, 0, 0, 0, 0, 0, 0], #[15, 4, 0, -5, 1, 0, 0], 6⟩,
    ⟨#[1, 1, 0, 0, 0, 0, 0, 1], #[-5, 1, 0, 0, 0, 0, 0], 2⟩,
    ⟨#[2, 0, 0, 0, 0, 0, 0, 0], #[-29, 11, -1, 9, -6, 1, 0], 4⟩,
    ⟨#[2, 0, 0, 0, 0, 0, 0, 1], #[5, 9, 1, -6, 1, 0, 0], 4⟩,
    ⟨#[2, 0, 0, 0, 0, 0, 0, 2], #[1, 0, 0, 0, 0, 0, 0], 1⟩,
    ⟨#[2, 0, 0, 0, 0, 0, 1, 0], #[1, 0, 0, 0, 0, 0, 0], 1⟩,
    ⟨#[3, 0, 0, 0, 0, 0, 0, 0], #[1, 0, 0, 0, 0, 0, 0], 1⟩]

def outputPairs : List (Array Nat × Nat) :=
  rows.map fun d => (d.labels, d.multiplicity)

def tensorDataPairs : List (Array Nat × Nat) :=
  TensorSquareData.summands.map fun d => (d.labels, d.multiplicity)

theorem rows_length : rows.length = 40 := by
  decide

theorem row_sizes :
    ∀ d ∈ rows, d.labels.size = 8 ∧ d.coefficients.size = 7 := by
  decide

theorem evaluations_match :
    ∀ d ∈ rows, evaluate d = d.multiplicity := by
  norm_num [rows, evaluate, characterMultiplicities]

theorem output_perm_tensor_data : outputPairs.Perm tensorDataPairs := by
  decide

end Submission.TargetTensorKlimykData
