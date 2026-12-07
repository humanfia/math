import Submission.HighestWeightData

namespace Submission.TensorSquareData

structure SummandDatum where
  labels : Array Nat
  multiplicity : Nat
  dimension : Nat
  casimir : Nat
deriving DecidableEq, Repr

def summands : List SummandDatum :=
  [⟨#[0, 0, 0, 0, 0, 0, 0, 1], 2, 248, 60⟩,
    ⟨#[0, 0, 0, 0, 1, 0, 0, 0], 6, 146325270, 240⟩,
    ⟨#[0, 0, 0, 0, 0, 1, 1, 0], 1, 21039669000, 316⟩,
    ⟨#[0, 0, 1, 0, 0, 0, 0, 0], 7, 6696000, 196⟩,
    ⟨#[0, 0, 0, 0, 0, 1, 0, 0], 8, 2450240, 180⟩,
    ⟨#[0, 1, 0, 0, 0, 0, 0, 0], 5, 147250, 144⟩,
    ⟨#[1, 0, 0, 0, 0, 1, 0, 0], 4, 4825673125, 288⟩,
    ⟨#[0, 0, 1, 0, 0, 0, 1, 0], 1, 85424220000, 332⟩,
    ⟨#[0, 0, 0, 0, 1, 0, 0, 1], 2, 20288765952, 310⟩,
    ⟨#[1, 0, 0, 0, 0, 0, 0, 2], 7, 70680000, 228⟩,
    ⟨#[0, 1, 0, 0, 0, 0, 0, 1], 10, 26411008, 210⟩,
    ⟨#[2, 0, 0, 0, 0, 0, 0, 0], 4, 4881384, 200⟩,
    ⟨#[1, 0, 0, 0, 0, 0, 1, 0], 10, 76271625, 224⟩,
    ⟨#[0, 0, 0, 0, 0, 0, 0, 0], 1, 1, 0⟩,
    ⟨#[1, 0, 0, 0, 0, 0, 0, 3], 1, 3929713760, 300⟩,
    ⟨#[1, 1, 0, 0, 0, 0, 0, 1], 2, 45329752170, 320⟩,
    ⟨#[0, 0, 0, 1, 0, 0, 0, 0], 2, 6899079264, 300⟩,
    ⟨#[0, 0, 0, 0, 0, 0, 0, 3], 2, 1763125, 192⟩,
    ⟨#[3, 0, 0, 0, 0, 0, 0, 0], 1, 2903770000, 312⟩,
    ⟨#[2, 0, 0, 0, 0, 0, 0, 2], 1, 63513702720, 340⟩,
    ⟨#[0, 2, 0, 0, 0, 0, 0, 0], 1, 4076399250, 304⟩,
    ⟨#[0, 0, 0, 0, 0, 0, 1, 2], 3, 281545875, 256⟩,
    ⟨#[2, 0, 0, 0, 0, 0, 1, 0], 1, 66393847000, 336⟩,
    ⟨#[0, 0, 0, 0, 0, 1, 0, 1], 7, 344452500, 248⟩,
    ⟨#[0, 1, 0, 0, 0, 0, 1, 0], 5, 2275896000, 276⟩,
    ⟨#[1, 0, 0, 0, 0, 0, 0, 1], 9, 779247, 160⟩,
    ⟨#[1, 0, 1, 0, 0, 0, 0, 0], 2, 8634368000, 306⟩,
    ⟨#[0, 0, 0, 0, 0, 1, 0, 2], 1, 23592339045, 320⟩,
    ⟨#[0, 0, 0, 0, 0, 0, 1, 1], 8, 4096000, 186⟩,
    ⟨#[0, 0, 0, 0, 0, 0, 1, 0], 5, 30380, 120⟩,
    ⟨#[0, 0, 0, 0, 0, 0, 0, 2], 4, 27000, 124⟩,
    ⟨#[2, 0, 0, 0, 0, 0, 0, 1], 4, 820260000, 268⟩,
    ⟨#[1, 1, 0, 0, 0, 0, 0, 0], 6, 301694976, 250⟩,
    ⟨#[0, 0, 0, 0, 0, 0, 2, 0], 3, 203205000, 252⟩,
    ⟨#[0, 0, 1, 0, 0, 0, 0, 2], 1, 83080364250, 336⟩,
    ⟨#[1, 0, 0, 0, 0, 0, 0, 0], 3, 3875, 96⟩,
    ⟨#[1, 0, 0, 0, 0, 0, 1, 1], 4, 8634368000, 294⟩,
    ⟨#[0, 0, 0, 0, 0, 0, 0, 4], 1, 79143000, 264⟩,
    ⟨#[0, 1, 0, 0, 0, 0, 0, 2], 3, 2172667860, 280⟩,
    ⟨#[0, 0, 1, 0, 0, 0, 0, 1], 7, 1094951000, 264⟩]

def totalMultiplicity : Nat :=
  (summands.map SummandDatum.multiplicity).sum

def totalDimension : Nat :=
  (summands.map fun d => d.multiplicity * d.dimension).sum

theorem summands_length : summands.length = 40 := by
  decide

theorem labels_nodup : (summands.map SummandDatum.labels).Nodup := by
  decide

theorem labels_have_rank_eight :
    ∀ d ∈ summands, d.labels.size = 8 := by
  decide

theorem multiplicities_positive :
    ∀ d ∈ summands, 0 < d.multiplicity := by
  decide

theorem totalMultiplicity_eq : totalMultiplicity = 155 := by
  norm_num [totalMultiplicity, summands]

theorem totalDimension_eq : totalDimension = 779247 * 779247 := by
  norm_num [totalDimension, summands]

/-- The checked datum attached to a tensor-square isomorphism label. -/
def datum (i : Fin 40) : SummandDatum :=
  summands.get (Fin.cast summands_length.symm i)

theorem datum_multiplicity_positive (i : Fin 40) : 0 < (datum i).multiplicity := by
  exact multiplicities_positive _ (summands.get_mem (Fin.cast summands_length.symm i))

/-- One index for every simple summand copy, retaining its isomorphism label. -/
abbrev CopyIndex := Σ i : Fin 40, Fin (datum i).multiplicity

def copyLabel (j : CopyIndex) : Fin 40 := j.1

noncomputable def copyRepresentative (i : Fin 40) : CopyIndex :=
  ⟨i, ⟨0, datum_multiplicity_positive i⟩⟩

@[simp]
theorem copyLabel_representative (i : Fin 40) : copyLabel (copyRepresentative i) = i := rfl

set_option maxRecDepth 100000 in
theorem copyIndex_card : Fintype.card CopyIndex = 155 := by
  decide

end Submission.TensorSquareData
