/-
Adapted from this LOT tree, obligation o134, branch x0483, commit 921bfed240d12d589ba770fc0ea8c1a92265b9a6.
Source: Submission/Obl/br3_selected_critical_information_profile/MatchedFiniteBlock.lean.
Relocated to o210 by x0837; all earlier attributions are retained below.
-/

/-
Adapted from this LOT tree, obligation o080, branch x0559, commit 3ecb0ffed1b061fd6e804c9d31091d2c7ec1f42f.
Source: Submission/Obl/br3_positive_least_critical_aspect_exclusion/MatchedFiniteBlock.lean. All previous attributions retained below.
Relocated to o134 by x0483; simp attributes are confined to files.
-/

import Submission.Obl.br3_selected_profile_affine_block_laws.FiniteObservationIndex
import Submission.Obl.br3_selected_profile_affine_block_laws.MatchedBlockData
import Submission.Obl.br3_selected_profile_affine_block_laws.FiniteBlockLaw

namespace Submission.Obl.br3_selected_profile_affine_block_laws.PhysicalProfile

open scoped Classical

attribute [local simp] observationDecode_index observationIndex_eq_iff

/-- Finite alphabets for one actual pre-point and one actual advanced label. -/
structure FiniteAffineBlock (Ω : Type*) where
  np : ℕ
  nl : ℕ
  point : Ω → Fin np
  label : Ω → Fin nl
  X : Fin np → ℝ
  Y : Fin np → ℝ
  W : Fin np → ℝ
  Z : Fin np → ℝ
  c : Fin nl → ℝ
  r : Fin nl → ℝ

def FiniteAffineBlock.data {Ω : Type*} (B : FiniteAffineBlock Ω)
    (P : Fin B.np) (θ : Fin B.nl) : Fin 4 → ℝ :=
  FiniteBlocks.shear (B.X P) (B.Y P) (B.W P) (B.Z P) (B.c θ) (B.r θ)

variable {Ω : Type*} [Fintype Ω]

noncomputable def matchedFiniteBlock (ε ρ m i v w : ℝ)
    (time normal : Ω → ℝ) (V A : Ω → ℂ) : FiniteAffineBlock Ω :=
  let pre := matchedBlockPreCode ε ρ m i v time normal V A
  let lab := matchedLabelGrid ε m w time normal
  { np := Fintype.card (ObservationImage pre)
    nl := Fintype.card (ObservationImage lab)
    point := observationIndex pre
    label := observationIndex lab
    X := fun P => ρ * (observationDecode pre P 0 : ℝ)
    Y := fun P => ρ * (observationDecode pre P 1 : ℝ)
    W := fun P => ρ * (observationDecode pre P 2 : ℝ)
    Z := fun P => ρ * (observationDecode pre P 3 : ℝ)
    c := fun θ => matchedPrefixTimeStep ε v w (observationDecode lab θ) / (4 * ε ^ v)
    r := fun θ => matchedPrefixSlopeStep ε m v w (observationDecode lab θ) / (4 * ε ^ (m * v)) }

theorem matchedFiniteBlock_point_eq (ε ρ m i v w : ℝ)
    (time normal : Ω → ℝ) (V A : Ω → ℂ) (ω ω' : Ω) :
    (matchedFiniteBlock ε ρ m i v w time normal V A).point ω =
      (matchedFiniteBlock ε ρ m i v w time normal V A).point ω' ↔
      matchedBlockPreCode ε ρ m i v time normal V A ω =
        matchedBlockPreCode ε ρ m i v time normal V A ω' :=
  observationIndex_eq_iff _ _ _

theorem matchedFiniteBlock_label_eq (ε ρ m i v w : ℝ)
    (time normal : Ω → ℝ) (V A : Ω → ℂ) (ω ω' : Ω) :
    (matchedFiniteBlock ε ρ m i v w time normal V A).label ω =
      (matchedFiniteBlock ε ρ m i v w time normal V A).label ω' ↔
      matchedLabelGrid ε m w time normal ω = matchedLabelGrid ε m w time normal ω' :=
  observationIndex_eq_iff _ _ _

theorem matchedFiniteBlock_c_label (ε ρ m i v w : ℝ)
    (time normal : Ω → ℝ) (V A : Ω → ℂ) (ω : Ω) :
    (matchedFiniteBlock ε ρ m i v w time normal V A).c
      ((matchedFiniteBlock ε ρ m i v w time normal V A).label ω) =
      matchedPrefixTimeStep ε v w (matchedLabelGrid ε m w time normal ω) / (4 * ε ^ v) := by
  simp only [matchedFiniteBlock, observationDecode_index]

theorem matchedFiniteBlock_r_label (ε ρ m i v w : ℝ)
    (time normal : Ω → ℝ) (V A : Ω → ℂ) (ω : Ω) :
    (matchedFiniteBlock ε ρ m i v w time normal V A).r
      ((matchedFiniteBlock ε ρ m i v w time normal V A).label ω) =
      matchedPrefixSlopeStep ε m v w (matchedLabelGrid ε m w time normal ω) / (4 * ε ^ (m * v)) := by
  simp only [matchedFiniteBlock, observationDecode_index]

theorem matchedFiniteBlock_data (ε ρ m i v w : ℝ)
    (time normal : Ω → ℝ) (V A : Ω → ℂ) (ω : Ω) :
    (matchedFiniteBlock ε ρ m i v w time normal V A).data
      ((matchedFiniteBlock ε ρ m i v w time normal V A).point ω)
      ((matchedFiniteBlock ε ρ m i v w time normal V A).label ω) =
      matchedBlockCanonicalData ε ρ m i v w time normal V A ω := by
  ext j
  fin_cases j <;>
    simp [FiniteAffineBlock.data, matchedFiniteBlock, FiniteBlocks.shear,
      matchedBlockCanonicalData, affineBlockCanonicalData, blockShear,
      blockGridPoint, matchedBlockPreCode, matchedBlockResidual]

theorem matchedFiniteBlock_bounds {ε ρ m i v w : ℝ}
    (hε : 0 < ε) (hε1 : ε ≤ 1) (hρ : 0 < ρ) (hρsmall : ρ ≤ 1 / 8)
    (hm : 0 ≤ m) (hi : 0 ≤ i) (hv : 0 ≤ v) (hvw : v ≤ w)
    (time normal : Ω → ℝ) (V A : Ω → ℂ) :
    let B := matchedFiniteBlock ε ρ m i v w time normal V A
    (∀ P, |B.X P| ≤ 1 / 4 ∧ |B.Y P| ≤ 1 / 4 ∧ |B.W P| ≤ 1 / 4 ∧ |B.Z P| ≤ 1 / 4) ∧
      (∀ θ, |B.c θ| ≤ 1 / 4 ∧ |B.r θ| ≤ 1 / 4) := by
  dsimp only
  constructor
  · intro P
    obtain ⟨ω, hω⟩ := observationDecode_mem
      (matchedBlockPreCode ε ρ m i v time normal V A) P
    have hb := matchedBlockPrePoint_bound hε hε1 hρ hρsmall hm hi hv time normal V A ω
    change |ρ * (observationDecode _ P 0 : ℝ)| ≤ _ ∧
      |ρ * (observationDecode _ P 1 : ℝ)| ≤ _ ∧
      |ρ * (observationDecode _ P 2 : ℝ)| ≤ _ ∧
      |ρ * (observationDecode _ P 3 : ℝ)| ≤ _
    rw [← hω]
    exact ⟨hb 0, hb 1, hb 2, hb 3⟩
  · intro θ
    obtain ⟨ω, hω⟩ := observationDecode_mem (matchedLabelGrid ε m w time normal) θ
    change |matchedPrefixTimeStep ε v w (observationDecode _ θ) / (4 * ε ^ v)| ≤ _ ∧
      |matchedPrefixSlopeStep ε m v w (observationDecode _ θ) / (4 * ε ^ (m * v))| ≤ _
    rw [← hω]
    exact matchedBlockLabel_bounds hε hε1 hm hv hvw time normal ω

end Submission.Obl.br3_selected_profile_affine_block_laws.PhysicalProfile
