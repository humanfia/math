/-
Copyright 2026 Google LLC

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/

import Mathlib
import Formal.Cl3SecondMoment.D_strata
import Formal.Cl3SecondMoment.L3_2_exists
import Formal.Cl3SecondMoment.D_cl_torsion
import Formal.Cl3SecondMoment.D_ideal_prim_conj
import Formal.Cl3SecondMoment.D_imag_quad
import Formal.Cl3SecondMoment.D_minkowski_red_ideal
import Formal.Cl3SecondMoment.D_neg_fund_disc
import Formal.Cl3SecondMoment.D_rank2_datum
import Formal.Cl3SecondMoment.D_rank2_pair

set_option autoImplicit false
open Real

noncomputable section
namespace Cl3SecondMoment

theorem dyadRank2Count_le_sum_strata (B : ℝ) (hB : 2 ≤ B) :
    (dyadRank2Set B).Finite ∧
    (dyadV1ZeroSet B).Finite ∧
    (dyadM1ZeroSet B).Finite ∧
    (dyadNZeroSet B).Finite ∧
    (dyadNondegSet B).Finite ∧
    dyadRank2Count B ≤
      dyadV1ZeroCount B + dyadM1ZeroCount B + dyadNZeroCount B + dyadNondegCount B := by
  have hfinR : (dyadRank2Set B).Finite := dyadRank2Set_finite B
  have hfinV : (dyadV1ZeroSet B).Finite := dyadV1ZeroSet_finite B
  have hfinM : (dyadM1ZeroSet B).Finite := dyadM1ZeroSet_finite B
  have hfinN : (dyadNZeroSet B).Finite := dyadNZeroSet_finite B
  have hfinNd : (dyadNondegSet B).Finite := dyadNondegSet_finite B
  refine ⟨hfinR, hfinV, hfinM, hfinN, hfinNd, ?_⟩
  rw [dyadRank2Count_eq_ncard, dyadV1ZeroCount_eq_ncard, dyadM1ZeroCount_eq_ncard,
    dyadNZeroCount_eq_ncard, dyadNondegCount_eq_ncard]
  have hsub :
      dyadRank2Set B ⊆
        dyadV1ZeroSet B ∪ dyadM1ZeroSet B ∪ dyadNZeroSet B ∪ dyadNondegSet B := by
    intro p hp
    rcases hp with ⟨hlow, hhigh⟩
    rcases (exists_rank2_datum p).1 with ⟨d⟩
    rcases d.hbeta1_sign with hv_pos | ⟨hv0, _⟩
    · have hv1 : 1 ≤ d.v1 := by omega
      by_cases hM : d.M1 = 0
      · exact Or.inl (Or.inl (Or.inr ⟨hlow, hhigh, d, hv1, hM⟩))
      · by_cases hn : d.n2 * d.n3 * d.n4 = 0
        · exact Or.inl (Or.inr ⟨hlow, hhigh, d, hv1, hM, hn⟩)
        · exact Or.inr ⟨hlow, hhigh, d, hv1, hM, hn⟩
    · exact Or.inl (Or.inl (Or.inl ⟨hlow, hhigh, d, hv0⟩))
  have hfinU :
      (dyadV1ZeroSet B ∪ dyadM1ZeroSet B ∪ dyadNZeroSet B ∪ dyadNondegSet B).Finite :=
    ((hfinV.union hfinM).union hfinN).union hfinNd
  calc
    (dyadRank2Set B).ncard
        ≤ (dyadV1ZeroSet B ∪ dyadM1ZeroSet B ∪ dyadNZeroSet B ∪ dyadNondegSet B).ncard :=
          Set.ncard_le_ncard hsub hfinU
    _ ≤ (dyadV1ZeroSet B ∪ dyadM1ZeroSet B ∪ dyadNZeroSet B).ncard +
          (dyadNondegSet B).ncard :=
          Set.ncard_union_le _ _
    _ ≤ ((dyadV1ZeroSet B ∪ dyadM1ZeroSet B).ncard + (dyadNZeroSet B).ncard) +
          (dyadNondegSet B).ncard :=
          Nat.add_le_add_right (Set.ncard_union_le _ _) _
    _ ≤ (((dyadV1ZeroSet B).ncard + (dyadM1ZeroSet B).ncard) + (dyadNZeroSet B).ncard) +
          (dyadNondegSet B).ncard :=
          Nat.add_le_add_right (Nat.add_le_add_right (Set.ncard_union_le _ _) _) _

end Cl3SecondMoment
end
