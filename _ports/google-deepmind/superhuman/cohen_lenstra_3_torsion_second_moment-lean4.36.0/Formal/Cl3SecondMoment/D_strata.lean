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
import Formal.Cl3SecondMoment.D_neg_fund_disc
import Formal.Cl3SecondMoment.D_imag_quad
import Formal.Cl3SecondMoment.D_cl_torsion
import Formal.Cl3SecondMoment.D_rank2_pair
import Formal.Cl3SecondMoment.D_rank2_datum
import Formal.Cl3SecondMoment.D_ideal_prim_conj
import Formal.Cl3SecondMoment.D_minkowski_red_ideal

set_option autoImplicit false
open Real

noncomputable section
namespace Cl3SecondMoment

/-- The set of rank-2 3-torsion pairs `p = (D, H)` (`D > 4`) in the dyadic interval
`B ^ 4 ≤ D < 2 * B ^ 4`. -/
def dyadRank2Set (B : ℝ) : Set Rank2Pair :=
  {p : Rank2Pair | B ^ 4 ≤ (p.D : ℝ) ∧ (p.D : ℝ) < 2 * B ^ 4}

/-- The `v₁ = 0` stratum set of rank-2 3-torsion pairs `p = (D, H)` (`D > 4`) with
`B ^ 4 ≤ D < 2 * B ^ 4` admitting a rank-2 3-torsion datum with `v₁ = 0`. -/
def dyadV1ZeroSet (B : ℝ) : Set Rank2Pair :=
  {p : Rank2Pair | B ^ 4 ≤ (p.D : ℝ) ∧ (p.D : ℝ) < 2 * B ^ 4 ∧
    ∃ d : Rank2Datum p, d.v1 = 0}

/-- The `M₁ = 0` stratum set of rank-2 3-torsion pairs `p = (D, H)` (`D > 4`) with
`B ^ 4 ≤ D < 2 * B ^ 4` admitting a rank-2 3-torsion datum with `v₁ ≥ 1` and `M₁ = 0`. -/
def dyadM1ZeroSet (B : ℝ) : Set Rank2Pair :=
  {p : Rank2Pair | B ^ 4 ≤ (p.D : ℝ) ∧ (p.D : ℝ) < 2 * B ^ 4 ∧
    ∃ d : Rank2Datum p, 1 ≤ d.v1 ∧ d.M1 = 0}

/-- The `n = 0` stratum set of rank-2 3-torsion pairs `p = (D, H)` (`D > 4`) with
`B ^ 4 ≤ D < 2 * B ^ 4` admitting a rank-2 3-torsion datum with `v₁ ≥ 1`, `M₁ ≠ 0`, and
`n₂ n₃ n₄ = 0`. -/
def dyadNZeroSet (B : ℝ) : Set Rank2Pair :=
  {p : Rank2Pair | B ^ 4 ≤ (p.D : ℝ) ∧ (p.D : ℝ) < 2 * B ^ 4 ∧
    ∃ d : Rank2Datum p, 1 ≤ d.v1 ∧ d.M1 ≠ 0 ∧ d.n2 * d.n3 * d.n4 = 0}

/-- The non-degenerate stratum set of rank-2 3-torsion pairs `p = (D, H)` (`D > 4`) with
`B ^ 4 ≤ D < 2 * B ^ 4` admitting a non-degenerate rank-2 3-torsion datum
(`v₁ ≥ 1`, `M₁ ≠ 0`, `n₂ n₃ n₄ ≠ 0`). -/
def dyadNondegSet (B : ℝ) : Set Rank2Pair :=
  {p : Rank2Pair | B ^ 4 ≤ (p.D : ℝ) ∧ (p.D : ℝ) < 2 * B ^ 4 ∧
    ∃ d : Rank2Datum p, d.IsNondeg}

/-- The set of all rank-2 3-torsion pairs `p = (D, H)` with `4 < D ≤ X`. -/
def rank2Set (X : ℝ) : Set Rank2Pair :=
  {p : Rank2Pair | (p.D : ℝ) ≤ X}

/-- The dyadic count `𝓝₂^dyad(B)` of rank-2 3-torsion pairs `(D, H)` (`D > 4`) with
`B ^ 4 ≤ D < 2 * B ^ 4`. -/
def dyadRank2Count (B : ℝ) : ℕ :=
  Nat.card (dyadRank2Set B)

/-- The cardinality `𝓝_{v₁ = 0}(B)` of the `v₁ = 0` dyadic stratum. -/
def dyadV1ZeroCount (B : ℝ) : ℕ :=
  Nat.card (dyadV1ZeroSet B)

/-- The cardinality `𝓝_{M₁ = 0}(B)` of the `M₁ = 0` dyadic stratum. -/
def dyadM1ZeroCount (B : ℝ) : ℕ :=
  Nat.card (dyadM1ZeroSet B)

/-- The cardinality `𝓝_{n = 0}(B)` of the `n = 0` dyadic stratum. -/
def dyadNZeroCount (B : ℝ) : ℕ :=
  Nat.card (dyadNZeroSet B)

/-- The cardinality `𝓝_nd(B)` of the non-degenerate dyadic stratum. -/
def dyadNondegCount (B : ℝ) : ℕ :=
  Nat.card (dyadNondegSet B)

/-- The count `𝓝₂(X)` of all rank-2 3-torsion pairs `(D, H)` with `4 < D ≤ X`. -/
def rank2Count (X : ℝ) : ℕ :=
  Nat.card (rank2Set X)

@[simp]
theorem mem_dyadRank2Set_iff {B : ℝ} {p : Rank2Pair} :
    p ∈ dyadRank2Set B ↔ B ^ 4 ≤ (p.D : ℝ) ∧ (p.D : ℝ) < 2 * B ^ 4 :=
  Iff.rfl

@[simp]
theorem mem_dyadV1ZeroSet_iff {B : ℝ} {p : Rank2Pair} :
    p ∈ dyadV1ZeroSet B ↔
      B ^ 4 ≤ (p.D : ℝ) ∧ (p.D : ℝ) < 2 * B ^ 4 ∧ ∃ d : Rank2Datum p, d.v1 = 0 :=
  Iff.rfl

@[simp]
theorem mem_dyadM1ZeroSet_iff {B : ℝ} {p : Rank2Pair} :
    p ∈ dyadM1ZeroSet B ↔
      B ^ 4 ≤ (p.D : ℝ) ∧ (p.D : ℝ) < 2 * B ^ 4 ∧ ∃ d : Rank2Datum p, 1 ≤ d.v1 ∧ d.M1 = 0 :=
  Iff.rfl

@[simp]
theorem mem_dyadNZeroSet_iff {B : ℝ} {p : Rank2Pair} :
    p ∈ dyadNZeroSet B ↔
      B ^ 4 ≤ (p.D : ℝ) ∧ (p.D : ℝ) < 2 * B ^ 4 ∧
        ∃ d : Rank2Datum p, 1 ≤ d.v1 ∧ d.M1 ≠ 0 ∧ d.n2 * d.n3 * d.n4 = 0 :=
  Iff.rfl

@[simp]
theorem mem_dyadNondegSet_iff {B : ℝ} {p : Rank2Pair} :
    p ∈ dyadNondegSet B ↔
      B ^ 4 ≤ (p.D : ℝ) ∧ (p.D : ℝ) < 2 * B ^ 4 ∧ ∃ d : Rank2Datum p, d.IsNondeg :=
  Iff.rfl

@[simp]
theorem mem_rank2Set_iff {X : ℝ} {p : Rank2Pair} :
    p ∈ rank2Set X ↔ (p.D : ℝ) ≤ X :=
  Iff.rfl

theorem mem_rank2Set_iff_gt_four_and_le {X : ℝ} {p : Rank2Pair} :
    p ∈ rank2Set X ↔ 4 < p.D ∧ (p.D : ℝ) ≤ X :=
  ⟨fun hp => ⟨p.hD_gt, hp⟩, fun hp => hp.2⟩

theorem dyadRank2Set_subset_rank2Set (B : ℝ) :
    dyadRank2Set B ⊆ rank2Set (2 * B ^ 4) :=
  fun _ hp => _root_.le_of_lt hp.2

theorem dyadV1ZeroSet_subset (B : ℝ) : dyadV1ZeroSet B ⊆ dyadRank2Set B :=
  fun _ hp => ⟨hp.1, hp.2.1⟩

theorem dyadM1ZeroSet_subset (B : ℝ) : dyadM1ZeroSet B ⊆ dyadRank2Set B :=
  fun _ hp => ⟨hp.1, hp.2.1⟩

theorem dyadNZeroSet_subset (B : ℝ) : dyadNZeroSet B ⊆ dyadRank2Set B :=
  fun _ hp => ⟨hp.1, hp.2.1⟩

theorem dyadNondegSet_subset (B : ℝ) : dyadNondegSet B ⊆ dyadRank2Set B :=
  fun _ hp => ⟨hp.1, hp.2.1⟩

private lemma rank2Pair_eq_of_D_eq_of_ind_heq {q₁ q₂ : Rank2Pair}
    (hD : q₁.D = q₂.D)
    (hfn : HEq
      (fun x : clTorsion q₁.D 3 =>
        @decide ((x : ClassGroup (NumberField.RingOfIntegers (ImagQuadField q₁.D))) ∈ q₁.H)
          (Classical.propDecidable _))
      (fun x : clTorsion q₂.D 3 =>
        @decide ((x : ClassGroup (NumberField.RingOfIntegers (ImagQuadField q₂.D))) ∈ q₂.H)
          (Classical.propDecidable _))) :
    q₁ = q₂ := by
  have hle₁ : ∀ c ∈ q₁.H, c ∈ clTorsion q₁.D 3 := fun _ hc => q₁.le_clTorsion hc
  have hle₂ : ∀ c ∈ q₂.H, c ∈ clTorsion q₂.D 3 := fun _ hc => q₂.le_clTorsion hc
  cases q₁
  cases q₂
  dsimp only at hD hfn hle₁ hle₂
  subst hD
  have hfn_eq := eq_of_heq hfn
  refine Rank2Pair.ext rfl (heq_of_eq (SetLike.ext fun c => ⟨fun hc => ?_, fun hc => ?_⟩))
  · exact @of_decide_eq_true _ (Classical.propDecidable _)
      ((congrFun hfn_eq ⟨c, hle₁ c hc⟩).symm.trans
        (@decide_eq_true _ (Classical.propDecidable _) hc))
  · exact @of_decide_eq_true _ (Classical.propDecidable _)
      ((congrFun hfn_eq ⟨c, hle₂ c hc⟩).trans
        (@decide_eq_true _ (Classical.propDecidable _) hc))

private lemma finite_of_subset {α : Type*} {s t : Set α} [_root_.Finite t] (h : s ⊆ t) :
    _root_.Finite s :=
  _root_.Finite.of_injective (fun x : s => (⟨x.1, h x.2⟩ : t))
    (fun _ _ hxy => Subtype.ext (congrArg (Subtype.val : t → α) hxy))

/-- The subtype of `rank2Set X` is finite for every `X : ℝ`. -/
instance instFiniteRank2Set (X : ℝ) : _root_.Finite (rank2Set X) := by
  let N : ℕ := ⌊max X 0⌋₊ + 1
  have hlt : ∀ p : rank2Set X, p.1.D < N := fun p => by
    have h1 : (p.1.D : ℝ) ≤ max X 0 := _root_.le_trans p.2 (_root_.le_max_left X 0)
    have h2 : max X 0 < (⌊max X 0⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one (max X 0)
    have h3 : (p.1.D : ℝ) < ((N : ℕ) : ℝ) := by
      dsimp only [N]
      push_cast
      linarith
    exact Nat.cast_lt.mp h3
  have : ∀ d : {k : Fin N // IsNegFundDisc k.1},
      _root_.Finite (@clTorsion d.1.1 ⟨d.2⟩ 3 → Bool) := fun d => by
    have : _root_.Finite (@clTorsion d.1.1 ⟨d.2⟩ 3) := @instFiniteClTorsion d.1.1 ⟨d.2⟩ 3
    infer_instance
  let f : rank2Set X →
      Σ d : {k : Fin N // IsNegFundDisc k.1}, (@clTorsion d.1.1 ⟨d.2⟩ 3 → Bool) :=
    fun p =>
      ⟨⟨⟨p.1.D, hlt p⟩, p.1.hD⟩,
       fun x =>
         @decide ((x : ClassGroup (NumberField.RingOfIntegers (ImagQuadField p.1.D))) ∈ p.1.H)
           (Classical.propDecidable _)⟩
  refine _root_.Finite.of_injective f (fun p₁ p₂ heq => Subtype.ext ?_)
  dsimp only [f] at heq
  exact rank2Pair_eq_of_D_eq_of_ind_heq
    (congrArg (fun s => s.1.1.1) heq)
    (Sigma.mk.inj heq).2

/-- The subtype of `dyadRank2Set B` is finite for every `B : ℝ`. -/
instance instFiniteDyadRank2Set (B : ℝ) : _root_.Finite (dyadRank2Set B) :=
  finite_of_subset (dyadRank2Set_subset_rank2Set B)

/-- The subtype of `dyadV1ZeroSet B` is finite for every `B : ℝ`. -/
instance instFiniteDyadV1ZeroSet (B : ℝ) : _root_.Finite (dyadV1ZeroSet B) :=
  finite_of_subset (dyadV1ZeroSet_subset B)

/-- The subtype of `dyadM1ZeroSet B` is finite for every `B : ℝ`. -/
instance instFiniteDyadM1ZeroSet (B : ℝ) : _root_.Finite (dyadM1ZeroSet B) :=
  finite_of_subset (dyadM1ZeroSet_subset B)

/-- The subtype of `dyadNZeroSet B` is finite for every `B : ℝ`. -/
instance instFiniteDyadNZeroSet (B : ℝ) : _root_.Finite (dyadNZeroSet B) :=
  finite_of_subset (dyadNZeroSet_subset B)

/-- The subtype of `dyadNondegSet B` is finite for every `B : ℝ`. -/
instance instFiniteDyadNondegSet (B : ℝ) : _root_.Finite (dyadNondegSet B) :=
  finite_of_subset (dyadNondegSet_subset B)

theorem rank2Set_finite (X : ℝ) : (rank2Set X).Finite :=
  Set.toFinite (rank2Set X)

theorem dyadRank2Set_finite (B : ℝ) : (dyadRank2Set B).Finite :=
  Set.toFinite (dyadRank2Set B)

theorem dyadV1ZeroSet_finite (B : ℝ) : (dyadV1ZeroSet B).Finite :=
  Set.toFinite (dyadV1ZeroSet B)

theorem dyadM1ZeroSet_finite (B : ℝ) : (dyadM1ZeroSet B).Finite :=
  Set.toFinite (dyadM1ZeroSet B)

theorem dyadNZeroSet_finite (B : ℝ) : (dyadNZeroSet B).Finite :=
  Set.toFinite (dyadNZeroSet B)

theorem dyadNondegSet_finite (B : ℝ) : (dyadNondegSet B).Finite :=
  Set.toFinite (dyadNondegSet B)

theorem dyadRank2Count_eq_ncard (B : ℝ) :
    dyadRank2Count B = (dyadRank2Set B).ncard :=
  (Set.ncard_def (dyadRank2Set B)).symm

theorem dyadV1ZeroCount_eq_ncard (B : ℝ) :
    dyadV1ZeroCount B = (dyadV1ZeroSet B).ncard :=
  (Set.ncard_def (dyadV1ZeroSet B)).symm

theorem dyadM1ZeroCount_eq_ncard (B : ℝ) :
    dyadM1ZeroCount B = (dyadM1ZeroSet B).ncard :=
  (Set.ncard_def (dyadM1ZeroSet B)).symm

theorem dyadNZeroCount_eq_ncard (B : ℝ) :
    dyadNZeroCount B = (dyadNZeroSet B).ncard :=
  (Set.ncard_def (dyadNZeroSet B)).symm

theorem dyadNondegCount_eq_ncard (B : ℝ) :
    dyadNondegCount B = (dyadNondegSet B).ncard :=
  (Set.ncard_def (dyadNondegSet B)).symm

theorem rank2Count_eq_ncard (X : ℝ) :
    rank2Count X = (rank2Set X).ncard :=
  (Set.ncard_def (rank2Set X)).symm

end Cl3SecondMoment
end
