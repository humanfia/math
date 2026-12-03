import Submission.Obl.br3_near_extremizer_coarse_angle_selection.EdgeConditioning
import Submission.Lib.BR3PacketPreparation.Prediction

namespace Submission.Obl.br3_near_extremizer_coarse_angle_selection

open Finset
open Submission.Lib.BR3RateModel
open scoped Classical

/-- The good edge class has tag zero; its complement has tag one. -/
noncomputable def binaryTag {n m : ℕ} (good : Fin n → Fin m → Prop)
    (i : Fin n) (j : Fin m) : Fin 2 := by
  classical
  exact if good i j then 0 else 1

lemma binary_mass_zero {n m : ℕ} (p : Fin n → Fin m → ℝ)
    (good : Fin n → Fin m → Prop) :
    edgeMass p (binaryTag good) 0 = ∑ i, ∑ j, if good i j then p i j else 0 := by
  classical
  simp only [edgeMass, edgeRow, binaryTag]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  by_cases hh : good i j <;> simp [hh]

lemma binary_good_of_support {n m : ℕ} {p : Fin n → Fin m → ℝ}
    (hp : ∀ i j, 0 ≤ p i j) (good : Fin n → Fin m → Prop)
    (i : Fin n) (j : Fin m) (hij : 0 < edgeRestr p (binaryTag good) 0 i j) :
    0 < p i j ∧ good i j := by
  classical
  obtain ⟨hpij, hd⟩ := edgeRestr_support (binaryTag good) hp 0 i j hij
  refine ⟨hpij, ?_⟩
  by_contra hh
  simp [binaryTag, hh] at hd

/-- A binary class of mass at least one half retains near-maximal excess,
using the universal upper bound for the other conditional law. -/
theorem binary_retention {γ ρ a β η : ℝ} (F : FiniteCapData γ ρ a)
    (d : Fin F.n → Fin F.m → Fin 2) (hρ : 0 < ρ) (hρ1 : ρ < 1)
    (hη : 0 < η) (hnear : β - η < F.excess)
    (herror : 5 * Real.log 2 / Real.log (1 / ρ) < η)
    (hmass : 1 / 2 ≤ edgeMass F.p d 0)
    (hupper : ∀ t, 0 < edgeMass F.p d t → conditionExcess F d t ≤ β + η) :
    β - 6 * η < conditionExcess F d 0 := by
  have hPsum : edgeMass F.p d 0 + edgeMass F.p d 1 = 1 := by
    have hh := sum_edgeMass (p := F.p) d
    rw [F.prob, Fin.sum_univ_two] at hh
    exact hh
  have hm := excess_le_condition_mixture F d hρ hρ1
  rw [Fin.sum_univ_two] at hm
  have hP1 : 0 ≤ edgeMass F.p d 1 := edgeMass_nonneg d F.nonneg 1
  have hbad : edgeMass F.p d 1 * conditionExcess F d 1 ≤
      edgeMass F.p d 1 * (β + η) := by
    rcases hP1.eq_or_lt with hz | ht
    · simp [← hz]
    · exact mul_le_mul_of_nonneg_left (hupper 1 ht) hP1
  by_contra hh
  have hgood := mul_le_mul_of_nonneg_left (le_of_not_gt hh)
    (edgeMass_nonneg d F.nonneg 0)
  have hstrong : edgeMass F.p d 0 * (β - 6 * η) +
      edgeMass F.p d 1 * (β + η) ≤ β - 2 * η := by
    rw [show edgeMass F.p d 1 = 1 - edgeMass F.p d 0 by linarith]
    nlinarith [mul_nonneg (show 0 ≤ edgeMass F.p d 0 - 1 / 2 by linarith) hη.le]
  have hbound : F.excess < β - η := by linarith
  exact (not_lt_of_ge hbound.le hnear)

/-- The output law uses precisely the original particle and label indices. -/
structure SelectedLaw {γ ρ a : ℝ} (F : FiniteCapData γ ρ a) (K : ℝ) where
  q : Fin F.n → Fin F.m → ℝ
  μ : Fin F.n → ℝ
  ν : Fin F.m → ℝ
  h : ℝ
  u : Fin F.n → ℂ
  nonneg : ∀ i j, 0 ≤ q i j
  prob : (∑ i, ∑ j, q i j) = 1
  row : ∀ i, μ i = ∑ j, q i j
  col : ∀ j, ν j = ∑ i, q i j
  support : ∀ i j, 0 < q i j → 0 < F.p i j
  unit : ∀ i, ‖u i‖ = 1
  angle : ∀ i j, 0 < q i j → |(F.r j * star (u i)).im| ≤
    16 * ρ ^ (max (a - K) 0)
  cap : CapMassBound ρ γ (1 + a) μ F.V F.A₀ h

noncomputable def SelectedLaw.excess {γ ρ a : ℝ} {F : FiniteCapData γ ρ a} {K : ℝ}
    (S : SelectedLaw F K) : ℝ :=
  (1 - γ) * a - logTransport S.q S.μ S.ν F.c / Real.log (1 / ρ) - S.h

/-- Once a predictable angular event has mass at least one half, the
universal bound supplies a supported replacement at loss `6 η`. -/
theorem selection_of_half_mass_predictor {γ β E η : ℝ}
    (H : FiniteBound γ β E) (hη : 0 < η) :
    ∃ ρ₀ : ℝ, 0 < ρ₀ ∧ ∀ ρ : ℝ, 0 < ρ → ρ < min ρ₀ 1 →
      ∀ a : ℝ, 0 ≤ a → a ≤ E → ∀ F : FiniteCapData γ ρ a,
      β - η < F.excess → ∀ K : ℝ, ∀ u : Fin F.n → ℂ,
      (∀ i, ‖u i‖ = 1) →
      (1 / 2 ≤ ∑ i, ∑ j, if |(F.r j * star (u i)).im| ≤
        16 * ρ ^ (max (a - K) 0) then F.p i j else 0) →
      ∃ S : SelectedLaw F K, β - 6 * η < S.excess := by
  classical
  obtain ⟨ρ₁, hρ₁, Hρ⟩ := H η hη
  obtain ⟨ρ₂, hρ₂, Herr⟩ :=
    Submission.Lib.BR3Transport.exists_precision_threshold (C := 5 * Real.log 2) hη
  refine ⟨min ρ₁ ρ₂, lt_min hρ₁ hρ₂, ?_⟩
  intro ρ hρ hρ₀ a ha haE F hnear K u hu hmass
  have hρ1 : ρ < 1 := hρ₀.trans_le (min_le_right _ _)
  have hρsmall : ρ < min ρ₁ 1 := by
    exact lt_min (hρ₀.trans_le ((min_le_left _ _).trans (min_le_left _ _))) hρ1
  have hρerr : ρ < min ρ₂ 1 := by
    exact lt_min (hρ₀.trans_le ((min_le_left _ _).trans (min_le_right _ _))) hρ1
  let good (i : Fin F.n) (j : Fin F.m) : Prop :=
    |(F.r j * star (u i)).im| ≤ 16 * ρ ^ (max (a - K) 0)
  let d := binaryTag good
  have hmass' : 1 / 2 ≤ edgeMass F.p d 0 := by
    rw [binary_mass_zero]
    exact hmass
  have ht : 0 < edgeMass F.p d 0 := by linarith
  have hupper (t : Fin 2) (ht : 0 < edgeMass F.p d t) :
      conditionExcess F d t ≤ β + η :=
    Hρ ρ hρ hρsmall a ha haE (conditionData F d t hρ hρ1 ht)
  have hs := binary_retention F d hρ hρ1 hη hnear (Herr ρ hρ hρerr) hmass' hupper
  let S : SelectedLaw F K :=
    { q := edgeRestr F.p d 0
      μ := fun i => ∑ j, edgeRestr F.p d 0 i j
      ν := fun j => ∑ i, edgeRestr F.p d 0 i j
      h := F.h + Real.log (1 / edgeMass F.p d 0) / Real.log (1 / ρ)
      u := u
      nonneg := edgeRestr_nonneg d F.nonneg 0
      prob := edgeRestr_prob d 0 ht
      row := fun _ => rfl
      col := fun _ => rfl
      support := fun i j hij => (binary_good_of_support F.nonneg good i j hij).1
      unit := hu
      angle := fun i j hij => (binary_good_of_support F.nonneg good i j hij).2
      cap := (conditionData F d 0 hρ hρ1 ht).cap }
  exact ⟨S, hs⟩

/-- Probability of angular agreement for two labels sampled independently
conditional on the exact particle. -/
noncomputable def pairNear {γ ρ a : ℝ} (F : FiniteCapData γ ρ a) (K : ℝ) : ℝ :=
  ∑ i, ∑ j, ∑ l, if |(F.r l * star (F.r j)).im| ≤ 16 * ρ ^ (max (a - K) 0)
    then F.p i j * F.p i l / F.μ i else 0

lemma predictor_of_half_pair {γ ρ a : ℝ} (F : FiniteCapData γ ρ a) (K : ℝ)
    (hh : 1 / 2 ≤ pairNear F K) :
    ∃ u : Fin F.n → ℂ, (∀ i, ‖u i‖ = 1) ∧
      (1 / 2 ≤ ∑ i, ∑ j, if |(F.r j * star (u i)).im| ≤
        16 * ρ ^ (max (a - K) 0) then F.p i j else 0) := by
  classical
  haveI : Nonempty (Fin F.m) := by
    by_contra hm
    haveI : IsEmpty (Fin F.m) := not_nonempty_iff.mp hm
    have hp := F.prob
    simp at hp
  obtain ⟨f, hf⟩ := Submission.Lib.BR3PacketPreparation.exists_predictor_of_conditional_copies
    F.p F.nonneg (fun j l => |(F.r l * star (F.r j)).im| ≤
      16 * ρ ^ (max (a - K) 0))
  refine ⟨fun i => F.r (f i), fun i => (F.time (f i)).2, hh.trans ?_⟩
  simpa only [pairNear, F.row] using hf

theorem selection_of_half_pair {γ β E η : ℝ}
    (H : FiniteBound γ β E) (hη : 0 < η) :
    ∃ ρ₀ : ℝ, 0 < ρ₀ ∧ ∀ ρ : ℝ, 0 < ρ → ρ < min ρ₀ 1 →
      ∀ a : ℝ, 0 ≤ a → a ≤ E → ∀ F : FiniteCapData γ ρ a,
      β - η < F.excess → ∀ K : ℝ, 1 / 2 ≤ pairNear F K →
      ∃ S : SelectedLaw F K, β - 6 * η < S.excess := by
  obtain ⟨ρ₀, hρ₀, Hρ⟩ := selection_of_half_mass_predictor H hη
  refine ⟨ρ₀, hρ₀, ?_⟩
  intro ρ hρ hρsmall a ha haE F hnear K hpair
  obtain ⟨u, hu, hm⟩ := predictor_of_half_pair F K hpair
  exact Hρ ρ hρ hρsmall a ha haE F hnear K u hu hm

end Submission.Obl.br3_near_extremizer_coarse_angle_selection
