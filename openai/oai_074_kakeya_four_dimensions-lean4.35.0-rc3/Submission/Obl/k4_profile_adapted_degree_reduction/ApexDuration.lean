import Submission.Obl.k4_profile_adapted_degree_reduction.OriginalTimeBlocks
import Submission.Obl.k4_profile_adapted_degree_reduction.AtlasUpgradeBridge
import Submission.Obl.k4_profile_adapted_degree_reduction.SourcePreparation
import Submission.Obl.k4_quadratic_finite_greedy_cover.Terminal

namespace Submission.Obl.k4_profile_adapted_degree_reduction.ApexDuration

open Set MeasureTheory

noncomputable section

/-- Full original assignments on equal-length fine blocks have total prior
times duration bounded by their common old block. The number of packets does
not occur: the accepted half-open packet disjointness theorem does the packing. -/
theorem assignment_duration_budget {X ι : Type*} [MeasurableSpace X] [Fintype ι]
    (ν : Measure X) (A : ι → Set X) (j : ι → ℕ) {D start stop : ℝ} (hD : 0 < D)
    (hA : ∀ b, MeasurableSet (A b))
    (hdisj : ∀ b b', b ≠ b' → j b = j b' → Disjoint (A b) (A b'))
    (hblock : ∀ b, Icc ((j b : ℝ)/D) (((j b : ℝ)+1)/D) ⊆ Icc start stop)
    (Lines : Set X) (hLines : MeasurableSet Lines) :
    (∑ b, ν (Lines ∩ A b) * ENNReal.ofReal D⁻¹) ≤
      ENNReal.ofReal (stop-start) * ν Lines := by
  let packet (b : ι) := (Lines ∩ A b) ×ˢ Ico ((j b : ℝ)/D) (((j b : ℝ)+1)/D)
  have hp : Pairwise (fun b b' => Disjoint (packet b) (packet b')) := by
    exact Submission.Obl.k4_quadratic_finite_greedy_cover.halfOpen_packets_disjoint
      (fun b => Lines ∩ A b) j D hD (fun b b' hne hj =>
        (hdisj b b' hne hj).mono inter_subset_right inter_subset_right)
  have hm (b : ι) : MeasurableSet (packet b) := (hLines.inter (hA b)).prod measurableSet_Ico
  have hsum : ((ν.prod volume) (⋃ b, packet b)) =
      ∑ b, ν (Lines ∩ A b) * ENNReal.ofReal D⁻¹ := by
    rw [measure_iUnion hp hm, tsum_fintype]
    apply Finset.sum_congr rfl
    intro b _
    rw [Measure.prod_prod, Real.volume_Ico]
    congr 2
    ring
  have hsub : (⋃ b, packet b) ⊆ Lines ×ˢ Icc start stop := by
    intro p hp
    obtain ⟨b,hb⟩ := mem_iUnion.mp hp
    exact ⟨hb.1.1,hblock b ⟨hb.2.1,hb.2.2.le⟩⟩
  rw [← hsum]
  exact (measure_mono hsub).trans_eq (by rw [Measure.prod_prod, Real.volume_Icc, mul_comm])

/-- Arbitrarily many small apex time windows cost only their relative
duration times the original old-block line prior. The counted sets need not
be measurable; the comparison uses measurable original assignment rectangles. -/
theorem window_mass_budget {X ι : Type*} [MeasurableSpace X] [Fintype ι]
    (ν : Measure X) (A : ι → Set X) (j : ι → ℕ) {D start stop : ℝ} (hD : 0 < D)
    (hA : ∀ b, MeasurableSet (A b))
    (hdisj : ∀ b b', b ≠ b' → j b = j b' → Disjoint (A b) (A b'))
    (hblock : ∀ b, Icc ((j b : ℝ)/D) (((j b : ℝ)+1)/D) ⊆ Icc start stop)
    (Lines : Set X) (hLines : MeasurableSet Lines)
    (J : ι → Set ℝ) (fraction : ENNReal)
    (hshort : ∀ b, volume (J b) ≤ fraction * ENNReal.ofReal D⁻¹)
    (S : ι → Set (X × ℝ)) (hS : ∀ b, S b ⊆ (Lines ∩ A b) ×ˢ J b) :
    (∑ b, (ν.prod volume) (S b)) ≤
      fraction * ENNReal.ofReal (stop-start) * ν Lines := by
  calc
    _ ≤ ∑ b, ν (Lines ∩ A b) * volume (J b) :=
      Finset.sum_le_sum (fun b _ => (measure_mono (hS b)).trans (Measure.prod_prod_le _ _))
    _ ≤ ∑ b, fraction * (ν (Lines ∩ A b) * ENNReal.ofReal D⁻¹) := by
      apply Finset.sum_le_sum
      intro b _
      simpa only [mul_left_comm] using mul_le_mul' le_rfl (hshort b)
    _ = fraction * ∑ b, ν (Lines ∩ A b) * ENNReal.ofReal D⁻¹ := by rw [Finset.mul_sum]
    _ ≤ fraction * (ENNReal.ofReal (stop-start) * ν Lines) :=
      mul_le_mul' le_rfl (assignment_duration_budget ν A j hD hA hdisj hblock Lines hLines)
    _ = _ := (mul_assoc _ _ _).symm

/-- Original duration efficiency converts the absolute apex time bound to a
relative source-mass bound, without conditioning or dividing by source mass. -/
theorem relative_charge_of_efficiency {N loss : ℝ} (hN : 0 < N)
    {mass prior charge fraction : ENNReal}
    (hprior : ENNReal.ofReal (N^(-loss)) * prior ≤ 2*mass)
    (hcharge : charge ≤ fraction*prior) :
    charge ≤ (2*fraction*ENNReal.ofReal (N^loss))*mass := by
  have hcancel : ENNReal.ofReal (N^loss) * ENNReal.ofReal (N^(-loss)) = 1 := by
    rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hN.le _), ← Real.rpow_add hN,
      add_neg_cancel, Real.rpow_zero, ENNReal.ofReal_one]
  calc
    charge ≤ fraction*prior := hcharge
    _ = (fraction*ENNReal.ofReal (N^loss)) *
        (ENNReal.ofReal (N^(-loss))*prior) := by rw [mul_assoc, ← mul_assoc
          (ENNReal.ofReal (N^loss)), hcancel, one_mul]
    _ ≤ (fraction*ENNReal.ofReal (N^loss))*(2*mass) := mul_le_mul' le_rfl hprior
    _ = _ := by ring

section Actual

variable {Nk L : ℝ} {W : ℕ} {ω : Fin W → ℝ} {ν : Fin W → Measure Ln}
    {E : Fin W → Set Ev} {B : Fin W → ℝ} {m : ℕ} {s r : ℕ → ℝ}
    {T : ℕ → ℕ} {nw : ℕ → ℝ} {gain κ : ℝ}
    {Mf Df q : ℕ} {α e : ℝ} {C : ℕ}
    {lev : Fin C → ℕ} {γ : Fin C → Fin W} {j : Fin C → ℕ}
    {R : Fin C → Po} {A : Fin C → Set Ln} {F : Fin C → Set Ev}
    {H : Fin W → Set Ev} {d : AtlasData W C}
    {f : ℝ → ℝ} {κ₁ δ₀ σ : ℝ} {Mp Dp : ℕ}
    {par : Fin C → Fin C} {c u : Fin C → P2}
    {Q : Fin C → Matrix (Fin 2) (Fin 2) ℝ}
    {lst : ℕ → Fin W → Ob → Finset (Fin C)}

set_option maxHeartbeats 1000000 in
/-- Literal original-packet apex charge. Only packets of positive original
product mass are used to infer whole-block containment; endpoint-only contacts
are removed at zero cost. The source law may be the original restricted law or
any smaller measure. No capacity or posterior law is assumed. -/
theorem actual_original_window_mass_budget
    (hpath : Ψ Nk L W ω ν E B f κ₁ m s δ₀ Mp Dp σ r T nw κ C
      lev par γ j c u Q R A F lst)
    (hd : d.Valid Nk L W ω ν E B m s r T nw gain κ Mf Df q α e C lev γ j R A F H)
    (hN : 1 ≤ Nk) (hL : 0 ≤ L) (hα : 0 ≤ α)
    (a : Fin d.C₂) (Source : Set Ev) (hSF : Source ⊆ d.F₂ a)
    (Lines : Set Ln) (hLines : MeasurableSet Lines) (hSL : Source ⊆ Lines ×ˢ (univ : Set ℝ))
    (packets : Finset (Fin C)) (iFine : ℕ)
    (hlev : ∀ b ∈ packets, lev b = iFine)
    (hworld : ∀ b ∈ packets, γ b = γ (d.Χ a))
    (hdeep : (2 : ℝ)^T d.i*Nk^(d.β*L+|nw d.i|+4*α) ≤ (2 : ℝ)^T iFine)
    (J : Fin C → Set ℝ) (fraction : ENNReal)
    (hshort : ∀ b ∈ packets, volume (J b) ≤ fraction * ENNReal.ofReal (((2 : ℝ)^T iFine)⁻¹))
    (μ : Measure Ev) (hμ : μ ≤ (ν (γ (d.Χ a))).prod volume) :
    (∑ b ∈ packets, μ (Source ∩ F b ∩ ((univ : Set Ln) ×ˢ J b))) ≤
      fraction * ENNReal.ofReal (((2 : ℝ)^T d.i)⁻¹) * ν (γ (d.Χ a)) Lines := by
  classical
  let μfull : Measure Ev := (ν (γ (d.Χ a))).prod volume
  let S (b : Fin C) := Source ∩ F b ∩ ((univ : Set Ln) ×ˢ J b)
  let active := packets.filter (fun b => μfull (Source ∩ F b) ≠ 0)
  have hmem (b : ↥active) : (b : Fin C) ∈ packets := (Finset.mem_filter.mp b.property).1
  have hpositive (b : ↥active) : μfull (Source ∩ F b) ≠ 0 :=
    (Finset.mem_filter.mp b.property).2
  have hjAtlas (v : Fin d.C₂) : j (d.Χ v) < 2^T d.i := by
    have hi : lev (d.Χ v) = d.i := (hd.2.2.2.2.2.2.2.2.1 v).1
    simpa only [hi] using (hpath.2.2.2.2.2.2.2 (d.Χ v)).2.1
  have hAm (b : Fin C) : MeasurableSet (A b) := by
    obtain ⟨_,_,_,_,_,_,hA,_⟩ := (hpath.2.2.2.2.2.2.2 b).2.2
    exact hA
  have hdisj (b b' : ↥active) (hne : b ≠ b') (hj : j b = j b') :
      Disjoint (A b) (A b') := by
    exact hpath.2.2.2.2.2.2.1 b b' (Subtype.coe_injective.ne hne)
      ((hlev b (hmem b)).trans (hlev b' (hmem b')).symm)
      ((hworld b (hmem b)).trans (hworld b' (hmem b')).symm) hj
  have hblock (b : ↥active) :
      Icc ((j b : ℝ)/(2 : ℝ)^T iFine) (((j b : ℝ)+1)/(2 : ℝ)^T iFine) ⊆
        Icc ((j (d.Χ a) : ℝ)/(2 : ℝ)^T d.i) (((j (d.Χ a) : ℝ)+1)/(2 : ℝ)^T d.i) := by
    have hpos : ((ν (γ b)).prod volume) (Source ∩ F b) ≠ 0 := by
      simpa only [hworld b (hmem b)] using hpositive b
    have hc := hd.source_block_contained hpath hN hL hα hjAtlas a b (Source ∩ F b)
      (fun p hp => ⟨hSF hp.1,hp.2⟩) hpos
      (by simpa only [hlev b (hmem b)] using hdeep)
    simpa only [hlev b (hmem b)] using hc
  have hSupport (b : ↥active) : S b ⊆ (Lines ∩ A b) ×ˢ J b := by
    intro p hp
    have hf := (UpgradeBridge.geometry hpath).counted_support (b : Fin C) p hp.1.2
    exact ⟨⟨(hSL hp.1.1).1,hf.2.1⟩,hp.2.2⟩
  have hbudget := window_mass_budget (ν (γ (d.Χ a))) (fun b : ↥active => A b)
    (fun b : ↥active => j b) (by positivity : (0 : ℝ) < 2^T iFine)
    (fun b => hAm b) hdisj hblock Lines hLines (fun b : ↥active => J b) fraction
    (fun b => hshort b (hmem b)) (fun b : ↥active => S b) hSupport
  have hsum : (∑ b ∈ packets, μfull (S b)) = ∑ b : ↥active, μfull (S b) := by
    rw [Finset.sum_coe_sort active (fun b : Fin C => μfull (S b))]
    change (∑ b ∈ packets, μfull (S b)) =
      ∑ b ∈ packets.filter (fun b => μfull (Source ∩ F b) ≠ 0), μfull (S b)
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro b hb
    by_cases hpos : μfull (Source ∩ F b) ≠ 0
    · exact (if_pos hpos).symm
    · rw [if_neg hpos]
      exact measure_mono_null inter_subset_left (not_ne_iff.mp hpos)
  have hlength : (((j (d.Χ a) : ℝ)+1)/(2 : ℝ)^T d.i) -
      ((j (d.Χ a) : ℝ)/(2 : ℝ)^T d.i) = ((2 : ℝ)^T d.i)⁻¹ := by ring
  calc
    _ ≤ ∑ b ∈ packets, μfull (S b) := Finset.sum_le_sum (fun b _ => hμ (S b))
    _ = ∑ b : ↥active, μfull (S b) := hsum
    _ ≤ _ := by simpa only [hlength] using hbudget

end Actual

end
end Submission.Obl.k4_profile_adapted_degree_reduction.ApexDuration
