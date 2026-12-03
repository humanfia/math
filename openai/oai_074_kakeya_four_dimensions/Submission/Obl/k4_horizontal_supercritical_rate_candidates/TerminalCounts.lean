import Submission.Obl.k4_horizontal_supercritical_rate_candidates.Boxes
import Submission.Obl.k4_horizontal_supercritical_rate_candidates.Grid
import Submission.Obl.k4_horizontal_supercritical_rate_candidates.Mass

namespace Submission.Obl.k4_horizontal_supercritical_rate_candidates

open Set MeasureTheory

noncomputable section

/-- Whole true-label witnesses meeting one small reference box are counted
using their original floors and the original spatial cell caps. -/
theorem whole_witness_count_from_contacts {Ω ι γ : Type*}
    [MeasurableSpace Ω] [DecidableEq γ]
    (μ : Measure Ω) (S : Finset ι) (j : ι → γ) (W : ι → Set Ω)
    (x : Ω → Fin 3 → ℝ) (f : Ω → ℝ) (c : ι → Fin 5 → ℝ)
    {δ q K X C m p r v τ : ℝ}
    (hδ : 0 < δ) (hq : 0 < q) (hq₁ : 2 * q ≤ 1) (hδq : δ ≤ q ^ 2)
    (hK : 1 ≤ K) (hX : 0 ≤ X) (hC : 0 ≤ C) (hm : 0 ≤ m)
    (hp : |p| ≤ K) (hv : |v| ≤ K) (hτ : |τ| ≤ K)
    (hW : ∀ i ∈ S, MeasurableSet (W i))
    (hdisj : ∀ i ∈ S, ∀ i' ∈ S, i ≠ i' → j i = j i' → Disjoint (W i) (W i'))
    (hfloor : ∀ i ∈ S, ENNReal.ofReal m ≤ μ (W i))
    (hc : ∀ i ∈ S, |c i 1| ≤ K ∧ |c i 3 + c i 0 + τ * c i 1| ≤ K * q ∧
      |c i 4 - τ| ≤ K * q)
    (hspan : ∀ i ∈ S, ∀ z ∈ W i, ∀ z' ∈ W i, |x z 0 - x z' 0| ≤ q)
    (hbox : ∀ i ∈ S, ∀ z ∈ W i,
      |x z 1 - c i 0 - x z 0 * c i 1| ≤ K * q ∧
      |x z 2 - c i 2 - x z 0 * c i 3 - c i 4 * x z 1| ≤ K * q ^ 2 ∧ |f z| ≤ X)
    (hcontact : ∀ i ∈ S, ∃ z ∈ W i, |x z 0 - τ| ≤ q ∧
      |x z 1 - (p + x z 0 * v)| ≤ K * q ∧
      |x z 2 - (r - x z 0 * p) - τ * (x z 1 - (p + x z 0 * v))| ≤ K * q ^ 2)
    (hcap : ∀ z k, μ {a | (fun i => ⌊x a i / δ⌋) = z ∧ ⌊f a⌋ = k} ≤
      ENNReal.ofReal (C * δ ^ 3)) :
    (S.card : ℝ) * m ≤ ((S.image j).card : ℝ) *
      (819 * (12 * K ^ 2) ^ 3 * (2 * q) ^ 4 * (2 * X + 5) * C) := by
  let H := 12 * K ^ 2
  let E : Set Ω := {z | |x z 0 - τ| ≤ 2 * q ∧
    |x z 1 - (p + x z 0 * v)| ≤ H * (2 * q) ∧
    |x z 2 - (r - x z 0 * p) - τ * (x z 1 - (p + x z 0 * v))| ≤ H * (2 * q) ^ 2 ∧
    |f z| ≤ X}
  have hK₀ : 0 ≤ K := zero_le_one.trans hK
  have hKsq : K ≤ K ^ 2 := by nlinarith only [hK]
  have hH : 1 ≤ H := by dsimp [H]; nlinarith only [hK, hKsq]
  have hH₀ : 0 ≤ H := zero_le_one.trans hH
  have hKH : K ≤ H := by dsimp [H]; nlinarith only [hK₀, hKsq]
  have h5 : 5 * K ≤ 2 * H := by dsimp [H]; nlinarith only [hK₀, hKsq]
  have hδq' : δ ≤ (2 * q) ^ 2 := by nlinarith only [hδq, sq_nonneg q]
  have hsub : ∀ i ∈ S, W i ⊆ E := by
    intro i hi z hz
    obtain ⟨z₀, hz₀, ht₀, hZ₀, hY₀⟩ := hcontact i hi
    obtain ⟨hc₁, halign, htilt⟩ := hc i hi
    obtain ⟨hZ, hY, hf⟩ := hbox i hi z hz
    obtain ⟨hZb₀, hYb₀, _⟩ := hbox i hi z₀ hz₀
    have hspan' := hspan i hi z hz z₀ hz₀
    have hout := horizontal_box_from_contact (c i) p r v τ
      (x z 0) (x z₀ 0) (x z 1) (x z 2) (x z₀ 1) (x z₀ 2) K q
      hK hq.le hc₁ hv halign htilt hspan' (by simpa only [abs_sub_comm] using ht₀)
      hZ hY hZb₀ hYb₀ hZ₀ hY₀
    refine ⟨(abs_sub_le _ (x z₀ 0) _).trans (by linarith only [hspan', ht₀]), ?_, ?_, hf⟩
    · exact hout.1.trans (by nlinarith only [mul_le_mul_of_nonneg_right h5 hq.le])
    · apply hout.2.trans
      dsimp only [H]
      nlinarith only [mul_nonneg (by positivity : 0 ≤ 12 * K ^ 2) (sq_nonneg q)]
  let V := 819 * H ^ 3 * (2 * q) ^ 4 * (2 * X + 5) * C
  have hV : 0 ≤ V := by dsimp [V]; positivity
  have hEcap : μ E ≤ ENNReal.ofReal V := by
    simpa only [V, mul_one] using horizontal_box_joint_bound μ x f E
      hδ (by positivity : 0 < 2 * q) hq₁ hδq' hH hX hC τ p r v τ
      (hp.trans hKH) (hv.trans hKH) (hτ.trans hKH) (fun _ hz => hz) 1
      (fun z k => by simpa only [mul_one] using hcap z k)
  exact whole_witness_count μ S j W E hm hV hW hdisj hsub hfloor hEcap

/-- A scalar time cell no wider than a true block meets only boundedly many
integer block indices, including closed-block endpoints. -/
theorem card_block_indices_of_contacts {ι : Type*} (S : Finset ι) (j : ι → ℤ)
    {q σ τ : ℝ} (hq : 0 < q) (hσ : σ ≤ q)
    (hcontact : ∀ i ∈ S, ∃ t : ℝ, |t - τ| ≤ σ ∧
      (j i : ℝ) * q ≤ t ∧ t ≤ ((j i : ℝ) + 1) * q) :
    ((S.image j).card : ℝ) ≤ 9 := by
  have hsub : S.image j ⊆ intervalBins q τ (2 * q) := by
    intro k hk
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hk
    obtain ⟨t, ht, hl, hu⟩ := hcontact i hi
    have hx : |(j i : ℝ) * q - τ| ≤ 2 * q := by
      rw [abs_le] at ht ⊢
      constructor <;> linarith only [ht.1, ht.2, hl, hu, hσ, hq]
    have hm := mem_intervalBins hq hx
    have heq : (j i : ℝ) * q / q = j i := by field_simp
    simpa only [heq, Int.floor_intCast] using hm
  calc
    _ ≤ ((intervalBins q τ (2 * q)).card : ℝ) :=
      Nat.cast_le.mpr (Finset.card_le_card hsub)
    _ ≤ 2 * (2 * q) / q + 5 := card_intervalBins hq (by positivity) τ
    _ = 9 := by field_simp <;> norm_num

end

end Submission.Obl.k4_horizontal_supercritical_rate_candidates
