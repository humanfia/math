import Submission.Obl.k4_general_parent_projected_layers.Caps
import Submission.Lib.K4AffineMeshCaps.Transport

namespace Submission.Obl.k4_general_parent_projected_layers

open MeasureTheory Set
open scoped ENNReal
open Submission.Lib.K4MovingMeshBoxes

noncomputable section

theorem group_transverse {b : Fin 6 → ℝ} {chi g : ℝ} {tag gamma : Fin 2 → ℤ}
    (hg : 0 < g) (hb : group b chi g tag gamma) :
    |b 1 - (gamma 0 : ℝ) * g| ≤ g ∧ |b 4 - (gamma 1 : ℝ) * g| ≤ g := by
  have he := Submission.Obl.k4_scalar_coefficient_clustering.floor_scaled_error hg
  have h₀ := he (b 1)
  have h₁ := he (b 4)
  rw [hb.2.2.1, mul_comm g] at h₀
  rw [hb.2.2.2, mul_comm g] at h₁
  exact ⟨h₀, h₁⟩

/-- Whole-group mass, with the original palette weight unchanged. This gives
the lower fixed-power bound for the scalar density ratio after conditioning. -/
theorem group_total_cap {α : Type*} [MeasurableSpace α]
    (μ : Measure (α × ℝ)) (b : α → Fin 6 → ℝ) (signal : α × ℝ → ℝ)
    {delta chi g L K C : ℝ} (tag gamma : Fin 2 → ℤ) {W : ℝ≥0∞} (hW : W ≠ ⊤)
    (hd : 0 < delta) (hc : 0 < chi) (hg : 0 < g)
    (hd1 : delta ≤ 1) (hdc : delta ≤ 2 * chi) (hdg : delta ≤ 2 * g)
    (hL : 0 ≤ L) (hK : 0 ≤ K) (hC : 0 ≤ C)
    (hz₁ : |(tag 0 : ℝ) * chi| ≤ L) (hy₁ : |(gamma 1 : ℝ) * g| ≤ L)
    (hmz : L * delta ≤ 2 * chi) (hmy : L * delta ≤ 2 * g)
    (htime : ∀ᵐ p ∂μ, p.2 ∈ Icc (0 : ℝ) 1)
    (hbound : ∀ᵐ p ∂μ, |signal p| ≤ K)
    (hcap : ∀ (q : Fin 3 → ℤ) (j : ℤ),
      μ {p | baseMesh delta (basePoint (b p.1) p.2) = q ∧
        ⌊signal p⌋ = j ∧ ⌊b p.1 3 / chi⌋ = tag 0} ≤
          ENNReal.ofReal (C * delta ^ 3) * W) :
    μ {p | group (b p.1) chi g tag gamma} ≤
      ENNReal.ofReal (2400 * (4 * K + 2) * C * chi * g) * W := by
  let condition := fun p : α × ℝ => ⌊b p.1 3 / chi⌋ = tag 0
  have hcap' (q : Fin 3 → ℤ) (j : ℤ) :
      μ {p | baseMesh delta (basePoint (b p.1) p.2) = q ∧
        ⌊signal p / 1⌋ = j ∧ condition p} ≤
          ENNReal.ofReal ((C * W.toReal) * delta ^ 3) := by
    have Hcap : μ {p | baseMesh delta (basePoint (b p.1) p.2) = q ∧
        ⌊signal p / 1⌋ = j ∧ condition p} ≤ ENNReal.ofReal (C * delta ^ 3) * W := by
      simpa only [div_one] using hcap q j
    apply Hcap.trans_eq
    rw [show (C * W.toReal) * delta ^ 3 = (C * delta ^ 3) * W.toReal by ring]
    symm
    rw [ENNReal.ofReal_mul (by positivity : 0 ≤ C * delta ^ 3), ENNReal.ofReal_toReal hW]
  have hbase (q : Fin 3 → ℤ) :
      μ {p | baseMesh delta (basePoint (b p.1) p.2) = q ∧ condition p} ≤
        ENNReal.ofReal (((4 * K + 2) * C * W.toReal) * delta ^ 3) := by
    have H := Submission.Lib.K4AffineMeshCaps.base_cell_cap_of_bounded_signal μ
      (fun p => basePoint (b p.1) p.2) signal condition hd (by norm_num : (0 : ℝ) < 1)
      hK (mul_nonneg hC ENNReal.toReal_nonneg) (hbound.mono (fun _ h _ => h)) hcap' q
    convert H using 1
    congr 1
    ring
  let center : Fin 2 → ℝ := ![(tag 1 : ℝ) * chi, (gamma 0 : ℝ) * g]
  let velocity : Fin 2 → ℝ := ![(tag 0 : ℝ) * chi, (gamma 1 : ℝ) * g]
  let width : Fin 2 → ℝ := ![2 * chi, 2 * g]
  have hv (i : Fin 2) : |velocity i| ≤ L := by fin_cases i <;> assumption
  have hdw (i : Fin 2) : delta ≤ width i := by fin_cases i <;> assumption
  have hmove (i : Fin 2) : L * delta ≤ width i := by fin_cases i <;> assumption
  have hgeom : {p | group (b p.1) chi g tag gamma} ≤ᵐ[μ]
      {p | basePoint (b p.1) p.2 ∈ movingBox 0 1 center velocity width ∧ condition p} := by
    filter_upwards [htime] with p ht hp
    have ht1 : |p.2| ≤ 1 := by rw [abs_of_nonneg ht.1]; exact ht.2
    refine ⟨⟨?_, ?_⟩, hp.1⟩
    · simpa only [basePoint, Matrix.cons_val_zero, sub_zero] using ht1
    · intro i
      fin_cases i
      · have hm := group_major hc hp
        change |b p.1 0 + p.2 * b p.1 3 - ((tag 1 : ℝ) * chi + p.2 * ((tag 0 : ℝ) * chi))| ≤ 2 * chi
        have heq : b p.1 0 + p.2 * b p.1 3 - ((tag 1 : ℝ) * chi + p.2 * ((tag 0 : ℝ) * chi)) =
            (b p.1 0 - (tag 1 : ℝ) * chi) + p.2 * (b p.1 3 - (tag 0 : ℝ) * chi) := by ring
        rw [heq]
        calc
          _ ≤ |b p.1 0 - (tag 1 : ℝ) * chi| + |p.2| * |b p.1 3 - (tag 0 : ℝ) * chi| := by
            rw [← abs_mul]; exact abs_add_le _ _
          _ ≤ chi + 1 * chi := add_le_add hm.1 (mul_le_mul ht1 hm.2 (abs_nonneg _) zero_le_one)
          _ = _ := by ring
      · have hm := group_transverse hg hp
        change |b p.1 1 + p.2 * b p.1 4 - ((gamma 0 : ℝ) * g + p.2 * ((gamma 1 : ℝ) * g))| ≤ 2 * g
        have heq : b p.1 1 + p.2 * b p.1 4 - ((gamma 0 : ℝ) * g + p.2 * ((gamma 1 : ℝ) * g)) =
            (b p.1 1 - (gamma 0 : ℝ) * g) + p.2 * (b p.1 4 - (gamma 1 : ℝ) * g) := by ring
        rw [heq]
        calc
          _ ≤ |b p.1 1 - (gamma 0 : ℝ) * g| + |p.2| * |b p.1 4 - (gamma 1 : ℝ) * g| := by
            rw [← abs_mul]; exact abs_add_le _ _
          _ ≤ g + 1 * g := add_le_add hm.1 (mul_le_mul ht1 hm.2 (abs_nonneg _) zero_le_one)
          _ = _ := by ring
  have H := measure_movingBox_of_cell_cap μ (fun p => basePoint (b p.1) p.2) condition hd hd1 hL
    (by positivity : 0 ≤ (4 * K + 2) * C * W.toReal) 0 center velocity width hv hdw hmove hbase
  apply (measure_mono_ae hgeom).trans
  apply H.trans_eq
  dsimp [width]
  rw [show 600 * ((4 * K + 2) * C * W.toReal) * 1 * (2 * chi) * (2 * g) =
      (2400 * (4 * K + 2) * C * chi * g) * W.toReal by ring,
    ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_toReal hW]

end

end Submission.Obl.k4_general_parent_projected_layers
