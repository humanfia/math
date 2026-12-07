import Submission.Obl.br3_affine_block_law_closure_rules.FramePointLaw

namespace Submission.Obl.br3_affine_block_law_closure_rules

open Finset Submission.Lib.BR3FiniteCore

namespace TiedBlockLaw

variable {x q z s σ ρ κ : ℝ} (D : TiedBlockLaw x q z s σ ρ κ)

noncomputable def middleX (vertical : Bool) (k : Fin D.M) (a : Fin D.N) : ℝ :=
  -frameX vertical (D.gridCoord k 1 a) (D.gridCoord k 2 a)

noncomputable def middleY (vertical : Bool) (k : Fin D.M) (a : Fin D.N) : ℝ :=
  frameY vertical (D.gridCoord k 1 a) (D.gridCoord k 2 a)

theorem middle_bound (hρ : 0 < ρ) (hρhalf : ρ ≤ 1 / 2)
    (vertical : Bool) (k : Fin D.M) (a : Fin D.N) :
    |D.middleX vertical k a| ≤ 1 ∧ |D.middleY vertical k a| ≤ 1 := by
  cases vertical
  · simpa [middleX, middleY, frameX, frameY] using
      And.intro (D.gridCoord_bound hρ hρhalf k 1 a) (D.gridCoord_bound hρ hρhalf k 2 a)
  · simpa [middleX, middleY, frameX, frameY] using
      And.intro (D.gridCoord_bound hρ hρhalf k 2 a) (D.gridCoord_bound hρ hρhalf k 1 a)

theorem middle_cap (hρ : 0 < ρ) (hq2 : q ≤ 2) (vertical : Bool)
    (k : Fin D.M) (hk : 0 < D.ν k) (t₁ t₂ R : ℝ) (hR : ρ ≤ R) :
    ∑ a ∈ univ.filter (fun a => |D.middleX vertical k a - t₁| ≤ R ∧
      |D.middleY vertical k a - t₂| ≤ R), D.frameLaw k a ≤ (4 * ρ ^ (-κ)) * R ^ q := by
  cases vertical
  · convert D.grid_u_cap hρ hq2 k hk (-t₁) t₂ R hR using 1
    congr 1
    ext a
    simp only [mem_filter, mem_univ, true_and, middleX, middleY, frameX, frameY,
      Bool.false_eq_true, ite_false]
    rw [show -D.gridCoord k 1 a - t₁ = -(D.gridCoord k 1 a - -t₁) by ring, abs_neg]
  · convert D.grid_u_cap hρ hq2 k hk t₂ (-t₁) R hR using 1
    congr 1
    ext a
    simp only [mem_filter, mem_univ, true_and, middleX, middleY, frameX, frameY,
      ite_true]
    rw [show -D.gridCoord k 2 a - t₁ = -(D.gridCoord k 2 a - -t₁) by ring, abs_neg]
    exact and_comm

theorem middle_grid_eq (vertical : Bool) {k : Fin D.M} {a b : Fin D.N}
    (h : D.groupBins k a 1 = D.groupBins k b 1) :
    D.middleX vertical k a = D.middleX vertical k b ∧
    D.middleY vertical k a = D.middleY vertical k b := by
  obtain ⟨h₁, h₂⟩ := D.group_one_grid_eq h
  simp only [middleX, middleY, h₁, h₂, and_self]

theorem outer_close (hρ : 0 < ρ) {k : Fin D.M} {a b : Fin D.N}
    (h₀ : D.groupBins k a 0 = D.groupBins k b 0)
    (h₂ : D.groupBins k a 2 = D.groupBins k b 2) :
    |D.o a k 0 - D.o b k 0| ≤ ρ ∧ |D.o a k 3 - D.o b k 3| ≤ ρ := by
  constructor
  · exact (GroupedBlockLaw.close_of_floor_eq hρ ((D.groupBins_eq_iff k a b 0).mp h₀ 0 rfl)).le
  · exact (GroupedBlockLaw.close_of_floor_eq hρ ((D.groupBins_eq_iff k a b 2).mp h₂ 3 rfl)).le

theorem framed_z_difference (vertical : Bool) (a : Fin D.N) (k l : Fin D.M) :
    D.o a l 3 = D.o a k 3 +
      frameX vertical (D.g l - D.g k) (D.e l - D.e k) *
        frameY vertical (D.o a k 1) (D.o a k 2) +
      frameY vertical (D.g l - D.g k) (D.e l - D.e k) *
        frameX vertical (D.o a k 1) (D.o a k 2) +
      frameX vertical (D.g l - D.g k) (D.e l - D.e k) *
        frameY vertical (D.g l - D.g k) (D.e l - D.e k) * D.o a k 0 := by
  have h := (D.change_label a k l).2.2.2
  cases vertical <;> simp [frameX, frameY] <;> linarith

end TiedBlockLaw

/-- The elementary error estimate for the middle-plane endpoint test. -/
theorem middle_projection_error {ρ sep u v slope U V GU GV X X₀ Z Z₀ Z' T : ℝ}
    (hρ : 0 ≤ ρ) (hsep : 0 < sep) (hsep1 : sep ≤ 1) (hu : sep ≤ |u|)
    (hv : |v| ≤ 1) (ha : |slope| ≤ 1) (heq : slope = v / u)
    (hU : |GU - U| ≤ ρ) (hV : |GV - V| ≤ ρ) (hX : |X - X₀| ≤ ρ)
    (hZ : |Z - Z₀| ≤ ρ) (hT : |Z' - T| ≤ ρ)
    (hchange : Z' = Z + u * V + v * U + u * v * X) :
    |GV + slope * GU - ((T - Z₀) / u - v * X₀)| ≤ 6 * ρ / sep := by
  have hu0 : 0 < |u| := hsep.trans_le hu
  have hun : u ≠ 0 := abs_pos.mp hu0
  have he : GV + slope * GU - ((T - Z₀) / u - v * X₀) =
      (GV - V) + slope * (GU - U) + ((Z' - T) + (Z₀ - Z)) / u + v * (X₀ - X) := by
    rw [heq, hchange]
    field_simp
    ring
  rw [he]
  have h₁ : |slope * (GU - U)| ≤ ρ := by
    rw [abs_mul]
    exact (mul_le_mul ha hU (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
  have h₂ : |((Z' - T) + (Z₀ - Z)) / u| ≤ 2 * ρ / sep := by
    rw [abs_div]
    calc
      _ ≤ (2 * ρ) / |u| := div_le_div_of_nonneg_right
        ((abs_add_le _ _).trans (by rw [abs_sub_comm Z₀ Z]; linarith)) hu0.le
      _ ≤ _ := div_le_div_of_nonneg_left (by positivity) hsep hu
  have h₃ : |v * (X₀ - X)| ≤ ρ := by
    rw [abs_mul, abs_sub_comm X₀ X]
    exact (mul_le_mul hv hX (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
  have ht₁ := abs_add_le (GV - V) (slope * (GU - U))
  have ht₂ := abs_add_le ((GV - V) + slope * (GU - U)) (((Z' - T) + (Z₀ - Z)) / u)
  have ht₃ := abs_add_le ((GV - V) + slope * (GU - U) +
    ((Z' - T) + (Z₀ - Z)) / u) (v * (X₀ - X))
  have hb : ρ ≤ ρ / sep := (le_div_iff₀ hsep).mpr (by nlinarith)
  have hbound : |(GV - V) + slope * (GU - U) +
      ((Z' - T) + (Z₀ - Z)) / u + v * (X₀ - X)| ≤ 3 * ρ + 2 * ρ / sep := by
    linarith only [hV, h₁, h₂, h₃, ht₁, ht₂, ht₃]
  apply hbound.trans
  simp only [div_eq_mul_inv] at hb ⊢
  nlinarith only [hb, hρ]

namespace PairDirectionData

variable {x q z s σ ρ κ ε : ℝ} {D : TiedBlockLaw x q z s σ ρ κ}
    (P : PairDirectionData D ε)

theorem middle_projection_close (hρ : 0 < ρ) (hsep1 : ρ ^ ε ≤ 1)
    {k l : Fin D.M} (hkl : 0 < P.law k l) (a₀ a b : Fin D.N)
    (h₀ : D.groupBins k a 0 = D.groupBins k a₀ 0)
    (h₂ : D.groupBins k a 2 = D.groupBins k a₀ 2)
    (h₁ : D.groupBins k a 1 = D.groupBins k b 1) :
    |D.middleY P.vertical k b - P.slope k l * D.middleX P.vertical k b -
      ((D.gridCoord l 3 a - D.o a₀ k 3) /
        frameX P.vertical (D.g l - D.g k) (D.e l - D.e k) -
      frameY P.vertical (D.g l - D.g k) (D.e l - D.e k) * D.o a₀ k 0)| ≤
        6 * ρ / ρ ^ ε := by
  obtain ⟨hx, hz⟩ := D.outer_close hρ h₀ h₂
  obtain ⟨hb₁, hb₂⟩ := D.middle_grid_eq P.vertical h₁
  rw [← hb₁, ← hb₂]
  have hv : |frameY P.vertical (D.g l - D.g k) (D.e l - D.e k)| ≤ 1 := by
    have hg := (abs_sub (D.g l) (D.g k)).trans (add_le_add (D.parameter_bound l).1 (D.parameter_bound k).1)
    have he := (abs_sub (D.e l) (D.e k)).trans (add_le_add (D.parameter_bound l).2 (D.parameter_bound k).2)
    cases P.vertical <;> simp [frameY] <;> linarith
  have hGU : |frameX P.vertical (D.gridCoord k 1 a) (D.gridCoord k 2 a) -
      frameX P.vertical (D.o a k 1) (D.o a k 2)| ≤ ρ := by
    cases P.vertical <;> simpa [frameX] using D.gridCoord_close hρ k _ a
  have hGV : |frameY P.vertical (D.gridCoord k 1 a) (D.gridCoord k 2 a) -
      frameY P.vertical (D.o a k 1) (D.o a k 2)| ≤ ρ := by
    cases P.vertical <;> simpa [frameY] using D.gridCoord_close hρ k _ a
  have hT : |D.o a l 3 - D.gridCoord l 3 a| ≤ ρ := by
    simpa only [abs_sub_comm] using D.gridCoord_close hρ l 3 a
  convert middle_projection_error hρ.le (Real.rpow_pos_of_pos hρ ε) hsep1
    (P.separated k l hkl) hv (P.slope_bound k l) (P.slope_eq k l hkl)
    hGU hGV hx hz hT (D.framed_z_difference P.vertical a k l) using 1 <;>
    simp only [TiedBlockLaw.middleX, TiedBlockLaw.middleY] <;> ring

/-- The middle-plane projected images are covered by the original free-Z
bins. Every resampled source point carries an actual physical witness. -/
theorem middle_cover (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (hsep1 : ρ ^ ε ≤ 1)
    (k : Fin D.M) (a₀ : Fin D.N) (p : Fin D.N → Fin D.M → ℝ)
    (hwitness : ∀ b l, 0 < p b l → ∃ a, 0 < D.π a l ∧ 0 < P.law k l ∧
      D.groupBins k a 0 = D.groupBins k a₀ 0 ∧
      D.groupBins k a 2 = D.groupBins k a₀ 2 ∧
      D.groupBins k a 1 = D.groupBins k b 1) (l : Fin D.M) :
    ∃ S : Finset ℝ, S.card ≤ ⌊ρ ^ (-κ) * ρ ^ (-z)⌋₊ ∧
      ∀ b, 0 < p b l → ∃ c ∈ S,
        |D.middleY P.vertical k b - P.slope k l * D.middleX P.vertical k b - c| ≤
          6 * ρ / ρ ^ ε := by
  classical
  by_cases hl : 0 < D.ν l
  · let B := (univ.filter (fun a => 0 < D.π a l)).image (fun a => ⌊D.o a l 3 / ρ⌋)
    let f := fun t : ℤ => ((ρ * (t : ℝ) - D.o a₀ k 3) /
      frameX P.vertical (D.g l - D.g k) (D.e l - D.e k) -
      frameY P.vertical (D.g l - D.g k) (D.e l - D.e k) * D.o a₀ k 0)
    refine ⟨B.image f, card_image_le.trans (Nat.le_floor (D.z_support l hl ρ le_rfl hρ1)), ?_⟩
    intro b hb
    obtain ⟨a, ha, hkl, h₀, h₂, h₁⟩ := hwitness b l hb
    refine ⟨f ⌊D.o a l 3 / ρ⌋,
      mem_image_of_mem f (mem_image_of_mem _ (mem_filter.mpr ⟨mem_univ a, ha⟩)), ?_⟩
    exact P.middle_projection_close hρ hsep1 hkl a₀ a b h₀ h₂ h₁
  · refine ⟨∅, by simp, ?_⟩
    intro b hb
    obtain ⟨a, ha, _⟩ := hwitness b l hb
    exact (hl (D.label_pos ha)).elim

end PairDirectionData

end Submission.Obl.br3_affine_block_law_closure_rules
