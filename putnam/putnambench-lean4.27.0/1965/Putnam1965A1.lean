import Mathlib

open EuclideanGeometry Real

private lemma angle_eq_or_angle_add_eq_pi_of_collinear
    {a b c d : EuclideanSpace ℝ (Fin 2)}
    (hcol : Collinear ℝ ({c, b, d} : Set (EuclideanSpace ℝ (Fin 2))))
    (hc : c ≠ b) (hd : d ≠ b) :
    ∠ a b d = ∠ a b c ∨ ∠ a b c + ∠ a b d = π := by
  rcases (collinear_iff_eq_or_eq_or_angle_eq_zero_or_angle_eq_pi).1 hcol with
    hcb | hdb | hzero | hpi
  · exact (hc hcb).elim
  · exact (hd hdb).elim
  · left
    rcases (angle_eq_zero_iff_ne_and_wbtw).1 hzero with ⟨_, hw⟩ | ⟨_, hw⟩
    · exact (hw.angle_eq_right a hc).symm
    · exact hw.angle_eq_right a hd
  · right
    exact angle_add_angle_eq_pi_of_angle_eq_pi a hpi

noncomputable abbrev putnam_1965_a1_solution : ℝ := Real.pi / 15
-- Real.pi / 15
/--
Let $\triangle ABC$ satisfy $\angle CAB < \angle BCA < \frac{\pi}{2} < \angle ABC$. If the bisector of the external angle at $A$ meets line $BC$ at $P$, the bisector of the external angle at $B$ meets line $CA$ at $Q$, and $AP = BQ = AB$, find $\angle CAB$.
-/
theorem putnam_1965_a1
(A B C X Y : EuclideanSpace ℝ (Fin 2))
(hABC : ¬Collinear ℝ {A, B, C})
(hangles : ∠ C A B < ∠ B C A ∧ ∠ B C A < π/2 ∧ π/2 < ∠ A B C)
(hX : Collinear ℝ {X, B, C} ∧ ∠ X A B = (π - ∠ C A B)/2 ∧ dist A X = dist A B)
(hY : Collinear ℝ {Y, C, A} ∧ ∠ Y B C = (π - ∠ A B C)/2 ∧ dist B Y = dist A B)
: ∠ C A B = putnam_1965_a1_solution :=
by
  rw [putnam_1965_a1_solution]
  rcases hangles with ⟨hαγ, hγ_lt, hβ_gt⟩
  rcases hX with ⟨hXcol, hXang, hXdist⟩
  rcases hY with ⟨hYcol, hYang, hYdist⟩
  set α : ℝ := ∠ C A B
  set β : ℝ := ∠ A B C
  set γ : ℝ := ∠ B C A
  have hAB : A ≠ B := ne₁₂_of_not_collinear hABC
  have hAC : A ≠ C := ne₁₃_of_not_collinear hABC
  have hBC : B ≠ C := ne₂₃_of_not_collinear hABC
  have hαγ' : α < γ := by simpa [α, γ] using hαγ
  have hγ_lt' : γ < π / 2 := by simpa [γ] using hγ_lt
  have hβ_gt' : π / 2 < β := by simpa [β] using hβ_gt
  have hα_lt_half : α < π / 2 := lt_trans hαγ' hγ_lt'
  have hγ_nonneg : 0 ≤ γ := by simpa [γ] using angle_nonneg B C A
  have hsum : β + γ + α = π := by
    simpa [β, γ, α] using angle_add_angle_add_angle_eq_pi C hAB.symm
  have hXang' : ∠ X A B = (π - α) / 2 := by simpa [α] using hXang
  have hYang' : ∠ Y B C = (π - β) / 2 := by simpa [β] using hYang

  have hAX : A ≠ X := by
    intro hAXeq
    have hdist : dist A B = 0 := by
      rw [← hXdist, hAXeq, dist_self]
    exact hAB (dist_eq_zero.1 hdist)
  have hXB : X ≠ B := by
    intro hXB
    have hzero : ∠ X A B = 0 := by
      simpa [hXB] using angle_self_of_ne hAB.symm
    have hpos : 0 < (π - α) / 2 := by
      linarith [hα_lt_half, Real.pi_pos]
    linarith
  have hbaseX : ∠ B X A = ∠ A B X := by
    have h := angle_eq_angle_of_dist_eq (p₁ := A) (p₂ := X) (p₃ := B) hXdist
    simpa [angle_comm] using h
  have hsumX : ∠ X A B + ∠ A B X + ∠ B X A = π := by
    exact angle_add_angle_add_angle_eq_pi B hAX
  have hABX_eq : ∠ A B X = (π + α) / 4 := by
    linarith
  have hlinX : 3 * α + 4 * γ = π := by
    have hXcol' : Collinear ℝ ({C, B, X} : Set (EuclideanSpace ℝ (Fin 2))) := by
      simpa [Set.insert_comm, Set.pair_comm] using hXcol
    rcases angle_eq_or_angle_add_eq_pi_of_collinear (a := A) (b := B) (c := C) (d := X)
        hXcol' hBC.symm hXB with hsame | hop
    · have hβ_eq : β = ∠ A B X := by
        simpa [β] using hsame.symm
      have hβ_lt : β < π / 2 := by
        rw [hβ_eq, hABX_eq]
        linarith [hα_lt_half]
      linarith
    · have hop' : β + ∠ A B X = π := by
        simpa [β] using hop
      linarith

  have hBY : B ≠ Y := by
    have hpos : 0 < dist B Y := by
      simpa [hYdist] using dist_pos.2 hAB
    exact dist_pos.1 hpos
  have hYA : Y ≠ A := by
    intro hYA
    have hβ_eq : β = (π - β) / 2 := by
      simpa [β, hYA] using hYang
    linarith [hβ_gt', Real.pi_pos]
  have hbaseY : ∠ B Y A = ∠ B A Y := by
    have hdist : dist B Y = dist B A := by
      simpa [dist_comm] using hYdist
    exact angle_eq_angle_of_dist_eq (p₁ := B) (p₂ := Y) (p₃ := A) hdist
  have hsumY : ∠ A B Y + ∠ B A Y + ∠ B A Y = π := by
    have h := angle_add_angle_add_angle_eq_pi Y hAB.symm
    linarith [hbaseY, angle_comm Y A B]
  have hBAY_eq : ∠ B A Y = α := by
    have hYcolA : Collinear ℝ ({C, A, Y} : Set (EuclideanSpace ℝ (Fin 2))) := by
      simpa [Set.insert_comm, Set.pair_comm] using hYcol
    rcases angle_eq_or_angle_add_eq_pi_of_collinear (a := B) (b := A) (c := C) (d := Y)
        hYcolA hAC.symm hYA with hsame | hop
    · simpa [α, angle_comm] using hsame
    · have hop' : α + ∠ B A Y = π := by
        simpa [α, angle_comm] using hop
      have hnonneg : 0 ≤ ∠ A B Y := angle_nonneg A B Y
      linarith
  have hABY_eq : ∠ A B Y = π - 2 * α := by
    linarith
  have hlinY : γ = 3 * α := by
    rcases hYcol.wbtw_or_wbtw_or_wbtw with hYCA | hCAY | hAYC
    · have hadd : ∠ A B C + ∠ C B Y = ∠ A B Y := by
        exact angle_add_of_ne_of_ne hAB.symm hBY hYCA.symm
      have hdelta : ∠ C B Y = (π - β) / 2 := by
        rw [angle_comm]
        exact hYang'
      have hcase : β + (π - β) / 2 = π - 2 * α := by
        linarith
      linarith
    · have hadd : ∠ C B A + ∠ A B Y = ∠ C B Y := by
        exact angle_add_of_ne_of_ne hBC hBY hCAY
      have hdelta : ∠ C B Y = (π - β) / 2 := by
        rw [angle_comm]
        exact hYang'
      have hCBA : ∠ C B A = β := by
        simpa [β] using angle_comm C B A
      linarith [hβ_gt', hα_lt_half, Real.pi_pos]
    · have hadd : ∠ A B Y + ∠ Y B C = ∠ A B C := by
        exact angle_add_of_ne_of_ne hAB.symm hBC hAYC
      have hcase : π - 2 * α + (π - β) / 2 = β := by
        linarith
      have hbad : α = 3 * γ := by
        linarith
      linarith
  have hα : α = π / 15 := by
    linarith
  simpa [α] using hα
