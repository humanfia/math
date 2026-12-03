import Submission.Obl.br3_heavy_transverse_projection_grid.FiberCore
import Submission.Obl.br3_heavy_transverse_projection_grid.PopularTransverse

namespace Submission.Obl.br3_heavy_transverse_projection_grid

set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 4096

/-- Heavy transverse common-grid selection from a family of bad projections. -/
theorem _root_.Submission.br3_heavy_transverse_projection_grid :
    ∀ t k : ℝ, 0 < t → t < 2 → 0 < k → k ≤ 1 →
    ∀ σ : ℝ, 0 < σ → ∃ e h d : ℝ, 0 < e ∧ 0 < h ∧ 0 < d ∧
    ∀ δ : ℝ, 0 < δ → δ < d →
    ∀ P : Finset (EuclideanSpace ℝ (Fin 2)), P.Nonempty →
    ∀ S : Finset ℝ, S.Nonempty → (∀ a ∈ S, a ∈ Set.Icc (0 : ℝ) 1) →
    (∀ y r : ℝ, δ ≤ r → r ≤ 1 →
      ((S.filter (fun a => |a-y| ≤ r)).card : ℝ) ≤ δ ^ (-h) * r ^ k * S.card) →
    (∀ a ∈ S, ∀ y r : ℝ, δ ≤ r → r ≤ 1 →
      ((P.filter (fun x => |x 1-a*x 0-y| ≤ r)).card : ℝ) ≤ δ ^ (-h) * r ^ (k/8) * P.card) →
    ∀ Q : ℝ → Finset (EuclideanSpace ℝ (Fin 2)),
    (∀ a ∈ S, Q a ⊆ P ∧ δ ^ e * P.card ≤ ((Q a).card : ℝ) ∧
      (((Q a).image (fun x => ⌊(x 1-a*x 0)/δ⌋)).card : ℝ) < δ ^ (-t/2-e)) →
    ∃ a0 ∈ S, ∃ a1 ∈ S, δ ^ σ ≤ |a1-a0| ∧
    ∃ R : Finset (EuclideanSpace ℝ (Fin 2)), R ⊆ P ∧
      (∀ b ∈ ({a0,a1} : Finset ℝ),
        ((R.image (fun x => δ * (Int.floor ((x 1-b*x 0)/δ) : ℝ))).card : ℝ) ≤ δ ^ (-t/2-σ) ∧
        ∀ y r : ℝ, δ ≤ r → r ≤ 1 →
          (((R.image (fun x => δ * (Int.floor ((x 1-b*x 0)/δ) : ℝ))).filter
            (fun x => |x-y| ≤ r)).card : ℝ) ≤ δ ^ (-t/2-σ) * r ^ (k/16)) ∧
      ∃ T : Finset ℝ, T ⊆ S ∧ T.Nonempty ∧
        (∀ y r : ℝ, δ ≤ r → r ≤ 1 →
          ((T.filter (fun a => |a-y| ≤ r)).card : ℝ) ≤ δ ^ (-σ) * r ^ k * T.card) ∧
        ∃ F : ℝ → Finset (EuclideanSpace ℝ (Fin 2)),
          ∀ a ∈ T, F a ⊆ R ∧ δ ^ σ * P.card ≤ ((F a).card : ℝ) ∧
            (((F a).image (fun x => ⌊(x 1-a*x 0)/δ⌋)).card : ℝ) < δ ^ (-t/2-σ) := by
  classical
  intro t k ht ht2 hk hk1 σ hσ
  let τ := min σ (1 / 2)
  have hτ : 0 < τ := lt_min hσ (by norm_num)
  have hτσ : τ ≤ σ := min_le_left _ _
  have hτ1 : τ ≤ 1 := (min_le_right _ _).trans (by norm_num)
  let β := min (σ / 100) (τ * k / 100)
  have hβ : 0 < β := by dsimp [β]; positivity
  have hβσ : 100 * β ≤ σ := by have := min_le_left (σ / 100) (τ * k / 100); dsimp [β]; linarith
  have hβτk : 100 * β ≤ τ * k := by have := min_le_right (σ / 100) (τ * k / 100); dsimp [β]; linarith
  obtain ⟨dC, hdC, hdC1, hconst⟩ := Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products.exists_power_bound 128 hβ
  refine ⟨β, β, min dC (1 / 2), hβ, hβ, lt_min hdC (by norm_num), ?_⟩
  intro δ hδ hδd P hP S hS hSunit hSnc hPnc Q hQ
  have hδC : δ ≤ dC := (hδd.trans_le (min_le_left _ _)).le
  have hδ1 : δ ≤ 1 := (hδd.trans_le (min_le_right _ _)).le.trans (by norm_num)
  have h128 : (128 : ℝ) ≤ δ ^ (-β) := hconst δ hδ hδC
  have h32 : (32 : ℝ) ≤ δ ^ (-β) := (by norm_num : (32 : ℝ) ≤ 128).trans h128
  have h16 : (16 : ℝ) ≤ δ ^ (-β) := (by norm_num : (16 : ℝ) ≤ 128).trans h128
  have h4 : (4 : ℝ) ≤ δ ^ (-β) := (by norm_num : (4 : ℝ) ≤ 128).trans h128
  have hC1 : (1 : ℝ) ≤ δ ^ (-β) := (by norm_num : (1 : ℝ) ≤ 128).trans h128
  have hNp : (0 : ℝ) < P.card := by exact_mod_cast hP.card_pos
  let q := δ ^ β
  have hq : 0 < q := Real.rpow_pos_of_pos hδ _
  have hqpow (n : ℕ) : q ^ n = δ ^ ((n : ℝ) * β) := by
    dsimp [q]
    rw [← Real.rpow_mul_natCast hδ.le]
    congr 1
    ring
  have hq2 : q ^ 2 = δ ^ (2 * β) := by simpa only [Nat.cast_ofNat] using hqpow 2
  have hq4 : q ^ 4 = δ ^ (4 * β) := by simpa only [Nat.cast_ofNat] using hqpow 4
  have hq6 : q ^ 6 = δ ^ (6 * β) := by simpa only [Nat.cast_ofNat] using hqpow 6
  let bad (a : ℝ) := S.filter (fun b => |b - a| ≤ δ ^ τ)
  have hδτ : δ ≤ δ ^ τ := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge hδ hδ1 hτ1
  have hδτ1 : δ ^ τ ≤ 1 := Real.rpow_le_one hδ.le hδ1 hτ.le
  have hbad (a : ℝ) (ha : a ∈ S) :
      ((S ∩ bad a).card : ℝ) ≤ (q ^ 2 / 4) * S.card := by
    have hnc := hSnc a (δ ^ τ) hδτ hδτ1
    have hid : δ ^ (-β) * (δ ^ τ) ^ k = δ ^ (τ * k - β) := by
      rw [← Real.rpow_mul hδ.le, ← Real.rpow_add hδ]
      congr 1
      ring
    have hbudget : 4 * δ ^ (τ * k - β) ≤ δ ^ (2 * β) :=
      constant_mul_rpow_le hδ hδ1 h4 (by linarith)
    calc
      _ = ((bad a).card : ℝ) := by rw [Finset.inter_eq_right.mpr (Finset.filter_subset _ _)]
      _ ≤ δ ^ (-β) * (δ ^ τ) ^ k * S.card := hnc
      _ = δ ^ (τ * k - β) * S.card := by rw [hid]
      _ ≤ (q ^ 2 / 4) * S.card := by
        apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
        rw [hq2]
        nlinarith
  obtain ⟨a0, ha0, a1, ha1, hnotbad, T, hTS, hT, hTsize, htriple⟩ :=
    popular_transverse_triples S P Q bad hq hS hP
      (fun a ha => (hQ a ha).1) (fun a ha => (hQ a ha).2.1) hbad
  rw [hq6] at hTsize
  simp_rw [hq4] at htriple
  have hsep : δ ^ σ ≤ |a1 - a0| := by
    have hnot : ¬ |a1 - a0| ≤ δ ^ τ := fun hh =>
      hnotbad (Finset.mem_filter.mpr ⟨ha1, hh⟩)
    exact (Real.rpow_le_rpow_of_exponent_ge hδ hδ1 hτσ).trans (lt_of_not_ge hnot).le
  let K := δ ^ (-t / 2 - β)
  have hK : 0 < K := Real.rpow_pos_of_pos hδ _
  have hKσ : K ≤ δ ^ (-t / 2 - σ) :=
    Real.rpow_le_rpow_of_exponent_ge hδ hδ1 (by linarith)
  let g (b : ℝ) (x : EuclideanSpace ℝ (Fin 2)) := floorGrid δ (x 1 - b * x 0)
  have hgrid_card (b : ℝ) (hb : b ∈ S)
      (V : Finset (EuclideanSpace ℝ (Fin 2))) (hV : V ⊆ Q b) :
      ((V.image (g b)).card : ℝ) ≤ K := by
    calc
      _ ≤ (((Q b).image (g b)).card : ℝ) := by
        exact_mod_cast Finset.card_le_card (Finset.image_subset_image hV)
      _ ≤ (((Q b).image (fun x => Int.floor ((x 1 - b * x 0) / δ))).card : ℝ) := by
        exact_mod_cast floorGrid_image_card_le (Q b) (fun x => x 1 - b * x 0) δ
      _ ≤ K := (hQ b hb).2.2.le
  let R0 := Q a0 ∩ Q a1
  have hR0P : R0 ⊆ P := Finset.inter_subset_left.trans (hQ a0 ha0).1
  have hA0 : ((R0.image (g a0)).card : ℝ) ≤ K := hgrid_card a0 ha0 R0 Finset.inter_subset_left
  have hA1 : ((R0.image (g a1)).card : ℝ) ≤ K := hgrid_card a1 ha1 R0 Finset.inter_subset_right
  let m := δ ^ (t / 2 + 5 * β) * (P.card : ℝ) / 64
  have hm : 0 < m := by dsimp [m]; positivity
  have hmK : m * K = δ ^ (4 * β) * (P.card : ℝ) / 64 := by
    have hp : δ ^ (t / 2 + 5 * β) * δ ^ (-t / 2 - β) = δ ^ (4 * β) := by
      rw [← Real.rpow_add hδ]
      congr 1
      ring
    calc
      _ = (δ ^ (t / 2 + 5 * β) * δ ^ (-t / 2 - β)) * (P.card : ℝ) / 64 := by dsimp [m, K]; ring
      _ = _ := by rw [hp]
  obtain ⟨R, hRR0, hRsize, hdegree⟩ := two_fiber_core R0 (g a0) (g a1) hm.le hm.le
  have hRP : R ⊆ P := hRR0.trans hR0P
  have hremoved : ((R0 \ R).card : ℝ) ≤ δ ^ (4 * β) * (P.card : ℝ) / 32 := by
    have hc : ((R0 \ R).card : ℝ) + (R.card : ℝ) = R0.card := by
      exact_mod_cast Finset.card_sdiff_add_card_eq_card hRR0
    have hmul0 := mul_le_mul_of_nonneg_left hA0 hm.le
    have hmul1 := mul_le_mul_of_nonneg_left hA1 hm.le
    nlinarith
  have hcoef : 2 * δ ^ (-β) * (P.card : ℝ) / m = 128 * δ ^ (-t / 2 - 6 * β) := by
    apply (div_eq_iff hm.ne').mpr
    symm
    have hp : δ ^ (-t / 2 - 6 * β) * δ ^ (t / 2 + 5 * β) = δ ^ (-β) := by
      rw [← Real.rpow_add hδ]
      congr 1
      ring
    calc
      _ = 2 * (δ ^ (-t / 2 - 6 * β) * δ ^ (t / 2 + 5 * β)) * (P.card : ℝ) := by dsimp [m]; ring
      _ = _ := by rw [hp]
  have hcoord (b : ℝ) (hb : b ∈ ({a0, a1} : Finset ℝ)) :
      ((R.image (g b)).card : ℝ) ≤ δ ^ (-t / 2 - σ) ∧
      ∀ y r : ℝ, δ ≤ r → r ≤ 1 →
        (((R.image (g b)).filter (fun x => |x - y| ≤ r)).card : ℝ) ≤
          δ ^ (-t / 2 - σ) * r ^ (k / 16) := by
    have hbS : b ∈ S := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hb
      rcases hb with rfl | rfl <;> assumption
    have hRQb : R ⊆ Q b := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hb
      rcases hb with rfl | rfl
      · exact hRR0.trans Finset.inter_subset_left
      · exact hRR0.trans Finset.inter_subset_right
    have hheavy : ∀ x ∈ R, m ≤ ((R.filter (fun y => g b y = g b x)).card : ℝ) := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hb
      rcases hb with rfl | rfl
      · exact (hdegree x hx).1
      · exact (hdegree x hx).2
    refine ⟨(hgrid_card b hbS R hRQb).trans hKσ, ?_⟩
    intro y r hδr hr1
    have hsource := scalar_count_all_r P (fun x => x 1 - b * x 0)
      (by linarith : 0 ≤ k / 8) hC1 (hPnc b hbS)
    have hh := heavy_fiber_marginal_bound P R (fun x => x 1 - b * x 0) (g b)
      hm hδ (by linarith : 0 ≤ k / 8) (by linarith : k / 8 ≤ 1)
      (Real.rpow_nonneg hδ.le _) hRP hheavy
      (fun x hx => floorGrid_error hδ _) hsource y r hδr
    rw [hcoef] at hh
    have hconstant : 128 * δ ^ (-t / 2 - 6 * β) ≤ δ ^ (-t / 2 - σ) :=
      constant_mul_rpow_le hδ hδ1 h128 (by linarith)
    have hpow : r ^ (k / 8) ≤ r ^ (k / 16) :=
      Real.rpow_le_rpow_of_exponent_ge (hδ.trans_le hδr) hr1 (by linarith)
    exact hh.trans (mul_le_mul hconstant hpow (Real.rpow_nonneg (hδ.trans_le hδr).le _) (Real.rpow_nonneg hδ.le _))
  have hratio : (S.card : ℝ) ≤ 32 * δ ^ (-(6 * β)) * (T.card : ℝ) := by
    have hh := mul_le_mul_of_nonneg_left hTsize
      (show 0 ≤ 32 * δ ^ (-(6 * β)) by positivity)
    have hid : 32 * δ ^ (-(6 * β)) * (δ ^ (6 * β) / 32 * (S.card : ℝ)) = S.card := by
      calc
        _ = (δ ^ (-(6 * β)) * δ ^ (6 * β)) * (S.card : ℝ) := by ring
        _ = _ := by rw [← Real.rpow_add hδ, neg_add_cancel, Real.rpow_zero, one_mul]
    rwa [hid] at hh
  have hTnc (y r : ℝ) (hδr : δ ≤ r) (hr1 : r ≤ 1) :
      ((T.filter (fun a => |a - y| ≤ r)).card : ℝ) ≤ δ ^ (-σ) * r ^ k * T.card := by
    have hsub : T.filter (fun a => |a - y| ≤ r) ⊆ S.filter (fun a => |a - y| ≤ r) := by
      intro a ha
      exact Finset.mem_filter.mpr ⟨hTS (Finset.mem_filter.mp ha).1, (Finset.mem_filter.mp ha).2⟩
    have hid : δ ^ (-β) * δ ^ (-(6 * β)) = δ ^ (-(7 * β)) := by
      rw [← Real.rpow_add hδ]
      congr 1
      ring
    have hconstant : 32 * δ ^ (-(7 * β)) ≤ δ ^ (-σ) :=
      constant_mul_rpow_le hδ hδ1 h32 (by linarith)
    calc
      _ ≤ ((S.filter (fun a => |a - y| ≤ r)).card : ℝ) := by exact_mod_cast Finset.card_le_card hsub
      _ ≤ δ ^ (-β) * r ^ k * S.card := hSnc y r hδr hr1
      _ ≤ δ ^ (-β) * r ^ k * (32 * δ ^ (-(6 * β)) * T.card) :=
        mul_le_mul_of_nonneg_left hratio (mul_nonneg (Real.rpow_nonneg hδ.le _)
          (Real.rpow_nonneg (hδ.trans_le hδr).le _))
      _ = (32 * δ ^ (-(7 * β))) * r ^ k * T.card := by
        calc
          _ = 32 * (δ ^ (-β) * δ ^ (-(6 * β))) * r ^ k * T.card := by ring
          _ = _ := by rw [hid]
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hconstant (Real.rpow_nonneg (hδ.trans_le hδr).le _))
        (Nat.cast_nonneg T.card)
  let F (a : ℝ) := R ∩ Q a
  have hF (a : ℝ) (ha : a ∈ T) :
      F a ⊆ R ∧ δ ^ σ * P.card ≤ ((F a).card : ℝ) ∧
        (((F a).image (fun x => ⌊(x 1 - a * x 0) / δ⌋)).card : ℝ) < δ ^ (-t / 2 - σ) := by
    have hcover : R0 ∩ Q a ⊆ F a ∪ (R0 \ R) := by
      intro x hx
      obtain ⟨hx0, hxa⟩ := Finset.mem_inter.mp hx
      by_cases hxR : x ∈ R
      · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hxR, hxa⟩)
      · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hx0, hxR⟩)
    have hc : ((R0 ∩ Q a).card : ℝ) ≤ (F a).card + ((R0 \ R).card : ℝ) := by
      exact_mod_cast (Finset.card_le_card hcover).trans (Finset.card_union_le _ _)
    have htri : δ ^ (4 * β) / 8 * (P.card : ℝ) ≤ ((R0 ∩ Q a).card : ℝ) := htriple a ha
    have hremain : δ ^ (4 * β) / 16 * (P.card : ℝ) ≤ (F a).card := by linarith
    have hbudget : 16 * δ ^ σ ≤ δ ^ (4 * β) :=
      constant_mul_rpow_le hδ hδ1 h16 (by linarith)
    have hsmall : δ ^ σ ≤ δ ^ (4 * β) / 16 := by linarith
    have hFlo : δ ^ σ * P.card ≤ ((F a).card : ℝ) :=
      (mul_le_mul_of_nonneg_right hsmall (Nat.cast_nonneg _)).trans hremain
    have hFhi : (((F a).image (fun x => ⌊(x 1 - a * x 0) / δ⌋)).card : ℝ) < K :=
      (show (((F a).image (fun x => ⌊(x 1 - a * x 0) / δ⌋)).card : ℝ) ≤
          (((Q a).image (fun x => ⌊(x 1 - a * x 0) / δ⌋)).card : ℝ) by
        exact_mod_cast Finset.card_le_card (Finset.image_subset_image Finset.inter_subset_right)).trans_lt
          (hQ a (hTS ha)).2.2
    exact ⟨Finset.inter_subset_left, hFlo, hFhi.trans_le hKσ⟩
  refine ⟨a0, ha0, a1, ha1, hsep, R, hRP, ?_, T, hTS, hT, hTnc, F, hF⟩
  intro b hb
  exact hcoord b hb

end Submission.Obl.br3_heavy_transverse_projection_grid
