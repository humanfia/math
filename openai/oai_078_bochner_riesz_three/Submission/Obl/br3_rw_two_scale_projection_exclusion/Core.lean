import Mathlib
import Submission.Obl.br3_rw_two_scale_projection_exclusion.CoreHelpers

/-!
# The ABC model of the two-scale exclusion (o124)

After the selection of an angular cell, a base direction `w0`, one of its coarse
strips `s` and a family `C` of nearby directions `w l ∈ (w0 - r, w0]`, the
retained points give an instance of the weighted ABC principle at scale `r / 5`:

* `A` is the set of shifted fine transverse positions of the pruned base set `P0`
  in the five strips `s - 2, ..., s + 2`, rescaled by `r / 5`;
* `B` is the population `Y` of the strip `s`, with longitudinal positions `y 0`;
* the directions are `(w0 - w l) / (5 r) ∈ [0, 1/5)`.

For a direction `l`, the relation `H` pairs a good point `y` with the transverse
positions of the points of `P0 ∩ P l` in its coordinate cell. Its projection in
the direction of `l` is controlled by the fine projection of the pruned set `P l`
in at most nine strips of `l`. The weighted ABC conclusion then contradicts the
numerical hypotheses. All own code (x0454).
-/

set_option linter.unusedVariables false

namespace Submission.Obl.br3_rw_two_scale_projection_exclusion

open Finset

/-- The weighted ABC conclusion at one fixed scale `δ`, exactly as in the frozen
hypothesis of o124 (exponents `a b g`, gain `e`, Frostman tolerance `h`). -/
def WABCAt (a b g e h δ : ℝ) : Prop :=
  ∀ (A : Finset ℝ) (B C : Finset ℕ) (v w ν ω : ℕ → ℝ), A.Nonempty →
    (∀ x ∈ A, x ∈ Set.Icc (0 : ℝ) 1) → (∀ x ∈ A, ∀ y ∈ A, x ≠ y → δ ≤ |x-y|) →
    (A.card : ℝ) ≤ δ ^ (-a) → (∀ j ∈ B, 0 ≤ ν j ∧ v j ∈ Set.Icc (0 : ℝ) 1) →
    (∀ k ∈ C, 0 ≤ ω k ∧ w k ∈ Set.Icc (0 : ℝ) 1) → (∑ j ∈ B, ν j) = 1 →
    (∑ k ∈ C, ω k) = 1 →
    (∀ z r : ℝ, δ ≤ r → r ≤ 1 →
      ∑ j ∈ B.filter (fun j => |v j-z| ≤ r), ν j ≤ δ ^ (-h) * r ^ b) →
    (∀ z r : ℝ, δ ≤ r → r ≤ 1 →
      ∑ k ∈ C.filter (fun k => |w k-z| ≤ r), ω k ≤ δ ^ (-h) * r ^ g) →
    ∃ k ∈ C, 0 < ω k ∧ ∀ H : Finset (ℝ × ℕ), H ⊆ A.product B →
      δ ^ e * A.card ≤ ∑ p ∈ H, ν p.2 →
      δ ^ (-e) * A.card ≤ ((H.image (fun p => ⌊(p.1 + w k*v p.2)/δ⌋)).card : ℝ)

/-- **Core contradiction.** The selected two-scale data contradict the weighted
ABC conclusion at scale `r / 5`. -/
theorem core_contradiction
    {a b g e hW r δ T L θ KB KC w0 : ℝ} {s : ℤ}
    (hABC : WABCAt a b g e hW (r / 5))
    (hr0 : 0 < r) (hr1 : r < 1) (hδ : δ = r * r)
    (hb0 : 0 ≤ b) (hb1 : b ≤ 1) (hg0 : 0 ≤ g) (hg1 : g ≤ 1)
    (hw0 : w0 ∈ Set.Icc (0 : ℝ) 1)
    (μ : EuclideanSpace ℝ (Fin 2) → ℝ)
    (P0 : Finset (EuclideanSpace ℝ (Fin 2)))
    (hP0 : ∀ j : ℤ, (((P0.filter (fun x => ⌊(x 1 - w0 * x 0) / r⌋ = j)).image
        (fun x => ⌊(x 1 - w0 * x 0) / δ⌋)).card : ℝ) ≤ T)
    (Y : Finset (EuclideanSpace ℝ (Fin 2)))
    (hYμ : ∀ y ∈ Y, 0 ≤ μ y) (hY0 : ∀ y ∈ Y, y 0 ∈ Set.Icc (0 : ℝ) 1)
    (hYs : ∀ y ∈ Y, ⌊(y 1 - w0 * y 0) / r⌋ = s)
    (hm : 0 < ∑ y ∈ Y, μ y)
    (hKB0 : 0 ≤ KB)
    (hYfrost : ∀ z R : ℝ, r ≤ R → R ≤ 1 →
      ∑ y ∈ Y.filter (fun y => |y 0 - z| ≤ R), μ y ≤ KB * R ^ b * ∑ y ∈ Y, μ y)
    (C : Finset ℕ) (w ω : ℕ → ℝ) (P : ℕ → Finset (EuclideanSpace ℝ (Fin 2)))
    (hC : ∀ l ∈ C, 0 ≤ ω l ∧ w l ≤ w0 ∧ w0 - r < w l)
    (hΩ : 0 < ∑ l ∈ C, ω l)
    (hCfrost : ∀ z R : ℝ, δ ≤ R → R ≤ r →
      ∑ l ∈ C.filter (fun l => |w l - z| ≤ R), ω l ≤ KC * (R / r) ^ g * ∑ l ∈ C, ω l)
    (hP : ∀ l ∈ C, 0 < ω l → ∀ j : ℤ, ((((P l).filter
        (fun x => ⌊(x 1 - w l * x 0) / r⌋ = j)).image
        (fun x => ⌊(x 1 - w l * x 0) / δ⌋)).card : ℝ) ≤ T)
    (hgood : ∀ l ∈ C, 0 < ω l → θ * ∑ y ∈ Y, μ y ≤
      ∑ y ∈ Y.filter (fun y => L ≤ ((((P0 ∩ P l).filter
        (fun x => (fun j : Fin 2 => ⌊x j / r⌋) = (fun j : Fin 2 => ⌊y j / r⌋))).image
          (fun x => ⌊(x 1 - w0 * x 0) / δ⌋)).card : ℝ)), μ y)
    (hθ : 0 < θ) (hL : 0 < L) (hKC : 1 ≤ KC)
    (hA : 10 * T ≤ (r / 5) ^ (-a))
    (hKB' : 5 * KB ≤ (r / 5) ^ (-hW))
    (hKC' : 5 * KC ≤ (r / 5) ^ (-hW))
    (hmass : (r / 5) ^ e * (10 * T) ≤ θ * (L / 2))
    (hfinal : 45 * T < (r / 5) ^ (-e) * (L / 2)) : False := by
  classical
  have hδ0 : 0 < δ := by rw [hδ]; positivity
  have hr5 : 0 < r / 5 := by positivity
  set m : ℝ := ∑ y ∈ Y, μ y with hm_def
  set Ω : ℝ := ∑ l ∈ C, ω l with hΩ_def
  set c : ℝ := ((s:ℝ) - 2) * r / δ with hc
  -- the transverse positions, the fat strip and the set `A`
  set pp : EuclideanSpace ℝ (Fin 2) → ℤ := fun x => ⌊(x 1 - w0 * x 0) / δ - c⌋ with hpp
  set fat : Finset (EuclideanSpace ℝ (Fin 2)) :=
    P0.filter (fun x => ⌊(x 1 - w0 * x 0) / r⌋ ∈ Icc (s - 2) (s + 2)) with hfat
  set A : Finset ℝ := fat.image (fun x => ((pp x : ℤ) : ℝ) * (r / 5)) with hAdef
  -- the cell sets and the good points
  set Q : ℕ → EuclideanSpace ℝ (Fin 2) → Finset (EuclideanSpace ℝ (Fin 2)) := fun l y =>
    (P0 ∩ P l).filter
      (fun x => (fun j : Fin 2 => ⌊x j / r⌋) = (fun j : Fin 2 => ⌊y j / r⌋)) with hQ
  set G : ℕ → Finset (EuclideanSpace ℝ (Fin 2)) := fun l =>
    Y.filter (fun y => L ≤ (((Q l y).image (fun x => ⌊(x 1 - w0 * x 0) / δ⌋)).card : ℝ))
    with hG
  have hgood' : ∀ l ∈ C, 0 < ω l → θ * m ≤ ∑ y ∈ G l, μ y := fun l hl hωl => hgood l hl hωl
  -- basic facts on the fat strip
  have hfat_bounds : ∀ x ∈ fat,
      ((s:ℝ) - 2) * r ≤ x 1 - w0 * x 0 ∧ x 1 - w0 * x 0 < ((s:ℝ) + 3) * r := by
    intro x hx
    have hj := (mem_filter.mp hx).2
    rw [mem_Icc] at hj
    obtain ⟨h1, h2⟩ := mem_Ico_of_floor_div_eq hr0 (rfl : ⌊(x 1 - w0 * x 0) / r⌋ = _)
    have hj1 : ((s:ℝ) - 2) ≤ ((⌊(x 1 - w0 * x 0) / r⌋ : ℤ) : ℝ) := by exact_mod_cast hj.1
    have hj2 : ((⌊(x 1 - w0 * x 0) / r⌋ : ℤ) : ℝ) ≤ (s:ℝ) + 2 := by exact_mod_cast hj.2
    have hm1 : ((s:ℝ) - 2) * r ≤ ((⌊(x 1 - w0 * x 0) / r⌋ : ℤ) : ℝ) * r :=
      mul_le_mul_of_nonneg_right hj1 hr0.le
    have hm2 : (((⌊(x 1 - w0 * x 0) / r⌋ : ℤ) : ℝ) + 1) * r ≤ ((s:ℝ) + 3) * r :=
      mul_le_mul_of_nonneg_right (by linarith) hr0.le
    constructor
    · linarith
    · linarith
  have hQ_fat : ∀ l, ∀ y ∈ Y, ∀ x ∈ Q l y, x ∈ fat := by
    intro l y hy x hx
    obtain ⟨hxPP, hxy⟩ := mem_filter.mp hx
    obtain ⟨h1, h2⟩ := tr_bounds_of_same_cell hr0 hw0 (hYs y hy) hxy
    refine mem_filter.mpr ⟨(mem_inter.mp hxPP).1, ?_⟩
    apply floor_div_mem_Icc hr0
    · push_cast; linarith
    · push_cast
      have : ((s:ℝ) + 2 + 1) * r = ((s:ℝ) + 3) * r := by ring
      rw [this]; exact h2
  have hpp_bounds : ∀ x ∈ fat, 0 ≤ pp x ∧ ((pp x : ℤ) : ℝ) * (r / 5) < 1 := by
    intro x hx
    obtain ⟨h1, h2⟩ := hfat_bounds x hx
    exact tpos_bounds hr0 hδ h1 h2
  -- cardinality of `A`
  have hfat_card : ((fat.image (fun x => ⌊(x 1 - w0 * x 0) / δ⌋)).card : ℝ) ≤ 5 * T := by
    have hsub : fat.image (fun x => ⌊(x 1 - w0 * x 0) / δ⌋) ⊆
        (Icc (s - 2) (s + 2)).biUnion (fun j =>
          (P0.filter (fun x => ⌊(x 1 - w0 * x 0) / r⌋ = j)).image
            (fun x => ⌊(x 1 - w0 * x 0) / δ⌋)) := by
      intro n hn
      obtain ⟨x, hx, rfl⟩ := mem_image.mp hn
      obtain ⟨hxP0, hxj⟩ := mem_filter.mp hx
      exact mem_biUnion.mpr ⟨_, hxj, mem_image_of_mem _ (mem_filter.mpr ⟨hxP0, rfl⟩)⟩
    calc ((fat.image (fun x => ⌊(x 1 - w0 * x 0) / δ⌋)).card : ℝ)
        ≤ (((Icc (s - 2) (s + 2)).biUnion (fun j =>
          (P0.filter (fun x => ⌊(x 1 - w0 * x 0) / r⌋ = j)).image
            (fun x => ⌊(x 1 - w0 * x 0) / δ⌋))).card : ℝ) := by
          exact_mod_cast card_le_card hsub
      _ ≤ ∑ j ∈ Icc (s - 2) (s + 2), (((P0.filter (fun x => ⌊(x 1 - w0 * x 0) / r⌋ = j)).image
            (fun x => ⌊(x 1 - w0 * x 0) / δ⌋)).card : ℝ) := by
          exact_mod_cast card_biUnion_le
      _ ≤ ∑ j ∈ Icc (s - 2) (s + 2), T := sum_le_sum (fun j _ => hP0 j)
      _ = 5 * T := by
          rw [sum_const, nsmul_eq_mul, Int.card_Icc]
          congr 1
          have : (s + 2 + 1 - (s - 2)).toNat = 5 := by omega
          rw [this]; norm_num
  have hA_card : (A.card : ℝ) ≤ 10 * T := by
    have h1 : (A.card : ℝ) ≤ ((fat.image pp).card : ℝ) := by
      have : A = (fat.image pp).image (fun n : ℤ => (n : ℝ) * (r / 5)) := by
        rw [hAdef, image_image]; rfl
      rw [this]
      exact_mod_cast card_image_le
    have h2 : ((fat.image pp).card : ℝ) ≤ 2 * (fat.image (fun x => ⌊(x 1 - w0 * x 0) / δ⌋)).card :=
      card_image_floor_sub_le fat (fun x => (x 1 - w0 * x 0) / δ) c
    linarith
  -- a positive direction and nonempty good sets
  obtain ⟨l₀, hl₀C, hωl₀⟩ : ∃ l ∈ C, 0 < ω l := by
    by_contra hcon
    push Not at hcon
    have : Ω ≤ 0 := sum_nonpos hcon
    linarith
  have hGne : ∀ l ∈ C, 0 < ω l → (G l).Nonempty := by
    intro l hl hωl
    have h1 := hgood' l hl hωl
    by_contra hne
    rw [not_nonempty_iff_eq_empty] at hne
    rw [hne, sum_empty] at h1
    have : 0 < θ * m := mul_pos hθ hm
    linarith
  have hQ_card : ∀ l, ∀ y ∈ G l, L / 2 ≤ (((Q l y).image pp).card : ℝ) := by
    intro l y hy
    have h1 := (mem_filter.mp hy).2
    have h2 : (((Q l y).image (fun x => ⌊(x 1 - w0 * x 0) / δ⌋)).card : ℝ) ≤
        2 * ((Q l y).image pp).card :=
      card_image_floor_le_of_sub (Q l y) (fun x => (x 1 - w0 * x 0) / δ) c
    linarith
  have hQne : ∀ l, ∀ y ∈ G l, (Q l y).Nonempty := by
    intro l y hy
    have h1 := hQ_card l y hy
    by_contra hne
    rw [not_nonempty_iff_eq_empty] at hne
    rw [hne, image_empty, card_empty, Nat.cast_zero] at h1
    linarith
  have hA_sub : ∀ l, ∀ y ∈ G l, (Q l y).image (fun x => ((pp x : ℤ) : ℝ) * (r / 5)) ⊆ A := by
    intro l y hy α hα
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hα
    exact mem_image_of_mem _ (hQ_fat l y (mem_filter.mp hy).1 x hx)
  -- the hypotheses of the weighted ABC principle: the set `A`
  have hAne : A.Nonempty := by
    obtain ⟨y, hy⟩ := hGne l₀ hl₀C hωl₀
    obtain ⟨x, hx⟩ := hQne l₀ y hy
    exact ⟨_, hA_sub l₀ y hy (mem_image_of_mem _ hx)⟩
  have hA01 : ∀ x ∈ A, x ∈ Set.Icc (0 : ℝ) 1 := by
    intro α hα
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hα
    obtain ⟨h1, h2⟩ := hpp_bounds x hx
    have h1' : (0:ℝ) ≤ ((pp x : ℤ) : ℝ) := by exact_mod_cast h1
    exact ⟨mul_nonneg h1' hr5.le, h2.le⟩
  have hAsep : ∀ x ∈ A, ∀ y ∈ A, x ≠ y → r / 5 ≤ |x - y| := by
    intro α hα α' hα' hne
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hα
    obtain ⟨x', hx', rfl⟩ := mem_image.mp hα'
    have hn : pp x ≠ pp x' := by
      intro h; apply hne; rw [h]
    have h1 : (1:ℝ) ≤ |((pp x : ℤ) : ℝ) - ((pp x' : ℤ) : ℝ)| := by
      have : (1:ℤ) ≤ |pp x - pp x'| := Int.one_le_abs (sub_ne_zero.mpr hn)
      have h' : ((1:ℤ):ℝ) ≤ ((|pp x - pp x'| : ℤ) : ℝ) := by exact_mod_cast this
      push_cast at h'
      exact h'
    rw [← sub_mul, abs_mul, abs_of_pos hr5]
    calc r / 5 = 1 * (r / 5) := (one_mul _).symm
      _ ≤ |((pp x : ℤ) : ℝ) - ((pp x' : ℤ) : ℝ)| * (r / 5) :=
          mul_le_mul_of_nonneg_right h1 hr5.le
  have hAcard : (A.card : ℝ) ≤ (r / 5) ^ (-a) := hA_card.trans hA
  -- the set `B`, enumerated
  obtain ⟨idx, hidx⟩ := exists_injOn_nat Y
  have : Nonempty (EuclideanSpace ℝ (Fin 2)) := ⟨0⟩
  set pt : ℕ → EuclideanSpace ℝ (Fin 2) := Function.invFunOn idx (Y : Set _) with hpt_def
  have hpt : ∀ y ∈ Y, pt (idx y) = y := fun y hy => hidx.leftInvOn_invFunOn (mem_coe.mpr hy)
  set B : Finset ℕ := Y.image idx with hBdef
  set ν : ℕ → ℝ := fun j => μ (pt j) / m with hν
  set v : ℕ → ℝ := fun j => (pt j) 0 with hv
  have hB1 : ∀ j ∈ B, 0 ≤ ν j ∧ v j ∈ Set.Icc (0 : ℝ) 1 := by
    intro j hj
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hj
    simp only [hν, hv, hpt y hy]
    exact ⟨div_nonneg (hYμ y hy) hm.le, hY0 y hy⟩
  have hB2 : ∑ j ∈ B, ν j = 1 := by
    rw [hBdef, sum_image hidx]
    calc ∑ y ∈ Y, ν (idx y) = ∑ y ∈ Y, μ y / m :=
          sum_congr rfl (fun y hy => by simp only [hν, hpt y hy])
      _ = m / m := by rw [sum_div]
      _ = 1 := div_self hm.ne'
  have hB3 : ∀ z R : ℝ, r / 5 ≤ R → R ≤ 1 →
      ∑ j ∈ B.filter (fun j => |v j - z| ≤ R), ν j ≤ (r / 5) ^ (-hW) * R ^ b := by
    intro z R hR1 hR2
    have hR0 : 0 < R := lt_of_lt_of_le hr5 hR1
    have hfil : B.filter (fun j => |v j - z| ≤ R) =
        (Y.filter (fun y => |y 0 - z| ≤ R)).image idx := by
      rw [hBdef, filter_image]
      congr 1
      apply filter_congr
      intro y hy
      simp only [hv, hpt y hy]
    have hinj : Set.InjOn idx ↑(Y.filter (fun y => |y 0 - z| ≤ R)) :=
      hidx.mono (coe_subset.mpr (filter_subset _ _))
    rw [hfil, sum_image hinj]
    have hsum : ∑ y ∈ Y.filter (fun y => |y 0 - z| ≤ R), ν (idx y) =
        (∑ y ∈ Y.filter (fun y => |y 0 - z| ≤ R), μ y) / m := by
      rw [sum_div]
      exact sum_congr rfl (fun y hy => by simp only [hν, hpt y (mem_filter.mp hy).1])
    rw [hsum]
    have hbound : ∑ y ∈ Y.filter (fun y => |y 0 - z| ≤ R), μ y ≤ 5 * KB * R ^ b * m := by
      have hRb : 0 ≤ R ^ b := Real.rpow_nonneg hR0.le b
      rcases le_or_gt r R with hrR | hrR
      · calc ∑ y ∈ Y.filter (fun y => |y 0 - z| ≤ R), μ y ≤ KB * R ^ b * m :=
              hYfrost z R hrR hR2
          _ ≤ 5 * KB * R ^ b * m := by
              have : 0 ≤ KB * R ^ b * m := by positivity
              calc KB * R ^ b * m ≤ 5 * (KB * R ^ b * m) := by linarith
                _ = 5 * KB * R ^ b * m := by ring
      · have hsub : Y.filter (fun y => |y 0 - z| ≤ R) ⊆ Y.filter (fun y => |y 0 - z| ≤ r) :=
          fun y hy => by
            rw [mem_filter] at hy ⊢
            exact ⟨hy.1, hy.2.trans hrR.le⟩
        have h1 : ∑ y ∈ Y.filter (fun y => |y 0 - z| ≤ R), μ y ≤
            ∑ y ∈ Y.filter (fun y => |y 0 - z| ≤ r), μ y :=
          sum_le_sum_of_subset_of_nonneg hsub
            (fun y hy _ => hYμ y (mem_filter.mp hy).1)
        have h2 := hYfrost z r le_rfl hr1.le
        have h3 : r ^ b ≤ 5 * R ^ b := by
          calc r ^ b ≤ (5 * R) ^ b := Real.rpow_le_rpow hr0.le (by linarith) hb0
            _ = 5 ^ b * R ^ b := Real.mul_rpow (by norm_num) hR0.le
            _ ≤ 5 * R ^ b := by
                have : (5:ℝ) ^ b ≤ 5 := by
                  calc (5:ℝ) ^ b ≤ 5 ^ (1:ℝ) :=
                        Real.rpow_le_rpow_of_exponent_le (by norm_num) hb1
                    _ = 5 := Real.rpow_one 5
                exact mul_le_mul_of_nonneg_right this hRb
        calc ∑ y ∈ Y.filter (fun y => |y 0 - z| ≤ R), μ y ≤ KB * r ^ b * m := h1.trans h2
          _ ≤ KB * (5 * R ^ b) * m := by
              apply mul_le_mul_of_nonneg_right _ hm.le
              exact mul_le_mul_of_nonneg_left h3 hKB0
          _ = 5 * KB * R ^ b * m := by ring
    calc (∑ y ∈ Y.filter (fun y => |y 0 - z| ≤ R), μ y) / m ≤ 5 * KB * R ^ b * m / m :=
          div_le_div_of_nonneg_right hbound hm.le
      _ = 5 * KB * R ^ b := by field_simp
      _ ≤ (r / 5) ^ (-hW) * R ^ b :=
          mul_le_mul_of_nonneg_right hKB' (Real.rpow_nonneg hR0.le b)
  -- the directions
  set w' : ℕ → ℝ := fun l => (w0 - w l) / (5 * r) with hw'
  set ω' : ℕ → ℝ := fun l => ω l / Ω with hω'
  have hC1 : ∀ l ∈ C, 0 ≤ ω' l ∧ w' l ∈ Set.Icc (0 : ℝ) 1 := by
    intro l hl
    obtain ⟨h1, h2, h3⟩ := hC l hl
    refine ⟨div_nonneg h1 hΩ.le, ?_, ?_⟩
    · exact div_nonneg (by linarith) (by positivity)
    · rw [div_le_one (by positivity)]
      linarith
  have hC2 : ∑ l ∈ C, ω' l = 1 := by
    rw [hω', ← sum_div]
    exact div_self hΩ.ne'
  have hC3 : ∀ z R : ℝ, r / 5 ≤ R → R ≤ 1 →
      ∑ l ∈ C.filter (fun l => |w' l - z| ≤ R), ω' l ≤ (r / 5) ^ (-hW) * R ^ g := by
    intro z R hR1 hR2
    have hR0 : 0 < R := lt_of_lt_of_le hr5 hR1
    have hRg : 0 ≤ R ^ g := Real.rpow_nonneg hR0.le g
    have hRRg : R ≤ R ^ g := by
      calc R = R ^ (1:ℝ) := (Real.rpow_one R).symm
        _ ≤ R ^ g := Real.rpow_le_rpow_of_exponent_ge hR0 hR2 hg1
    have hfinalC : 5 * KC * R ^ g ≤ (r / 5) ^ (-hW) * R ^ g :=
      mul_le_mul_of_nonneg_right hKC' hRg
    rcases le_or_gt R (1 / 5) with hR5 | hR5
    · have hfil : C.filter (fun l => |w' l - z| ≤ R) =
          C.filter (fun l => |w l - (w0 - 5 * r * z)| ≤ 5 * r * R) := by
        apply filter_congr
        intro l hl
        have heq : w' l - z = -(w l - (w0 - 5 * r * z)) / (5 * r) := by
          simp only [hw']
          field_simp
          ring
        rw [heq, abs_div, abs_neg, abs_of_pos (by positivity : (0:ℝ) < 5 * r),
          div_le_iff₀ (by positivity : (0:ℝ) < 5 * r)]
        constructor <;> intro h <;> linarith
      rw [hfil, hω', ← sum_div]
      have hδR : δ ≤ 5 * r * R := by
        have h5R : r ≤ 5 * R := by linarith
        calc δ = r * r := hδ
          _ ≤ r * (5 * R) := mul_le_mul_of_nonneg_left h5R hr0.le
          _ = 5 * r * R := by ring
      have hRr : 5 * r * R ≤ r := by
        calc 5 * r * R = r * (5 * R) := by ring
          _ ≤ r * 1 := mul_le_mul_of_nonneg_left (by linarith) hr0.le
          _ = r := mul_one r
      have h1 := hCfrost (w0 - 5 * r * z) (5 * r * R) hδR hRr
      have h2 : (5 * r * R / r) ^ g ≤ 5 * R ^ g := by
        have : 5 * r * R / r = 5 * R := by field_simp
        rw [this, Real.mul_rpow (by norm_num) hR0.le]
        have : (5:ℝ) ^ g ≤ 5 := by
          calc (5:ℝ) ^ g ≤ 5 ^ (1:ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hg1
            _ = 5 := Real.rpow_one 5
        exact mul_le_mul_of_nonneg_right this hRg
      calc (∑ l ∈ C.filter (fun l => |w l - (w0 - 5 * r * z)| ≤ 5 * r * R), ω l) / Ω
          ≤ KC * (5 * r * R / r) ^ g * Ω / Ω := div_le_div_of_nonneg_right h1 hΩ.le
        _ = KC * (5 * r * R / r) ^ g := by field_simp
        _ ≤ KC * (5 * R ^ g) := mul_le_mul_of_nonneg_left h2 (by linarith)
        _ = 5 * KC * R ^ g := by ring
        _ ≤ (r / 5) ^ (-hW) * R ^ g := hfinalC
    · have h1 : ∑ l ∈ C.filter (fun l => |w' l - z| ≤ R), ω' l ≤ ∑ l ∈ C, ω' l :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
          (fun l hl _ => (hC1 l hl).1)
      rw [hC2] at h1
      have h2 : 1 ≤ 5 * KC * R ^ g := by
        have h3 : 5 * R ^ g ≤ 5 * KC * R ^ g := by
          calc 5 * R ^ g = 5 * 1 * R ^ g := by ring
            _ ≤ 5 * KC * R ^ g :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hKC (by norm_num)) hRg
        linarith
      linarith
  -- apply the weighted ABC principle
  obtain ⟨l, hlC, hωl', hH⟩ :=
    hABC A B C v w' ν ω' hAne hA01 hAsep hAcard hB1 hC1 hB2 hC2 hB3 hC3
  have hωl : 0 < ω l := by
    have : ω l = ω' l * Ω := by simp only [hω']; field_simp
    rw [this]; exact mul_pos hωl' hΩ
  obtain ⟨hωl0, hwl1, hwl2⟩ := hC l hlC
  -- the relation of the returned direction
  set H : Finset (ℝ × ℕ) := (G l).biUnion
    (fun y => (Q l y).image (fun x => (((pp x : ℤ) : ℝ) * (r / 5), idx y))) with hHdef
  have hHsub : H ⊆ A.product B := by
    intro q hq
    obtain ⟨y, hy, hq'⟩ := mem_biUnion.mp hq
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hq'
    show _ ∈ A ×ˢ B
    rw [mem_product]
    exact ⟨mem_image_of_mem _ (hQ_fat l y (mem_filter.mp hy).1 x hx),
      mem_image_of_mem idx (mem_filter.mp hy).1⟩
  have hdisj : (↑(G l) : Set (EuclideanSpace ℝ (Fin 2))).PairwiseDisjoint
      (fun y => (Q l y).image (fun x => (((pp x : ℤ) : ℝ) * (r / 5), idx y))) := by
    intro y hy y' hy' hne
    rw [Function.onFun, disjoint_left]
    intro q hq hq'
    obtain ⟨x, _, rfl⟩ := mem_image.mp hq
    obtain ⟨x', _, hx'⟩ := mem_image.mp hq'
    have h2 := congrArg Prod.snd hx'
    simp only at h2
    exact hne (hidx (mem_coe.mpr (mem_filter.mp (mem_coe.mp hy)).1)
      (mem_coe.mpr (mem_filter.mp (mem_coe.mp hy')).1) h2.symm)
  have hinner : ∀ y ∈ G l, ∑ q ∈ (Q l y).image (fun x => (((pp x : ℤ) : ℝ) * (r / 5), idx y)),
      ν q.2 = ((Q l y).image pp).card * (μ y / m) := by
    intro y hy
    have hcard : ((Q l y).image (fun x => (((pp x : ℤ) : ℝ) * (r / 5), idx y))).card =
        ((Q l y).image pp).card := by
      have : (Q l y).image (fun x => (((pp x : ℤ) : ℝ) * (r / 5), idx y)) =
          ((Q l y).image pp).image (fun n : ℤ => ((n : ℝ) * (r / 5), idx y)) := by
        rw [image_image]; rfl
      rw [this]
      apply card_image_of_injective
      intro n n' hnn
      have h1 := congrArg Prod.fst hnn
      simp only at h1
      have h2 : (n : ℝ) = n' := mul_right_cancel₀ hr5.ne' h1
      exact_mod_cast h2
    calc ∑ q ∈ (Q l y).image (fun x => (((pp x : ℤ) : ℝ) * (r / 5), idx y)), ν q.2
        = ∑ q ∈ (Q l y).image (fun x => (((pp x : ℤ) : ℝ) * (r / 5), idx y)), μ y / m := by
          apply sum_congr rfl
          intro q hq
          obtain ⟨x, _, rfl⟩ := mem_image.mp hq
          simp only [hν, hpt y (mem_filter.mp hy).1]
      _ = ((Q l y).image pp).card * (μ y / m) := by
          rw [sum_const, nsmul_eq_mul, hcard]
  have hHmass : (r / 5) ^ e * A.card ≤ ∑ q ∈ H, ν q.2 := by
    rw [hHdef, sum_biUnion hdisj, sum_congr rfl hinner]
    have h1 : ∑ y ∈ G l, (L / 2) * (μ y / m) ≤
        ∑ y ∈ G l, (((Q l y).image pp).card : ℝ) * (μ y / m) := by
      apply sum_le_sum
      intro y hy
      exact mul_le_mul_of_nonneg_right (hQ_card l y hy)
        (div_nonneg (hYμ y (mem_filter.mp hy).1) hm.le)
    have h2 : ∑ y ∈ G l, (L / 2) * (μ y / m) = (L / 2) * ((∑ y ∈ G l, μ y) / m) := by
      rw [← mul_sum, sum_div]
    have h3 : θ ≤ (∑ y ∈ G l, μ y) / m := by
      rw [le_div_iff₀ hm]; exact hgood' l hlC hωl
    have h4 : (r / 5) ^ e * A.card ≤ (r / 5) ^ e * (10 * T) :=
      mul_le_mul_of_nonneg_left hA_card (Real.rpow_nonneg hr5.le e)
    have h5 : θ * (L / 2) ≤ (L / 2) * ((∑ y ∈ G l, μ y) / m) := by
      calc θ * (L / 2) = (L / 2) * θ := mul_comm _ _
        _ ≤ (L / 2) * ((∑ y ∈ G l, μ y) / m) :=
          mul_le_mul_of_nonneg_left h3 (by linarith)
    linarith
  have hlow := hH H hHsub hHmass
  -- the projection of `H` in the direction of `l` is small
  set Z : Finset (EuclideanSpace ℝ (Fin 2)) := (G l).biUnion (Q l) with hZ
  have hZ_card : ((Z.image (fun x => ⌊(x 1 - w l * x 0) / δ⌋)).card : ℝ) ≤ 9 * T := by
    have hsub : Z.image (fun x => ⌊(x 1 - w l * x 0) / δ⌋) ⊆
        (Icc (s - 4) (s + 4)).biUnion (fun j =>
          ((P l).filter (fun x => ⌊(x 1 - w l * x 0) / r⌋ = j)).image
            (fun x => ⌊(x 1 - w l * x 0) / δ⌋)) := by
      intro n hn
      obtain ⟨x, hx, rfl⟩ := mem_image.mp hn
      obtain ⟨y, hy, hxy⟩ := mem_biUnion.mp hx
      have hyY := (mem_filter.mp hy).1
      obtain ⟨hxPP, hcell⟩ := mem_filter.mp hxy
      obtain ⟨h1, h2⟩ := tr_bounds_of_same_cell hr0 hw0 (hYs y hyY) hcell
      have hj := floor_tr_mem_of_near (wl := w l) hr0 hr1 (by linarith) (by linarith) (hY0 y hyY) hcell h1 h2
      exact mem_biUnion.mpr ⟨_, hj,
        mem_image_of_mem _ (mem_filter.mpr ⟨(mem_inter.mp hxPP).2, rfl⟩)⟩
    calc ((Z.image (fun x => ⌊(x 1 - w l * x 0) / δ⌋)).card : ℝ)
        ≤ (((Icc (s - 4) (s + 4)).biUnion (fun j =>
          ((P l).filter (fun x => ⌊(x 1 - w l * x 0) / r⌋ = j)).image
            (fun x => ⌊(x 1 - w l * x 0) / δ⌋))).card : ℝ) := by
          exact_mod_cast card_le_card hsub
      _ ≤ ∑ j ∈ Icc (s - 4) (s + 4), ((((P l).filter
            (fun x => ⌊(x 1 - w l * x 0) / r⌋ = j)).image
            (fun x => ⌊(x 1 - w l * x 0) / δ⌋)).card : ℝ) := by
          exact_mod_cast card_biUnion_le
      _ ≤ ∑ j ∈ Icc (s - 4) (s + 4), T := sum_le_sum (fun j _ => hP l hlC hωl j)
      _ = 9 * T := by
          rw [sum_const, nsmul_eq_mul, Int.card_Icc]
          congr 1
          have : (s + 4 + 1 - (s - 4)).toNat = 9 := by omega
          rw [this]; norm_num
  have hproj : ((H.image (fun q => ⌊(q.1 + w' l * v q.2) / (r / 5)⌋)).card : ℝ) ≤ 45 * T := by
    have hsub : H.image (fun q => ⌊(q.1 + w' l * v q.2) / (r / 5)⌋) ⊆
        (Z.image (fun x => ⌊(x 1 - w l * x 0) / δ⌋)).biUnion
          (fun f => Icc (⌊(f : ℝ) - c⌋ - 2) (⌊(f : ℝ) - c⌋ + 2)) := by
      intro n hn
      obtain ⟨q, hq, rfl⟩ := mem_image.mp hn
      obtain ⟨y, hy, hq'⟩ := mem_biUnion.mp hq
      obtain ⟨x, hx, rfl⟩ := mem_image.mp hq'
      have hyY := (mem_filter.mp hy).1
      have hcell := (mem_filter.mp hx).2
      refine mem_biUnion.mpr ⟨⌊(x 1 - w l * x 0) / δ⌋,
        mem_image_of_mem _ (mem_biUnion.mpr ⟨y, hy, hx⟩), ?_⟩
      have hval : v (idx y) = y 0 := by simp only [hv, hpt y hyY]
      simp only [hval, hw']
      exact abc_value_mem hr0 hδ (by linarith) (by linarith) hcell
    calc ((H.image (fun q => ⌊(q.1 + w' l * v q.2) / (r / 5)⌋)).card : ℝ)
        ≤ (((Z.image (fun x => ⌊(x 1 - w l * x 0) / δ⌋)).biUnion
          (fun f => Icc (⌊(f : ℝ) - c⌋ - 2) (⌊(f : ℝ) - c⌋ + 2))).card : ℝ) := by
          exact_mod_cast card_le_card hsub
      _ ≤ ∑ f ∈ Z.image (fun x => ⌊(x 1 - w l * x 0) / δ⌋),
            ((Icc (⌊(f : ℝ) - c⌋ - 2) (⌊(f : ℝ) - c⌋ + 2)).card : ℝ) := by
          exact_mod_cast card_biUnion_le
      _ = ∑ f ∈ Z.image (fun x => ⌊(x 1 - w l * x 0) / δ⌋), (5 : ℝ) := by
          apply sum_congr rfl
          intro f _
          rw [Int.card_Icc]
          have : (⌊(f : ℝ) - c⌋ + 2 + 1 - (⌊(f : ℝ) - c⌋ - 2)).toNat = 5 := by omega
          rw [this]; norm_num
      _ = 5 * (Z.image (fun x => ⌊(x 1 - w l * x 0) / δ⌋)).card := by
          rw [sum_const, nsmul_eq_mul]; ring
      _ ≤ 5 * (9 * T) := by linarith
      _ = 45 * T := by ring
  -- `A` is not too small
  have hA_low : L / 2 ≤ (A.card : ℝ) := by
    obtain ⟨y, hy⟩ := hGne l hlC hωl
    have h1 := hQ_card l y hy
    have h2 : ((Q l y).image (fun x => ((pp x : ℤ) : ℝ) * (r / 5))).card =
        ((Q l y).image pp).card := by
      have : (Q l y).image (fun x => ((pp x : ℤ) : ℝ) * (r / 5)) =
          ((Q l y).image pp).image (fun n : ℤ => (n : ℝ) * (r / 5)) := by
        rw [image_image]; rfl
      rw [this]
      apply card_image_of_injective
      intro n n' hnn
      have h3 : (n : ℝ) = n' := mul_right_cancel₀ hr5.ne' hnn
      exact_mod_cast h3
    have h3 : (((Q l y).image (fun x => ((pp x : ℤ) : ℝ) * (r / 5))).card : ℝ) ≤ A.card := by
      exact_mod_cast card_le_card (hA_sub l y hy)
    rw [h2] at h3
    linarith
  have hfin : (r / 5) ^ (-e) * (L / 2) ≤ (r / 5) ^ (-e) * A.card :=
    mul_le_mul_of_nonneg_left hA_low (Real.rpow_nonneg hr5.le _)
  linarith

end Submission.Obl.br3_rw_two_scale_projection_exclusion
