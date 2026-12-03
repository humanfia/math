import Submission.Obl.br3_bourgain_subset_projection.Energy

namespace Submission.Obl.br3_bourgain_subset_projection

private theorem marginal_small_rpow (p c : ℝ) (hp : 0 < p) (hc : 0 < c) :
    ∃ d : ℝ, 0 < d ∧ ∀ δ : ℝ, 0 < δ → δ < d → δ ^ p < c := by
  refine ⟨c ^ (1/p), Real.rpow_pos_of_pos hc _, ?_⟩
  intro δ hδ hsmall
  have h := Real.rpow_lt_rpow hδ.le hsmall hp
  rw [← Real.rpow_mul hc.le, one_div_mul_cancel hp.ne', Real.rpow_one] at h
  exact h

/-- The retained strip estimates give the weak marginals needed for a heavy grid. -/
theorem marginal_subset (k H : ℝ) (hk : 0 < k) (hk1 : k ≤ 1) (hH : 0 < H) :
    ∃ h D : ℝ, 0 < h ∧ 0 < D ∧
      ∀ δ : ℝ, 0 < δ → δ < D →
      ∀ P : Finset (EuclideanSpace ℝ (Fin 2)),
        (∀ x ∈ P, x 0 ∈ Set.Icc (0 : ℝ) 1 ∧ x 1 ∈ Set.Icc (0 : ℝ) 1) →
        (∀ (z : EuclideanSpace ℝ (Fin 2)) (r : ℝ), δ ≤ r → r ≤ 1 →
          ((P.filter (fun x => dist x z ≤ r)).card : ℝ) ≤
            δ ^ (-h) * r ^ k * P.card) →
      ∀ S : Finset ℝ, S.Nonempty →
        (∀ a ∈ S, a ∈ Set.Icc (0 : ℝ) 1) →
        (∀ y r : ℝ, δ ≤ r → r ≤ 1 →
          ((S.filter (fun a => |a-y| ≤ r)).card : ℝ) ≤
            δ ^ (-h) * r ^ k * S.card) →
      ∃ T : Finset ℝ, T ⊆ S ∧ ((S \ T).card : ℝ) ≤ (S.card : ℝ)/2 ∧
        ∀ a ∈ T, ∀ y r : ℝ, δ ≤ r → r ≤ 1 →
          ((P.filter (fun x => |x 1-a*x 0-y| ≤ r)).card : ℝ) ≤
            δ ^ (-H) * r ^ (k/8) * P.card := by
  classical
  let u : ℝ := H/8
  have hu : 0 < u := by dsimp [u]; positivity
  obtain ⟨n, hn⟩ := exists_nat_gt (1/u)
  have hnR : (0 : ℝ) < n := (one_div_pos.mpr hu).trans hn
  have hn0 : 0 < n := by exact_mod_cast hnR
  have hne : 1/(n : ℝ) ≤ u := by
    apply (div_le_iff₀ hnR).mpr
    have h := (div_lt_iff₀ hu).mp hn
    linarith
  let c : ℝ := min (1/(2*((n : ℝ)+1))) (1/12)
  have hc : 0 < c := by dsimp [c]; positivity
  obtain ⟨ds, hds, hsmall⟩ := marginal_small_rpow (H/2) c (by positivity) hc
  refine ⟨u, min (1/2) ds, hu, lt_min (by norm_num) hds, ?_⟩
  intro δ hδ hδD P hPbox hPF S hS hSbox hSF
  have hδ1 : δ < 1 := by
    have := hδD.trans_le (min_le_left _ _)
    linarith
  have hpow : δ ^ (H/2) ≤ c :=
    (hsmall δ hδ (hδD.trans_le (min_le_right _ _))).le
  have hpow12 : δ ^ (H/2) ≤ 1/12 := hpow.trans (min_le_right _ _)
  have hcount : ((n : ℝ)+1) * δ ^ (4*u) ≤ 1/2 := by
    calc
      ((n : ℝ)+1) * δ ^ (4*u) = ((n : ℝ)+1) * δ ^ (H/2) := by
        congr 1
        dsimp [u]
        ring
      _ ≤ ((n : ℝ)+1) * (1/(2*((n : ℝ)+1))) :=
        mul_le_mul_of_nonneg_left (hpow.trans (min_le_left _ _)) (by positivity)
      _ = 1/2 := by field_simp
  have hpow2 : δ ^ (H-3*u) ≤ 1/12 := by
    apply le_trans (Real.rpow_le_rpow_of_exponent_ge hδ hδ1.le ?_) hpow12
    dsimp [u]
    linarith
  have hcoef : 6 * δ ^ (-(3*u)) ≤ δ ^ (-H) := by
    have hsplit : δ ^ (-(3*u)) = δ ^ (H-3*u) * δ ^ (-H) := by
      rw [← Real.rpow_add hδ]
      congr 1
      ring
    calc
      6 * δ ^ (-(3*u)) = (6 * δ ^ (H-3*u)) * δ ^ (-H) := by rw [hsplit]; ring
      _ ≤ 1 * δ ^ (-H) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = δ ^ (-H) := one_mul _
  have hpowH : δ ^ H ≤ 1/2 := by
    calc
      δ ^ H ≤ δ ^ (H/2) := Real.rpow_le_rpow_of_exponent_ge hδ hδ1.le (by linarith)
      _ ≤ 1/12 := hpow12
      _ ≤ 1/2 := by norm_num
  have hloss : 2 ≤ δ ^ (-H) := by
    have hid : δ ^ H * δ ^ (-H) = 1 := by rw [← Real.rpow_add hδ]; simp
    have hm := mul_le_mul_of_nonneg_right hpowH (Real.rpow_nonneg hδ.le (-H))
    nlinarith
  rcases P.eq_empty_or_nonempty with hP | hP
  · refine ⟨S, Finset.Subset.refl _, ?_, ?_⟩
    · simp only [Finset.sdiff_self, Finset.card_empty, Nat.cast_zero]
      positivity
    · intro a ha y r hr hr1
      simp [hP]
  have hM : (0 : ℝ) < P.card := by exact_mod_cast hP.card_pos
  have hbad := card_not_stripGood_le n hn0 hne hδ hδ1 hk hk1 hM
    (fun ρ hρ hρ1 => sum_energy_le hδ hδ1.le hk hk1 hu.le hPbox hPF hSbox hSF hρ hρ1)
  let T := S.filter (fun a => StripGood P δ u k (P.card : ℝ) a)
  refine ⟨T, Finset.filter_subset _ _, ?_, ?_⟩
  · have heq : S \ T = S.filter (fun a => ¬ StripGood P δ u k (P.card : ℝ) a) := by
      ext a
      simp only [T, Finset.mem_sdiff, Finset.mem_filter]
      tauto
    rw [heq]
    calc
      ((S.filter (fun a => ¬ StripGood P δ u k (P.card : ℝ) a)).card : ℝ) ≤
          ((n : ℝ)+1) * δ ^ (4*u) * S.card := by simpa only [Nat.cast_add, Nat.cast_one] using hbad
      _ ≤ (1/2) * S.card := mul_le_mul_of_nonneg_right hcount (Nat.cast_nonneg _)
      _ = (S.card : ℝ)/2 := by ring
  · intro a ha y r hr hr1
    have hr0 : 0 < r := hδ.trans_le hr
    have hgood := (Finset.mem_filter.mp ha).2
    change ((P.filter (fun x => |proj a x-y| ≤ r)).card : ℝ) ≤ _
    by_cases h2r : 2*r ≤ 1
    · have hfilter : P.filter (fun x => |proj a x-y| ≤ r) =
          P.filter (fun x => y-r ≤ proj a x ∧ proj a x ≤ y-r+2*r) := by
        ext x
        simp only [Finset.mem_filter, abs_le]
        constructor
        · rintro ⟨hx, hlo, hhi⟩
          exact ⟨hx, by linarith, by linarith⟩
        · rintro ⟨hx, hlo, hhi⟩
          exact ⟨hx, by linarith, by linarith⟩
      have htwo : (2*r) ^ (k/4) ≤ 2 * r ^ (k/8) := by
        rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hr0.le]
        apply mul_le_mul
        · calc
            (2 : ℝ) ^ (k/4) ≤ 2 ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
            _ = 2 := Real.rpow_one _
        · exact Real.rpow_le_rpow_of_exponent_ge hr0 hr1 (by linarith)
        · exact Real.rpow_nonneg hr0.le _
        · norm_num
      calc
        ((P.filter (fun x => |proj a x-y| ≤ r)).card : ℝ) =
            ((P.filter (fun x => y-r ≤ proj a x ∧ proj a x ≤ y-r+2*r)).card : ℝ) := by rw [hfilter]
        _ ≤ 3 * δ ^ (-(3*u)) * (2*r) ^ (k/4) * P.card :=
          hgood (y-r) (2*r) (by linarith) h2r
        _ ≤ 3 * δ ^ (-(3*u)) * (2 * r ^ (k/8)) * P.card :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left htwo (by positivity))
            (Nat.cast_nonneg _)
        _ = (6 * δ ^ (-(3*u))) * r ^ (k/8) * P.card := by ring
        _ ≤ δ ^ (-H) * r ^ (k/8) * P.card :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hcoef (Real.rpow_nonneg hr0.le _))
            (Nat.cast_nonneg _)
    · have hrhalf : (1 : ℝ)/2 ≤ r ^ (k/8) := by
        have hrbig : (1 : ℝ)/2 ≤ r := by linarith
        apply hrbig.trans
        calc
          r = r ^ (1 : ℝ) := (Real.rpow_one _).symm
          _ ≤ r ^ (k/8) := Real.rpow_le_rpow_of_exponent_ge hr0 hr1 (by linarith)
      have hprod : 1 ≤ δ ^ (-H) * r ^ (k/8) := by
        calc
          (1 : ℝ) = 2 * (1/2) := by norm_num
          _ ≤ δ ^ (-H) * r ^ (k/8) := mul_le_mul hloss hrhalf (by norm_num) (by positivity)
      calc
        ((P.filter (fun x => |proj a x-y| ≤ r)).card : ℝ) ≤ (P.card : ℝ) := by
          exact_mod_cast Finset.card_filter_le P _
        _ = 1 * P.card := by ring
        _ ≤ δ ^ (-H) * r ^ (k/8) * P.card :=
          mul_le_mul_of_nonneg_right hprod (Nat.cast_nonneg _)

end Submission.Obl.br3_bourgain_subset_projection
