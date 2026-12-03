import Submission.Obl.br3_affine_block_law_closure_rules.MiddleProj

/-!
# Estimates for the pinned point population of a tied block law

Written by session x0840 for o211 (Mathlib and this tree's own code only), for
the scalar `Y` profile test of the supplied paper (Section 7, tied clocks).
Points `(X, Y)` at a pinned label `k₀`, all labels free with slopes
`g k₀ - g k`; the projection of `(X, Y_{k₀})` along such a slope is `Y_k`.

* `pts_window_le`: square windows, from the product bound, the `X` cap and the
  coarse time-bin masses.
* `pts_cover`: per free label, the projections lie in few coarse bins.
* `pts_incidence`: the incidences carry a fixed share of the product mass.
* `q_bound`: the finest time bins of the pinned points bound `q` from below.
-/

namespace Submission.Obl.br3_affine_block_law_closure_rules

open Finset Submission.Lib.BR3FiniteCore

namespace TiedBlockLaw

variable {x q z s σ ρ κ : ℝ} (D : TiedBlockLaw x q z s σ ρ κ)

/-- A square window of the pinned points. -/
theorem pts_window_le (hρ : 0 < ρ) (hρ1 : ρ < 1) (hx0 : 0 ≤ x) (hx1 : x ≤ 1)
    {J : ℕ} (hJ : 0 < J) (k₀ : Fin D.M) (hk₀ : 0 < D.ν k₀) (pts : Finset (Fin D.N))
    {j : ℕ} (hj : j ≤ J) {g : ℝ}
    (hpts : ∀ a ∈ pts, D.cmass (dscale ρ J j) k₀ a ≤ ρ ^ g * D.ν k₀)
    (z₀ z₁ R : ℝ) (hR : ρ ≤ R) (hRℓ : R ≤ dscale ρ J j) :
    ∑ a ∈ pts.filter (fun a => |D.o a k₀ 0 - z₀| ≤ R ∧ |D.o a k₀ 1 - z₁| ≤ R), D.π a k₀ ≤
      10 * (ρ ^ (-κ) * ρ ^ (-κ)) * R ^ x * ρ ^ g * D.ν k₀ := by
  classical
  set ℓ := dscale ρ J j with hℓ
  have hℓpos : 0 < ℓ := dscale_pos hρ J j
  have hρℓ : ρ ≤ ℓ := le_dscale hρ hρ1 hJ hj
  set E := pts.filter (fun a => |D.o a k₀ 0 - z₀| ≤ R ∧ |D.o a k₀ 1 - z₁| ≤ R) with hE
  set C := E.image (D.cbin ℓ k₀) with hC
  have hw := D.window_le hρ k₀ hk₀ E z₀ R ℓ C (fun a ha => (mem_filter.mp ha).2.1)
    (fun a ha => mem_image_of_mem _ ha)
  have hX := D.x_cap k₀ hk₀ z₀ (R + ρ) (by linarith)
  -- few coarse bins meet the window
  have hCcard : (C.card : ℝ) ≤ 5 := by
    have hcf := card_floor_image_le E (fun a => ρ * (⌊D.o a k₀ 1 / ρ⌋ : ℝ)) hℓpos
      (lo := z₁ - R - ρ) (hi := z₁ + R) (fun a ha => by
        obtain ⟨h1, h2⟩ := D.fine_left_bounds hρ k₀ a
        have h3 := (mem_filter.mp ha).2.2
        rw [abs_le] at h3
        constructor <;> linarith) (by linarith)
    have heq : C = E.image (fun a => ⌊ρ * (⌊D.o a k₀ 1 / ρ⌋ : ℝ) / ℓ⌋) := rfl
    rw [heq]
    refine hcf.trans ?_
    have : (z₁ + R - (z₁ - R - ρ)) / ℓ ≤ 3 := by
      rw [div_le_iff₀ hℓpos]; linarith
    linarith
  -- each coarse bin met is light
  have hCsum : ∑ c ∈ C, fiberMass (fun a => D.π a k₀) (D.cbin ℓ k₀) c ≤
      C.card * (ρ ^ g * D.ν k₀) := by
    rw [← nsmul_eq_mul]
    refine sum_le_card_nsmul _ _ _ fun c hc => ?_
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hc
    exact hpts a (mem_filter.mp ha).1
  have hg : 0 ≤ ρ ^ g * D.ν k₀ := mul_nonneg (Real.rpow_nonneg hρ.le _) hk₀.le
  have hK : 0 ≤ ρ ^ (-κ) := Real.rpow_nonneg hρ.le _
  have hRx : (R + ρ) ^ x ≤ 2 * R ^ x := by
    have hR0 : 0 < R := hρ.trans_le hR
    calc (R + ρ) ^ x ≤ (2 * R) ^ x := Real.rpow_le_rpow (by linarith) (by linarith) hx0
      _ = 2 ^ x * R ^ x := Real.mul_rpow (by norm_num) hR0.le
      _ ≤ 2 * R ^ x := by
          refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hR0.le _)
          calc (2 : ℝ) ^ x ≤ 2 ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hx1
            _ = 2 := Real.rpow_one 2
  have hXnn : 0 ≤ ∑ a ∈ univ.filter (fun a => |D.o a k₀ 0 - z₀| ≤ R + ρ), D.π a k₀ :=
    sum_nonneg fun a _ => D.nonneg a k₀
  have hCnn : 0 ≤ ∑ c ∈ C, fiberMass (fun a => D.π a k₀) (D.cbin ℓ k₀) c :=
    sum_nonneg fun c _ => fiberMass_nonneg (fun a => D.nonneg a k₀) _ _
  have hstep : (∑ a ∈ E, D.π a k₀) * D.ν k₀ ≤
      (10 * (ρ ^ (-κ) * ρ ^ (-κ)) * R ^ x * ρ ^ g * D.ν k₀) * D.ν k₀ := by
    refine hw.trans ?_
    calc ρ ^ (-κ) * (∑ a ∈ univ.filter (fun a => |D.o a k₀ 0 - z₀| ≤ R + ρ), D.π a k₀) *
          (∑ c ∈ C, fiberMass (fun a => D.π a k₀) (D.cbin ℓ k₀) c)
        ≤ ρ ^ (-κ) * (ρ ^ (-κ) * (2 * R ^ x) * D.ν k₀) * (5 * (ρ ^ g * D.ν k₀)) := by
          have hR0 : 0 ≤ R ^ x := Real.rpow_nonneg (hρ.le.trans hR) _
          refine mul_le_mul (mul_le_mul_of_nonneg_left ?_ hK) ?_ hCnn
            (mul_nonneg hK (mul_nonneg (mul_nonneg hK (mul_nonneg (by norm_num) hR0)) hk₀.le))
          · refine hX.trans ?_
            exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hRx hK) hk₀.le
          · exact hCsum.trans (mul_le_mul_of_nonneg_right hCcard hg)
      _ = (10 * (ρ ^ (-κ) * ρ ^ (-κ)) * R ^ x * ρ ^ g * D.ν k₀) * D.ν k₀ := by ring
  exact le_of_mul_le_mul_right hstep hk₀

/-- Per free label, the projections of the pinned points lie in few coarse bins. -/
theorem pts_cover (hρ : 0 < ρ) (Ω : Finset (Fin D.N × Fin D.M)) {ℓ g : ℝ} (hℓ : ρ ≤ ℓ)
    (hΩpos : ∀ p ∈ Ω, 0 < D.pm p)
    (hΩ : ∀ p ∈ Ω, ρ ^ g * D.ν p.2 < D.cmass ℓ p.2 p.1) (k₀ k : Fin D.M) :
    ∃ S : Finset ℝ, S.card ≤ ⌊ρ ^ (-g)⌋₊ ∧ ∀ a, (a, k) ∈ Ω →
      ∃ c ∈ S, |D.o a k₀ 1 - (D.g k₀ - D.g k) * D.o a k₀ 0 - c| ≤ ℓ := by
  classical
  have hℓpos : 0 < ℓ := hρ.trans_le hℓ
  set Ωk := univ.filter (fun a => (a, k) ∈ Ω) with hΩk
  set CB := Ωk.image (D.cbin ℓ k) with hCB
  refine ⟨CB.image (fun c : ℤ => (c : ℝ) * ℓ + (ℓ + ρ) / 2), ?_, ?_⟩
  · refine (card_image_le).trans ?_
    by_cases hne : Ωk.Nonempty
    · obtain ⟨a, ha⟩ := hne
      have hk : 0 < D.ν k := D.label_pos (hΩpos _ (mem_filter.mp ha).2)
      have hheavy := card_image_mul_le_of_heavy (fun a => D.nonneg a k) (D.cbin ℓ k) Ωk
        (ρ ^ g * D.ν k) (fun a ha => (hΩ _ (mem_filter.mp ha).2).le)
      rw [← D.marginal k] at hheavy
      have hgpos : 0 < ρ ^ g := Real.rpow_pos_of_pos hρ g
      have h1 : (CB.card : ℝ) * ρ ^ g ≤ 1 := by
        have h2 : (CB.card : ℝ) * ρ ^ g * D.ν k ≤ 1 * D.ν k := by
          rw [one_mul, mul_assoc]; exact hheavy
        exact le_of_mul_le_mul_right h2 hk
      have hcard : (CB.card : ℝ) ≤ ρ ^ (-g) := by
        rw [Real.rpow_neg hρ.le, inv_eq_one_div, le_div_iff₀ hgpos]
        exact h1
      exact Nat.le_floor hcard
    · rw [not_nonempty_iff_eq_empty] at hne
      simp [hCB, hne]
  · intro a ha
    have haΩk : a ∈ Ωk := mem_filter.mpr ⟨mem_univ a, ha⟩
    refine ⟨(D.cbin ℓ k a : ℝ) * ℓ + (ℓ + ρ) / 2,
      mem_image_of_mem _ (mem_image_of_mem _ haΩk), ?_⟩
    have hch := (D.change_label a k₀ k).2.1
    have hY : D.o a k₀ 1 - (D.g k₀ - D.g k) * D.o a k₀ 0 = D.o a k 1 := by
      rw [hch]; ring
    rw [hY]
    obtain ⟨h1, h2⟩ := D.fine_left_bounds hρ k a
    set w := ρ * (⌊D.o a k 1 / ρ⌋ : ℝ) with hw
    have hc1 := Int.floor_le (w / ℓ)
    have hc2 := Int.lt_floor_add_one (w / ℓ)
    have hcb : D.cbin ℓ k a = ⌊w / ℓ⌋ := rfl
    rw [hcb]
    have e1 : (⌊w / ℓ⌋ : ℝ) * ℓ ≤ w := by
      have := mul_le_mul_of_nonneg_right hc1 hℓpos.le
      rwa [div_mul_cancel₀ _ hℓpos.ne'] at this
    have e2 : w < ((⌊w / ℓ⌋ : ℝ) + 1) * ℓ := by
      have := mul_lt_mul_of_pos_right hc2 hℓpos
      rwa [div_mul_cancel₀ _ hℓpos.ne'] at this
    rw [abs_le]
    constructor <;> nlinarith

/-- The incidences of the pinned points carry a fixed share of the product of the
point law and the label marginal. -/
theorem pts_incidence (hρ : 0 < ρ) (Ω : Finset (Fin D.N × Fin D.M))
    (pts : Finset (Fin D.N)) {m : ℝ} (hm : 0 ≤ m)
    (hP : ∀ a ∈ pts, 0 < ∑ k, D.π a k)
    (hPstar : ∀ a ∈ pts, m / 2 * ∑ k, D.π a k ≤
      ∑ k ∈ univ.filter (fun k => (a, k) ∈ Ω), D.π a k)
    (μ : Fin D.N → ℝ) (hμ0 : ∀ a, 0 ≤ μ a) (hμ1 : ∑ a, μ a = 1)
    (hμsupp : ∀ a, a ∉ pts → μ a = 0) :
    ρ ^ κ * (m / 2) ≤ ∑ a, ∑ k, (if a ∈ pts ∧ (a, k) ∈ Ω then μ a * D.ν k else 0) := by
  classical
  have hrow : ∀ a, μ a * (ρ ^ κ * (m / 2)) ≤
      ∑ k, (if a ∈ pts ∧ (a, k) ∈ Ω then μ a * D.ν k else 0) := by
    intro a
    by_cases ha : a ∈ pts
    · have hPa := hP a ha
      have hlow : ρ ^ κ * (m / 2) ≤ ∑ k ∈ univ.filter (fun k => (a, k) ∈ Ω), D.ν k := by
        have hterm : ∀ k, ρ ^ κ * D.π a k / ∑ k', D.π a k' ≤ D.ν k := by
          intro k
          rw [div_le_iff₀ hPa]
          have hpair := (D.pair a k).2
          have hinv : ρ ^ κ * ρ ^ (-κ) = 1 := by rw [← Real.rpow_add hρ]; simp
          calc ρ ^ κ * D.π a k ≤ ρ ^ κ * (ρ ^ (-κ) * (∑ k', D.π a k') * D.ν k) :=
                mul_le_mul_of_nonneg_left hpair (Real.rpow_nonneg hρ.le _)
            _ = (ρ ^ κ * ρ ^ (-κ)) * (D.ν k * ∑ k', D.π a k') := by ring
            _ = D.ν k * ∑ k', D.π a k' := by rw [hinv, one_mul]
        calc ρ ^ κ * (m / 2) = ρ ^ κ * (m / 2 * ∑ k, D.π a k) / ∑ k, D.π a k := by
              field_simp
          _ ≤ ρ ^ κ * (∑ k ∈ univ.filter (fun k => (a, k) ∈ Ω), D.π a k) / ∑ k, D.π a k := by
              apply div_le_div_of_nonneg_right _ hPa.le
              exact mul_le_mul_of_nonneg_left (hPstar a ha) (Real.rpow_nonneg hρ.le _)
          _ = ∑ k ∈ univ.filter (fun k => (a, k) ∈ Ω), ρ ^ κ * D.π a k / ∑ k', D.π a k' := by
              rw [mul_sum, sum_div]
          _ ≤ ∑ k ∈ univ.filter (fun k => (a, k) ∈ Ω), D.ν k := sum_le_sum fun k _ => hterm k
      calc μ a * (ρ ^ κ * (m / 2)) ≤ μ a * ∑ k ∈ univ.filter (fun k => (a, k) ∈ Ω), D.ν k :=
            mul_le_mul_of_nonneg_left hlow (hμ0 a)
        _ = ∑ k, (if a ∈ pts ∧ (a, k) ∈ Ω then μ a * D.ν k else 0) := by
            rw [mul_sum, sum_filter]
            refine sum_congr rfl fun k _ => ?_
            simp [ha]
    · rw [hμsupp a ha, zero_mul]
      exact sum_nonneg fun k _ => by split_ifs <;> simp [hμ0]
  calc ρ ^ κ * (m / 2) = ∑ a, μ a * (ρ ^ κ * (m / 2)) := by rw [← sum_mul, hμ1, one_mul]
    _ ≤ _ := sum_le_sum fun a _ => hrow a

/-- The pinned points meet many finest time bins, which are at most `ρ^(-κ-q)`. -/
theorem q_bound (hρ : 0 < ρ) (hρ1 : ρ < 1) (k₀ : Fin D.M) (hk₀ : 0 < D.ν k₀)
    (pts : Finset (Fin D.N)) (hpos : ∀ a ∈ pts, 0 < D.π a k₀) {ℓ g m : ℝ}
    (hpts : ∀ a ∈ pts, D.cmass ℓ k₀ a ≤ ρ ^ g * D.ν k₀)
    (hM : m / 2 * D.ν k₀ ≤ ∑ a ∈ pts, D.π a k₀) :
    m / 2 ≤ ρ ^ (-κ) * ρ ^ (-q) * ρ ^ g := by
  classical
  have hθ : 0 ≤ ρ ^ g * D.ν k₀ := mul_nonneg (Real.rpow_nonneg hρ.le _) hk₀.le
  have hlight := sum_light_le (fun a => D.nonneg a k₀) (D.cbin ℓ k₀) pts hθ
  have hfilt : pts.filter (fun a => fiberMass (fun a => D.π a k₀) (D.cbin ℓ k₀)
      (D.cbin ℓ k₀ a) ≤ ρ ^ g * D.ν k₀) = pts := filter_true_of_mem fun a ha => hpts a ha
  rw [hfilt] at hlight
  have hcard := D.card_cbin_le hρ hρ1.le k₀ hk₀ ℓ pts hpos
  have h := hM.trans (hlight.trans (mul_le_mul_of_nonneg_right hcard hθ))
  have h' : m / 2 * D.ν k₀ ≤ (ρ ^ (-κ) * ρ ^ (-q) * ρ ^ g) * D.ν k₀ := by
    calc m / 2 * D.ν k₀ ≤ ρ ^ (-κ) * ρ ^ (-q) * (ρ ^ g * D.ν k₀) := h
      _ = (ρ ^ (-κ) * ρ ^ (-q) * ρ ^ g) * D.ν k₀ := by ring
  exact le_of_mul_le_mul_right h' hk₀

end TiedBlockLaw

end Submission.Obl.br3_affine_block_law_closure_rules

namespace Submission.Obl.br3_affine_block_law_closure_rules

open Finset Submission.Lib.BR3FiniteCore

namespace TiedBlockLaw

variable {x q z s σ ρ κ : ℝ} (D : TiedBlockLaw x q z s σ ρ κ)

/-- The Frostman bound of the pinned points at all radii down to the test
scale, from the profile at the depths between `jlo` and `jd`. -/
theorem pts_frostman (hρ : 0 < ρ) (hρ1 : ρ < 1) (hx0 : 0 ≤ x) (hx1 : x ≤ 1)
    {J jlo jd : ℕ} (hJ : 0 < J) (hjlo : 1 ≤ jlo) (hjlod : jlo ≤ jd) (hjdJ : jd ≤ J)
    (k₀ : Fin D.M) (hk₀ : 0 < D.ν k₀) (pts : Finset (Fin D.N)) {Mp C : ℝ}
    (hMpos : 0 < Mp) (hMp : ∑ a ∈ pts, D.π a k₀ ≤ Mp) (hνM : D.ν k₀ ≤ C * Mp)
    (G : ℕ → ℝ) {γ : ℝ} (hγ : 0 ≤ γ)
    (hG : ∀ a ∈ pts, ∀ j, jlo ≤ j → j ≤ jd →
      D.cmass (dscale ρ J j) k₀ a ≤ ρ ^ (G j) * D.ν k₀)
    (hprof : ∀ j, jlo ≤ j → j ≤ jd → γ * ((j : ℝ) / J) ≤ G j)
    (z₀ z₁ r : ℝ) (hr : dscale ρ J jd ≤ r) (hr1 : r ≤ 1) :
    (∑ a ∈ pts.filter (fun a => |D.o a k₀ 0 - z₀| ≤ r ∧ |D.o a k₀ 1 - z₁| ≤ r), D.π a k₀) /
        Mp ≤
      max (ρ ^ (-((x + γ) * ((jlo : ℝ) / J))))
        (10 * C * (ρ ^ (-κ) * ρ ^ (-κ)) * ρ ^ (-(γ / J))) * r ^ (x + γ) := by
  have hC : 0 ≤ C := by
    by_contra hneg
    push Not at hneg
    have : C * Mp < 0 := mul_neg_of_neg_of_pos hneg hMpos
    linarith
  have hK2 : 0 ≤ ρ ^ (-κ) * ρ ^ (-κ) :=
    mul_nonneg (Real.rpow_nonneg hρ.le _) (Real.rpow_nonneg hρ.le _)
  let F : ℝ → ℝ := fun R => (∑ a ∈ pts.filter
    (fun a => |D.o a k₀ 0 - z₀| ≤ R ∧ |D.o a k₀ 1 - z₁| ≤ R), D.π a k₀) / Mp
  have hF1 : ∀ R, F R ≤ 1 := by
    intro R
    show (∑ a ∈ pts.filter _, D.π a k₀) / Mp ≤ 1
    rw [div_le_one hMpos]
    exact (sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
      (fun a _ _ => D.nonneg a k₀)).trans hMp
  have hF2 : ∀ j, jlo ≤ j → j ≤ jd → ∀ R, ρ ≤ R → R ≤ dscale ρ J j →
      F R ≤ (10 * C * (ρ ^ (-κ) * ρ ^ (-κ))) * R ^ x * dscale ρ J j ^ γ := by
    intro j hj1 hj2 R hR hRj
    have hjJ : j ≤ J := hj2.trans hjdJ
    have hwin := D.pts_window_le hρ hρ1 hx0 hx1 hJ k₀ hk₀ pts hjJ (g := G j)
      (fun a ha => hG a ha j hj1 hj2) z₀ z₁ R hR hRj
    have hpow : ρ ^ (G j) ≤ dscale ρ J j ^ γ := by
      unfold dscale
      rw [← Real.rpow_mul hρ.le]
      apply Real.rpow_le_rpow_of_exponent_ge hρ hρ1.le
      have := hprof j hj1 hj2
      linarith
    have hR0 : 0 ≤ R ^ x := Real.rpow_nonneg (hρ.le.trans hR) _
    have hd0 : 0 ≤ dscale ρ J j ^ γ := Real.rpow_nonneg (dscale_pos hρ J j).le _
    show (∑ a ∈ pts.filter _, D.π a k₀) / Mp ≤ _
    rw [div_le_iff₀ hMpos]
    calc ∑ a ∈ pts.filter (fun a => |D.o a k₀ 0 - z₀| ≤ R ∧ |D.o a k₀ 1 - z₁| ≤ R), D.π a k₀
        ≤ 10 * (ρ ^ (-κ) * ρ ^ (-κ)) * R ^ x * ρ ^ (G j) * D.ν k₀ := hwin
      _ ≤ 10 * (ρ ^ (-κ) * ρ ^ (-κ)) * R ^ x * dscale ρ J j ^ γ * (C * Mp) := by
          have h10 : 0 ≤ 10 * (ρ ^ (-κ) * ρ ^ (-κ)) * R ^ x := by positivity
          exact mul_le_mul (mul_le_mul_of_nonneg_left hpow h10) hνM hk₀.le
            (mul_nonneg h10 hd0)
      _ = (10 * C * (ρ ^ (-κ) * ρ ^ (-κ))) * R ^ x * dscale ρ J j ^ γ * Mp := by ring
  exact frostman_of_profile hρ hρ1 hJ hjlo hjlod hjdJ hx0 hγ (by positivity) F hF1 hF2 r hr hr1

end TiedBlockLaw

end Submission.Obl.br3_affine_block_law_closure_rules
