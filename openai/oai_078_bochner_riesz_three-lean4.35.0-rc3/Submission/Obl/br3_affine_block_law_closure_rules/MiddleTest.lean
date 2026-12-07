import Submission.Obl.br3_affine_block_law_closure_rules.MiddleEstimates

/-!
# The scalar time-profile projection test of one tied block law

Written by session x0840 for o211 (Mathlib and this tree's own code only), for
the supplied paper's tied-clock test `x > 0 ⇒ q ≥ s` (Section 7, end of
"Replication and the first projection tests").

`profile_test`: on one finite tied block law, with all losses small, there are a
depth `d ≥ dmin` and a ratio `Γ ≥ 0` (the time profile at depth `d` in units of
`d`, almost minimal among the coarser depths) with `Γ ≤ q + κ + ε` and
`projExp (min 2 (x + max (Γ - ε₂) 0)) s ≤ Γ + ε₁/d + ε₃ + α`.
The projection test is applied at precision `ρ^d` to the pinned points
`(X, Y_{k₀})` of a homogeneous class, with all labels free.
-/

namespace Submission.Obl.br3_affine_block_law_closure_rules

open Finset Submission.Lib.BR3FiniteCore

/-- The projection test at the pinned label, at the depth `jd/J`. -/
theorem pin_test {x q z s σ ρ κ : ℝ} (D : TiedBlockLaw x q z s σ ρ κ)
    {η₀ ρ₀ ε₃ α : ℝ} (HP : UniformProj η₀ ρ₀ ε₃ α s)
    (hρ : 0 < ρ) (hρ1 : ρ < 1) (hκ : 0 ≤ κ) (hx : 0 < x) (hx1 : x ≤ 1)
    {J jd jlo : ℕ} (hJ : 0 < J) (hjd1 : 1 ≤ jd) (hjdJ : jd ≤ J)
    (hjlo : 1 ≤ jlo) (hjlod : jlo ≤ jd)
    {ε₁ γ Df d Γ m : ℝ} (hd : d = (jd : ℝ) / J) (hm : 0 < m)
    (Ω : Finset (Fin D.N × Fin D.M)) (G : ℕ → ℝ) (hΩpos : ∀ p ∈ Ω, 0 < D.pm p)
    (hGbd : ∀ p ∈ Ω, ∀ j, 1 ≤ j → j ≤ J →
      ρ ^ (G j + ε₁) * D.ν p.2 < D.cmass (dscale ρ J j) p.2 p.1 ∧
        D.cmass (dscale ρ J j) p.2 p.1 ≤ ρ ^ (G j) * D.ν p.2)
    (k₀ : Fin D.M) (pts : Finset (Fin D.N)) (hptsΩ : ∀ a ∈ pts, (a, k₀) ∈ Ω)
    (hMpos : 0 < ∑ a ∈ pts, D.π a k₀) (hMlow : m / 2 * D.ν k₀ ≤ ∑ a ∈ pts, D.π a k₀)
    (hPstar : ∀ a ∈ pts, m / 2 * ∑ k, D.π a k ≤
      ∑ k ∈ univ.filter (fun k => (a, k) ∈ Ω), D.π a k)
    (hγ0 : 0 ≤ γ) (hprof : ∀ j, jlo ≤ j → j ≤ jd → γ * ((j : ℝ) / J) ≤ G j)
    (hGjd : G jd = Γ * d)
    (hDf1 : ε₃ ≤ Df) (hDf2 : Df ≤ 2) (hDfle : Df ≤ x + γ)
    (hL1 : (x + γ) * ((jlo : ℝ) / J) ≤ d * η₀)
    (hL2 : 10 * (2 / m) * (ρ ^ (-κ) * ρ ^ (-κ)) * ρ ^ (-(γ / J)) ≤ ρ ^ (-(d * η₀)))
    (hL3 : κ ≤ d * η₀)
    (hL4 : ρ ^ (d * η₀) ≤ ρ ^ κ * (m / 2))
    (hρ₀ : ρ ^ d < ρ₀) :
    projExp Df s ≤ Γ + ε₁ / d + ε₃ + α := by
  classical
  have hJr : (0 : ℝ) < J := by exact_mod_cast hJ
  have hjdr : (0 : ℝ) < jd := by exact_mod_cast hjd1
  have hd0 : 0 < d := by rw [hd]; exact div_pos hjdr hJr
  obtain ⟨Mp, hMp⟩ : ∃ Mp, Mp = ∑ a ∈ pts, D.π a k₀ := ⟨_, rfl⟩
  rw [← hMp] at hMpos hMlow
  have hptspos : ∀ a ∈ pts, 0 < D.π a k₀ := fun a ha => hΩpos _ (hptsΩ a ha)
  have hk₀ : 0 < D.ν k₀ := by
    obtain ⟨a, ha⟩ : pts.Nonempty := by
      by_contra h
      rw [not_nonempty_iff_eq_empty] at h
      rw [hMp, h, sum_empty] at hMpos
      exact lt_irrefl _ hMpos
    exact D.label_pos (hptspos a ha)
  -- the scale of the test
  obtain ⟨ℓs, hℓs⟩ : ∃ ℓs, ℓs = dscale ρ J jd := ⟨_, rfl⟩
  have hℓs_eq : ℓs = ρ ^ d := by rw [hℓs, hd]; rfl
  have hℓs0 : 0 < ℓs := by rw [hℓs]; exact dscale_pos hρ J jd
  have hρℓs : ρ ≤ ℓs := by rw [hℓs]; exact le_dscale hρ hρ1 hJ hjdJ
  have hℓs1 : ℓs < 1 := by rw [hℓs_eq]; exact Real.rpow_lt_one hρ.le hρ1 hd0
  have hℓsρ₀ : ℓs < ρ₀ := by rw [hℓs_eq]; exact hρ₀
  have hℓsη : ℓs ^ (-η₀) = ρ ^ (-(d * η₀)) := by
    rw [hℓs_eq, ← Real.rpow_mul hρ.le]; ring_nf
  -- the point law
  let μ : Fin D.N → ℝ := fun a => if a ∈ pts then D.π a k₀ / Mp else 0
  have hμ0 : ∀ a, 0 ≤ μ a := fun a => by
    show 0 ≤ (if a ∈ pts then D.π a k₀ / Mp else 0)
    split_ifs
    · exact div_nonneg (D.nonneg a k₀) hMpos.le
    · exact le_rfl
  have hμ1 : ∑ a, μ a = 1 := by
    show ∑ a, (if a ∈ pts then D.π a k₀ / Mp else 0) = 1
    rw [← sum_filter]
    have : univ.filter (fun a => a ∈ pts) = pts := by ext a; simp
    rw [this, ← sum_div, ← hMp, div_self hMpos.ne']
  have hμsupp : ∀ a, a ∉ pts → μ a = 0 := fun a ha => by
    show (if a ∈ pts then D.π a k₀ / Mp else 0) = 0
    rw [if_neg ha]
  have hνM : D.ν k₀ ≤ 2 / m * Mp := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hm]
    linarith
  have hPROJ := HP Df hDf1 hDf2 ℓs hℓs0 hℓsρ₀ (Fin D.N) (Fin D.M) μ
    (fun a => D.o a k₀ 0) (fun a => D.o a k₀ 1) D.ν (fun k => D.g k₀ - D.g k)
    (fun a k => a ∈ pts ∧ (a, k) ∈ Ω) ⌊ρ ^ (-(G jd + ε₁))⌋₊ hμ0 hμ1
    (fun a => ⟨(D.abs_o_le_half a k₀ 0).trans (by norm_num),
      (D.abs_o_le_half a k₀ 1).trans (by norm_num)⟩)
    D.label_nonneg D.label_total
    (fun k => by
      have h1 := (D.parameter_bound k₀).1
      have h2 := (D.parameter_bound k).1
      calc |D.g k₀ - D.g k| ≤ |D.g k₀| + |D.g k| := abs_sub _ _
        _ ≤ 1 := by linarith)
    (fun z₀ z₁ r hr hr1 => by
      have hLHS : ∑ P ∈ univ.filter (fun P => |D.o P k₀ 0 - z₀| ≤ r ∧ |D.o P k₀ 1 - z₁| ≤ r),
          μ P = (∑ a ∈ pts.filter (fun a => |D.o a k₀ 0 - z₀| ≤ r ∧ |D.o a k₀ 1 - z₁| ≤ r),
            D.π a k₀) / Mp := by
        show ∑ P ∈ univ.filter _, (if P ∈ pts then D.π P k₀ / Mp else 0) = _
        rw [sum_div, ← sum_filter]
        congr 1
        ext a
        simp only [mem_filter, mem_univ, true_and]
        tauto
      rw [hLHS]
      have hfr := D.pts_frostman hρ hρ1 hx.le hx1 hJ hjlo hjlod hjdJ k₀ hk₀ pts hMpos
        (le_of_eq hMp.symm) hνM G hγ0
        (fun a ha j hj1 hj2 => (hGbd _ (hptsΩ a ha) j (hjlo.trans hj1) (hj2.trans hjdJ)).2)
        hprof z₀ z₁ r (by rw [← hℓs]; exact hr) hr1
      refine hfr.trans ?_
      have hr0 : 0 < r := hℓs0.trans_le hr
      have hrpow : r ^ (x + γ) ≤ r ^ Df := Real.rpow_le_rpow_of_exponent_ge hr0 hr1 hDfle
      refine mul_le_mul (max_le ?_ ?_) hrpow (Real.rpow_nonneg hr0.le _)
        (Real.rpow_nonneg hℓs0.le _)
      · rw [hℓsη]
        exact Real.rpow_le_rpow_of_exponent_ge hρ hρ1.le (by linarith)
      · rw [hℓsη]; exact hL2)
    (fun t r hr hr1 => by
      have hfilt : univ.filter (fun k => |D.g k₀ - D.g k - t| ≤ r) =
          univ.filter (fun k => |D.g k - (D.g k₀ - t)| ≤ r) := by
        ext k
        simp only [mem_filter, mem_univ, true_and]
        rw [show D.g k₀ - D.g k - t = -(D.g k - (D.g k₀ - t)) by ring, abs_neg]
      rw [hfilt]
      refine ((D.parameter_caps (D.g k₀ - t) r (hρℓs.trans hr)).1).trans ?_
      refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg (hℓs0.le.trans hr) _)
      rw [hℓsη]
      exact Real.rpow_le_rpow_of_exponent_ge hρ hρ1.le (by linarith))
    (by
      have hinc := D.pts_incidence hρ Ω pts hm.le
        (fun a ha => D.point_pos (hptspos a ha)) hPstar μ hμ0 hμ1 hμsupp
      refine le_trans ?_ hinc
      rw [hℓs_eq, ← Real.rpow_mul hρ.le]
      exact hL4)
    (fun k => by
      obtain ⟨S, hS, hcov⟩ := D.pts_cover hρ Ω (ℓ := ℓs) (g := G jd + ε₁) hρℓs hΩpos
        (fun p hp => by
          have := (hGbd p hp jd hjd1 hjdJ).1
          rw [hℓs]; exact this) k₀ k
      exact ⟨S, hS, fun a ha => hcov a ha.2⟩)
  -- compare the count with its exponent
  have hcount : (⌊ρ ^ (-(G jd + ε₁))⌋₊ : ℝ) ≤ ℓs ^ (-(Γ + ε₁ / d)) := by
    refine (Nat.floor_le (Real.rpow_nonneg hρ.le _)).trans (le_of_eq ?_)
    rw [hℓs_eq, ← Real.rpow_mul hρ.le, hGjd]
    congr 1
    field_simp
  have h := hPROJ.trans hcount
  rw [Real.rpow_le_rpow_left_iff_of_base_lt_one hℓs0 hℓs1] at h
  linarith

set_option maxHeartbeats 1000000 in
/-- The scalar time-profile test on one finite tied block law with small losses. -/
theorem profile_test {x q z s σ ρ κ : ℝ} (D : TiedBlockLaw x q z s σ ρ κ)
    {η₀ ρ₀ ε₃ α : ℝ} (HP : UniformProj η₀ ρ₀ ε₃ α s)
    (hρ : 0 < ρ) (hρ1 : ρ < 1) (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1)
    (hx : 0 < x) (hx1 : x ≤ 1) (hq : 0 ≤ q) (hq2 : q ≤ 2)
    {J K n₂ : ℕ} {ε ε₁ ε₂ dmin T : ℝ} (hJ : 0 < J) (hε : 0 < ε) (hε1 : ε ≤ 1) (hε₁ : 0 < ε₁)
    (hε₂ : 0 < ε₂) (hε₂1 : ε₂ ≤ 1) (hη₀ : 0 < η₀) (hε₃x : ε₃ ≤ x)
    (hdmin : dmin = (ε₂ / 4) ^ n₂) (hT : T = ((K : ℝ) + 1) ^ J)
    (hn₂ : 4 ≤ n₂ * ε₂) (hε₂η : ε₂ ≤ η₀ / 4)
    (hJbig : 16 ≤ J * (dmin * η₀))
    (hκsmall : κ ≤ dmin * η₀ / 8)
    (hcap : ρ ^ (-κ) * ρ ^ (-q) * ρ ^ ((K : ℝ) * ε₁) * J < 1 / T)
    (hqc : ρ ^ ε * (2 * T) ≤ 1)
    (hfc : 20 * T ≤ ρ ^ (-(dmin * η₀ / 4)))
    (hic : 2 * T ≤ ρ ^ (-(dmin * η₀ / 2)))
    (hρ₀ : ρ ^ dmin < ρ₀) :
    ∃ Γ d : ℝ, dmin ≤ d ∧ 0 ≤ Γ ∧ Γ ≤ q + κ + ε ∧
      projExp (min 2 (x + max (Γ - ε₂) 0)) s ≤ Γ + ε₁ / d + ε₃ + α := by
  classical
  have hdmin0 : 0 < dmin := by rw [hdmin]; exact pow_pos (by linarith) _
  have hT1 : 1 ≤ T := by
    rw [hT]; exact one_le_pow₀ (by have := Nat.cast_nonneg (α := ℝ) K; linarith)
  have hT0 : 0 < T := by linarith
  have hJr : (0 : ℝ) < J := by exact_mod_cast hJ
  -- the class and the pin
  obtain ⟨Ω, G, hΩpos, hΩmass, hG0, hGbd⟩ :=
    D.exists_class hρ hρ1 hJ hε₁ (by rw [← hT]; exact hcap)
  rw [← hT] at hΩmass
  have hm : 0 < 1 / T := by positivity
  obtain ⟨k₀, pts, hptsΩ, hMpos, hMlow, hPstar⟩ := D.exists_pin Ω hΩpos hm hΩmass
  have hptspos : ∀ a ∈ pts, 0 < D.π a k₀ := fun a ha => hΩpos _ (hptsΩ a ha)
  have hk₀ : 0 < D.ν k₀ := by
    obtain ⟨a, ha⟩ : pts.Nonempty := by
      by_contra h
      rw [not_nonempty_iff_eq_empty] at h
      rw [h, sum_empty] at hMpos
      exact lt_irrefl _ hMpos
    exact D.label_pos (hptspos a ha)
  -- the profile at the finest depth bounds q
  have hGJ : G J ≤ q + κ + ε := by
    have h := D.q_bound hρ hρ1 k₀ hk₀ pts hptspos (ℓ := dscale ρ J J) (g := G J) (m := 1 / T)
      (fun a ha => (hGbd _ (hptsΩ a ha) J hJ le_rfl).2) hMlow
    have hcomb : ρ ^ (-κ) * ρ ^ (-q) * ρ ^ (G J) = ρ ^ (G J - κ - q) := by
      rw [← Real.rpow_add hρ, ← Real.rpow_add hρ]; ring_nf
    rw [hcomb] at h
    have hε' : ρ ^ ε ≤ 1 / T / 2 := by
      rw [div_div, le_div_iff₀ (by positivity)]
      linarith
    have h2 := (Real.rpow_le_rpow_left_iff_of_base_lt_one hρ hρ1).mp (hε'.trans h)
    linarith
  -- descent to an almost minimal ratio
  let f : ℕ → ℝ := fun j => G j * J / j
  have hf0 : ∀ j, (1 ≤ j ∧ j ≤ J) → 0 ≤ f j := fun j _ =>
    div_nonneg (mul_nonneg (hG0 j) (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
  have hfJ : f J = G J := by
    show G J * J / J = G J
    field_simp
  have hfJle : f J ≤ n₂ * ε₂ := by rw [hfJ]; linarith
  obtain ⟨jd, ⟨hjd1, hjdJ⟩, -, hjdlow, hfjd, hmin⟩ :=
    exists_descent (fun j => 1 ≤ j ∧ j ≤ J) f hf0 hε₂ (c := ε₂ / 4) (by positivity)
      (by linarith) n₂ J ⟨hJ, le_rfl⟩ hfJle
  rw [← hdmin] at hjdlow
  have hjdr : (0 : ℝ) < jd := by exact_mod_cast hjd1
  obtain ⟨d, hd⟩ : ∃ d : ℝ, d = (jd : ℝ) / J := ⟨_, rfl⟩
  obtain ⟨Γ, hΓ⟩ : ∃ Γ, Γ = f jd := ⟨_, rfl⟩
  have hd0 : 0 < d := by rw [hd]; exact div_pos hjdr hJr
  have hdmin_d : dmin ≤ d := by
    rw [hd, le_div_iff₀ hJr]; exact hjdlow
  have hΓ0 : 0 ≤ Γ := hΓ ▸ hf0 jd ⟨hjd1, hjdJ⟩
  have hΓq : Γ ≤ q + κ + ε := by rw [hΓ]; exact hfjd.trans (hfJ ▸ hGJ)
  have hGjd : G jd = Γ * d := by
    rw [hΓ, hd]
    show G jd = G jd * J / jd * (jd / J)
    field_simp
  -- the coarsest depth of the Frostman range
  obtain ⟨jlo, hjlo⟩ : ∃ jlo, jlo = max 1 ⌈ε₂ / 4 * jd⌉₊ := ⟨_, rfl⟩
  have hjlo1 : 1 ≤ jlo := hjlo ▸ le_max_left _ _
  have hjlod : jlo ≤ jd := hjlo ▸ max_le hjd1 (Nat.ceil_le.mpr (by
      have : ε₂ / 4 * jd ≤ 1 * jd := mul_le_mul_of_nonneg_right (by linarith) hjdr.le
      simpa using this))
  have hjlo_le : (jlo : ℝ) ≤ ε₂ / 4 * jd + 1 := by
    rcases le_total 1 ⌈ε₂ / 4 * (jd : ℝ)⌉₊ with h | h
    · rw [hjlo, max_eq_right h]
      have := Nat.ceil_lt_add_one (show 0 ≤ ε₂ / 4 * (jd : ℝ) by positivity)
      linarith
    · rw [hjlo, max_eq_left h]
      have : 0 ≤ ε₂ / 4 * (jd : ℝ) := by positivity
      push_cast; linarith
  -- the profile exponent
  obtain ⟨γ, hγ⟩ : ∃ γ, γ = max (Γ - ε₂) 0 := ⟨_, rfl⟩
  have hγ0 : 0 ≤ γ := hγ ▸ le_max_right _ _
  have hγΓ : γ ≤ Γ := hγ ▸ max_le (by linarith) hΓ0
  have hprof : ∀ j, jlo ≤ j → j ≤ jd → γ * ((j : ℝ) / J) ≤ G j := by
    intro j hj1 hj2
    have hj1' : 1 ≤ j := hjlo1.trans hj1
    have hjJ : j ≤ J := hj2.trans hjdJ
    have hjr : (0 : ℝ) < j := by exact_mod_cast hj1'
    have hcj : ε₂ / 4 * jd ≤ j := by
      have := Nat.le_ceil (ε₂ / 4 * (jd : ℝ))
      have h' : (⌈ε₂ / 4 * (jd : ℝ)⌉₊ : ℝ) ≤ jlo := by
        rw [hjlo]; exact_mod_cast le_max_right _ _
      have h'' : (jlo : ℝ) ≤ j := by exact_mod_cast hj1
      linarith
    have hm' := hmin j ⟨hj1', hjJ⟩ hj2 hcj
    rcases le_total (Γ - ε₂) 0 with h0 | h0
    · rw [hγ, max_eq_right h0, zero_mul]; exact hG0 j
    · rw [hγ, max_eq_left h0]
      have : Γ - ε₂ ≤ G j * J / j := by rw [hΓ]; exact hm'
      rw [le_div_iff₀ hjr] at this
      rw [mul_div_assoc', div_le_iff₀ hJr]
      linarith
  -- the loss conditions
  have hdη : dmin * η₀ ≤ d * η₀ := mul_le_mul_of_nonneg_right hdmin_d hη₀.le
  have hJinv : 4 / (J : ℝ) ≤ dmin * η₀ / 4 := by
    rw [div_le_iff₀ hJr]
    have e : dmin * η₀ / 4 * J = J * (dmin * η₀) / 4 := by ring
    rw [e]; linarith
  have hL1 : (x + γ) * ((jlo : ℝ) / J) ≤ d * η₀ := by
    have h1 : (jlo : ℝ) / J ≤ ε₂ / 4 * d + 1 / J := by
      rw [hd, div_le_iff₀ hJr]
      calc (jlo : ℝ) ≤ ε₂ / 4 * jd + 1 := hjlo_le
        _ = (ε₂ / 4 * (jd / J) + 1 / J) * J := by field_simp
    have h2 : x + γ ≤ 5 := by linarith
    have h3 : 0 ≤ (jlo : ℝ) / J := by positivity
    calc (x + γ) * ((jlo : ℝ) / J) ≤ 5 * ((jlo : ℝ) / J) :=
          mul_le_mul_of_nonneg_right h2 h3
      _ ≤ 5 * (ε₂ / 4 * d + 1 / J) := by linarith
      _ = 5 / 4 * (ε₂ * d) + 5 / 4 * (4 / J) := by ring
      _ ≤ 5 / 4 * (η₀ / 4 * d) + 5 / 4 * (dmin * η₀ / 4) := by
          have ha : ε₂ * d ≤ η₀ / 4 * d := mul_le_mul_of_nonneg_right hε₂η hd0.le
          linarith
      _ ≤ d * η₀ := by
          have h := hdη
          have e : 5 / 4 * (η₀ / 4 * d) + 5 / 4 * (dmin * η₀ / 4) =
            5 / 16 * (d * η₀) + 5 / 16 * (dmin * η₀) := by ring
          rw [e]
          have hdη0 : 0 ≤ d * η₀ := mul_nonneg hd0.le hη₀.le
          linarith
  have hL2 : 10 * (2 / (1 / T)) * (ρ ^ (-κ) * ρ ^ (-κ)) * ρ ^ (-(γ / J)) ≤
      ρ ^ (-(d * η₀)) := by
    have e1 : 10 * (2 / (1 / T)) = 20 * T := by field_simp; ring
    rw [e1]
    have h1 : ρ ^ (-κ) * ρ ^ (-κ) ≤ ρ ^ (-(dmin * η₀ / 4)) := by
      rw [← Real.rpow_add hρ]
      exact Real.rpow_le_rpow_of_exponent_ge hρ hρ1.le (by linarith)
    have h2 : ρ ^ (-(γ / J)) ≤ ρ ^ (-(dmin * η₀ / 4)) := by
      apply Real.rpow_le_rpow_of_exponent_ge hρ hρ1.le
      have : γ / J ≤ 4 / J := div_le_div_of_nonneg_right (by linarith) hJr.le
      linarith
    have h3 : ρ ^ (-(dmin * η₀ / 4)) * ρ ^ (-(dmin * η₀ / 4)) * ρ ^ (-(dmin * η₀ / 4)) ≤
        ρ ^ (-(d * η₀)) := by
      rw [← Real.rpow_add hρ, ← Real.rpow_add hρ]
      exact Real.rpow_le_rpow_of_exponent_ge hρ hρ1.le (by linarith)
    calc 20 * T * (ρ ^ (-κ) * ρ ^ (-κ)) * ρ ^ (-(γ / J))
        ≤ ρ ^ (-(dmin * η₀ / 4)) * ρ ^ (-(dmin * η₀ / 4)) * ρ ^ (-(dmin * η₀ / 4)) := by
          gcongr
      _ ≤ ρ ^ (-(d * η₀)) := h3
  have hL3 : κ ≤ d * η₀ := by
    have : 0 ≤ dmin * η₀ := mul_nonneg hdmin0.le hη₀.le
    linarith
  have hL4 : ρ ^ (d * η₀) ≤ ρ ^ κ * (1 / T / 2) := by
    have h1 : ρ ^ (d * η₀ / 2) ≤ ρ ^ κ := by
      apply Real.rpow_le_rpow_of_exponent_ge hρ hρ1.le
      have : 0 ≤ dmin * η₀ := mul_nonneg hdmin0.le hη₀.le
      linarith
    have h2 : ρ ^ (d * η₀ / 2) ≤ 1 / T / 2 := by
      have h3 : ρ ^ (d * η₀ / 2) ≤ ρ ^ (dmin * η₀ / 2) :=
        Real.rpow_le_rpow_of_exponent_ge hρ hρ1.le (by linarith)
      have h4 : ρ ^ (dmin * η₀ / 2) * (2 * T) ≤ 1 := by
        have h5 : ρ ^ (dmin * η₀ / 2) * ρ ^ (-(dmin * η₀ / 2)) = 1 := by
          rw [← Real.rpow_add hρ]; simp
        have h6 := mul_le_mul_of_nonneg_left hic (Real.rpow_nonneg hρ.le (dmin * η₀ / 2))
        linarith
      rw [div_div, le_div_iff₀ (by positivity)]
      have h7 := mul_le_mul_of_nonneg_right h3 (by positivity : (0 : ℝ) ≤ T * 2)
      linarith
    calc ρ ^ (d * η₀) = ρ ^ (d * η₀ / 2) * ρ ^ (d * η₀ / 2) := by
          rw [← Real.rpow_add hρ]; ring_nf
      _ ≤ ρ ^ κ * (1 / T / 2) :=
          mul_le_mul h1 h2 (Real.rpow_nonneg hρ.le _) (Real.rpow_nonneg hρ.le _)
  have hρ₀' : ρ ^ d < ρ₀ :=
    lt_of_le_of_lt (Real.rpow_le_rpow_of_exponent_ge hρ hρ1.le hdmin_d) hρ₀
  refine ⟨Γ, d, hdmin_d, hΓ0, hΓq, ?_⟩
  rw [← hγ]
  exact pin_test D HP hρ hρ1 hκ hx hx1 hJ hjd1 hjdJ hjlo1 hjlod hd hm Ω G hΩpos hGbd k₀ pts
    hptsΩ hMpos hMlow hPstar hγ0 hprof hGjd
    (le_min (by linarith) (by linarith)) (min_le_left _ _) (min_le_right _ _)
    hL1 hL2 hL3 hL4 hρ₀'

/-- A small power of a small base. -/
theorem rpow_lt_of_lt_root {ρ c e : ℝ} (hρ : 0 < ρ) (hc : 0 < c) (he : 0 < e)
    (h : ρ < c ^ (1 / e)) : ρ ^ e < c := by
  have h1 : ρ ^ e < (c ^ (1 / e)) ^ e := Real.rpow_lt_rpow hρ.le h he
  rwa [← Real.rpow_mul hc.le, one_div_mul_cancel he.ne', Real.rpow_one] at h1

/-- **Tied clocks, the scalar time profile.** A tied block-law family with a
positive `X` rate has middle rate at least the time rate: `x > 0 ⇒ q ≥ s`. -/
theorem middle_rate_ge (H : Submission.Lib.BR3RateModel.ProjectionHypothesis)
    {x q z s σ : ℝ} (hx : 0 < x) (hx1 : x ≤ 1) (hq : 0 ≤ q) (hq2 : q ≤ 2)
    (hs : 0 < s) (hs1 : s ≤ 1) (hfam : TiedFamily x q z s σ) : s ≤ q := by
  by_contra hlt
  push Not at hlt
  -- the accuracy
  obtain ⟨ε, hε, hεx, hεq, hε1⟩ : ∃ ε : ℝ, 0 < ε ∧ 16 * ε ≤ x ∧ 16 * ε ≤ s - q ∧ ε ≤ 1 / 16 :=
    ⟨min (x / 16) (min ((s - q) / 16) (1 / 16)), by positivity,
      by have := min_le_left (x / 16) (min ((s - q) / 16) (1 / 16)); linarith,
      by have := (min_le_right (x / 16) (min ((s - q) / 16) (1 / 16))).trans
            (min_le_left _ _); linarith,
      (min_le_right _ _).trans (min_le_right _ _)⟩
  obtain ⟨η₀, ρ₀, hη₀, hρ₀, HP⟩ := proj_uniform H hs hs1 hε hε
  -- the descent threshold and the depth floor
  obtain ⟨ε₂, hε₂⟩ : ∃ ε₂, ε₂ = min ε (η₀ / 4) := ⟨_, rfl⟩
  have hε₂0 : 0 < ε₂ := by rw [hε₂]; positivity
  have hε₂ε : ε₂ ≤ ε := hε₂ ▸ min_le_left _ _
  have hε₂η : ε₂ ≤ η₀ / 4 := hε₂ ▸ min_le_right _ _
  obtain ⟨n₂, hn₂⟩ : ∃ n₂ : ℕ, n₂ = ⌈4 / ε₂⌉₊ := ⟨_, rfl⟩
  have hn₂' : 4 ≤ n₂ * ε₂ := by
    rw [hn₂]
    have := Nat.le_ceil (4 / ε₂)
    have h2 : 4 / ε₂ * ε₂ = 4 := div_mul_cancel₀ _ hε₂0.ne'
    nlinarith
  obtain ⟨dmin, hdmin⟩ : ∃ dmin, dmin = (ε₂ / 4) ^ n₂ := ⟨_, rfl⟩
  have hdmin0 : 0 < dmin := by rw [hdmin]; positivity
  have hdmin1 : dmin ≤ 1 := by
    rw [hdmin]; exact pow_le_one₀ (by positivity) (by linarith)
  -- the mesh, the level step and the classes
  obtain ⟨J, hJ⟩ : ∃ J : ℕ, J = ⌈16 / (dmin * η₀)⌉₊ + 1 := ⟨_, rfl⟩
  have hJ0 : 0 < J := by omega
  have hJbig : 16 ≤ J * (dmin * η₀) := by
    have hdη : 0 < dmin * η₀ := mul_pos hdmin0 hη₀
    have h1 := Nat.le_ceil (16 / (dmin * η₀))
    have h2 : ((⌈16 / (dmin * η₀)⌉₊ : ℕ) : ℝ) ≤ J := by rw [hJ]; push_cast; linarith
    have h3 : 16 / (dmin * η₀) * (dmin * η₀) = 16 := div_mul_cancel₀ _ hdη.ne'
    nlinarith
  obtain ⟨ε₁, hε₁⟩ : ∃ ε₁, ε₁ = ε * dmin := ⟨_, rfl⟩
  have hε₁0 : 0 < ε₁ := by rw [hε₁]; positivity
  obtain ⟨K, hK⟩ : ∃ K : ℕ, K = ⌈4 / ε₁⌉₊ := ⟨_, rfl⟩
  have hKε : 4 ≤ (K : ℝ) * ε₁ := by
    rw [hK]
    have := Nat.le_ceil (4 / ε₁)
    have h2 : 4 / ε₁ * ε₁ = 4 := div_mul_cancel₀ _ hε₁0.ne'
    nlinarith
  obtain ⟨T, hT⟩ : ∃ T : ℝ, T = ((K : ℝ) + 1) ^ J := ⟨_, rfl⟩
  have hT1 : 1 ≤ T := by
    rw [hT]; exact one_le_pow₀ (by have := Nat.cast_nonneg (α := ℝ) K; linarith)
  have hT0 : 0 < T := by linarith
  -- the loss
  obtain ⟨κ, hκ⟩ : ∃ κ, κ = min (dmin * η₀ / 8) ε := ⟨_, rfl⟩
  have hκ0 : 0 < κ := by rw [hκ]; positivity
  have hκd : κ ≤ dmin * η₀ / 8 := hκ ▸ min_le_left _ _
  have hκε : κ ≤ ε := hκ ▸ min_le_right _ _
  -- the precision threshold
  have hJr : (0 : ℝ) < J := by exact_mod_cast hJ0
  obtain ⟨ρ₁, hρ₁⟩ : ∃ ρ₁ : ℝ, ρ₁ = min (1 / 2) (min (1 / (J * T))
      (min ((1 / (2 * T)) ^ (1 / ε)) (min ((1 / (20 * T)) ^ (1 / (dmin * η₀ / 4)))
        (ρ₀ ^ (1 / dmin))))) := ⟨_, rfl⟩
  have hρ₁0 : 0 < ρ₁ := by rw [hρ₁]; positivity
  obtain ⟨ρ, hρ, hρlt, ⟨D⟩⟩ := hfam κ hκ0 ρ₁ hρ₁0
  have hρ12 : ρ < 1 / 2 := hρlt.trans_le (hρ₁ ▸ min_le_left _ _)
  have hρ1 : ρ < 1 := by linarith
  have hρc2 : ρ < 1 / (J * T) :=
    hρlt.trans_le (hρ₁ ▸ (min_le_right _ _).trans (min_le_left _ _))
  have hρc3 : ρ < (1 / (2 * T)) ^ (1 / ε) :=
    hρlt.trans_le (hρ₁ ▸ (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hρc4 : ρ < (1 / (20 * T)) ^ (1 / (dmin * η₀ / 4)) :=
    hρlt.trans_le (hρ₁ ▸ (min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans (min_le_left _ _))))
  have hρc6 : ρ < ρ₀ ^ (1 / dmin) :=
    hρlt.trans_le (hρ₁ ▸ (min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans (min_le_right _ _))))
  -- the smallness conditions
  have hcap : ρ ^ (-κ) * ρ ^ (-q) * ρ ^ ((K : ℝ) * ε₁) * J < 1 / T := by
    have he : ρ ^ (-κ) * ρ ^ (-q) * ρ ^ ((K : ℝ) * ε₁) = ρ ^ ((K : ℝ) * ε₁ - κ - q) := by
      rw [← Real.rpow_add hρ, ← Real.rpow_add hρ]; ring_nf
    rw [he]
    have h1 : ρ ^ ((K : ℝ) * ε₁ - κ - q) ≤ ρ := by
      calc ρ ^ ((K : ℝ) * ε₁ - κ - q) ≤ ρ ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_ge hρ hρ1.le (by linarith)
        _ = ρ := Real.rpow_one ρ
    have h2 : ρ * J < 1 / T := by
      rw [lt_div_iff₀ hT0]
      have := (lt_div_iff₀ (by positivity : (0 : ℝ) < J * T)).mp hρc2
      linarith
    calc ρ ^ ((K : ℝ) * ε₁ - κ - q) * J ≤ ρ * J := mul_le_mul_of_nonneg_right h1 hJr.le
      _ < 1 / T := h2
  have hqc : ρ ^ ε * (2 * T) ≤ 1 := by
    have h := rpow_lt_of_lt_root hρ (by positivity) hε hρc3
    rw [lt_div_iff₀ (by positivity)] at h
    linarith
  have hfc : 20 * T ≤ ρ ^ (-(dmin * η₀ / 4)) := by
    have hpos : 0 < dmin * η₀ / 4 := by positivity
    have h := rpow_lt_of_lt_root hρ (by positivity) hpos hρc4
    rw [Real.rpow_neg hρ.le, le_inv_comm₀ (by positivity) (Real.rpow_pos_of_pos hρ _)]
    rw [one_div] at h
    exact h.le
  have hic : 2 * T ≤ ρ ^ (-(dmin * η₀ / 2)) := by
    have h1 : ρ ^ (-(dmin * η₀ / 4)) ≤ ρ ^ (-(dmin * η₀ / 2)) :=
      Real.rpow_le_rpow_of_exponent_ge hρ hρ1.le (by
        have : 0 ≤ dmin * η₀ := by positivity
        linarith)
    linarith
  have hρ₀' : ρ ^ dmin < ρ₀ := rpow_lt_of_lt_root hρ hρ₀ hdmin0 hρc6
  -- the test
  obtain ⟨Γ, d, hdd, hΓ0, hΓq, hproj⟩ := profile_test D HP hρ hρ1 hκ0.le (by linarith)
    hx hx1 hq hq2 hJ0 hε (by linarith) hε₁0 hε₂0 (by linarith) hη₀ (by linarith)
    hdmin hT hn₂' hε₂η hJbig hκd hcap hqc hfc hic hρ₀'
  -- the contradiction
  have hd0 : 0 < d := hdmin0.trans_le hdd
  have hε₁d : ε₁ / d ≤ ε := by
    rw [div_le_iff₀ hd0, hε₁]
    exact mul_le_mul_of_nonneg_left hdd hε.le
  have hΓ1 : Γ + 3 * ε < 1 := by linarith
  have hlow : Γ + 3 * ε < projExp (min 2 (x + max (Γ - ε₂) 0)) s := by
    unfold projExp
    have hDf : Γ + 3 * ε < min 2 (x + max (Γ - ε₂) 0) := by
      apply lt_min (by linarith)
      have := le_max_left (Γ - ε₂) 0
      linarith
    refine lt_min hΓ1 (lt_min hDf ?_)
    rcases le_total 2 (x + max (Γ - ε₂) 0) with h | h
    · rw [min_eq_left h]; linarith
    · rw [min_eq_right h]
      have := le_max_left (Γ - ε₂) 0
      linarith
  linarith
