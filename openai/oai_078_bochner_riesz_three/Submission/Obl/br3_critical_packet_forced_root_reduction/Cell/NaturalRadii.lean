import Submission.Obl.br3_critical_packet_forced_root_reduction.Cell.Repayment

/-!
# Natural list radii for the isotropic repayment

For local systems of duration `2h` with common endpoint depth `u`, the natural scales are
`ρ_t = ε^u`, `ρ₀ = ε^(u+h)`, `σ_t = ε^(u+2h)`, line-cell meshes `ε^(u-h)` and `ε^(u+h)/2`.
With the tail cutoff `T₀ = ε^(-θ)` and incoming geometry of constant `C_in` in natural
units, `natural_radii` chooses all list radii of `iso_cut_repayment` and bounds its error
term by `8θ + 2δ + κ + α + (3 log(4 C_w) + log L_J + C_nat)/ℓ`, with `C_nat` depending only
on `R'`, `C_in`, `B.J`, the coherence constant and `γ`.
-/

open scoped BigOperators

namespace Submission.Obl.br3_critical_packet_forced_root_reduction.Cell

open Submission.Obl.br3_critical_packet_forced_root_reduction.PacketSystem
open Submission.Obl.br3_packet_preliminary_rate

/-- The natural scales of a system of duration `2h`. -/
theorem natural_scales {B : ClassBounds} {S : PacketSystem} (hS : S.InClass B) {h : ℝ}
    (ht : S.t = 2 * h) :
    S.ρt = S.ε ^ endDepth S ∧ S.ρ0 = S.ε ^ (endDepth S + h) ∧
      S.σt = S.ε ^ (endDepth S + 2 * h) ∧ meshV S h = S.ε ^ (endDepth S - h) ∧
      meshX S h = S.ε ^ (endDepth S + h) / 2 := by
  have hε := hS.1
  have hε1 := hS.2.1
  refine ⟨rhot_eq_rpow hS, ?_, ?_, rfl, ?_⟩
  · have hρ := Submission.Obl.br3_packet_preliminary_rate.PacketSystem.rho0_pos hS
    apply Real.log_injOn_pos (Set.mem_Ioi.mpr hρ) (Set.mem_Ioi.mpr (Real.rpow_pos_of_pos hε _))
    rw [Submission.Obl.br3_packet_preliminary_rate.PacketSystem.log_rho0_eq hS,
      Real.log_rpow hε, Submission.Obl.br3_packet_preliminary_rate.PacketSystem.log_eps_eq hS]
    unfold endDepth
    rw [ht]
    ring
  · rw [sigmat_eq_rpow hS, ht]
  · unfold meshX ptDuration
    rw [ht, show endDepth S - h + (2 * h + Real.log 2 / S.ℓ) =
      (endDepth S + h) + Real.log 2 / S.ℓ by ring, Real.rpow_add hε]
    have : S.ε ^ (Real.log 2 / S.ℓ) = 1 / 2 := by
      have h2 := rpow_log_two_div_ell hε hε1
      rw [show S.ℓ = Real.log (1 / S.ε) from rfl]
      exact h2
    rw [this]
    ring

/-- A ceiling bound. -/
theorem two_ceil_add_one_le {x : ℝ} (hx : 0 ≤ x) : (2 * (⌈x⌉₊ : ℝ) + 1) ≤ 2 * x + 3 := by
  have := Nat.ceil_lt_add_one hx
  linarith

/-- `2^{-n_t} ≤ ε^t`. -/
theorem inv_pow_nt_le_rpow (S : PacketSystem) (hε : 0 < S.ε) (hε1 : S.ε < 1) (ht : 0 ≤ S.t) :
    1 / (2 : ℝ) ^ S.nt ≤ S.ε ^ S.t := by
  have hlog : 0 ≤ S.t * Real.logb 2 (1 / S.ε) := by
    apply mul_nonneg ht
    apply Real.logb_nonneg (by norm_num)
    rw [one_div, one_le_inv₀ hε]; exact hε1.le
  have hceil : S.t * Real.logb 2 (1 / S.ε) ≤ (S.nt : ℝ) := Nat.le_ceil _
  have hpow : (1 / S.ε) ^ S.t ≤ (2 : ℝ) ^ S.nt := by
    have h1 : (2 : ℝ) ^ (S.t * Real.logb 2 (1 / S.ε)) ≤ (2 : ℝ) ^ (S.nt : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) hceil
    have e : (2 : ℝ) ^ (S.t * Real.logb 2 (1 / S.ε)) = (1 / S.ε) ^ S.t := by
      rw [mul_comm, Real.rpow_mul (by norm_num),
        Real.rpow_logb (by norm_num) (by norm_num) (by positivity)]
    rw [e, Real.rpow_natCast] at h1
    exact h1
  have hinv : S.ε ^ S.t * (1 / S.ε) ^ S.t = 1 := by
    rw [← Real.mul_rpow hε.le (by positivity)]
    field_simp
    simp
  have hN : (0 : ℝ) < 2 ^ S.nt := by positivity
  rw [div_le_iff₀ hN]
  nlinarith [Real.rpow_pos_of_pos hε S.t]

/-- **Natural radii.** -/
theorem natural_radii {G : Type*} (B : ClassBounds) (Sl : G → PacketSystem)
    (hSl : ∀ g, (Sl g).InClass B) {ε h u s R' Cin θ : ℝ}
    (hεg : ∀ g, (Sl g).ε = ε) (htg : ∀ g, (Sl g).t = 2 * h) (hug : ∀ g, endDepth (Sl g) = u)
    (hs : 0 < s) (hR'0 : 0 ≤ R') (hCin : 0 ≤ Cin) (hθ : 0 ≤ θ) (hh : 0 ≤ h)
    (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∃ Nq Kb Nv Nx Nv' Nx' NX : ℕ,
      (∀ g, (cutRc R' (ε ^ (-θ)) (Sl g) + (Sl g).ρ0) / (Sl g).ρ0 + 1 ≤ Nq) ∧
      (2 * Cin + 2 ≤ Kb) ∧
      (∀ g, (cutWidth R' (Sl g) + Cin * ε ^ (u - h)) / meshV (Sl g) h + 1 ≤ Nv) ∧
      (∀ g, (cutRc R' (ε ^ (-θ)) (Sl g) + (Sl g).ρ0 + (Cin * s * ε ^ (u + h) +
        (1 + 2 * Cin) * s / 2 ^ (Sl g).nt * (Cin * ε ^ (u - h))) / s) / meshX (Sl g) h + 1 ≤ Nx) ∧
      (∀ g, (cutWidth R' (Sl g) + 2 * (Sl g).ρt) / meshV (Sl g) h + 1 ≤ Nv') ∧
      (∀ g, (cutRc R' (ε ^ (-θ)) (Sl g) + (Sl g).ρ0 + 2 * (Sl g).σt) / meshX (Sl g) h + 1 ≤ Nx') ∧
      (∀ g, cutWidth R' (Sl g) / ε ^ endDepth (Sl g) + 1 ≤ NX) ∧
      ((2 * Nq + 1 : ℝ) ≤ (8 * R' + 2 * (4 * R' + 5 + 2 * Cin + 2 * (1 + 2 * Cin) * Cin) + 25) *
          ε ^ (-θ)) ∧
      ((2 * Nx + 1 : ℝ) ≤ (8 * R' + 2 * (4 * R' + 5 + 2 * Cin + 2 * (1 + 2 * Cin) * Cin) + 25) *
          ε ^ (-θ)) ∧
      ((2 * Nx' + 1 : ℝ) ≤ (8 * R' + 2 * (4 * R' + 5 + 2 * Cin + 2 * (1 + 2 * Cin) * Cin) + 25) *
          ε ^ (-θ)) ∧
      ((2 * Kb + 1 : ℝ) ≤ 2 * (64 * (2 * R' + 1) + Cin + 4) + 4 * Cin + 8) ∧
      ((2 * Nv + 1 : ℝ) ≤ 2 * (64 * (2 * R' + 1) + Cin + 4) + 4 * Cin + 8) ∧
      ((2 * Nv' + 1 : ℝ) ≤ 2 * (64 * (2 * R' + 1) + Cin + 4) + 4 * Cin + 8) ∧
      ((2 * NX + 1 : ℝ) ≤ 2 * (64 * (2 * R' + 1) + Cin + 4) + 4 * Cin + 8) := by
  set T := ε ^ (-θ) with hT
  have hT1 : 1 ≤ T := Real.one_le_rpow_of_pos_of_le_one_of_nonpos hε0 hε1.le (by linarith)
  have hεh : ε ^ h ≤ 1 := Real.rpow_le_one hε0.le hε1.le hh
  have hεh0 : 0 < ε ^ h := Real.rpow_pos_of_pos hε0 h
  set c₁ := 4 * R' + 5 + 2 * Cin + 2 * (1 + 2 * Cin) * Cin with hc₁
  have hc₁0 : 0 ≤ c₁ := by positivity
  -- the scales of each local system
  have hsc : ∀ g, (Sl g).ρt = ε ^ u ∧ (Sl g).ρ0 = ε ^ (u + h) ∧ (Sl g).σt = ε ^ (u + 2 * h) ∧
      meshV (Sl g) h = ε ^ (u - h) ∧ meshX (Sl g) h = ε ^ (u + h) / 2 := by
    intro g
    have := natural_scales (hSl g) (htg g)
    rw [hεg, hug] at this
    exact this
  have hpos : ∀ x : ℝ, 0 < ε ^ x := fun x => Real.rpow_pos_of_pos hε0 x
  have hsplit1 : ∀ x y : ℝ, ε ^ (x + y) = ε ^ x * ε ^ y := fun x y => Real.rpow_add hε0 x y
  have hsplit2 : ∀ x y : ℝ, ε ^ (x - y) = ε ^ x / ε ^ y := fun x y => Real.rpow_sub hε0 x y
  have hnt : ∀ g, 1 / (2 : ℝ) ^ (Sl g).nt ≤ ε ^ (2 * h) := by
    intro g
    have := inv_pow_nt_le_rpow (Sl g) (hSl g).1 (hSl g).2.1 (by rw [htg]; linarith)
    rwa [hεg, htg] at this
  refine ⟨⌈T + 2 * R' + 3⌉₊, ⌈2 * Cin + 2⌉₊, ⌈64 * (2 * R' + 1) + Cin + 1⌉₊, ⌈2 * T + c₁⌉₊,
    ⌈64 * (2 * R' + 1) + 3⌉₊, ⌈2 * T + 4 * R' + 9⌉₊, ⌈64 * (2 * R' + 1) + 1⌉₊,
    ?_, Nat.le_ceil _, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro g
    obtain ⟨-, h0, -, -, -⟩ := hsc g
    refine le_trans (le_of_eq ?_) (Nat.le_ceil _)
    unfold cutRc
    rw [h0]
    field_simp [(hpos (u + h)).ne']
    ring
  · intro g
    obtain ⟨ht, -, -, hv, -⟩ := hsc g
    refine le_trans ?_ (Nat.le_ceil _)
    unfold cutWidth
    rw [ht, hv]
    have e : (64 * ((2 * R' + 1) * ε ^ u) + Cin * ε ^ (u - h)) / ε ^ (u - h) =
        64 * (2 * R' + 1) * ε ^ h + Cin := by
      rw [hsplit2]
      field_simp [(hpos u).ne', hεh0.ne']
      try (rw [show u = (u - h) + h by ring, hsplit1, show u - h + h - h = u - h by ring]; ring)
    rw [e]
    nlinarith
  · intro g
    obtain ⟨-, h0, -, -, hx⟩ := hsc g
    refine le_trans ?_ (Nat.le_ceil _)
    unfold cutRc
    rw [h0, hx]
    have hn := hnt g
    have hN : (0 : ℝ) < 2 ^ (Sl g).nt := by positivity
    have key : (1 + 2 * Cin) * s / 2 ^ (Sl g).nt * (Cin * ε ^ (u - h)) / s ≤
        (1 + 2 * Cin) * Cin * ε ^ (u + h) := by
      have e1 : (1 + 2 * Cin) * s / 2 ^ (Sl g).nt * (Cin * ε ^ (u - h)) / s =
          (1 + 2 * Cin) * Cin * ε ^ (u - h) * (1 / 2 ^ (Sl g).nt) := by
        field_simp
      rw [e1]
      have e2 : ε ^ (u + h) = ε ^ (u - h) * ε ^ (2 * h) := by
        rw [← hsplit1]; congr 1; ring
      rw [e2]
      have : 0 ≤ (1 + 2 * Cin) * Cin * ε ^ (u - h) := by positivity
      nlinarith
    have hE : (0 : ℝ) < ε ^ (u + h) := hpos _
    have e3 : ((T + 2 * R' + 1) * ε ^ (u + h) + ε ^ (u + h) +
        (Cin * s * ε ^ (u + h) + (1 + 2 * Cin) * s / 2 ^ (Sl g).nt * (Cin * ε ^ (u - h))) / s) /
          (ε ^ (u + h) / 2) + 1 =
        2 * (T + 2 * R' + 1) + 2 + 2 * Cin +
          2 * ((1 + 2 * Cin) * s / 2 ^ (Sl g).nt * (Cin * ε ^ (u - h)) / s) / ε ^ (u + h) + 1 := by
      field_simp
      ring
    rw [e3]
    have hk : 2 * ((1 + 2 * Cin) * s / 2 ^ (Sl g).nt * (Cin * ε ^ (u - h)) / s) / ε ^ (u + h) ≤
        2 * ((1 + 2 * Cin) * Cin) := by
      rw [div_le_iff₀ hE]
      nlinarith
    rw [hc₁]
    nlinarith
  · intro g
    obtain ⟨ht, -, -, hv, -⟩ := hsc g
    refine le_trans ?_ (Nat.le_ceil _)
    unfold cutWidth
    rw [ht, hv]
    have e : (64 * ((2 * R' + 1) * ε ^ u) + 2 * ε ^ u) / ε ^ (u - h) =
        (64 * (2 * R' + 1) + 2) * ε ^ h := by
      rw [hsplit2]
      field_simp [(hpos u).ne', hεh0.ne']
      try (rw [show u = (u - h) + h by ring, hsplit1, show u - h + h - h = u - h by ring]; ring)
    rw [e]
    nlinarith
  · intro g
    obtain ⟨-, h0, hσ, -, hx⟩ := hsc g
    refine le_trans ?_ (Nat.le_ceil _)
    unfold cutRc
    rw [h0, hσ, hx]
    have e : ((T + 2 * R' + 1) * ε ^ (u + h) + ε ^ (u + h) + 2 * ε ^ (u + 2 * h)) /
        (ε ^ (u + h) / 2) + 1 = 2 * (T + 2 * R' + 1) + 2 + 4 * ε ^ h + 1 := by
      rw [show u + 2 * h = (u + h) + h by ring, hsplit1 (u + h) h]
      field_simp [(hpos (u + h)).ne']
      ring
    rw [e]
    nlinarith
  · intro g
    obtain ⟨ht, -, -, -, -⟩ := hsc g
    refine le_trans (le_of_eq ?_) (Nat.le_ceil _)
    unfold cutWidth
    rw [ht, hug]
    field_simp [(hpos u).ne']
  · have := two_ceil_add_one_le (x := T + 2 * R' + 3) (by linarith)
    nlinarith
  · have := two_ceil_add_one_le (x := 2 * T + c₁) (by linarith)
    nlinarith
  · have := two_ceil_add_one_le (x := 2 * T + 4 * R' + 9) (by linarith)
    nlinarith
  · have := two_ceil_add_one_le (x := 2 * Cin + 2) (by linarith)
    linarith
  · have := two_ceil_add_one_le (x := 64 * (2 * R' + 1) + Cin + 1) (by positivity)
    linarith
  · have := two_ceil_add_one_le (x := 64 * (2 * R' + 1) + 3) (by positivity)
    linarith
  · have := two_ceil_add_one_le (x := 64 * (2 * R' + 1) + 1) (by positivity)
    linarith

/-- The constant of the natural error bound. -/
noncomputable def natConst (R' Cin : ℝ) (BJ : ℕ) (Cco γ : ℝ) : ℝ :=
  8 * Real.log (8 * R' + 2 * (4 * R' + 5 + 2 * Cin + 2 * (1 + 2 * Cin) * Cin) + 25) +
    7 * Real.log (2 * (64 * (2 * R' + 1) + Cin + 4) + 4 * Cin + 8) +
    Real.log ((BJ : ℝ) * 18 ^ 4) + 2 * Real.log Cco + Real.log (8 * Cco) + Real.log 16 +
    γ * Real.log 2 + Real.log 49

/-- **Natural error bound** for the error term of `iso_cut_repayment`. -/
theorem natural_error_le {ε θ R' Cin Cw LJ Cco γ δ κ α : ℝ} (BJ : ℕ)
    {Nq Kb Nv Nx Nv' Nx' NX : ℕ} (hε0 : 0 < ε) (hε1 : ε < 1) (hR'0 : 0 ≤ R') (hCin : 0 ≤ Cin)
    (hCw : 0 < Cw) (hLJ : 0 < LJ)
    (hq : (2 * Nq + 1 : ℝ) ≤ (8 * R' + 2 * (4 * R' + 5 + 2 * Cin + 2 * (1 + 2 * Cin) * Cin) + 25) *
      ε ^ (-θ))
    (hx : (2 * Nx + 1 : ℝ) ≤ (8 * R' + 2 * (4 * R' + 5 + 2 * Cin + 2 * (1 + 2 * Cin) * Cin) + 25) *
      ε ^ (-θ))
    (hx' : (2 * Nx' + 1 : ℝ) ≤ (8 * R' + 2 * (4 * R' + 5 + 2 * Cin + 2 * (1 + 2 * Cin) * Cin) + 25) *
      ε ^ (-θ))
    (hkb : (2 * Kb + 1 : ℝ) ≤ 2 * (64 * (2 * R' + 1) + Cin + 4) + 4 * Cin + 8)
    (hv : (2 * Nv + 1 : ℝ) ≤ 2 * (64 * (2 * R' + 1) + Cin + 4) + 4 * Cin + 8)
    (hv' : (2 * Nv' + 1 : ℝ) ≤ 2 * (64 * (2 * R' + 1) + Cin + 4) + 4 * Cin + 8)
    (hX : (2 * NX + 1 : ℝ) ≤ 2 * (64 * (2 * R' + 1) + Cin + 4) + 4 * Cin + 8) :
    2 * (((3 / 2 : ℝ) * Real.log (4 * Cw) + Real.log (((2 * Nq + 1) ^ 2 : ℕ) : ℝ) +
        (1 / 2 : ℝ) * Real.log ((BJ : ℝ) * 18 ^ 4) + Real.log Cco +
        (1 / 2 : ℝ) * Real.log (8 * Cco)) / Real.log (1 / ε)) +
      (2 * δ + (Real.log 16 + γ * Real.log 2) / Real.log (1 / ε) + κ) +
      (α + (Real.log (LJ * (((2 * Kb + 1) * ((2 * Nv + 1) ^ 2 * (2 * Nx + 1) ^ 2) : ℕ) : ℝ)) +
        Real.log 49 + Real.log (((2 * NX + 1) ^ 2 : ℕ) : ℝ) +
        Real.log ((((2 * Nv' + 1) ^ 2 * (2 * Nx' + 1) ^ 2 : ℕ) : ℝ))) / Real.log (1 / ε)) ≤
    8 * θ + 2 * δ + κ + α +
      (3 * Real.log (4 * Cw) + Real.log LJ + natConst R' Cin BJ Cco γ) / Real.log (1 / ε) := by
  set ℓ := Real.log (1 / ε) with hℓdef
  have hℓ : 0 < ℓ := by rw [hℓdef, one_div, Real.log_inv]; exact neg_pos.mpr (Real.log_neg hε0 hε1)
  set A := 8 * R' + 2 * (4 * R' + 5 + 2 * Cin + 2 * (1 + 2 * Cin) * Cin) + 25 with hAdef
  set A₂ := 2 * (64 * (2 * R' + 1) + Cin + 4) + 4 * Cin + 8 with hA₂def
  have hA : 0 < A := by positivity
  have hA₂ : 0 < A₂ := by positivity
  have hT : Real.log (ε ^ (-θ)) = θ * ℓ := by
    rw [Real.log_rpow hε0, hℓdef, one_div, Real.log_inv]; ring
  have hTpos : 0 < ε ^ (-θ) := Real.rpow_pos_of_pos hε0 _
  -- logarithms of the radii
  have lA : ∀ N : ℕ, (2 * N + 1 : ℝ) ≤ A * ε ^ (-θ) →
      Real.log (2 * N + 1 : ℝ) ≤ Real.log A + θ * ℓ := by
    intro N hN
    rw [← hT, ← Real.log_mul hA.ne' hTpos.ne']
    exact Real.log_le_log (by positivity) hN
  have lA₂ : ∀ N : ℕ, (2 * N + 1 : ℝ) ≤ A₂ → Real.log (2 * N + 1 : ℝ) ≤ Real.log A₂ := by
    intro N hN
    exact Real.log_le_log (by positivity) hN
  have hpos : ∀ N : ℕ, (0 : ℝ) < 2 * N + 1 := fun N => by positivity
  have l1 : Real.log (((2 * Nq + 1) ^ 2 : ℕ) : ℝ) ≤ 2 * Real.log A + 2 * θ * ℓ := by
    push_cast
    rw [Real.log_pow]
    have := lA Nq hq
    push_cast at this ⊢
    norm_num
    linarith
  have l2 : Real.log (LJ * (((2 * Kb + 1) * ((2 * Nv + 1) ^ 2 * (2 * Nx + 1) ^ 2) : ℕ) : ℝ)) ≤
      Real.log LJ + 3 * Real.log A₂ + 2 * Real.log A + 2 * θ * ℓ := by
    push_cast
    rw [Real.log_mul hLJ.ne' (by positivity), Real.log_mul (hpos Kb).ne' (by positivity),
      Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]
    have h1 := lA₂ Kb hkb
    have h2 := lA₂ Nv hv
    have h3 := lA Nx hx
    push_cast at h1 h2 h3 ⊢
    norm_num
    linarith
  have l3 : Real.log (((2 * NX + 1) ^ 2 : ℕ) : ℝ) ≤ 2 * Real.log A₂ := by
    push_cast
    rw [Real.log_pow]
    have := lA₂ NX hX
    push_cast at this ⊢
    norm_num
    linarith
  have l4 : Real.log ((((2 * Nv' + 1) ^ 2 * (2 * Nx' + 1) ^ 2 : ℕ) : ℝ)) ≤
      2 * Real.log A₂ + 2 * Real.log A + 2 * θ * ℓ := by
    push_cast
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]
    have h1 := lA₂ Nv' hv'
    have h2 := lA Nx' hx'
    push_cast at h1 h2 ⊢
    norm_num
    linarith
  -- assemble
  set L1 := Real.log (((2 * Nq + 1) ^ 2 : ℕ) : ℝ)
  set L2 := Real.log (LJ * (((2 * Kb + 1) * ((2 * Nv + 1) ^ 2 * (2 * Nx + 1) ^ 2) : ℕ) : ℝ))
  set L3 := Real.log (((2 * NX + 1) ^ 2 : ℕ) : ℝ)
  set L4 := Real.log ((((2 * Nv' + 1) ^ 2 * (2 * Nx' + 1) ^ 2 : ℕ) : ℝ))
  have hnum : 2 * ((3 / 2 : ℝ) * Real.log (4 * Cw) + L1 + (1 / 2 : ℝ) * Real.log ((BJ : ℝ) * 18 ^ 4) +
      Real.log Cco + (1 / 2 : ℝ) * Real.log (8 * Cco)) + (Real.log 16 + γ * Real.log 2) +
      (L2 + Real.log 49 + L3 + L4) ≤
      8 * θ * ℓ + (3 * Real.log (4 * Cw) + Real.log LJ + natConst R' Cin BJ Cco γ) := by
    unfold natConst
    rw [← hAdef, ← hA₂def]
    linarith
  have e1 : 2 * (((3 / 2 : ℝ) * Real.log (4 * Cw) + L1 + (1 / 2 : ℝ) * Real.log ((BJ : ℝ) * 18 ^ 4) +
      Real.log Cco + (1 / 2 : ℝ) * Real.log (8 * Cco)) / ℓ) +
      (2 * δ + (Real.log 16 + γ * Real.log 2) / ℓ + κ) + (α + (L2 + Real.log 49 + L3 + L4) / ℓ) =
      (2 * ((3 / 2 : ℝ) * Real.log (4 * Cw) + L1 + (1 / 2 : ℝ) * Real.log ((BJ : ℝ) * 18 ^ 4) +
        Real.log Cco + (1 / 2 : ℝ) * Real.log (8 * Cco)) + (Real.log 16 + γ * Real.log 2) +
        (L2 + Real.log 49 + L3 + L4)) / ℓ + (2 * δ + κ + α) := by
    field_simp
    ring
  have e2 : 8 * θ + 2 * δ + κ + α +
      (3 * Real.log (4 * Cw) + Real.log LJ + natConst R' Cin BJ Cco γ) / ℓ =
      (8 * θ * ℓ + (3 * Real.log (4 * Cw) + Real.log LJ + natConst R' Cin BJ Cco γ)) / ℓ +
        (2 * δ + κ + α) := by
    field_simp
    ring
  rw [e1, e2]
  have := div_le_div_of_nonneg_right hnum hℓ.le
  linarith

end Submission.Obl.br3_critical_packet_forced_root_reduction.Cell
