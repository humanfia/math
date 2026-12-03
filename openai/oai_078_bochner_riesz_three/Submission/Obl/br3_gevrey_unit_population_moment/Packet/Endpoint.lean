-- Adapted from this LOT tree, obligation o060, session x0229, commit 1ddc4ea,
-- file Submission/Obl/br3_finite_synthesis_moment_of_positive_transport/Endpoint.lean.
-- Namespace/module paths changed; Final omits the unused weighted moment theorem.

import Submission.Obl.br3_gevrey_unit_population_moment.Packet.Growth
import Submission.Lib.BR3Packet.LogSum

/-!
# The endpoint specialization

The frozen data define a packet system with `ε = lam⁻¹`, `H_P = t = 1`: its sites have
velocity center `0` and scale `ρ_t = 1`, position scale `σ_t = lam⁻¹`, and the sites with
time `1` get their own color (the last dyadic time box is closed).  The endpoint law
proportional to `m_O^(3/2)`, with one trivial aperture of depths `0, 0` per site, has
score `log Σ m_O^(3/2)`.  `PacketGrowth γ (γ/2)` therefore bounds the cubic sum for
`lam` beyond a threshold; below it `EndpointTrivial` (a packing bound, `Trivial.lean`)
applies.
-/

namespace Submission.Obl.br3_gevrey_unit_population_moment

open scoped BigOperators
open Submission.Lib.BR3Packet

/-- The packet system of the frozen endpoint data. -/
noncomputable def endpointSystem (lam σ : ℝ) (ζ : E2 → E2 → E2) (Φ : ℝ → E2 → E2 → ℝ)
    {n : ℕ} (V X : Fin n → E2) (η : Fin n → E2 → ℂ) (co : Fin n → ℂ) {J : ℕ}
    (col : Fin n → Fin J) {m : ℕ} (c : Fin m → ℝ) (Y : Fin m → E2) (ψ : Fin m → E2 → ℂ) :
    PacketSystem where
  ε := lam⁻¹
  lam := lam
  t := 1
  σ := σ
  ζ := ζ
  Φ := Φ
  n := n
  V := V
  X := X
  η := η
  co := co
  col := fun i => (col i : ℕ)
  m := m
  c := c
  W := fun _ => 0
  Y := Y
  ψ := ψ
  scol := fun O => if c O = 1 then 1 else 0

/-- The bounded-frequency range: a constant depending on the class and on an upper bound
for `lam` bounds the cubic endpoint sum by the cube of the coefficient energy.  Proved by
packing in `Trivial.lean`. -/
def EndpointTrivial : Prop :=
  ∀ R : ℝ, 1 ≤ R → ∀ (J : ℕ) (M : ℕ → ℝ) (lam₀ : ℝ), ∃ C : ℝ, 0 < C ∧
  ∀ lam : ℝ, 2 ≤ lam → lam ≤ lam₀ → ∀ (Φ : ℝ → E2 → E2 → ℝ) (ρ : ℝ), ρ = lam ^ (-(1 : ℝ) / 2) →
  ∀ (n : ℕ) (V X : Fin n → E2) (η : Fin n → E2 → ℂ) (co : Fin n → ℂ)
    (col : Fin n → Fin J), AtomHyp J R ρ M V X η col →
  ∀ (m : ℕ) (c : Fin m → ℝ) (Y : Fin m → E2) (ψ : Fin m → E2 → ℂ), SiteHyp lam R M c Y ψ →
  (∑ i, ‖endpointPairing lam Φ (c i) (Y i) (ψ i) (synth lam ρ Φ V X η co)‖ ^ 3) ≤
    C * (∑ i, ‖co i‖ ^ 2) ^ ((3 : ℝ) / 2)

section EndpointFacts

variable {lam σ : ℝ} {ζ : E2 → E2 → E2} {Φ : ℝ → E2 → E2 → ℝ} {n : ℕ} {V X : Fin n → E2}
  {η : Fin n → E2 → ℂ} {co : Fin n → ℂ} {J : ℕ} {col : Fin n → Fin J} {m : ℕ}
  {c : Fin m → ℝ} {Y : Fin m → E2} {ψ : Fin m → E2 → ℂ}

theorem endpointSystem_ℓ (hlam : 1 < lam) :
    (endpointSystem lam σ ζ Φ V X η co col c Y ψ).ℓ = Real.log lam := by
  simp [PacketSystem.ℓ, endpointSystem]

theorem endpointSystem_HP (hlam : 1 < lam) :
    (endpointSystem lam σ ζ Φ V X η co col c Y ψ).HP = 1 := by
  rw [PacketSystem.HP, endpointSystem_ℓ hlam]
  exact div_self (Real.log_pos hlam).ne'

theorem endpointSystem_ρt (hlam : 1 < lam) :
    (endpointSystem lam σ ζ Φ V X η co col c Y ψ).ρt = 1 := by
  have h0 : 0 < lam := by linarith
  simp only [PacketSystem.ρt, endpointSystem]
  rw [Real.inv_rpow h0.le, ← Real.rpow_neg h0.le, ← Real.rpow_add h0]
  norm_num

theorem endpointSystem_σt (hlam : 1 < lam) :
    (endpointSystem lam σ ζ Φ V X η co col c Y ψ).σt = lam⁻¹ := by
  have h0 : 0 < lam := by linarith
  simp only [PacketSystem.σt, endpointSystem]
  rw [Real.inv_rpow h0.le, ← Real.rpow_neg h0.le, ← Real.rpow_add h0]
  norm_num
  exact Real.rpow_neg_one lam

theorem endpointSystem_refPos (O : Fin m) :
    (endpointSystem lam σ ζ Φ V X η co col c Y ψ).refPos O = Y O := by
  simp [PacketSystem.refPos, endpointSystem]

theorem endpointSystem_mass (hlam : 1 < lam) (O : Fin m) :
    (endpointSystem lam σ ζ Φ V X η co col c Y ψ).mass O =
      ‖endpointPairing lam Φ (c O) (Y O) (ψ O)
        (synth lam (lam ^ (-(1 : ℝ) / 2)) Φ V X η co)‖ ^ 2 := by
  simp only [PacketSystem.mass, PacketSystem.pairing, endpointSystem_ρt hlam]
  simp [endpointSystem, PacketSystem.input, PacketSystem.ρ0, endpointPairing]

end EndpointFacts

/-- Two times in `[0,1]` in the same dyadic box of exponent `k`, both `< 1` or both
`= 1`, differ by less than `2^(-k)`. -/
theorem abs_sub_lt_of_box_eq {k : ℕ} {x y : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1)
    (hy : y ∈ Set.Icc (0 : ℝ) 1) (hxy : (x = 1 ↔ y = 1))
    (hbox : min ⌊x * 2 ^ k⌋ (2 ^ k - 1 : ℤ) = min ⌊y * 2 ^ k⌋ (2 ^ k - 1 : ℤ)) :
    |x - y| < (2 : ℝ) ^ (-(k : ℤ)) := by
  have h2 : (0 : ℝ) < 2 ^ k := by positivity
  by_cases h1 : x = 1
  · have : y = 1 := hxy.mp h1
    rw [h1, this, sub_self, abs_zero]
    positivity
  · have hy1 : y ≠ 1 := fun h => h1 (hxy.mpr h)
    have hxlt : x < 1 := lt_of_le_of_ne hx.2 h1
    have hylt : y < 1 := lt_of_le_of_ne hy.2 hy1
    have hfx : ⌊x * 2 ^ k⌋ ≤ (2 ^ k - 1 : ℤ) := by
      have : x * 2 ^ k < 2 ^ k := by nlinarith
      have h := Int.floor_lt.mpr (show x * (2:ℝ) ^ k < ((2 ^ k : ℤ) : ℝ) by push_cast; linarith)
      omega
    have hfy : ⌊y * 2 ^ k⌋ ≤ (2 ^ k - 1 : ℤ) := by
      have : y * 2 ^ k < 2 ^ k := by nlinarith
      have h := Int.floor_lt.mpr (show y * (2:ℝ) ^ k < ((2 ^ k : ℤ) : ℝ) by push_cast; linarith)
      omega
    rw [min_eq_left hfx, min_eq_left hfy] at hbox
    have ha := Int.floor_le (x * 2 ^ k)
    have hb := Int.lt_floor_add_one (x * 2 ^ k)
    have hc := Int.floor_le (y * 2 ^ k)
    have hd := Int.lt_floor_add_one (y * 2 ^ k)
    rw [hbox] at ha hb
    have hlt : |x * 2 ^ k - y * 2 ^ k| < 1 := by
      rw [abs_lt]; constructor <;> linarith
    rw [← sub_mul, abs_mul, abs_of_pos h2] at hlt
    rw [zpow_neg, zpow_natCast, ← one_div, lt_div_iff₀ h2]
    exact hlt

end Submission.Obl.br3_gevrey_unit_population_moment

namespace Submission.Obl.br3_gevrey_unit_population_moment

open scoped BigOperators
open Submission.Lib.BR3Packet

section EndpointClass

variable {lam σ : ℝ} {ζ : E2 → E2 → E2} {Φ : ℝ → E2 → E2 → ℝ} {n : ℕ} {V X : Fin n → E2}
  {η : Fin n → E2 → ℂ} {co : Fin n → ℂ} {J : ℕ} {col : Fin n → Fin J} {m : ℕ}
  {c : Fin m → ℝ} {Y : Fin m → E2} {ψ : Fin m → E2 → ℂ}

/-- The class of the endpoint systems of fixed frozen data. -/
noncomputable def endpointClass (R a₀ a₁ A : ℝ) (J : ℕ) (M : ℕ → ℝ) : ClassBounds where
  a₀ := a₀
  a₁ := a₁
  A := fun k => A ^ (k + 1) * (Nat.factorial k : ℝ) ^ 3
  R := R
  M := M
  J := max J 2
  Hlo := 1
  Hhi := 1
  tlo := 1

theorem endpointClass_valid {R a₀ a₁ A : ℝ} (hR : 1 ≤ R) (ha₀ : 0 < a₀) (hA : 1 ≤ A)
    (J : ℕ) (M : ℕ → ℝ) :
    (endpointClass R a₀ a₁ A J M).Valid := by
  refine ⟨ha₀, one_pos, le_rfl, le_rfl, hR, ?_, A, hA, fun k => le_rfl⟩
  simp only [endpointClass]
  omega

theorem two_pow_nt_ge (hlam : 1 < lam) :
    lam ≤ (2 : ℝ) ^ (endpointSystem lam σ ζ Φ V X η co col c Y ψ).nt := by
  have h0 : 0 < lam := by linarith
  simp only [PacketSystem.nt, endpointSystem, one_div, inv_inv, one_mul]
  calc lam = (2 : ℝ) ^ (Real.logb 2 lam) := (Real.rpow_logb (by norm_num) (by norm_num) h0).symm
    _ ≤ (2 : ℝ) ^ ((⌈Real.logb 2 lam⌉₊ : ℕ) : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (Nat.le_ceil _)
    _ = _ := Real.rpow_natCast _ _

theorem endpointSystem_inClass {R a₀ a₁ A : ℝ} {M : ℕ → ℝ} (hR : 0 ≤ R) (hlam : 1 < lam)
    (hσ : σ = 1 ∨ σ = -1) (hphase : PhaseHyp a₀ a₁ A σ ζ Φ)
    (hatoms : AtomHyp J R (lam ^ (-(1 : ℝ) / 2)) M V X η col)
    (hsites : SiteHyp lam R M c Y ψ) :
    (endpointSystem lam σ ζ Φ V X η co col c Y ψ).InClass (endpointClass R a₀ a₁ A J M) := by
  have h0 : 0 < lam := by linarith
  obtain ⟨hΦ, hζ, hsym, hdef, hgev, hgrad⟩ := hphase
  obtain ⟨hcolsep, hatom⟩ := hatoms
  obtain ⟨hsep, hsite⟩ := hsites
  have hHP := endpointSystem_HP (σ := σ) (ζ := ζ) (Φ := Φ) (V := V) (X := X) (η := η) (co := co)
    (col := col) (c := c) (Y := Y) (ψ := ψ) hlam
  refine ⟨inv_pos.mpr h0, inv_lt_one_of_one_lt₀ hlam, hlam, ?_, ?_, ?_, ?_,
    ⟨hσ, hΦ, hζ, hsym, hdef, hgev, hgrad⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hHP]; rfl
  · rw [hHP]; rfl
  · rfl
  · rw [hHP]; rfl
  · intro i
    simp only [endpointSystem, endpointClass]
    have := (col i).isLt
    omega
  · intro i j hij hc
    simp only [endpointSystem, PacketSystem.ρ0] at hc ⊢
    exact hcolsep i j hij (Fin.ext hc)
  · intro i
    exact hatom i
  · intro O
    simp only [endpointSystem, endpointClass]
    split_ifs <;> omega
  · intro O O' hOO' hscol hbox
    right
    rw [endpointSystem_σt hlam]
    simp only [PacketSystem.refPos, endpointSystem, smul_zero, add_zero]
    have hiff : (c O = 1 ↔ c O' = 1) := by
      simp only [endpointSystem] at hscol
      by_cases h1 : c O = 1 <;> by_cases h2 : c O' = 1 <;> simp_all
    have hlt := abs_sub_lt_of_box_eq (hsite O).1 (hsite O').1 hiff hbox
    have hpow : (2 : ℝ) ^ (-((endpointSystem lam σ ζ Φ V X η co col c Y ψ).nt : ℤ)) ≤ lam⁻¹ := by
      rw [zpow_neg, zpow_natCast]
      exact inv_anti₀ h0 (two_pow_nt_ge hlam)
    have hlt' : |c O - c O'| < lam⁻¹ := lt_of_lt_of_le hlt hpow
    rcases hsep O O' hOO' with h | h
    · exact absurd h (not_le.mpr hlt')
    · exact h
  · intro O
    refine ⟨(hsite O).1, ?_, (hsite O).2.1, (hsite O).2.2.1, (hsite O).2.2.2.1,
      (hsite O).2.2.2.2⟩
    show ‖(0 : E2)‖ ≤ R
    rw [norm_zero]
    exact hR

theorem endpointSystem_rootBoundedS {γ K : ℝ} (hlam : 1 < lam)
    (hK : RootBounded lam γ K V X co) :
    (endpointSystem lam σ ζ Φ V X η co col c Y ψ).RootBoundedS γ K := by
  have h0 : 0 < lam := by linarith
  have hε : ∀ x : ℝ, (endpointSystem lam σ ζ Φ V X η co col c Y ψ).ε ^ x = lam ^ (-x) := by
    intro x
    simp only [endpointSystem]
    rw [Real.inv_rpow h0.le, ← Real.rpow_neg h0.le]
  rw [PacketSystem.RootBoundedS, endpointSystem_ℓ hlam, endpointSystem_HP hlam]
  refine ⟨?_, hK.2⟩
  intro k q U z w b a hq hqsum hshape hcompat
  apply hK.1 k q U z w b a hq hqsum
  · intro j
    have := hshape j
    refine ⟨this.1, this.2.1, ?_⟩
    linarith [this.2.2]
  · intro i j hij
    have := hcompat i j hij
    simp only [hε] at this
    exact this

end EndpointClass


namespace PacketSystem

variable (S : PacketSystem)

theorem mass_nonneg (O : Fin S.m) : 0 ≤ S.mass O := by
  unfold mass; positivity

/-- The trivial aperture of a site: its own time box, velocity center and transported
position, with depths `0, 0`. -/
noncomputable def trivialAperture (O : Fin S.m) : Aperture :=
  ⟨S.box (S.c O), LinearIsometry.id, S.W O, S.refPos O, 0, 0⟩

/-- A bound `L` for the scores of all endpoint laws bounds `log Σ m_O^(3/2)`: test it on
the law proportional to `m_O^(3/2)` with trivial apertures. -/
theorem sum_mass_rpow_le_of_score_bound (γ L : ℝ) (hε : 0 < S.ε) (htHP : S.t ≤ S.HP)
    (hbound : ∀ (k : ℕ) (π : Fin S.m → Fin k → ℝ) (D : Fin k → Aperture),
      S.EndpointLaw π D → S.scoreNat γ π D ≤ L) :
    (∑ O, S.mass O ^ ((3 : ℝ) / 2)) ≤ Real.exp L := by
  classical
  set w : Fin S.m → ℝ := fun O => S.mass O ^ ((3 : ℝ) / 2) with hwdef
  have hw : ∀ O, 0 ≤ w O := fun O => Real.rpow_nonneg (S.mass_nonneg O) _
  set W := ∑ O, w O with hWdef
  have hW0 : 0 ≤ W := Finset.sum_nonneg fun O _ => hw O
  rcases hW0.eq_or_lt with hWz | hWpos
  · change W ≤ _
    rw [← hWz]
    exact (Real.exp_pos L).le
  set p : Fin S.m → ℝ := fun O => w O / W with hpdef
  set π : Fin S.m → Fin S.m → ℝ := fun O j => if O = j then p O else 0 with hπdef
  set D : Fin S.m → Aperture := fun j => S.trivialAperture j with hDdef
  have hp0 : ∀ O, 0 ≤ p O := fun O => div_nonneg (hw O) hWpos.le
  have hrow : ∀ O, (∑ j, π O j) = p O := by
    intro O
    simp [hπdef]
  have hcolsum : ∀ j, (∑ O, π O j) = p j := by
    intro j
    simp [hπdef]
  have hpsum : (∑ O, p O) = 1 := by
    simp only [hpdef]
    rw [← Finset.sum_div, div_self hWpos.ne']
  have hmpos : ∀ O, 0 < p O → 0 < S.mass O := by
    intro O hO
    by_contra hneg
    have hm0 : S.mass O = 0 := le_antisymm (not_lt.mp hneg) (S.mass_nonneg O)
    have : p O = 0 := by
      simp [hpdef, hwdef, hm0]
    linarith
  have hlaw : S.EndpointLaw π D := by
    refine ⟨?_, ?_, ?_⟩
    · intro O j
      simp only [hπdef]
      split_ifs
      · exact hp0 O
      · exact le_rfl
    · simp only [hrow, hpsum]
    · intro O j hOj
      have hOj' : O = j := by
        by_contra hne
        simp [hπdef, hne] at hOj
      subst hOj'
      have hpO : 0 < p O := by
        have : π O O = p O := by simp [hπdef]
        rwa [this] at hOj
      refine ⟨⟨le_rfl, le_rfl, ?_⟩, ⟨rfl, ?_, ?_⟩, hmpos O hpO⟩
      · show (0 : ℝ) ≤ (S.HP - S.t) / 2
        linarith
      · show InRect LinearIsometry.id (S.W O) (S.ε ^ (0 : ℝ)) (S.ε ^ (0 : ℝ)) (S.W O)
        simp [InRect]
      · show InRect LinearIsometry.id (S.refPos O) (S.ε ^ ((0 : ℝ) + S.t))
          (S.ε ^ ((0 : ℝ) + S.t)) (S.refPos O)
        have hε0 : 0 ≤ S.ε ^ ((0 : ℝ) + S.t) := Real.rpow_nonneg hε.le _
        simp only [InRect, sub_self, map_zero, PiLp.zero_apply, abs_zero]
        exact ⟨hε0, hε0⟩
  have hscore := hbound S.m π D hlaw
  have hscoreEq : S.scoreNat γ π D = Real.log W := by
    have hmid : (∑ O, ∑ j, π O j * Real.log ((∑ O', π O' j) / π O j)) = 0 := by
      apply Finset.sum_eq_zero
      intro O _
      apply Finset.sum_eq_zero
      intro j _
      by_cases hOj : O = j
      · subst hOj
        rw [hcolsum]
        have : π O O = p O := by simp [hπdef]
        rw [this]
        rcases (hp0 O).eq_or_lt with h | h
        · rw [← h]; simp
        · rw [div_self h.ne', Real.log_one, mul_zero]
      · simp [hπdef, hOj]
    have hlast : (∑ O, ∑ j, π O j * apWeight γ (D j).b (D j).a) = 0 := by
      simp [hDdef, trivialAperture, apWeight]
    have hthird : (∑ O, ∑ j, π O j * Real.log (S.mass O)) =
        ∑ O, p O * Real.log (S.mass O) := by
      apply Finset.sum_congr rfl
      intro O _
      rw [← Finset.sum_mul, hrow]
    have hid := finite_log_sum_eq Finset.univ w (fun O _ => hw O) hWpos
    rw [scoreNat, hmid, hlast, hthird]
    simp only [hrow]
    rw [← hid]
    simp only [mul_zero, add_zero]
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro O _
    rcases (hw O).eq_or_lt with h | h
    · have hpO : p O = 0 := by simp [hpdef, ← h]
      rw [hpO, ← h]
      simp
    · have hmO : 0 < S.mass O := by
        by_contra hneg
        have hm0 : S.mass O = 0 := le_antisymm (not_lt.mp hneg) (S.mass_nonneg O)
        simp [hwdef, hm0] at h
      rw [Real.negMulLog]
      simp only [hpdef, hwdef]
      rw [Real.log_rpow hmO]
      ring
  rw [hscoreEq] at hscore
  calc W = Real.exp (Real.log W) := (Real.exp_log hWpos).symm
    _ ≤ Real.exp L := Real.exp_le_exp.mpr hscore

end PacketSystem

/-- **Endpoint growth from packet growth and the bounded-frequency bound.** -/
theorem endpointGrowth_of_packetGrowth {γ : ℝ} (hγ0 : 0 < γ) (hPG : PacketGrowth γ (γ / 2))
    (htriv : EndpointTrivial) : EndpointGrowth γ := by
  intro R a₀ a₁ A hR ha₀ hA J hJ M ν hν
  obtain ⟨ε₀, hε₀, hgrow⟩ := hPG (endpointClass R a₀ a₁ A J M)
    (endpointClass_valid hR ha₀ hA J M) (ν / 2) (by linarith)
  set lam₀ : ℝ := max 2 (2 / ε₀) with hlam₀
  obtain ⟨Ct, hCt, htrivial⟩ := htriv R hR J M lam₀
  refine ⟨max 1 Ct, lt_of_lt_of_le one_pos (le_max_left _ _), ?_⟩
  intro lam hlam σ hσ ζ Φ hphase ρ hρ n V X η co col hatoms K hK m c Y ψ hsites
  have hlam1 : 1 < lam := by linarith
  have h0 : 0 < lam := by linarith
  have hlamK : 0 < lam ^ K := Real.rpow_pos_of_pos h0 _
  have hlamγ : 1 ≤ lam ^ (γ / 2 + ν) := Real.one_le_rpow hlam1.le (by positivity)
  set W : ℝ := ∑ i, ‖endpointPairing lam Φ (c i) (Y i) (ψ i) (synth lam ρ Φ V X η co)‖ ^ 3
    with hWdef
  have hW0 : 0 ≤ W := Finset.sum_nonneg fun i _ => by positivity
  -- the coefficient energy is bounded by `lam^K`
  have hEK : (∑ i, ‖co i‖ ^ 2) ^ ((3 : ℝ) / 2) ≤ lam ^ K := by
    set E := ∑ i, ‖co i‖ ^ 2
    have hE0 : 0 ≤ E := Finset.sum_nonneg fun i _ => sq_nonneg _
    rcases hE0.eq_or_lt with hE | hE
    · rw [← hE, Real.zero_rpow (by norm_num)]
      exact hlamK.le
    · have h2 := hK.2
      rw [Real.rpow_def_of_pos hE, Real.rpow_def_of_pos h0]
      apply Real.exp_le_exp.mpr
      linarith
  by_cases hsmall : lam ≤ lam₀
  · -- bounded frequencies
    have h := htrivial lam hlam hsmall Φ ρ hρ n V X η co col hatoms m c Y ψ hsites
    calc W ≤ Ct * (∑ i, ‖co i‖ ^ 2) ^ ((3 : ℝ) / 2) := h
      _ ≤ max 1 Ct * lam ^ K := mul_le_mul (le_max_right _ _) hEK (by positivity)
          (by positivity)
      _ ≤ max 1 Ct * lam ^ K * lam ^ (γ / 2 + ν) := by
          have : 0 ≤ max 1 Ct * lam ^ K := by positivity
          nlinarith
  · -- large frequencies: packet growth
    push Not at hsmall
    have hεsmall : lam⁻¹ < ε₀ := by
      have h1 : 2 / ε₀ < lam := lt_of_le_of_lt (le_max_right _ _) hsmall
      rw [inv_lt_comm₀ h0 hε₀]
      calc ε₀⁻¹ < 2 / ε₀ := by rw [div_eq_mul_inv]; linarith [inv_pos.mpr hε₀]
        _ < lam := h1
    have hS : (endpointSystem lam σ ζ Φ V X η co col c Y ψ).InClass
        (endpointClass R a₀ a₁ A J M) := by
      rw [hρ] at hatoms
      exact endpointSystem_inClass (by linarith) hlam1 hσ hphase hatoms hsites
    have hRB : (endpointSystem lam σ ζ Φ V X η co col c Y ψ).RootBoundedS γ K :=
      endpointSystem_rootBoundedS hlam1 hK
    have hbound := (endpointSystem lam σ ζ Φ V X η co col c Y ψ).sum_mass_rpow_le_of_score_bound
      γ ((K + (γ / 2 + ν / 2) * 1) * Real.log lam) (by simp [endpointSystem]; positivity)
      (by rw [endpointSystem_HP hlam1]; rfl)
      (fun k π D hπ => by
        have := hgrow _ hS hεsmall K hRB k π D hπ
        rwa [endpointSystem_ℓ hlam1] at this)
    have hWeq : W = ∑ O, (endpointSystem lam σ ζ Φ V X η co col c Y ψ).mass O ^ ((3 : ℝ) / 2) := by
      rw [hWdef]
      apply Finset.sum_congr rfl
      intro O _
      rw [endpointSystem_mass hlam1, ← hρ, ← Real.rpow_natCast, ← Real.rpow_natCast,
        ← Real.rpow_mul (norm_nonneg _)]
      norm_num
    rw [← hWeq] at hbound
    have hWle : W ≤ lam ^ (K + (γ / 2 + ν / 2)) := by
      rw [Real.rpow_def_of_pos h0]
      refine hbound.trans (le_of_eq ?_)
      congr 1
      ring
    calc W ≤ lam ^ (K + (γ / 2 + ν / 2)) := hWle
      _ = lam ^ K * lam ^ (γ / 2 + ν / 2) := Real.rpow_add h0 _ _
      _ ≤ lam ^ K * lam ^ (γ / 2 + ν) := by
          apply mul_le_mul_of_nonneg_left _ hlamK.le
          exact Real.rpow_le_rpow_of_exponent_le hlam1.le (by linarith)
      _ ≤ max 1 Ct * lam ^ K * lam ^ (γ / 2 + ν) := by
          have : 0 ≤ lam ^ K * lam ^ (γ / 2 + ν) := by positivity
          nlinarith [le_max_left 1 Ct]

end Submission.Obl.br3_gevrey_unit_population_moment
