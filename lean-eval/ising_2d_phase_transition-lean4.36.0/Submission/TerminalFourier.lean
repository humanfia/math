import Submission.TerminalMatrix
import Submission.TerminalSymbol
import Submission.SymbolLimit

open scoped BigOperators Matrix

namespace Submission.TerminalFourier

open LeanEval.Analysis.IsingPhaseTransition
open Submission.Helpers Submission.TorusSectors
open Submission.SymbolLimit
open TerminalMatrix

noncomputable def sectorShiftX : Fin 4 → ℝ
  | ⟨0, _⟩ => 0
  | ⟨1, _⟩ => 1 / 2
  | ⟨2, _⟩ => 0
  | ⟨3, _⟩ => 1 / 2

noncomputable def sectorShiftY : Fin 4 → ℝ
  | ⟨0, _⟩ => 0
  | ⟨1, _⟩ => 0
  | ⟨2, _⟩ => 1 / 2
  | ⟨3, _⟩ => 1 / 2

noncomputable def fourierRoot (L : ℕ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I / L)

noncomputable def shiftPhase (L : ℕ) (a : ℝ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * a / L)

noncomputable def modePhase (L : ℕ) (a : ℝ) (q : Fin L) : ℂ :=
  shiftPhase L a * fourierRoot L ^ q.val

theorem fourierRoot_primitive (L : ℕ) [NeZero L] :
    IsPrimitiveRoot (fourierRoot L) L := by
  exact Complex.isPrimitiveRoot_exp L (NeZero.ne L)

theorem fourierRoot_pow (L : ℕ) [NeZero L] : fourierRoot L ^ L = 1 :=
  (fourierRoot_primitive L).pow_eq_one

theorem shiftPhase_ne_zero (L : ℕ) (a : ℝ) : shiftPhase L a ≠ 0 := by
  exact Complex.exp_ne_zero _

theorem modePhase_ne_zero (L : ℕ) (a : ℝ) (q : Fin L) :
    modePhase L a q ≠ 0 := by
  exact mul_ne_zero (shiftPhase_ne_zero L a)
    (pow_ne_zero _ (Complex.exp_ne_zero _))

theorem modePhase_pow (L : ℕ) [NeZero L] (a : ℝ) (q : Fin L) :
    modePhase L a q ^ L = shiftPhase L a ^ L := by
  rw [modePhase, mul_pow, ← pow_mul, Nat.mul_comm, pow_mul,
    fourierRoot_pow, one_pow, mul_one]

theorem modePhase_injective (L : ℕ) [NeZero L] (a : ℝ) :
    Function.Injective (modePhase L a) := by
  intro q r hqr
  rw [modePhase, modePhase] at hqr
  have hpow : fourierRoot L ^ q.val = fourierRoot L ^ r.val :=
    mul_left_cancel₀ (shiftPhase_ne_zero L a) hqr
  apply Fin.ext
  exact (fourierRoot_primitive L).pow_inj q.isLt r.isLt hpow

theorem modePhase_ratio_pow (L : ℕ) [NeZero L] (a : ℝ)
    (q r : Fin L) :
    ((modePhase L a q)⁻¹ * modePhase L a r) ^ L = 1 := by
  rw [mul_pow, inv_pow, modePhase_pow, modePhase_pow]
  exact inv_mul_cancel₀ (pow_ne_zero _ (shiftPhase_ne_zero L a))

theorem sum_inv_modePhase_pow_mul_modePhase_pow
    (L : ℕ) [NeZero L] (a : ℝ) (q r : Fin L) :
    (∑ x : Fin L,
      (modePhase L a q ^ x.val)⁻¹ * modePhase L a r ^ x.val) =
      if q = r then (L : ℂ) else 0 := by
  by_cases hqr : q = r
  · subst r
    simp [modePhase_ne_zero]
  · rw [if_neg hqr]
    let z : ℂ := (modePhase L a q)⁻¹ * modePhase L a r
    have hzpow : z ^ L = 1 := modePhase_ratio_pow L a q r
    have hzne : z ≠ 1 := by
      intro hz
      have hphase : modePhase L a q = modePhase L a r := by
        apply (inv_mul_eq_one₀ (modePhase_ne_zero L a q)).mp
        exact hz
      exact hqr (modePhase_injective L a hphase)
    have hgeom := mul_geom_sum z L
    rw [hzpow, sub_self] at hgeom
    have hsum : (∑ x ∈ Finset.range L, z ^ x) = 0 := by
      exact (mul_eq_zero.mp hgeom).resolve_left (sub_ne_zero.mpr hzne)
    have hfun :
        (fun x : Fin L =>
          (modePhase L a q ^ x.val)⁻¹ * modePhase L a r ^ x.val) =
          fun x : Fin L => z ^ x.val := by
      funext x
      simp only [z, mul_pow, inv_pow]
    rw [hfun, Fin.sum_univ_eq_sum_range]
    exact hsum

def lastFin (L : ℕ) [NeZero L] : Fin L :=
  ⟨L - 1, Nat.sub_lt (NeZero.pos L) zero_lt_one⟩

def cyclicSucc (L : ℕ) [NeZero L] (x : Fin L) : Fin L := x + 1

def seamSign (L : ℕ) [NeZero L] (twisted : Bool) (x : Fin L) : ℂ :=
  if twisted = true ∧ x = lastFin L then -1 else 1

theorem seamSign_sq (L : ℕ) [NeZero L] (twisted : Bool) (x : Fin L) :
    seamSign L twisted x ^ 2 = 1 := by
  simp only [seamSign]
  split_ifs <;> norm_num

theorem cyclicSucc_lastFin (L : ℕ) [NeZero L] :
    cyclicSucc L (lastFin L) = 0 := by
  by_cases hL : L = 1
  · subst L
    exact Subsingleton.elim _ _
  have hpos := NeZero.pos L
  have hLtwo : 1 < L := by omega
  apply Fin.ext
  change ((lastFin L + 1 : Fin L).val) = 0
  rw [Fin.val_add_eq_ite]
  simp only [lastFin, Fin.val_mk]
  have hone : ((1 : Fin L).val) = 1 := Nat.mod_eq_of_lt hLtwo
  have hsum : L - 1 + 1 = L := Nat.sub_add_cancel hpos
  rw [hone]
  simp [hsum]

theorem cyclicSucc_val_of_ne_last (L : ℕ) [NeZero L] (x : Fin L)
    (hx : x ≠ lastFin L) :
    (cyclicSucc L x).val = x.val + 1 := by
  have hlt : x.val + 1 < L := by
    have hle : x.val + 1 ≤ L := Nat.succ_le_iff.mpr x.isLt
    apply lt_of_le_of_ne hle
    intro heq
    apply hx
    apply Fin.ext
    simp only [lastFin, Fin.val_mk]
    omega
  have hLtwo : 1 < L := by
    by_contra h
    have hL : L = 1 := by omega
    subst L
    exact hx (Subsingleton.elim _ _)
  change (x + 1 : Fin L).val = x.val + 1
  rw [Fin.val_add_eq_of_add_lt]
  · simp [Nat.mod_eq_of_lt hLtwo]
  · simpa [Nat.mod_eq_of_lt hLtwo] using hlt

theorem seamSign_mul_phase_cyclicSucc
    (L : ℕ) [NeZero L] (twisted : Bool) (z : ℂ)
    (hpow : z ^ L = if twisted = true then -1 else 1) (x : Fin L) :
    seamSign L twisted x * z ^ (cyclicSucc L x).val = z ^ x.val * z := by
  by_cases hx : x = lastFin L
  · subst x
    rw [cyclicSucc_lastFin]
    simp only [Fin.val_zero, pow_zero, mul_one]
    have hval : (lastFin L).val + 1 = L := by
      simp only [lastFin, Fin.val_mk]
      exact Nat.sub_add_cancel (NeZero.pos L)
    rw [← pow_succ, hval, hpow]
    cases twisted <;> simp [seamSign]
  · rw [cyclicSucc_val_of_ne_last L x hx, pow_succ]
    simp [seamSign, hx]

def cyclicPred (L : ℕ) [NeZero L] (x : Fin L) : Fin L := x - 1

theorem cyclicSucc_eq_add_one (L : ℕ) [NeZero L] (x : Fin L) :
    cyclicSucc L x = x + 1 := by
  rfl

theorem cyclicSucc_cyclicPred (L : ℕ) [NeZero L] (x : Fin L) :
    cyclicSucc L (cyclicPred L x) = x := by
  rw [cyclicSucc_eq_add_one]
  simp [cyclicPred]

theorem seamSign_mul_phase_cyclicPred
    (L : ℕ) [NeZero L] (twisted : Bool) (z : ℂ)
    (hz : z ≠ 0)
    (hpow : z ^ L = if twisted = true then -1 else 1) (x : Fin L) :
    seamSign L twisted (cyclicPred L x) * z ^ (cyclicPred L x).val =
      z ^ x.val * z⁻¹ := by
  have hsucc := seamSign_mul_phase_cyclicSucc L twisted z hpow (cyclicPred L x)
  rw [cyclicSucc_cyclicPred] at hsucc
  have hsignSq := seamSign_sq L twisted (cyclicPred L x)
  calc
    seamSign L twisted (cyclicPred L x) * z ^ (cyclicPred L x).val =
        seamSign L twisted (cyclicPred L x) *
          (seamSign L twisted (cyclicPred L x) * z ^ x.val * z⁻¹) := by
      congr 1
      apply (mul_right_cancel₀ hz)
      rw [mul_assoc, inv_mul_cancel₀ hz, mul_one]
      simpa only [mul_assoc] using hsucc.symm
    _ = z ^ x.val * z⁻¹ := by
      calc
        seamSign L twisted (cyclicPred L x) *
            (seamSign L twisted (cyclicPred L x) * z ^ x.val * z⁻¹) =
            seamSign L twisted (cyclicPred L x) ^ 2 * z ^ x.val * z⁻¹ := by
              ring
        _ = z ^ x.val * z⁻¹ := by rw [hsignSq]; ring

theorem complex_exp_pi_mul_I :
    Complex.exp ((Real.pi : ℂ) * Complex.I) = -1 := by
  calc
    Complex.exp ((Real.pi : ℂ) * Complex.I) =
        (Real.cos Real.pi : ℂ) + (Real.sin Real.pi : ℂ) * Complex.I :=
      Complex.exp_ofReal_mul_I Real.pi
    _ = -1 := by rw [Real.cos_pi, Real.sin_pi]; norm_num

theorem modePhase_pow_sectorShiftX
    (L : ℕ) [NeZero L] (i : Fin 4) (q : Fin L) :
    modePhase L (sectorShiftX i) q ^ L =
      if twistHorizontal i = true then -1 else 1 := by
  rw [modePhase_pow]
  have hLC : (L : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne L
  fin_cases i <;>
    simp [sectorShiftX, twistHorizontal, shiftPhase, ← Complex.exp_nat_mul]
  all_goals
    rw [show (L : ℂ) *
        (2 * (Real.pi : ℂ) * Complex.I * (2 : ℂ)⁻¹ / L) =
        (Real.pi : ℂ) * Complex.I by
      field_simp [hLC]]
    exact complex_exp_pi_mul_I

theorem modePhase_pow_sectorShiftY
    (L : ℕ) [NeZero L] (i : Fin 4) (q : Fin L) :
    modePhase L (sectorShiftY i) q ^ L =
      if twistVertical i = true then -1 else 1 := by
  rw [modePhase_pow]
  have hLC : (L : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne L
  fin_cases i <;>
    simp [sectorShiftY, twistVertical, shiftPhase, ← Complex.exp_nat_mul]
  all_goals
    rw [show (L : ℂ) *
        (2 * (Real.pi : ℂ) * Complex.I * (2 : ℂ)⁻¹ / L) =
        (Real.pi : ℂ) * Complex.I by
      field_simp [hLC]]
    exact complex_exp_pi_mul_I

abbrev FinSite (L : ℕ) := Fin L × Fin L

noncomputable def siteMode (L : ℕ) (i : Fin 4)
    (q p : FinSite L) : ℂ :=
  modePhase L (sectorShiftX i) q.1 ^ p.1.val *
    modePhase L (sectorShiftY i) q.2 ^ p.2.val

theorem siteMode_ne_zero (L : ℕ) (i : Fin 4) (q p : FinSite L) :
    siteMode L i q p ≠ 0 := by
  exact mul_ne_zero (pow_ne_zero _ (modePhase_ne_zero L _ _))
    (pow_ne_zero _ (modePhase_ne_zero L _ _))

theorem sum_inv_siteMode_mul_siteMode
    (L : ℕ) [NeZero L] (i : Fin 4) (q r : FinSite L) :
    (∑ p : FinSite L, (siteMode L i q p)⁻¹ * siteMode L i r p) =
      if q = r then (L : ℂ) ^ 2 else 0 := by
  classical
  rw [Fintype.sum_prod_type]
  calc
    (∑ x : Fin L, ∑ y : Fin L,
        (siteMode L i q (x, y))⁻¹ * siteMode L i r (x, y)) =
        ∑ x : Fin L,
          ((modePhase L (sectorShiftX i) q.1 ^ x.val)⁻¹ *
            modePhase L (sectorShiftX i) r.1 ^ x.val) *
          ∑ y : Fin L,
            ((modePhase L (sectorShiftY i) q.2 ^ y.val)⁻¹ *
              modePhase L (sectorShiftY i) r.2 ^ y.val) := by
      apply Finset.sum_congr rfl
      intro x _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro y _
      simp only [siteMode]
      ring
    _ = (∑ x : Fin L,
          (modePhase L (sectorShiftX i) q.1 ^ x.val)⁻¹ *
            modePhase L (sectorShiftX i) r.1 ^ x.val) *
        (∑ y : Fin L,
          (modePhase L (sectorShiftY i) q.2 ^ y.val)⁻¹ *
            modePhase L (sectorShiftY i) r.2 ^ y.val) := by
      rw [Finset.sum_mul]
    _ = _ := by
      rw [sum_inv_modePhase_pow_mul_modePhase_pow,
        sum_inv_modePhase_pow_mul_modePhase_pow]
      by_cases hx : q.1 = r.1
      · by_cases hy : q.2 = r.2
        · have hqr : q = r := Prod.ext hx hy
          simp [hqr, pow_two]
        · have hqr : q ≠ r := fun h => hy (congrArg Prod.snd h)
          simp [hx, hy, hqr]
      · have hqr : q ≠ r := fun h => hx (congrArg Prod.fst h)
        simp [hx, hqr]

theorem siteMode_linearIndependent (L : ℕ) [NeZero L] (i : Fin 4) :
    LinearIndependent ℂ (siteMode L i) := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro c hc r
  have hweighted := congrArg
    (fun f : FinSite L → ℂ =>
      ∑ p : FinSite L, (siteMode L i r p)⁻¹ * f p) hc
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
    mul_zero, Finset.sum_const_zero] at hweighted
  have hrearrange :
      (∑ p : FinSite L,
          (siteMode L i r p)⁻¹ *
            ∑ q : FinSite L, c q * siteMode L i q p) =
        ∑ q : FinSite L, c q *
          ∑ p : FinSite L,
            (siteMode L i r p)⁻¹ * siteMode L i q p := by
    calc
      (∑ p : FinSite L,
          (siteMode L i r p)⁻¹ *
            ∑ q : FinSite L, c q * siteMode L i q p) =
          ∑ p : FinSite L, ∑ q : FinSite L,
            (siteMode L i r p)⁻¹ * (c q * siteMode L i q p) := by
        apply Finset.sum_congr rfl
        intro p _
        rw [Finset.mul_sum]
      _ = ∑ q : FinSite L, ∑ p : FinSite L,
          (siteMode L i r p)⁻¹ * (c q * siteMode L i q p) :=
        Finset.sum_comm
      _ = ∑ q : FinSite L, c q *
          ∑ p : FinSite L,
            (siteMode L i r p)⁻¹ * siteMode L i q p := by
        apply Finset.sum_congr rfl
        intro q _
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro p _
        ring
  rw [hrearrange] at hweighted
  have hsingle :
      (∑ q : FinSite L, c q *
          ∑ p : FinSite L,
            (siteMode L i r p)⁻¹ * siteMode L i q p) =
        c r * (L : ℂ) ^ 2 := by
    rw [Finset.sum_eq_single r]
    · rw [sum_inv_siteMode_mul_siteMode, if_pos rfl]
    · intro q _ hqr
      rw [sum_inv_siteMode_mul_siteMode, if_neg (Ne.symm hqr)]
      ring
    · simp
  rw [hsingle] at hweighted
  exact (mul_eq_zero.mp hweighted).resolve_right
    (pow_ne_zero _ (Nat.cast_ne_zero.mpr (NeZero.ne L)))

noncomputable def siteModeBasis (L : ℕ) [NeZero L] (i : Fin 4) :
    Module.Basis (FinSite L) ℂ (FinSite L → ℂ) :=
  basisOfLinearIndependentOfCardEqFinrank
    (siteMode_linearIndependent L i)
    (Module.finrank_fintype_fun_eq_card ℂ).symm

@[simp]
theorem siteModeBasis_apply (L : ℕ) [NeZero L] (i : Fin 4)
    (q p : FinSite L) :
    siteModeBasis L i q p = siteMode L i q p := by
  rw [siteModeBasis, coe_basisOfLinearIndependentOfCardEqFinrank]

abbrev FinTerminal (L : ℕ) := FinSite L × Fin 4

def terminalCurry (L : ℕ) :
    (FinTerminal L → ℂ) ≃ₗ[ℂ] (Fin 4 → FinSite L → ℂ) where
  toFun f d p := f (p, d)
  invFun f x := f x.2 x.1
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp]
theorem terminalCurry_symm_apply (L : ℕ)
    (f : Fin 4 → FinSite L → ℂ) (x : FinTerminal L) :
    (terminalCurry L).symm f x = f x.2 x.1 := rfl

def directionModeEquiv (L : ℕ) :
    (Σ _ : Fin 4, FinSite L) ≃ Fin 4 × FinSite L where
  toFun x := (x.1, x.2)
  invFun x := ⟨x.1, x.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

@[simp]
theorem directionModeEquiv_symm_apply (L : ℕ)
    (x : Fin 4 × FinSite L) :
    (directionModeEquiv L).symm x = ⟨x.1, x.2⟩ := rfl

noncomputable def terminalModeBasis (L : ℕ) [NeZero L] (i : Fin 4) :
    Module.Basis (Fin 4 × FinSite L) ℂ (FinTerminal L → ℂ) :=
  (((Pi.basis fun _ : Fin 4 ↦ siteModeBasis L i).reindex
      (directionModeEquiv L)).map
    (terminalCurry L).symm)

@[simp]
theorem terminalModeBasis_apply (L : ℕ) [NeZero L] (i : Fin 4)
    (q : FinSite L) (d : Fin 4) (x : FinTerminal L) :
    terminalModeBasis L i (d, q) x =
      if d = x.2 then siteMode L i q x.1 else 0 := by
  classical
  simp only [terminalModeBasis, Module.Basis.map_apply,
    Module.Basis.reindex_apply, directionModeEquiv_symm_apply,
    Pi.basis_apply, terminalCurry_symm_apply, Pi.single_apply]
  by_cases h : d = x.2
  · have h' : x.2 = d := h.symm
    rw [if_pos h', if_pos h]
    exact siteModeBasis_apply L i q x.1
  · have h' : x.2 ≠ d := fun h' ↦ h h'.symm
    rw [if_neg h', if_neg h]
    rfl

def finSiteEquiv (L : ℕ) [NeZero L] : FinSite L ≃ IsingSite L :=
  (ZMod.finEquiv L).toEquiv.prodCongr (ZMod.finEquiv L).toEquiv

def finTerminalEquiv (L : ℕ) [NeZero L] :
    FinTerminal L ≃ Terminal L :=
  (finSiteEquiv L).prodCongr (Equiv.refl (Fin 4))

@[simp]
theorem finTerminalEquiv_apply (L : ℕ) [NeZero L]
    (x : FinTerminal L) :
    finTerminalEquiv L x = (finSiteEquiv L x.1, x.2) := rfl

theorem finSiteEquiv_right (L : ℕ) [NeZero L] (p : FinSite L) :
    finSiteEquiv L (cyclicSucc L p.1, p.2) =
      rightNeighbour (finSiteEquiv L p) := by
  ext <;> simp [finSiteEquiv, cyclicSucc, rightNeighbour]

theorem finSiteEquiv_up (L : ℕ) [NeZero L] (p : FinSite L) :
    finSiteEquiv L (p.1, cyclicSucc L p.2) =
      upNeighbour (finSiteEquiv L p) := by
  ext <;> simp [finSiteEquiv, cyclicSucc, upNeighbour]

theorem finSiteEquiv_left (L : ℕ) [NeZero L] (p : FinSite L) :
    finSiteEquiv L (cyclicPred L p.1, p.2) =
      ((finSiteEquiv L p).1 - 1, (finSiteEquiv L p).2) := by
  ext <;> simp [finSiteEquiv, cyclicPred]

theorem finSiteEquiv_down (L : ℕ) [NeZero L] (p : FinSite L) :
    finSiteEquiv L (p.1, cyclicPred L p.2) =
      ((finSiteEquiv L p).1, (finSiteEquiv L p).2 - 1) := by
  ext <;> simp [finSiteEquiv, cyclicPred]

theorem finEquiv_lastFin (L : ℕ) [NeZero L] :
    ZMod.finEquiv L (lastFin L) = -1 := by
  cases L with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ n =>
      change (⟨n, Nat.lt_succ_self n⟩ : Fin (n + 1)) = -1
      apply Fin.ext
      simp

theorem finEquiv_eq_neg_one_iff (L : ℕ) [NeZero L] (x : Fin L) :
    ZMod.finEquiv L x = -1 ↔ x = lastFin L := by
  constructor
  · intro h
    apply (ZMod.finEquiv L).injective
    rw [h, finEquiv_lastFin]
  · rintro rfl
    exact finEquiv_lastFin L

theorem terminalBondSign_horizontal (L : ℕ) [NeZero L]
    (i : Fin 4) (p : FinSite L) :
    (terminalBondSign i
      (Sum.inl (finSiteEquiv L p)) : ℂ) =
      seamSign L (twistHorizontal i) p.1 := by
  fin_cases i <;>
    simp [terminalBondSign, crossesHorizontalSeam, crossesVerticalSeam,
      finSiteEquiv, finEquiv_eq_neg_one_iff, seamSign, twistHorizontal,
      twistVertical] <;>
    split_ifs <;> norm_num

theorem terminalBondSign_vertical (L : ℕ) [NeZero L]
    (i : Fin 4) (p : FinSite L) :
    (terminalBondSign i
      (Sum.inr (finSiteEquiv L p)) : ℂ) =
      seamSign L (twistVertical i) p.2 := by
  fin_cases i <;>
    simp [terminalBondSign, crossesHorizontalSeam, crossesVerticalSeam,
      finSiteEquiv, finEquiv_eq_neg_one_iff, seamSign, twistHorizontal,
      twistVertical] <;>
    split_ifs <;> norm_num

theorem seamSign_mul_siteMode_right
    (L : ℕ) [NeZero L] (i : Fin 4) (q p : FinSite L) :
    seamSign L (twistHorizontal i) p.1 *
        siteMode L i q (cyclicSucc L p.1, p.2) =
      modePhase L (sectorShiftX i) q.1 * siteMode L i q p := by
  simp only [siteMode]
  have h := seamSign_mul_phase_cyclicSucc L (twistHorizontal i)
    (modePhase L (sectorShiftX i) q.1)
    (modePhase_pow_sectorShiftX L i q.1) p.1
  calc
    seamSign L (twistHorizontal i) p.1 *
          (modePhase L (sectorShiftX i) q.1 ^ (cyclicSucc L p.1).val *
            modePhase L (sectorShiftY i) q.2 ^ p.2.val) =
        (seamSign L (twistHorizontal i) p.1 *
          modePhase L (sectorShiftX i) q.1 ^ (cyclicSucc L p.1).val) *
            modePhase L (sectorShiftY i) q.2 ^ p.2.val := by ring
    _ = (modePhase L (sectorShiftX i) q.1 ^ p.1.val *
          modePhase L (sectorShiftX i) q.1) *
            modePhase L (sectorShiftY i) q.2 ^ p.2.val := by rw [h]
    _ = modePhase L (sectorShiftX i) q.1 *
          (modePhase L (sectorShiftX i) q.1 ^ p.1.val *
            modePhase L (sectorShiftY i) q.2 ^ p.2.val) := by ring

theorem seamSign_mul_siteMode_left
    (L : ℕ) [NeZero L] (i : Fin 4) (q p : FinSite L) :
    seamSign L (twistHorizontal i) (cyclicPred L p.1) *
        siteMode L i q (cyclicPred L p.1, p.2) =
      (modePhase L (sectorShiftX i) q.1)⁻¹ * siteMode L i q p := by
  simp only [siteMode]
  have h := seamSign_mul_phase_cyclicPred L (twistHorizontal i)
    (modePhase L (sectorShiftX i) q.1)
    (modePhase_ne_zero L _ _)
    (modePhase_pow_sectorShiftX L i q.1) p.1
  calc
    seamSign L (twistHorizontal i) (cyclicPred L p.1) *
          (modePhase L (sectorShiftX i) q.1 ^ (cyclicPred L p.1).val *
            modePhase L (sectorShiftY i) q.2 ^ p.2.val) =
        (seamSign L (twistHorizontal i) (cyclicPred L p.1) *
          modePhase L (sectorShiftX i) q.1 ^ (cyclicPred L p.1).val) *
            modePhase L (sectorShiftY i) q.2 ^ p.2.val := by ring
    _ = (modePhase L (sectorShiftX i) q.1 ^ p.1.val *
          (modePhase L (sectorShiftX i) q.1)⁻¹) *
            modePhase L (sectorShiftY i) q.2 ^ p.2.val := by rw [h]
    _ = (modePhase L (sectorShiftX i) q.1)⁻¹ *
          (modePhase L (sectorShiftX i) q.1 ^ p.1.val *
            modePhase L (sectorShiftY i) q.2 ^ p.2.val) := by ring

theorem seamSign_mul_siteMode_up
    (L : ℕ) [NeZero L] (i : Fin 4) (q p : FinSite L) :
    seamSign L (twistVertical i) p.2 *
        siteMode L i q (p.1, cyclicSucc L p.2) =
      modePhase L (sectorShiftY i) q.2 * siteMode L i q p := by
  simp only [siteMode]
  have h := seamSign_mul_phase_cyclicSucc L (twistVertical i)
    (modePhase L (sectorShiftY i) q.2)
    (modePhase_pow_sectorShiftY L i q.2) p.2
  calc
    seamSign L (twistVertical i) p.2 *
          (modePhase L (sectorShiftX i) q.1 ^ p.1.val *
            modePhase L (sectorShiftY i) q.2 ^ (cyclicSucc L p.2).val) =
        modePhase L (sectorShiftX i) q.1 ^ p.1.val *
          (seamSign L (twistVertical i) p.2 *
            modePhase L (sectorShiftY i) q.2 ^ (cyclicSucc L p.2).val) := by ring
    _ = modePhase L (sectorShiftX i) q.1 ^ p.1.val *
          (modePhase L (sectorShiftY i) q.2 ^ p.2.val *
            modePhase L (sectorShiftY i) q.2) := by rw [h]
    _ = modePhase L (sectorShiftY i) q.2 *
          (modePhase L (sectorShiftX i) q.1 ^ p.1.val *
            modePhase L (sectorShiftY i) q.2 ^ p.2.val) := by ring

theorem seamSign_mul_siteMode_down
    (L : ℕ) [NeZero L] (i : Fin 4) (q p : FinSite L) :
    seamSign L (twistVertical i) (cyclicPred L p.2) *
        siteMode L i q (p.1, cyclicPred L p.2) =
      (modePhase L (sectorShiftY i) q.2)⁻¹ * siteMode L i q p := by
  simp only [siteMode]
  have h := seamSign_mul_phase_cyclicPred L (twistVertical i)
    (modePhase L (sectorShiftY i) q.2)
    (modePhase_ne_zero L _ _)
    (modePhase_pow_sectorShiftY L i q.2) p.2
  calc
    seamSign L (twistVertical i) (cyclicPred L p.2) *
          (modePhase L (sectorShiftX i) q.1 ^ p.1.val *
            modePhase L (sectorShiftY i) q.2 ^ (cyclicPred L p.2).val) =
        modePhase L (sectorShiftX i) q.1 ^ p.1.val *
          (seamSign L (twistVertical i) (cyclicPred L p.2) *
            modePhase L (sectorShiftY i) q.2 ^ (cyclicPred L p.2).val) := by ring
    _ = modePhase L (sectorShiftX i) q.1 ^ p.1.val *
          (modePhase L (sectorShiftY i) q.2 ^ p.2.val *
            (modePhase L (sectorShiftY i) q.2)⁻¹) := by rw [h]
    _ = (modePhase L (sectorShiftY i) q.2)⁻¹ *
          (modePhase L (sectorShiftX i) q.1 ^ p.1.val *
            modePhase L (sectorShiftY i) q.2 ^ p.2.val) := by ring

noncomputable def complexTerminalMatrix
    (L : ℕ) [NeZero L] (i : Fin 4) (t : ℝ) :
    Matrix (FinTerminal L) (FinTerminal L) ℂ :=
  Matrix.reindex (finTerminalEquiv L).symm (finTerminalEquiv L).symm
    ((terminalMatrix L i t).map Complex.ofReal)

noncomputable def modeVector
    (L : ℕ) [NeZero L] (i : Fin 4)
    (q : FinSite L) (c : Fin 4 → ℂ) : FinTerminal L → ℂ :=
  fun x => siteMode L i q x.1 * c x.2

theorem terminalLocal_mulVec_mode
    (L : ℕ) [NeZero L] (i : Fin 4) (q p : FinSite L)
    (d : Fin 4) (c : Fin 4 → ℂ) :
    (∑ y : FinTerminal L,
        (terminalLocalEntry (finSiteEquiv L p, d)
          (finTerminalEquiv L y) : ℂ) * modeVector L i q c y) =
      siteMode L i q p *
        ∑ e : Fin 4, (localEntry d e : ℂ) * c e := by
  classical
  rw [Fintype.sum_prod_type]
  simp only [terminalLocalEntry, finTerminalEquiv_apply, modeVector]
  rw [Finset.sum_eq_single p]
  · simp only [if_true]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro e _
    ring
  · intro r _ hr
    have hne : finSiteEquiv L p ≠ finSiteEquiv L r := by
      intro h
      exact hr ((finSiteEquiv L).injective h).symm
    simp [hne]
  · simp

theorem terminalExternal_mulVec_mode
    (L : ℕ) [NeZero L] (i : Fin 4) (t : ℝ)
    (q p : FinSite L) (d : Fin 4) (c : Fin 4 → ℂ) :
    (∑ y : FinTerminal L,
        (terminalExternalEntry i t (finSiteEquiv L p, d)
          (finTerminalEquiv L y) : ℂ) * modeVector L i q c y) =
      siteMode L i q p *
        match d with
        | ⟨0, _⟩ => (t : ℂ) * modePhase L (sectorShiftX i) q.1 * c 2
        | ⟨1, _⟩ => (t : ℂ) * modePhase L (sectorShiftY i) q.2 * c 3
        | ⟨2, _⟩ =>
            -((t : ℂ) * (modePhase L (sectorShiftX i) q.1)⁻¹ * c 0)
        | ⟨3, _⟩ =>
            -((t : ℂ) * (modePhase L (sectorShiftY i) q.2)⁻¹ * c 1) := by
  classical
  fin_cases d
  · change (∑ y : FinTerminal L,
        (terminalExternalEntry i t (finSiteEquiv L p, (0 : Fin 4))
          (finTerminalEquiv L y) : ℂ) * modeVector L i q c y) =
      siteMode L i q p *
        ((t : ℂ) * modePhase L (sectorShiftX i) q.1 * c 2)
    let y₀ : FinTerminal L := ((cyclicSucc L p.1, p.2), 2)
    have hy₀ : finTerminalEquiv L y₀ =
        (rightNeighbour (finSiteEquiv L p), 2) := by
      apply Prod.ext
      · exact finSiteEquiv_right L p
      · rfl
    simp_rw [terminalExternalEntry_east]
    rw [Finset.sum_eq_single y₀]
    · rw [if_pos hy₀]
      simp only [modeVector, y₀]
      push_cast
      rw [terminalBondSign_horizontal]
      have hmode := seamSign_mul_siteMode_right L i q p
      calc
        (t : ℂ) * seamSign L (twistHorizontal i) p.1 *
              (siteMode L i q (cyclicSucc L p.1, p.2) * c 2) =
            (t : ℂ) *
              (seamSign L (twistHorizontal i) p.1 *
                siteMode L i q (cyclicSucc L p.1, p.2)) * c 2 := by ring
        _ = (t : ℂ) *
              (modePhase L (sectorShiftX i) q.1 * siteMode L i q p) * c 2 := by
          rw [hmode]
        _ = siteMode L i q p *
              ((t : ℂ) * modePhase L (sectorShiftX i) q.1 * c 2) := by ring
    · intro y _ hy
      rw [if_neg]
      · norm_num
      · intro htarget
        apply hy
        apply (finTerminalEquiv L).injective
        exact htarget.trans hy₀.symm
    · simp
  · change (∑ y : FinTerminal L,
        (terminalExternalEntry i t (finSiteEquiv L p, (1 : Fin 4))
          (finTerminalEquiv L y) : ℂ) * modeVector L i q c y) =
      siteMode L i q p *
        ((t : ℂ) * modePhase L (sectorShiftY i) q.2 * c 3)
    let y₀ : FinTerminal L := ((p.1, cyclicSucc L p.2), 3)
    have hy₀ : finTerminalEquiv L y₀ =
        (upNeighbour (finSiteEquiv L p), 3) := by
      apply Prod.ext
      · exact finSiteEquiv_up L p
      · rfl
    simp_rw [terminalExternalEntry_north]
    rw [Finset.sum_eq_single y₀]
    · rw [if_pos hy₀]
      simp only [modeVector, y₀]
      push_cast
      rw [terminalBondSign_vertical]
      have hmode := seamSign_mul_siteMode_up L i q p
      calc
        (t : ℂ) * seamSign L (twistVertical i) p.2 *
              (siteMode L i q (p.1, cyclicSucc L p.2) * c 3) =
            (t : ℂ) *
              (seamSign L (twistVertical i) p.2 *
                siteMode L i q (p.1, cyclicSucc L p.2)) * c 3 := by ring
        _ = (t : ℂ) *
              (modePhase L (sectorShiftY i) q.2 * siteMode L i q p) * c 3 := by
          rw [hmode]
        _ = siteMode L i q p *
              ((t : ℂ) * modePhase L (sectorShiftY i) q.2 * c 3) := by ring
    · intro y _ hy
      rw [if_neg]
      · norm_num
      · intro htarget
        apply hy
        apply (finTerminalEquiv L).injective
        exact htarget.trans hy₀.symm
    · simp
  · change (∑ y : FinTerminal L,
        (terminalExternalEntry i t (finSiteEquiv L p, (2 : Fin 4))
          (finTerminalEquiv L y) : ℂ) * modeVector L i q c y) =
      siteMode L i q p *
        (-((t : ℂ) * (modePhase L (sectorShiftX i) q.1)⁻¹ * c 0))
    let y₀ : FinTerminal L := ((cyclicPred L p.1, p.2), 0)
    have hy₀ : finTerminalEquiv L y₀ =
        (((finSiteEquiv L p).1 - 1, (finSiteEquiv L p).2), 0) := by
      apply Prod.ext
      · exact finSiteEquiv_left L p
      · rfl
    simp_rw [terminalExternalEntry_west]
    rw [Finset.sum_eq_single y₀]
    · rw [if_pos hy₀]
      simp only [modeVector, y₀]
      push_cast
      rw [← finSiteEquiv_left L p, terminalBondSign_horizontal]
      have hmode := seamSign_mul_siteMode_left L i q p
      calc
        -((t : ℂ) * seamSign L (twistHorizontal i)
              (cyclicPred L p.1)) *
              (siteMode L i q (cyclicPred L p.1, p.2) * c 0) =
            -((t : ℂ) *
              (seamSign L (twistHorizontal i) (cyclicPred L p.1) *
                siteMode L i q (cyclicPred L p.1, p.2)) * c 0) := by ring
        _ = -((t : ℂ) *
              ((modePhase L (sectorShiftX i) q.1)⁻¹ * siteMode L i q p) * c 0) := by
          rw [hmode]
        _ = siteMode L i q p *
              (-((t : ℂ) * (modePhase L (sectorShiftX i) q.1)⁻¹ * c 0)) := by
          ring
    · intro y _ hy
      rw [if_neg]
      · norm_num
      · intro htarget
        apply hy
        apply (finTerminalEquiv L).injective
        exact htarget.trans hy₀.symm
    · simp
  · change (∑ y : FinTerminal L,
        (terminalExternalEntry i t (finSiteEquiv L p, (3 : Fin 4))
          (finTerminalEquiv L y) : ℂ) * modeVector L i q c y) =
      siteMode L i q p *
        (-((t : ℂ) * (modePhase L (sectorShiftY i) q.2)⁻¹ * c 1))
    let y₀ : FinTerminal L := ((p.1, cyclicPred L p.2), 1)
    have hy₀ : finTerminalEquiv L y₀ =
        (((finSiteEquiv L p).1, (finSiteEquiv L p).2 - 1), 1) := by
      apply Prod.ext
      · exact finSiteEquiv_down L p
      · rfl
    simp_rw [terminalExternalEntry_south]
    rw [Finset.sum_eq_single y₀]
    · rw [if_pos hy₀]
      simp only [modeVector, y₀]
      push_cast
      rw [← finSiteEquiv_down L p, terminalBondSign_vertical]
      have hmode := seamSign_mul_siteMode_down L i q p
      calc
        -((t : ℂ) * seamSign L (twistVertical i)
              (cyclicPred L p.2)) *
              (siteMode L i q (p.1, cyclicPred L p.2) * c 1) =
            -((t : ℂ) *
              (seamSign L (twistVertical i) (cyclicPred L p.2) *
                siteMode L i q (p.1, cyclicPred L p.2)) * c 1) := by ring
        _ = -((t : ℂ) *
              ((modePhase L (sectorShiftY i) q.2)⁻¹ * siteMode L i q p) * c 1) := by
          rw [hmode]
        _ = siteMode L i q p *
              (-((t : ℂ) * (modePhase L (sectorShiftY i) q.2)⁻¹ * c 1)) := by
          ring
    · intro y _ hy
      rw [if_neg]
      · norm_num
      · intro htarget
        apply hy
        apply (finTerminalEquiv L).injective
        exact htarget.trans hy₀.symm
    · simp

theorem complexTerminalMatrix_mulVec_mode
    (L : ℕ) [NeZero L] (i : Fin 4) (t : ℝ)
    (q : FinSite L) (c : Fin 4 → ℂ) :
    (complexTerminalMatrix L i t).mulVec (modeVector L i q c) =
      modeVector L i q
        ((TerminalSymbol.terminalSymbolMatrix (t : ℂ)
          (modePhase L (sectorShiftX i) q.1)
          (modePhase L (sectorShiftX i) q.1)⁻¹
          (modePhase L (sectorShiftY i) q.2)
          (modePhase L (sectorShiftY i) q.2)⁻¹).mulVec c) := by
  funext x
  rcases x with ⟨p, d⟩
  rw [Matrix.mulVec, dotProduct]
  simp only [complexTerminalMatrix, Matrix.reindex_apply,
    Matrix.submatrix_apply, Equiv.symm_symm, Matrix.map_apply,
    finTerminalEquiv_apply, terminalMatrix]
  push_cast
  simp_rw [add_mul]
  rw [Finset.sum_add_distrib]
  change (∑ y : FinTerminal L,
      (terminalLocalEntry (finSiteEquiv L p, d)
        (finTerminalEquiv L y) : ℂ) * modeVector L i q c y) +
    ∑ y : FinTerminal L,
      (terminalExternalEntry i t (finSiteEquiv L p, d)
        (finTerminalEquiv L y) : ℂ) * modeVector L i q c y = _
  rw [terminalLocal_mulVec_mode, terminalExternal_mulVec_mode]
  change siteMode L i q p *
      (∑ e : Fin 4, (localEntry d e : ℂ) * c e) +
    siteMode L i q p * (match d with
      | ⟨0, _⟩ => (t : ℂ) * modePhase L (sectorShiftX i) q.1 * c 2
      | ⟨1, _⟩ => (t : ℂ) * modePhase L (sectorShiftY i) q.2 * c 3
      | ⟨2, _⟩ =>
          -((t : ℂ) * (modePhase L (sectorShiftX i) q.1)⁻¹ * c 0)
      | ⟨3, _⟩ =>
          -((t : ℂ) * (modePhase L (sectorShiftY i) q.2)⁻¹ * c 1)) = _
  fin_cases d <;>
    simp [modeVector, Matrix.mulVec, dotProduct,
      TerminalSymbol.terminalSymbolMatrix,
      Fin.sum_univ_succ, localEntry] <;>
    ring

theorem terminalModeBasis_eq_modeVector
    (L : ℕ) [NeZero L] (i : Fin 4)
    (d : Fin 4) (q : FinSite L) :
    terminalModeBasis L i (d, q) =
      modeVector L i q (Pi.single d 1) := by
  classical
  funext x
  rw [terminalModeBasis_apply]
  simp only [modeVector]
  by_cases h : d = x.2
  · have h' : x.2 = d := h.symm
    rw [if_pos h, ← h, Pi.single_eq_same, mul_one]
  · have h' : x.2 ≠ d := fun h' ↦ h h'.symm
    rw [if_neg h, Pi.single_eq_of_ne h', mul_zero]

theorem modeVector_eq_sum_terminalModeBasis
    (L : ℕ) [NeZero L] (i : Fin 4)
    (q : FinSite L) (c : Fin 4 → ℂ) :
    modeVector L i q c =
      ∑ d : Fin 4, c d • terminalModeBasis L i (d, q) := by
  classical
  funext x
  simp only [modeVector, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [Finset.sum_eq_single x.2]
  · rw [terminalModeBasis_apply, if_pos rfl]
    ring
  · intro d _ hd
    rw [terminalModeBasis_apply, if_neg hd]
    ring
  · simp

theorem terminalModeBasis_repr_modeVector
    (L : ℕ) [NeZero L] (i : Fin 4)
    (q r : FinSite L) (c : Fin 4 → ℂ) (d : Fin 4) :
    (terminalModeBasis L i).repr (modeVector L i q c) (d, r) =
      if q = r then c d else 0 := by
  classical
  rw [modeVector_eq_sum_terminalModeBasis]
  by_cases hqr : q = r
  · subst r
    simp [Finsupp.single_apply]
  · simp [hqr]

noncomputable def terminalOperator
    (L : ℕ) [NeZero L] (i : Fin 4) (t : ℝ) :
    (FinTerminal L → ℂ) →ₗ[ℂ] (FinTerminal L → ℂ) :=
  Matrix.toLin' (complexTerminalMatrix L i t)

theorem terminalOperator_toMatrix
    (L : ℕ) [NeZero L] (i : Fin 4) (t : ℝ) :
    LinearMap.toMatrix (terminalModeBasis L i) (terminalModeBasis L i)
        (terminalOperator L i t) =
      Matrix.blockDiagonal fun q : FinSite L =>
        TerminalSymbol.terminalSymbolMatrix (t : ℂ)
          (modePhase L (sectorShiftX i) q.1)
          (modePhase L (sectorShiftX i) q.1)⁻¹
          (modePhase L (sectorShiftY i) q.2)
          (modePhase L (sectorShiftY i) q.2)⁻¹ := by
  classical
  ext ⟨e, q⟩ ⟨d, r⟩
  rw [LinearMap.toMatrix_apply, terminalOperator,
    terminalModeBasis_eq_modeVector, Matrix.toLin'_apply,
    complexTerminalMatrix_mulVec_mode,
    terminalModeBasis_repr_modeVector]
  by_cases hqr : q = r
  · subst r
    rw [if_pos rfl, Matrix.blockDiagonal_apply_eq]
    simp [Matrix.mulVec]
  · rw [if_neg (Ne.symm hqr),
      Matrix.blockDiagonal_apply_ne _ _ _ hqr]

theorem det_complexTerminalMatrix
    (L : ℕ) [NeZero L] (i : Fin 4) (t : ℝ) :
    (complexTerminalMatrix L i t).det =
      ∏ q : FinSite L,
        (TerminalSymbol.terminalSymbolMatrix (t : ℂ)
          (modePhase L (sectorShiftX i) q.1)
          (modePhase L (sectorShiftX i) q.1)⁻¹
          (modePhase L (sectorShiftY i) q.2)
          (modePhase L (sectorShiftY i) q.2)⁻¹).det := by
  classical
  calc
    (complexTerminalMatrix L i t).det =
        (LinearMap.toMatrix (Pi.basisFun ℂ (FinTerminal L))
          (Pi.basisFun ℂ (FinTerminal L))
          (terminalOperator L i t)).det := by
      rw [LinearMap.toMatrix_eq_toMatrix', terminalOperator,
        LinearMap.toMatrix'_toLin']
    _ = LinearMap.det (terminalOperator L i t) :=
      LinearMap.det_toMatrix _ _
    _ = (LinearMap.toMatrix (terminalModeBasis L i)
        (terminalModeBasis L i) (terminalOperator L i t)).det :=
      (LinearMap.det_toMatrix (terminalModeBasis L i)
        (terminalOperator L i t)).symm
    _ = (Matrix.blockDiagonal fun q : FinSite L =>
        TerminalSymbol.terminalSymbolMatrix (t : ℂ)
          (modePhase L (sectorShiftX i) q.1)
          (modePhase L (sectorShiftX i) q.1)⁻¹
          (modePhase L (sectorShiftY i) q.2)
          (modePhase L (sectorShiftY i) q.2)⁻¹).det := by
      rw [terminalOperator_toMatrix]
    _ = _ := Matrix.det_blockDiagonal _

theorem det_complexTerminalMatrix_eq_ofReal
    (L : ℕ) [NeZero L] (i : Fin 4) (t : ℝ) :
    (complexTerminalMatrix L i t).det =
      ((terminalMatrix L i t).det : ℂ) := by
  rw [complexTerminalMatrix, Matrix.det_reindex_self]
  exact (Complex.ofRealHom.map_det (terminalMatrix L i t)).symm

theorem modePhase_eq_exp
    (L : ℕ) [NeZero L] (a : ℝ) (q : Fin L) :
    modePhase L a q =
      Complex.exp
        ((2 * Real.pi * (((q : ℝ) + a) / L) : ℝ) * Complex.I) := by
  rw [modePhase, shiftPhase, fourierRoot, ← Complex.exp_nat_mul,
    ← Complex.exp_add]
  congr 1
  push_cast
  field_simp [NeZero.ne L]
  ring

theorem modePhase_add_inv_eq_cos
    (L : ℕ) [NeZero L] (a : ℝ) (q : Fin L) :
    modePhase L a q + (modePhase L a q)⁻¹ =
      (2 * Real.cos (2 * Real.pi * (((q : ℝ) + a) / L)) : ℝ) := by
  let θ : ℝ := 2 * Real.pi * (((q : ℝ) + a) / L)
  rw [modePhase_eq_exp]
  change Complex.exp ((θ : ℂ) * Complex.I) +
      (Complex.exp ((θ : ℂ) * Complex.I))⁻¹ = _
  rw [← Complex.exp_neg]
  have hneg : -((θ : ℂ) * Complex.I) = (-θ : ℝ) * Complex.I := by
    push_cast
    ring
  rw [hneg]
  simpa [θ] using (Complex.two_cos (θ : ℂ)).symm

theorem det_terminalSymbolMatrix_eq_squareSymbol
    (L : ℕ) [NeZero L] (i : Fin 4) (t : ℝ) (q : FinSite L) :
    (TerminalSymbol.terminalSymbolMatrix (t : ℂ)
      (modePhase L (sectorShiftX i) q.1)
      (modePhase L (sectorShiftX i) q.1)⁻¹
      (modePhase L (sectorShiftY i) q.2)
      (modePhase L (sectorShiftY i) q.2)⁻¹).det =
        (squareSymbol t (((q.1 : ℝ) + sectorShiftX i) / L)
          (((q.2 : ℝ) + sectorShiftY i) / L) : ℝ) := by
  rw [TerminalSymbol.det_terminalSymbolMatrix]
  · rw [show
        modePhase L (sectorShiftX i) q.1 +
              (modePhase L (sectorShiftX i) q.1)⁻¹ +
              modePhase L (sectorShiftY i) q.2 +
              (modePhase L (sectorShiftY i) q.2)⁻¹ =
            (modePhase L (sectorShiftX i) q.1 +
              (modePhase L (sectorShiftX i) q.1)⁻¹) +
            (modePhase L (sectorShiftY i) q.2 +
              (modePhase L (sectorShiftY i) q.2)⁻¹) by ring]
    rw [modePhase_add_inv_eq_cos, modePhase_add_inv_eq_cos]
    simp only [squareSymbol]
    push_cast
    ring
  · exact mul_inv_cancel₀ (modePhase_ne_zero L _ _)
  · exact mul_inv_cancel₀ (modePhase_ne_zero L _ _)

theorem det_terminalMatrix_eq_modeProduct
    (L : ℕ) [NeZero L] (i : Fin 4) (t : ℝ) :
    (terminalMatrix L i t).det =
      ∏ q : FinSite L,
        squareSymbol t (((q.1 : ℝ) + sectorShiftX i) / L)
          (((q.2 : ℝ) + sectorShiftY i) / L) := by
  apply Complex.ofReal_injective
  rw [← det_complexTerminalMatrix_eq_ofReal,
    det_complexTerminalMatrix]
  simp_rw [det_terminalSymbolMatrix_eq_squareSymbol]
  exact (map_prod Complex.ofRealHom _ _).symm

end Submission.TerminalFourier
