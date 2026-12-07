-- Adapted from o048, session x0111, d16597b, ReferenceExchange.lean.
import Submission.Obl.Piccirillo__halfTwistOfBranchMeridian.RoundExchange

namespace Submission.Obl.Piccirillo__halfTwistOfBranchMeridian

open Submission.Lib.DiskMeridians (Conf)
open Function Set Complex

private noncomputable def referenceCoordinate {m : ℕ} : Option (Fin m) → ℝ
  | none => 3/2
  | some i => i.val+3

/-- The initial pair occupies positions 1 and 2 on the standard row. -/
noncomputable def referenceExchangeSite (m : ℕ) : ExchangeSite (Fin m) := by
  let c (i : Option (Fin m)) := (referenceCoordinate i : ℂ)
  have gap (i : Fin m) : referenceCoordinate (none (α := Fin m)) < referenceCoordinate (some i) := by
    change (3:ℝ)/2 < i.val+3
    linarith [Nat.cast_nonneg (α := ℝ) i.val]
  have inj : Injective c := by
    intro i j h
    have e := Complex.ofReal_injective h
    cases i with
    | none => cases j with
      | none => rfl
      | some j => exact ((gap j).ne e).elim
    | some i => cases j with
      | none => exact ((gap i).ne' e).elim
      | some j =>
        have : (i.val:ℝ)+3 = j.val+3 := e
        exact congrArg some (Fin.ext (Nat.cast_injective (add_right_cancel this)))
  refine ⟨(c, ((-1/2 : ℝ) : ℂ)), inj, by norm_num, fun i => ?_⟩
  change ‖((-1/2 : ℝ) : ℂ)‖ < dist ((referenceCoordinate none : ℝ) : ℂ)
    ((referenceCoordinate (some i) : ℝ) : ℂ)
  rw [dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
    Real.norm_eq_abs, abs_of_neg (sub_neg.mpr (gap i))]
  change |(-1 / 2 : ℝ)| < -(3/2-(i.val+3:ℝ))
  rw [abs_of_neg (by norm_num)]
  linarith [Nat.cast_nonneg (α := ℝ) i.val]

theorem reference_crossing_points (m : ℕ) (t : unitInterval) (i : Fin (m+2)) :
    exchangePoints (referenceExchangeSite m) (parabolicPhase t) i =
      Submission.Lib.DiskMeridians.crossingPoint 1 t (i.val+1) := by
  delta Submission.Lib.DiskMeridians.crossingPoint
  refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun k => ?_) j) i
  · apply Complex.ext <;>
      simp [exchangePoints, referenceExchangeSite, referenceCoordinate, parabolicPhase, parabolicPoint,
        Complex.mul_re, Complex.mul_im] <;> ring
  · apply Complex.ext <;>
      simp [exchangePoints, referenceExchangeSite, referenceCoordinate, parabolicPhase, parabolicPoint,
        Complex.mul_re, Complex.mul_im] <;> ring
  · simp [exchangePoints, referenceExchangeSite, referenceCoordinate]
    ring

/-- The exchange at the reference site traces exactly the first positive letter
of any family satisfying the frozen crossing-point formulas. -/
theorem reference_crossing (m : ℕ) (A : Submission.Lib.DiskMeridians.PositiveLoops (m+2)) (t : unitInterval) :
    (exchangeHomotopy parabolicPhase).evalAt (referenceExchangeSite m) t =
      A.loop 1 (by omega) t := by
  apply conf_ext
  rw [A.points]
  change range (exchangePoints (referenceExchangeSite m) (parabolicPhase t)) = _
  exact congrArg range (funext (reference_crossing_points m t))

theorem homotopic_exchange_loops {m : ℕ} (s : ExchangeSite (Fin m))
    {p q : Path phaseOne phaseNegOne} (hpq : p.Homotopic q) :
    ((exchangeHomotopy p).evalAt s).Homotopic ((exchangeHomotopy q).evalAt s) := by
  let f : C(ExchangePhase, Conf (m+2)) :=
    (exchangeConfigMap m).comp ((ContinuousMap.const _ s).prodMk (.id _))
  exact (hpq.map f).pathCast rfl (exchangeConfig_ends s).symm

private theorem replace_target_loop {X : Type*} [TopologicalSpace X] {x y z : X}
    (α : Path x x) (β : Path y y) (β' : Path z z) (δ : Path x y)
    (hb : ∀ t, β t = β' t)
    (hr : FundamentalGroup.fundamentalGroupMulEquivOfPath δ (FundamentalGroup.fromPath (.mk α)) =
      FundamentalGroup.fromPath (.mk β)) :
    ∃ p : Path x z, FundamentalGroup.fundamentalGroupMulEquivOfPath p
      (FundamentalGroup.fromPath (.mk α)) = FundamentalGroup.fromPath (.mk β') := by
  have hy := β.source.symm.trans ((hb 0).trans β'.source)
  subst z
  have hp : β = β' := Path.ext (funext hb)
  exact ⟨δ, hp ▸ hr⟩

theorem conjugate_rebase {X : Type*} [TopologicalSpace X] {x y : X} (p q : Path x y)
    (g : FundamentalGroup X x) :
    IsConj (FundamentalGroup.fundamentalGroupMulEquivOfPath p g)
      (FundamentalGroup.fundamentalGroupMulEquivOfPath q g) := by
  let P := Path.Homotopic.Quotient.mk p
  let Q := Path.Homotopic.Quotient.mk q
  refine isConj_iff.mpr ⟨FundamentalGroup.fromPath (P.symm.trans Q), ?_⟩
  apply (mul_inv_eq_iff_eq_mul).2
  apply congrArg FundamentalGroup.fromPath
  change (P.symm.trans (g.toPath.trans P)).trans (P.symm.trans Q) =
    (P.symm.trans Q).trans (Q.symm.trans (g.toPath.trans Q))
  simp only [Path.Homotopic.Quotient.trans_assoc]
  rw [← Path.Homotopic.Quotient.trans_assoc P P.symm Q, Path.Homotopic.Quotient.trans_symm,
    Path.Homotopic.Quotient.refl_trans, ← Path.Homotopic.Quotient.trans_assoc Q Q.symm,
    Path.Homotopic.Quotient.trans_symm, Path.Homotopic.Quotient.refl_trans]

/-- A small disk containing a round clockwise exchange of two sheets, with
every other sheet fixed outside, determines a conjugate of the first Artin
letter for every path marking its base configuration. -/
theorem clockwise_exchange_conjugate {m : ℕ} (A : Submission.Lib.DiskMeridians.PositiveLoops (m+2))
    (s : ExchangeSite (Fin m)) (tail : Path (Submission.Lib.DiskMeridians.standardConf _) (exchangeBase s)) :
    IsConj (FundamentalGroup.fundamentalGroupMulEquivOfPath tail.symm
      (FundamentalGroup.fromPath (.mk ((exchangeHomotopy clockwisePhase).evalAt s)))) (A.generator 1) := by
  have h := Path.Homotopic.Quotient.eq.mpr (homotopic_exchange_loops s clockwise_homotopic_parabolic)
  rw [h]
  let α := (exchangeHomotopy parabolicPhase).evalAt s
  obtain ⟨δ, hd⟩ := rebase_exchange parabolicPhase s (referenceExchangeSite m)
  obtain ⟨p, hp⟩ := replace_target_loop α _ (A.loop 1 (by omega)) δ (reference_crossing m A) hd
  have hk : A.generator 1 = FundamentalGroup.fromPath (.mk (A.loop 1 (by omega))) := by
    delta Submission.Lib.DiskMeridians.PositiveLoops.generator
    rw [dite_eq_left (by change 0 < 1 ∧ 1 < m+2; omega), ite_eq_left (by decide)]
    rfl
  rw [hk, ← hp]
  exact conjugate_rebase _ _ _

/-- The counterclockwise semicircle in the displacement parameter. -/
noncomputable def counterclockwisePhase : Path phaseOne phaseNegOne where
  toFun t := ⟨Complex.exp (((Real.pi * t : ℝ) : ℂ) * I), Complex.exp_ne_zero _, by
    simp [Complex.norm_exp]⟩
  continuous_toFun := by fun_prop
  source' := by apply Subtype.ext; simp [phaseOne]
  target' := by apply Subtype.ext; simp [phaseNegOne, Complex.exp_pi_mul_I]

theorem exchangeConfig_antipodal {m : ℕ} (s : ExchangeSite (Fin m)) (z z' : ExchangePhase)
    (hz : z.val = -z'.val) : exchangeConfig s z = exchangeConfig s z' := by
  apply conf_ext
  change range (exchangePoints s z) = range (exchangePoints s z')
  simp only [exchangePoints, hz, mul_neg, Fin.range_cons, sub_eq_add_neg, neg_neg, insert_comm]

theorem counterclockwise_exchange_reverse {m : ℕ} (s : ExchangeSite (Fin m)) :
    (exchangeHomotopy counterclockwisePhase).evalAt s = ((exchangeHomotopy clockwisePhase).evalAt s).symm := by
  apply Path.ext
  funext t
  apply exchangeConfig_antipodal
  change Complex.exp (((Real.pi * t : ℝ) : ℂ)*I) =
    -Complex.exp (((-(Real.pi*(1-(t:ℝ))) : ℝ) : ℂ)*I)
  have he : (((-(Real.pi*(1-(t:ℝ))) : ℝ) : ℂ)*I) =
      -(Real.pi*I) + (((Real.pi*t : ℝ) : ℂ)*I) := by push_cast; ring
  rw [he, Complex.exp_add, Complex.exp_neg, Complex.exp_pi_mul_I]
  simp

/-- Reversing the round half turn gives a conjugate of the negative letter. -/
theorem counterclockwise_exchange_conjugate {m : ℕ} (A : Submission.Lib.DiskMeridians.PositiveLoops (m+2))
    (s : ExchangeSite (Fin m)) (tail : Path (Submission.Lib.DiskMeridians.standardConf _) (exchangeBase s)) :
    IsConj (FundamentalGroup.fundamentalGroupMulEquivOfPath tail.symm
      (FundamentalGroup.fromPath (.mk ((exchangeHomotopy counterclockwisePhase).evalAt s))))
      (A.generator (-1)) := by
  rw [counterclockwise_exchange_reverse]
  let a := FundamentalGroup.fromPath (.mk ((exchangeHomotopy clockwisePhase).evalAt s))
  change IsConj (FundamentalGroup.fundamentalGroupMulEquivOfPath tail.symm a⁻¹) _
  rw [map_inv]
  have hk : A.generator (-1) = (A.generator 1)⁻¹ := by
    delta Submission.Lib.DiskMeridians.PositiveLoops.generator
    rw [dite_eq_left (by change 0 < 1 ∧ 1 < m+2; omega),
      ite_eq_right (by decide : ¬ 0 < (-1 : ℤ)), dite_eq_left (by change 0 < 1 ∧ 1 < m+2; omega),
      ite_eq_left (by decide : 0 < (1 : ℤ))]
    rfl
  rw [hk]
  obtain ⟨c, hc⟩ := isConj_iff.mp (clockwise_exchange_conjugate A s tail)
  exact isConj_iff.mpr ⟨c, by simpa [mul_assoc, a] using congrArg Inv.inv hc⟩

end Submission.Obl.Piccirillo__halfTwistOfBranchMeridian
