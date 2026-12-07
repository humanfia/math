-- Adapted from o048, session x0111, d16597b, ExchangeLoops.lean.
import Submission.Obl.Piccirillo__halfTwistOfBranchMeridian.ExchangeSites

namespace Submission.Obl.Piccirillo__halfTwistOfBranchMeridian

open Submission.Lib.DiskMeridians (Conf)
open Function Set Complex

/-- Any antipodal exchange path can be drawn inside this punctured parameter disk. -/
abbrev ExchangePhase := {z : ℂ // z ≠ 0 ∧ ‖z‖ ≤ 1}

def phaseOne : ExchangePhase := ⟨1,one_ne_zero, (norm_one (α := ℂ)).le⟩
def phaseNegOne : ExchangePhase := ⟨-1, neg_ne_zero.mpr one_ne_zero, by simp⟩

def exchangePoints {m : ℕ} (s : ExchangeSite (Fin m)) (z : ExchangePhase) : Fin (m+2) → ℂ :=
  let c := s.val.1 none
  let v := s.val.2 * z.val
  Fin.cons (c + v) (Fin.cons (c - v) (fun i => s.val.1 (some i)))

theorem exchangePoints_injective {m : ℕ} (s : ExchangeSite (Fin m)) (z : ExchangePhase) :
    Injective (exchangePoints s z) := by
  let c := s.val.1 none
  let v := s.val.2 * z.val
  have vn : v ≠ 0 := mul_ne_zero s.property.2.1 z.property.1
  have small : ‖v‖ ≤ ‖s.val.2‖ := (norm_mul _ _).le.trans
    (mul_le_of_le_one_right (norm_nonneg _) z.property.2)
  have miss (y : ℂ) (hy : dist c y ≤ ‖s.val.2‖) :
      y ∉ range (fun i => s.val.1 (some i)) := by
    rintro ⟨i, rfl⟩
    exact (s.property.2.2 i).not_ge hy
  have plus : c+v ∉ range (fun i => s.val.1 (some i)) :=
    miss _ (by simpa [dist_eq_norm, sub_add_eq_sub_sub] using small)
  have minus : c-v ∉ range (fun i => s.val.1 (some i)) :=
    miss _ (by simpa [dist_eq_norm] using small)
  have ne : c+v ≠ c-v := by
    intro he
    exact vn (by linear_combination (1/2:ℂ)*he)
  apply Fin.cons_injective_of_injective _ (Fin.cons_injective_of_injective minus
    (s.property.1.comp (Option.some_injective _)))
  rw [Fin.range_cons]
  exact fun h => h.elim ne plus

/-- The moving pair together with the stationary sheets. -/
def exchangeConfig {m : ℕ} (s : ExchangeSite (Fin m)) (z : ExchangePhase) : Conf (m+2) :=
  confOf _ (exchangePoints_injective s z)

theorem continuous_exchangeConfig {m : ℕ} :
    Continuous (fun p : ExchangeSite (Fin m) × ExchangePhase => exchangeConfig p.1 p.2) := by
  apply continuous_confOf
  intro i
  refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun k => ?_) j) i
  all_goals
    dsimp only [exchangePoints,Fin.cons_zero,Fin.cons_succ]
    fun_prop

theorem exchangeConfig_ends {m : ℕ} (s : ExchangeSite (Fin m)) :
    exchangeConfig s phaseNegOne = exchangeConfig s phaseOne := by
  apply conf_ext
  change range (exchangePoints s phaseNegOne) = range (exchangePoints s phaseOne)
  simp only [exchangePoints,phaseOne,phaseNegOne,mul_neg,mul_one,Fin.range_cons,sub_eq_add_neg,
    neg_neg,insert_comm]

def exchangeConfigMap (m : ℕ) : C(ExchangeSite (Fin m) × ExchangePhase, Conf (m+2)) :=
  ⟨_, continuous_exchangeConfig (m := m)⟩

noncomputable def exchangeBase {m : ℕ} : C(ExchangeSite (Fin m), Conf (m+2)) :=
  (exchangeConfigMap m).comp ((ContinuousMap.id _).prodMk (.const _ phaseOne))

noncomputable def exchangeHomotopy {m : ℕ} (p : Path phaseOne phaseNegOne) :
    (exchangeBase (m := m)).Homotopy exchangeBase where
  toContinuousMap := (exchangeConfigMap m).comp (ContinuousMap.snd.prodMk
    (p.toContinuousMap.comp ContinuousMap.fst))
  map_zero_left s := by change exchangeConfig s (p 0) = exchangeConfig s phaseOne; rw [p.source]
  map_one_left s := by
    change exchangeConfig s (p 1) = exchangeConfig s phaseOne
    rw [p.target, exchangeConfig_ends]

/-- A continuous family of unbased loops becomes a change of basepoint
between their classes, along the path traced by their common endpoint. -/
theorem rebase_loop_family {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {f : C(X,Y)} (H : f.Homotopy f) {x y : X} (a : Path x y) :
    FundamentalGroup.fundamentalGroupMulEquivOfPath (a.map f.continuous)
      (FundamentalGroup.fromPath (.mk (H.evalAt x))) =
      FundamentalGroup.fromPath (.mk (H.evalAt y)) := by
  let T := Path.Homotopic.Quotient.mk (a.map f.continuous)
  let A := Path.Homotopic.Quotient.mk (H.evalAt x)
  let B := Path.Homotopic.Quotient.mk (H.evalAt y)
  have eq : T.trans B = A.trans T := Path.Homotopic.Quotient.eq.mpr (.map_trans_evalAt H a)
  apply congrArg FundamentalGroup.fromPath
  change T.symm.trans (A.trans T) = B
  rw [← eq, ← Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.symm_trans,
    Path.Homotopic.Quotient.refl_trans]

theorem rebase_exchange {m : ℕ} (phase : Path phaseOne phaseNegOne) (a b : ExchangeSite (Fin m)) :
    ∃ access : Path (exchangeBase a) (exchangeBase b),
      FundamentalGroup.fundamentalGroupMulEquivOfPath access
        (FundamentalGroup.fromPath (.mk ((exchangeHomotopy phase).evalAt a))) =
        FundamentalGroup.fromPath (.mk ((exchangeHomotopy phase).evalAt b)) := by
  let c := (joined_exchange_sites a b).somePath
  exact ⟨c.map exchangeBase.continuous, rebase_loop_family (exchangeHomotopy phase) c⟩

end Submission.Obl.Piccirillo__halfTwistOfBranchMeridian
