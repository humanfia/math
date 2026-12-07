-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Geometry/Flow/RicciFlow/Evolution/Curvature/Derivatives/StarSum/Routing.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Evolution/Curvature/Derivatives/StarSum/SpatialCommutator.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Evolution/Curvature/Derivatives/StarSum/ResidualDecomposition.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Evolution/Curvature/Derivatives/StarSum/TimeRecursion.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Geometry.Flow.RicciFlow.Evolution.Curvature.Derivatives.StarSum.Binary
import Submission.DG.Geometry.Curvature.Contractions.CurvatureActionLowering
import Submission.DG.Geometry.Flow.RicciFlow.Evolution.Curvature.Derivatives.Evolution.HeatEquation

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Evolution/Curvature/Derivatives/StarSum/Routing.lean ======
section

open DifferentialGeometry.Tensor.RSTensor
open DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.PDE.RicciFlow

attribute [local instance] Fintype.ofFinite Classical.propDecidable

open Bundle DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Tensor.Coordinates DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff BigOperators

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
variable [FiniteDimensional Real E]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H} [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [IsManifold I 1 M] [IsManifold I 2 M]
variable [CompleteSpace E] [SigmaCompactSpace M] [T2Space M]
variable {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
variable {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}

private theorem fin_bijective_of_leftInverse {m n : ℕ} (f : Fin m → Fin n) (g : Fin n → Fin m)
    (h : Function.LeftInverse g f) (hcard : m = n) : Function.Bijective f := by
  rw [Fintype.bijective_iff_injective_and_card]
  exact ⟨h.injective, by simpa only [Fintype.card_fin] using hcard⟩

def tfPos (k : ℕ) (q : Fin (4 + (k + 1))) :
    Fin (((4 + (k + 1)) + (4 + 0)) + 2 * 0) → Fin ((4 + (k + 1)) + 2 * (2 + 0)) := fun a =>
  if a.val = 0 then ⟨0, by omega⟩
  else if a.val = q.val then ⟨2, by omega⟩
  else if h : a.val ≤ k + 4 then ⟨4 + a.val, by omega⟩
  else if a.val = k + 5 then ⟨1, by omega⟩
  else if a.val = k + 6 then ⟨4, by omega⟩
  else if a.val = k + 7 then ⟨4 + q.val, by have := q.isLt; omega⟩
  else ⟨3, by omega⟩

def sigmaCurvPos (k : ℕ) (q : Fin (4 + (k + 1))) (hq : q.val ≠ 0) :
    Fin (((4 + (k + 1)) + (4 + 0)) + 2 * 0) ≃ Fin ((4 + (k + 1)) + 2 * (2 + 0)) :=
  Equiv.ofBijective (tfPos k q) (by
    let inv : Fin ((4 + (k + 1)) + 2 * (2 + 0)) →
        Fin (((4 + (k + 1)) + (4 + 0)) + 2 * 0) := fun a =>
      if a.val = 0 then ⟨0, by omega⟩
      else if a.val = 1 then ⟨k + 5, by omega⟩
      else if a.val = 2 then ⟨q.val, by have := q.isLt; omega⟩
      else if a.val = 3 then ⟨k + 8, by omega⟩
      else if a.val = 4 then ⟨k + 6, by omega⟩
      else if a.val = 4 + q.val then ⟨k + 7, by omega⟩
      else ⟨a.val - 4, by have := a.isLt; omega⟩
    apply fin_bijective_of_leftInverse (tfPos k q) inv
    · intro a
      have hqlt := q.isLt
      have hq1 : 4 + q.val ≠ 1 := by omega
      have hq2 : 4 + q.val ≠ 2 := by omega
      have hq3 : 4 + q.val ≠ 3 := by omega
      have hq4 : 4 + q.val ≠ 4 := by omega
      have hq5 : k + 5 ≠ q.val := by omega
      have hq6 : k + 6 ≠ q.val := by omega
      have hq7 : k + 7 ≠ q.val := by omega
      apply Fin.ext
      rcases eq_or_ne a.val 0 with h0 | h0
      · simp [tfPos, inv, *]
      rcases eq_or_ne a.val q.val with haq | haq
      · simp [tfPos, inv, *]
      by_cases hle : a.val ≤ k + 4
      · have h40 : 4 + a.val ≠ 0 := by omega
        have h41 : 4 + a.val ≠ 1 := by omega
        have h42 : 4 + a.val ≠ 2 := by omega
        have h43 : 4 + a.val ≠ 3 := by omega
        have h44 : 4 + a.val ≠ 4 := by omega
        have h4q : 4 + a.val ≠ 4 + q.val := by omega
        simp [tfPos, inv, *]
      rcases eq_or_ne a.val (k + 5) with h5 | h5
      · simp [tfPos, inv, *]
      rcases eq_or_ne a.val (k + 6) with h6 | h6
      · simp [tfPos, inv, *]
      rcases eq_or_ne a.val (k + 7) with h7 | h7
      · simp [tfPos, inv, *]
      · simp [tfPos, inv, *]; omega
    · omega)

theorem sigmaCurvPos_cast_val (k : ℕ) (q : Fin (4 + (k + 1))) (hq : q.val ≠ 0)
    (p : Fin (4 + (k + 1))) :
    ((sigmaCurvPos k q hq) (Fin.castAdd (4 + 0) p)).val
      = if p.val = 0 then 0 else if p.val = q.val then 2 else 4 + p.val := by
  have hplt := p.isLt
  have hqlt := q.isLt
  simp only [sigmaCurvPos, Equiv.ofBijective_apply, tfPos, Fin.val_castAdd]
  split_ifs <;> first | rfl | omega

theorem sigmaCurvPos_nat_val (k : ℕ) (q : Fin (4 + (k + 1))) (hq : q.val ≠ 0)
    (p : Fin (4 + 0)) :
    ((sigmaCurvPos k q hq) (Fin.natAdd (4 + (k + 1)) p)).val
      = if p.val = 0 then 1 else if p.val = 1 then 4 else if p.val = 2 then 4 + q.val else 3 := by
  have hplt := p.isLt
  have hqlt := q.isLt
  simp only [sigmaCurvPos, Equiv.ofBijective_apply, tfPos, Fin.val_natAdd]
  split_ifs <;> first | rfl | omega

omit [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ M]
    [IsManifold I 1 M] [IsManifold I 2 M] [CompleteSpace E] [SigmaCompactSpace M] [T2Space M] in
theorem wRoute_val {Idx : Type*} {x : M}
    (basis : Module.Basis Idx Real (TangentSpace I x)) (k : ℕ) (i j : Idx)
    (m : Fin (4 + (k + 1)) → Idx) (idx : Fin (((4 + (k + 1)) + 2) + 2)) :
    metricTraceInput (I := I) (basis i) (basis i)
        (metricTraceInput (I := I) (basis j) (basis j) (fun p => basis (m p))) idx
      = if idx.val = 0 then basis i else if idx.val = 1 then basis i
        else if idx.val = 2 then basis j else if idx.val = 3 then basis j
        else basis (m ⟨idx.val - 4, by have := idx.isLt; omega⟩) := by
  rw [metricTraceInput_apply]
  by_cases h0 : idx.val = 0
  · rw [dite_eq_left h0, ite_eq_left h0]
  · rw [dite_eq_right h0, ite_eq_right h0]
    by_cases h1 : idx.val = 1
    · rw [dite_eq_left h1, ite_eq_left h1]
    · rw [dite_eq_right h1, ite_eq_right h1, metricTraceInput_apply]
      by_cases h2 : idx.val - 2 = 0
      · rw [dite_eq_left (by simpa using h2), ite_eq_left (by omega)]
      · rw [dite_eq_right (by simpa using h2), ite_eq_right (by omega)]
        by_cases h3 : idx.val - 2 = 1
        · rw [dite_eq_left (by simpa using h3), ite_eq_left (by omega)]
        · rw [dite_eq_right (by simpa using h3), ite_eq_right (by omega)]
          congr 2

omit [Module.Finite ℝ E] in
omit [I.Boundaryless] in
omit [SigmaCompactSpace M] in
theorem curvactStarPos
    [Module.Finite ℝ E]
    {Idx : Type*} [Fintype Idx] [DecidableEq Idx]
    (S : SolutionOn (I := I) (M := M) D) (t : Real) (k : ℕ)
    (q : Fin (4 + (k + 1))) (hq : q.val ≠ 0) {x : M}
    (basis : Module.Basis Idx Real (TangentSpace I x))
    (horth : ∀ i j : Idx,
      (S.family.metric t).inner x (basis i) (basis j) = if i = j then (1 : Real) else 0)
    (m : Fin (4 + (k + 1)) → Idx) :
    starBaseField (I := I) S t (k + 1) (k + 1) 0 0 (sigmaCurvPos k q hq) x (fun p => basis (m p))
      = ∑ j : Idx, ∑ i : Idx,
          nablaKRm04Field (I := I) S t (k + 1) x
              (Function.update (@Fin.cons (4 + k) (fun _ => TangentSpace I x) (basis i)
                (fun l : Fin (4 + k) => basis (m l.succ))) q (basis j))
            * nablaKRm04Field (I := I) S t 0 x
              (vec4 (I := I) (basis i) (basis (m 0))
                (@Fin.cons (4 + k) (fun _ => TangentSpace I x) (basis i)
                  (fun l : Fin (4 + k) => basis (m l.succ)) q) (basis j)) := by
  rw [starBaseProd_eq (I := I) S t (k + 1) (k + 1) 0 basis horth (sigmaCurvPos k q hq) m]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  have hqlt := q.isLt
  have hL : (fun p => metricTraceInput (I := I) (basis i) (basis i)
        (metricTraceInput (I := I) (basis j) (basis j) (fun p => basis (m p)))
        ((sigmaCurvPos k q hq) (Fin.castAdd (4 + 0) p)))
      = Function.update (@Fin.cons (4 + k) (fun _ => TangentSpace I x) (basis i)
        (fun l : Fin (4 + k) => basis (m l.succ))) q (basis j) := by
    funext p
    have hplt := p.isLt
    have hcons : ∀ r : Fin (4 + (k + 1)), r ≠ 0 →
        (@Fin.cons (4 + k) (fun _ => TangentSpace I x) (basis i)
          (fun l : Fin (4 + k) => basis (m l.succ))) r = basis (m r) := by
      intro r hr
      conv_lhs => rw [← Fin.succ_pred r hr]
      rw [Fin.cons_succ, Fin.succ_pred]
    rw [wRoute_val basis k i j m, Function.update_apply]
    rcases eq_or_ne p.val 0 with h0 | h0
    · have hcv : ((sigmaCurvPos k q hq) (Fin.castAdd (4 + 0) p)).val = 0 := by
        rw [sigmaCurvPos_cast_val]; split_ifs ; omega
      rw [ite_eq_left hcv, ite_eq_right (Fin.ne_of_val_ne (by omega)),
        Fin.ext (a := p) (b := 0) h0, Fin.cons_zero]
    · rcases eq_or_ne p.val q.val with hq2 | hq2
      · have hcv : ((sigmaCurvPos k q hq) (Fin.castAdd (4 + 0) p)).val = 2 := by
          rw [sigmaCurvPos_cast_val]; split_ifs <;> omega
        rw [ite_eq_right (by rw [hcv]; omega), ite_eq_right (by rw [hcv]; omega),
          ite_eq_left hcv, ite_eq_left (Fin.ext hq2)]
      · have hcv : ((sigmaCurvPos k q hq) (Fin.castAdd (4 + 0) p)).val = 4 + p.val := by
          rw [sigmaCurvPos_cast_val]; split_ifs <;> omega
        rw [ite_eq_right (by rw [hcv]; omega), ite_eq_right (by rw [hcv]; omega),
          ite_eq_right (by rw [hcv]; omega), ite_eq_right (by rw [hcv]; omega),
          ite_eq_right (Fin.ne_of_val_ne (by omega)), hcons p (Fin.ne_of_val_ne h0)]
        congr 2
        simp only [hcv, Nat.add_sub_cancel_left, Fin.eta]
  have hR : (fun p => metricTraceInput (I := I) (basis i) (basis i)
        (metricTraceInput (I := I) (basis j) (basis j) (fun p => basis (m p)))
        ((sigmaCurvPos k q hq) (Fin.natAdd (4 + (k + 1)) p)))
      = vec4 (I := I) (basis i) (basis (m 0))
          (@Fin.cons (4 + k) (fun _ => TangentSpace I x) (basis i)
            (fun l : Fin (4 + k) => basis (m l.succ)) q) (basis j) := by
    funext p
    have hplt := p.isLt
    rw [wRoute_val basis k i j m, vec4]
    rcases eq_or_ne p.val 0 with h0 | h0
    · have hcv : ((sigmaCurvPos k q hq) (Fin.natAdd (4 + (k + 1)) p)).val = 1 := by
        rw [sigmaCurvPos_nat_val]; split_ifs ; omega
      rw [ite_eq_right (by rw [hcv]; omega), ite_eq_left hcv, ite_eq_left (Fin.ext h0)]
    · rcases eq_or_ne p.val 1 with h1 | h1
      · have hcv : ((sigmaCurvPos k q hq) (Fin.natAdd (4 + (k + 1)) p)).val = 4 := by
          rw [sigmaCurvPos_nat_val]; split_ifs <;> omega
        rw [ite_eq_right (by rw [hcv]; omega), ite_eq_right (by rw [hcv]; omega),
          ite_eq_right (by rw [hcv]; omega), ite_eq_right (by rw [hcv]; omega),
          ite_eq_right (Fin.ne_of_val_ne h0), ite_eq_left (Fin.ext h1)]
        congr 2
        simp only [hcv]; rfl
      · rcases eq_or_ne p.val 2 with h2 | h2
        · have hcv : ((sigmaCurvPos k q hq) (Fin.natAdd (4 + (k + 1)) p)).val = 4 + q.val := by
            rw [sigmaCurvPos_nat_val]; split_ifs <;> omega
          have hcons : (@Fin.cons (4 + k) (fun _ => TangentSpace I x) (basis i)
              (fun l : Fin (4 + k) => basis (m l.succ))) q = basis (m q) := by
            conv_lhs => rw [← Fin.succ_pred q (Fin.ne_of_val_ne hq)]
            rw [Fin.cons_succ, Fin.succ_pred]
          rw [ite_eq_right (by rw [hcv]; omega), ite_eq_right (by rw [hcv]; omega),
            ite_eq_right (by rw [hcv]; omega), ite_eq_right (by rw [hcv]; omega),
            ite_eq_right (Fin.ne_of_val_ne h0), ite_eq_right (Fin.ne_of_val_ne h1),
            ite_eq_left (Fin.ext h2), hcons]
          congr 2
          simp only [hcv, Nat.add_sub_cancel_left, Fin.eta]
        · have hcv : ((sigmaCurvPos k q hq) (Fin.natAdd (4 + (k + 1)) p)).val = 3 := by
            rw [sigmaCurvPos_nat_val]; split_ifs <;> omega
          rw [ite_eq_right (by rw [hcv]; omega), ite_eq_right (by rw [hcv]; omega),
            ite_eq_right (by rw [hcv]; omega), ite_eq_left hcv,
            ite_eq_right (Fin.ne_of_val_ne h0), ite_eq_right (Fin.ne_of_val_ne h1),
            ite_eq_right (Fin.ne_of_val_ne h2)]
  rw [hL, hR]

def tf0 (k : ℕ) :
    Fin (((4 + (k + 1)) + (4 + 0)) + 2 * 0) → Fin ((4 + (k + 1)) + 2 * (2 + 0)) := fun a =>
  if a.val = 0 then ⟨2, by omega⟩
  else if h : a.val ≤ k + 4 then ⟨4 + a.val, by omega⟩
  else if a.val = k + 5 then ⟨0, by omega⟩
  else if a.val = k + 6 then ⟨4, by omega⟩
  else if a.val = k + 7 then ⟨1, by omega⟩
  else ⟨3, by omega⟩

def sigmaCurv0 (k : ℕ) :
    Fin (((4 + (k + 1)) + (4 + 0)) + 2 * 0) ≃ Fin ((4 + (k + 1)) + 2 * (2 + 0)) :=
  Equiv.ofBijective (tf0 k) (by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨fun a b hab => ?_, by simp only [Fintype.card_fin]⟩
    apply Fin.ext
    simp only [tf0] at hab
    split_ifs at hab <;> (try simp only [Fin.mk.injEq] at hab) <;> omega)

theorem sigmaCurv0_cast_val (k : ℕ) (p : Fin (4 + (k + 1))) :
    ((sigmaCurv0 k) (Fin.castAdd (4 + 0) p)).val
      = if p.val = 0 then 2 else 4 + p.val := by
  have hplt := p.isLt
  simp only [sigmaCurv0, Equiv.ofBijective_apply, tf0, Fin.val_castAdd]
  split_ifs <;> first | rfl | omega

theorem sigmaCurv0_nat_val (k : ℕ) (p : Fin (4 + 0)) :
    ((sigmaCurv0 k) (Fin.natAdd (4 + (k + 1)) p)).val
      = if p.val = 0 then 0 else if p.val = 1 then 4 else if p.val = 2 then 1 else 3 := by
  have hplt := p.isLt
  simp only [sigmaCurv0, Equiv.ofBijective_apply, tf0, Fin.val_natAdd]
  split_ifs <;> first | rfl | omega

omit [Module.Finite ℝ E] in
omit [I.Boundaryless] in
omit [SigmaCompactSpace M] in
theorem curvactStar0
    [Module.Finite ℝ E]
    {Idx : Type*} [Fintype Idx] [DecidableEq Idx]
    (S : SolutionOn (I := I) (M := M) D) (t : Real) (k : ℕ) {x : M}
    (basis : Module.Basis Idx Real (TangentSpace I x))
    (horth : ∀ i j : Idx,
      (S.family.metric t).inner x (basis i) (basis j) = if i = j then (1 : Real) else 0)
    (m : Fin (4 + (k + 1)) → Idx) :
    starBaseField (I := I) S t (k + 1) (k + 1) 0 0 (sigmaCurv0 k) x (fun p => basis (m p))
      = ∑ j : Idx, ∑ i : Idx,
          nablaKRm04Field (I := I) S t (k + 1) x
              (Function.update (@Fin.cons (4 + k) (fun _ => TangentSpace I x) (basis i)
                (fun l : Fin (4 + k) => basis (m l.succ))) 0 (basis j))
            * nablaKRm04Field (I := I) S t 0 x
              (vec4 (I := I) (basis i) (basis (m 0)) (basis i) (basis j)) := by
  rw [starBaseProd_eq (I := I) S t (k + 1) (k + 1) 0 basis horth (sigmaCurv0 k) m]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  have hL : (fun p => metricTraceInput (I := I) (basis i) (basis i)
        (metricTraceInput (I := I) (basis j) (basis j) (fun p => basis (m p)))
        ((sigmaCurv0 k) (Fin.castAdd (4 + 0) p)))
      = Function.update (@Fin.cons (4 + k) (fun _ => TangentSpace I x) (basis i)
          (fun l : Fin (4 + k) => basis (m l.succ))) 0 (basis j) := by
    funext p
    have hplt := p.isLt
    have hcons : ∀ r : Fin (4 + (k + 1)), r ≠ 0 →
        (@Fin.cons (4 + k) (fun _ => TangentSpace I x) (basis i)
          (fun l : Fin (4 + k) => basis (m l.succ))) r = basis (m r) := by
      intro r hr
      conv_lhs => rw [← Fin.succ_pred r hr]
      rw [Fin.cons_succ, Fin.succ_pred]
    rw [wRoute_val basis k i j m, Function.update_apply]
    rcases eq_or_ne p.val 0 with h0 | h0
    · have hcv : ((sigmaCurv0 k) (Fin.castAdd (4 + 0) p)).val = 2 := by
        rw [sigmaCurv0_cast_val]; split_ifs ; omega
      rw [ite_eq_right (by rw [hcv]; omega), ite_eq_right (by rw [hcv]; omega), ite_eq_left hcv,
        ite_eq_left (Fin.ext h0)]
    · have hcv : ((sigmaCurv0 k) (Fin.castAdd (4 + 0) p)).val = 4 + p.val := by
        rw [sigmaCurv0_cast_val]; split_ifs <;> omega
      rw [ite_eq_right (by rw [hcv]; omega), ite_eq_right (by rw [hcv]; omega),
        ite_eq_right (by rw [hcv]; omega), ite_eq_right (by rw [hcv]; omega),
        ite_eq_right (Fin.ne_of_val_ne h0), hcons p (Fin.ne_of_val_ne h0)]
      congr 2
      simp only [hcv, Nat.add_sub_cancel_left, Fin.eta]
  have hR : (fun p => metricTraceInput (I := I) (basis i) (basis i)
        (metricTraceInput (I := I) (basis j) (basis j) (fun p => basis (m p)))
        ((sigmaCurv0 k) (Fin.natAdd (4 + (k + 1)) p)))
      = vec4 (I := I) (basis i) (basis (m 0)) (basis i) (basis j) := by
    funext p
    have hplt := p.isLt
    rw [wRoute_val basis k i j m, vec4]
    rcases eq_or_ne p.val 0 with h0 | h0
    · have hcv : ((sigmaCurv0 k) (Fin.natAdd (4 + (k + 1)) p)).val = 0 := by
        rw [sigmaCurv0_nat_val]; split_ifs ; omega
      rw [ite_eq_left hcv, ite_eq_left (Fin.ext h0)]
    · rcases eq_or_ne p.val 1 with h1 | h1
      · have hcv : ((sigmaCurv0 k) (Fin.natAdd (4 + (k + 1)) p)).val = 4 := by
          rw [sigmaCurv0_nat_val]; split_ifs <;> omega
        rw [ite_eq_right (by rw [hcv]; omega), ite_eq_right (by rw [hcv]; omega),
          ite_eq_right (by rw [hcv]; omega), ite_eq_right (by rw [hcv]; omega),
          ite_eq_right (Fin.ne_of_val_ne h0), ite_eq_left (Fin.ext h1)]
        congr 2
        simp only [hcv]; rfl
      · rcases eq_or_ne p.val 2 with h2 | h2
        · have hcv : ((sigmaCurv0 k) (Fin.natAdd (4 + (k + 1)) p)).val = 1 := by
            rw [sigmaCurv0_nat_val]; split_ifs <;> omega
          rw [ite_eq_right (by rw [hcv]; omega), ite_eq_left hcv,
            ite_eq_right (Fin.ne_of_val_ne h0), ite_eq_right (Fin.ne_of_val_ne h1), ite_eq_left (Fin.ext h2)]
        · have hcv : ((sigmaCurv0 k) (Fin.natAdd (4 + (k + 1)) p)).val = 3 := by
            rw [sigmaCurv0_nat_val]; split_ifs <;> omega
          rw [ite_eq_right (by rw [hcv]; omega), ite_eq_right (by rw [hcv]; omega),
            ite_eq_right (by rw [hcv]; omega), ite_eq_left hcv,
            ite_eq_right (Fin.ne_of_val_ne h0), ite_eq_right (Fin.ne_of_val_ne h1),
            ite_eq_right (Fin.ne_of_val_ne h2)]
  rw [hL, hR]

def tfDiffA (k : ℕ) (q : Fin (4 + k)) :
    Fin (((4 + 1) + (4 + k)) + 2 * 0) →
      Fin ((4 + (k + 1)) + 2 * (2 + 0)) :=
  fun a =>
    if a.val = 0 then
      ⟨0, by omega⟩
    else if a.val = 1 then
      ⟨1, by omega⟩
    else if a.val = 2 then
      ⟨4, by omega⟩
    else if a.val = 3 then
      ⟨5 + q.val, by omega⟩
    else if a.val = 4 then
      ⟨2, by omega⟩
    else if a.val = 5 + q.val then
      ⟨3, by omega⟩
    else
      ⟨a.val, by omega⟩

def sigmaDiffA (k : ℕ) (q : Fin (4 + k)) :
    Fin (((4 + 1) + (4 + k)) + 2 * 0) ≃
      Fin ((4 + (k + 1)) + 2 * (2 + 0)) :=
  Equiv.ofBijective (tfDiffA k q) (by
    let inv : Fin ((4 + (k + 1)) + 2 * (2 + 0)) →
        Fin (((4 + 1) + (4 + k)) + 2 * 0) := fun a =>
      if a.val = 0 then ⟨0, by omega⟩
      else if a.val = 1 then ⟨1, by omega⟩
      else if a.val = 2 then ⟨4, by omega⟩
      else if a.val = 3 then ⟨5 + q.val, by have := q.isLt; omega⟩
      else if a.val = 4 then ⟨2, by omega⟩
      else if a.val = 5 + q.val then ⟨3, by omega⟩
      else ⟨a.val, by omega⟩
    apply fin_bijective_of_leftInverse (tfDiffA k q) inv
    · intro a
      have hq0 : 5 + q.val ≠ 0 := by omega
      have hq1 : 5 + q.val ≠ 1 := by omega
      have hq2 : 5 + q.val ≠ 2 := by omega
      have hq3 : 5 + q.val ≠ 3 := by omega
      have hq4 : 5 + q.val ≠ 4 := by omega
      apply Fin.ext
      rcases eq_or_ne a.val 0 with h0 | h0
      · simp [tfDiffA, inv, *]
      rcases eq_or_ne a.val 1 with h1 | h1
      · simp [tfDiffA, inv, *]
      rcases eq_or_ne a.val 2 with h2 | h2
      · simp [tfDiffA, inv, *]
      rcases eq_or_ne a.val 3 with h3 | h3
      · simp [tfDiffA, inv, *]
      rcases eq_or_ne a.val 4 with h4 | h4
      · simp [tfDiffA, inv, *]
      rcases eq_or_ne a.val (5 + q.val) with hq | hq
      · simp [tfDiffA, inv, *]
      · simp [tfDiffA, inv, *]
    · omega)

theorem sigmaDiffA_cast_val (k : ℕ) (q : Fin (4 + k)) (p : Fin (4 + 1)) :
    ((sigmaDiffA k q) (Fin.castAdd (4 + k) p)).val =
      if p.val = 0 then 0
      else if p.val = 1 then 1
      else if p.val = 2 then 4
      else if p.val = 3 then 5 + q.val
      else 2 := by
  have hplt := p.isLt
  have hqlt := q.isLt
  simp only [sigmaDiffA, Equiv.ofBijective_apply, tfDiffA, Fin.val_castAdd]
  split_ifs <;> first | rfl | omega

theorem sigmaDiffA_nat_val (k : ℕ) (q : Fin (4 + k)) (p : Fin (4 + k)) :
    ((sigmaDiffA k q) (Fin.natAdd (4 + 1) p)).val =
      if p.val = q.val then 3 else 5 + p.val := by
  have hplt := p.isLt
  have hqlt := q.isLt
  simp only [sigmaDiffA, Equiv.ofBijective_apply, tfDiffA, Fin.val_natAdd]
  split_ifs <;> first | rfl | omega

omit [Module.Finite ℝ E] in
omit [I.Boundaryless] in
omit [SigmaCompactSpace M] in
theorem slotdiffStarA
    [Module.Finite ℝ E]
    {Idx : Type*} [Fintype Idx] [DecidableEq Idx]
    (S : SolutionOn (I := I) (M := M) D) (t : Real) (k : ℕ) (q : Fin (4 + k))
    {x : M} (basis : Module.Basis Idx Real (TangentSpace I x))
    (horth : ∀ i j : Idx, (S.family.metric t).inner x (basis i) (basis j) =
      if i = j then (1 : Real) else 0)
    (m : Fin (4 + (k + 1)) → Idx) :
    starBaseField (I := I) S t (k + 1) 1 k 0 (sigmaDiffA k q) x
        (fun p => basis (m p)) =
      ∑ e : Idx, ∑ i : Idx,
        nablaKRm04Field (I := I) S t 1 x
          (vec5 (I := I) (basis i) (basis i) (basis (m 0)) (basis (m q.succ)) (basis e)) *
        nablaKRm04Field (I := I) S t k x
          (Function.update (fun p : Fin (4 + k) => basis (m p.succ)) q (basis e)) := by
  rw [starBaseProd_eq (I := I) S t (k + 1) 1 k basis horth (sigmaDiffA k q) m]
  refine Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun i _ => ?_
  have hL :
      (fun p => metricTraceInput (I := I) (basis i) (basis i)
        (metricTraceInput (I := I) (basis e) (basis e) (fun p => basis (m p)))
        ((sigmaDiffA k q) (Fin.castAdd (4 + k) p)))
        = vec5 (I := I) (basis i) (basis i) (basis (m 0)) (basis (m q.succ)) (basis e) := by
    funext p
    rw [wRoute_val basis k i e m, vec5]
    rcases eq_or_ne p.val 0 with h0 | h0
    · have hcv : ((sigmaDiffA k q) (Fin.castAdd (4 + k) p)).val = 0 := by
        rw [sigmaDiffA_cast_val]; split_ifs ; omega
      rw [ite_eq_left hcv, ite_eq_left (Fin.ext h0)]
    · rcases eq_or_ne p.val 1 with h1 | h1
      · have hcv : ((sigmaDiffA k q) (Fin.castAdd (4 + k) p)).val = 1 := by
          rw [sigmaDiffA_cast_val]; split_ifs <;> omega
        rw [ite_eq_right (by rw [hcv]; omega), ite_eq_left hcv,
          ite_eq_right (Fin.ne_of_val_ne h0), ite_eq_left (Fin.ext h1)]
      · rcases eq_or_ne p.val 2 with h2 | h2
        · have hcv : ((sigmaDiffA k q) (Fin.castAdd (4 + k) p)).val = 4 := by
            rw [sigmaDiffA_cast_val]; split_ifs <;> omega
          rw [ite_eq_right (by rw [hcv]; omega), ite_eq_right (by rw [hcv]; omega),
            ite_eq_right (by rw [hcv]; omega), ite_eq_right (by rw [hcv]; omega),
            ite_eq_right (Fin.ne_of_val_ne h0), ite_eq_right (Fin.ne_of_val_ne h1), ite_eq_left (Fin.ext h2)]
          congr 2
          have hidx :
              ((sigmaDiffA k q) (Fin.castAdd (4 + k) p)).val - 4 =
                (0 : Fin (4 + (k + 1))).val := by
            rw [hcv]
            norm_num
          exact Fin.ext hidx
        · rcases eq_or_ne p.val 3 with h3 | h3
          · have hcv : ((sigmaDiffA k q) (Fin.castAdd (4 + k) p)).val = 5 + q.val := by
              rw [sigmaDiffA_cast_val]; split_ifs <;> omega
            rw [ite_eq_right (by rw [hcv]; omega), ite_eq_right (by rw [hcv]; omega),
              ite_eq_right (by rw [hcv]; omega), ite_eq_right (by rw [hcv]; omega),
              ite_eq_right (Fin.ne_of_val_ne h0), ite_eq_right (Fin.ne_of_val_ne h1),
              ite_eq_right (Fin.ne_of_val_ne h2), ite_eq_left (Fin.ext h3)]
            congr 2
            have hidx :
                ((sigmaDiffA k q) (Fin.castAdd (4 + k) p)).val - 4 = q.succ.val := by
              rw [hcv, Fin.val_succ]
              omega
            exact Fin.ext hidx
          · have hcv : ((sigmaDiffA k q) (Fin.castAdd (4 + k) p)).val = 2 := by
              rw [sigmaDiffA_cast_val]; split_ifs <;> omega
            rw [ite_eq_right (by rw [hcv]; omega), ite_eq_right (by rw [hcv]; omega), ite_eq_left hcv,
              ite_eq_right (Fin.ne_of_val_ne h0), ite_eq_right (Fin.ne_of_val_ne h1),
              ite_eq_right (Fin.ne_of_val_ne h2), ite_eq_right (Fin.ne_of_val_ne h3)]
  have hR :
      (fun p => metricTraceInput (I := I) (basis i) (basis i)
        (metricTraceInput (I := I) (basis e) (basis e) (fun p => basis (m p)))
        ((sigmaDiffA k q) (Fin.natAdd (4 + 1) p)))
        = Function.update (fun p : Fin (4 + k) => basis (m p.succ)) q (basis e) := by
    funext p
    rw [wRoute_val basis k i e m, Function.update_apply]
    rcases eq_or_ne p.val q.val with hp | hp
    · have hpq : p = q := Fin.ext hp
      have hcv : ((sigmaDiffA k q) (Fin.natAdd 5 p)).val = 3 := by
        rw [sigmaDiffA_nat_val]; split_ifs ; omega
      rw [ite_eq_right (by rw [hcv]; omega), ite_eq_right (by rw [hcv]; omega),
        ite_eq_right (by rw [hcv]; omega), ite_eq_left hcv, ite_eq_left hpq]
    · have hpq : p ≠ q := by
        intro h
        exact hp (by simp [h])
      have hcv : ((sigmaDiffA k q) (Fin.natAdd 5 p)).val = 5 + p.val := by
        rw [sigmaDiffA_nat_val]; split_ifs <;> omega
      rw [ite_eq_right (by rw [hcv]; omega), ite_eq_right (by rw [hcv]; omega),
        ite_eq_right (by rw [hcv]; omega), ite_eq_right (by rw [hcv]; omega), ite_eq_right hpq]
      congr 2
      have hidx :
          ((sigmaDiffA k q) (Fin.natAdd (4 + 1) p)).val - 4 = p.succ.val := by
        change ((sigmaDiffA k q) (Fin.natAdd 5 p)).val - 4 = p.succ.val
        rw [hcv, Fin.val_succ]
        omega
      exact Fin.ext hidx
  rw [hL, hR]

def tfDiffB (k : ℕ) (q : Fin (4 + k)) :
    Fin (((4 + 0) + (4 + (k + 1))) + 2 * 0) →
      Fin ((4 + (k + 1)) + 2 * (2 + 0)) :=
  fun a =>
    if a.val = 0 then
      ⟨0, by omega⟩
    else if a.val = 1 then
      ⟨4, by omega⟩
    else if a.val = 2 then
      ⟨5 + q.val, by omega⟩
    else if a.val = 3 then
      ⟨2, by omega⟩
    else if a.val = 4 then
      ⟨1, by omega⟩
    else if a.val = 5 + q.val then
      ⟨3, by omega⟩
    else
      ⟨a.val, by omega⟩

def sigmaDiffB (k : ℕ) (q : Fin (4 + k)) :
    Fin (((4 + 0) + (4 + (k + 1))) + 2 * 0) ≃
      Fin ((4 + (k + 1)) + 2 * (2 + 0)) :=
  Equiv.ofBijective (tfDiffB k q) (by
    let inv : Fin ((4 + (k + 1)) + 2 * (2 + 0)) →
        Fin (((4 + 0) + (4 + (k + 1))) + 2 * 0) := fun a =>
      if a.val = 0 then ⟨0, by omega⟩
      else if a.val = 1 then ⟨4, by omega⟩
      else if a.val = 2 then ⟨3, by omega⟩
      else if a.val = 3 then ⟨5 + q.val, by have := q.isLt; omega⟩
      else if a.val = 4 then ⟨1, by omega⟩
      else if a.val = 5 + q.val then ⟨2, by omega⟩
      else ⟨a.val, by omega⟩
    apply fin_bijective_of_leftInverse (tfDiffB k q) inv
    · intro a
      have hq0 : 5 + q.val ≠ 0 := by omega
      have hq1 : 5 + q.val ≠ 1 := by omega
      have hq2 : 5 + q.val ≠ 2 := by omega
      have hq3 : 5 + q.val ≠ 3 := by omega
      have hq4 : 5 + q.val ≠ 4 := by omega
      apply Fin.ext
      rcases eq_or_ne a.val 0 with h0 | h0
      · simp [tfDiffB, inv, *]
      rcases eq_or_ne a.val 1 with h1 | h1
      · simp [tfDiffB, inv, *]
      rcases eq_or_ne a.val 2 with h2 | h2
      · simp [tfDiffB, inv, *]
      rcases eq_or_ne a.val 3 with h3 | h3
      · simp [tfDiffB, inv, *]
      rcases eq_or_ne a.val 4 with h4 | h4
      · simp [tfDiffB, inv, *]
      rcases eq_or_ne a.val (5 + q.val) with hq | hq
      · simp [tfDiffB, inv, *]
      · simp [tfDiffB, inv, *]
    · omega)

theorem sigmaDiffB_cast_val (k : ℕ) (q : Fin (4 + k)) (p : Fin (4 + 0)) :
    ((sigmaDiffB k q) (Fin.castAdd (4 + (k + 1)) p)).val =
      if p.val = 0 then 0
      else if p.val = 1 then 4
      else if p.val = 2 then 5 + q.val
      else 2 := by
  have hplt := p.isLt
  have hqlt := q.isLt
  simp only [sigmaDiffB, Equiv.ofBijective_apply, tfDiffB, Fin.val_castAdd]
  split_ifs <;> first | rfl | omega

theorem sigmaDiffB_nat_val (k : ℕ) (q : Fin (4 + k)) (p : Fin (4 + (k + 1))) :
    ((sigmaDiffB k q) (Fin.natAdd (4 + 0) p)).val =
      if p.val = 0 then 1
      else if p.val = q.val + 1 then 3
      else 4 + p.val := by
  have hplt := p.isLt
  have hqlt := q.isLt
  simp only [sigmaDiffB, Equiv.ofBijective_apply, tfDiffB, Fin.val_natAdd]
  split_ifs <;> first | rfl | omega

omit [Module.Finite ℝ E] in
omit [I.Boundaryless] in
omit [SigmaCompactSpace M] in
theorem slotdiffStarB
    [Module.Finite ℝ E]
    {Idx : Type*} [Fintype Idx] [DecidableEq Idx]
    (S : SolutionOn (I := I) (M := M) D) (t : Real) (k : ℕ) (q : Fin (4 + k))
    {x : M} (basis : Module.Basis Idx Real (TangentSpace I x))
    (horth : ∀ i j : Idx, (S.family.metric t).inner x (basis i) (basis j) =
      if i = j then (1 : Real) else 0)
    (m : Fin (4 + (k + 1)) → Idx) :
    starBaseField (I := I) S t (k + 1) 0 (k + 1) 0 (sigmaDiffB k q) x
        (fun p => basis (m p)) =
      ∑ e : Idx, ∑ i : Idx,
        nablaKRm04Field (I := I) S t 0 x
          (vec4 (I := I) (basis i) (basis (m 0)) (basis (m q.succ)) (basis e)) *
        nablaKRm04Field (I := I) S t (k + 1) x
          (Fin.cons (basis i)
            (Function.update (fun p : Fin (4 + k) => basis (m p.succ)) q (basis e))) := by
  rw [starBaseProd_eq (I := I) S t (k + 1) 0 (k + 1) basis horth (sigmaDiffB k q) m]
  refine Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun i _ => ?_
  have hL :
      (fun p => metricTraceInput (I := I) (basis i) (basis i)
        (metricTraceInput (I := I) (basis e) (basis e) (fun p => basis (m p)))
        ((sigmaDiffB k q) (Fin.castAdd (4 + (k + 1)) p)))
        = vec4 (I := I) (basis i) (basis (m 0)) (basis (m q.succ)) (basis e) := by
    funext p
    rw [wRoute_val basis k i e m, vec4]
    rcases eq_or_ne p.val 0 with h0 | h0
    · have hcv : ((sigmaDiffB k q) (Fin.castAdd (4 + (k + 1)) p)).val = 0 := by
        rw [sigmaDiffB_cast_val]; split_ifs ; omega
      rw [ite_eq_left hcv, ite_eq_left (Fin.ext h0)]
    · rcases eq_or_ne p.val 1 with h1 | h1
      · have hcv : ((sigmaDiffB k q) (Fin.castAdd (4 + (k + 1)) p)).val = 4 := by
          rw [sigmaDiffB_cast_val]; split_ifs <;> omega
        rw [ite_eq_right (by rw [hcv]; omega), ite_eq_right (by rw [hcv]; omega),
          ite_eq_right (by rw [hcv]; omega), ite_eq_right (by rw [hcv]; omega),
          ite_eq_right (Fin.ne_of_val_ne h0), ite_eq_left (Fin.ext h1)]
        congr 2
        have hidx :
            ((sigmaDiffB k q) (Fin.castAdd (4 + (k + 1)) p)).val - 4 =
              (0 : Fin (4 + (k + 1))).val := by
          rw [hcv]
          norm_num
        exact Fin.ext hidx
      · rcases eq_or_ne p.val 2 with h2 | h2
        · have hcv : ((sigmaDiffB k q) (Fin.castAdd (4 + (k + 1)) p)).val = 5 + q.val := by
            rw [sigmaDiffB_cast_val]; split_ifs <;> omega
          rw [ite_eq_right (by rw [hcv]; omega), ite_eq_right (by rw [hcv]; omega),
            ite_eq_right (by rw [hcv]; omega), ite_eq_right (by rw [hcv]; omega),
            ite_eq_right (Fin.ne_of_val_ne h0), ite_eq_right (Fin.ne_of_val_ne h1), ite_eq_left (Fin.ext h2)]
          congr 2
          have hidx :
              ((sigmaDiffB k q) (Fin.castAdd (4 + (k + 1)) p)).val - 4 = q.succ.val := by
            rw [hcv, Fin.val_succ]
            omega
          exact Fin.ext hidx
        · have hcv : ((sigmaDiffB k q) (Fin.castAdd (4 + (k + 1)) p)).val = 2 := by
            rw [sigmaDiffB_cast_val]; split_ifs <;> omega
          rw [ite_eq_right (by rw [hcv]; omega), ite_eq_right (by rw [hcv]; omega), ite_eq_left hcv,
            ite_eq_right (Fin.ne_of_val_ne h0), ite_eq_right (Fin.ne_of_val_ne h1),
            ite_eq_right (Fin.ne_of_val_ne h2)]
  have hR :
      (fun p => metricTraceInput (I := I) (basis i) (basis i)
        (metricTraceInput (I := I) (basis e) (basis e) (fun p => basis (m p)))
        ((sigmaDiffB k q) (Fin.natAdd (4 + 0) p)))
        = Fin.cons (basis i)
            (Function.update (fun p : Fin (4 + k) => basis (m p.succ)) q (basis e)) := by
    funext p
    rw [wRoute_val basis k i e m]
    rcases eq_or_ne p.val 0 with h0 | h0
    · have hp0 : p = 0 := Fin.ext h0
      have hcv : ((sigmaDiffB k q) (Fin.natAdd 4 p)).val = 1 := by
        rw [sigmaDiffB_nat_val]; split_ifs ; omega
      rw [ite_eq_right (by rw [hcv]; omega), ite_eq_left hcv, hp0]
      simp
    · rcases eq_or_ne p.val (q.val + 1) with hq | hq
      · have hpq : p = q.succ := by
          ext
          simpa [Fin.val_succ] using hq
        have hcv : ((sigmaDiffB k q) (Fin.natAdd 4 p)).val = 3 := by
          rw [sigmaDiffB_nat_val]; split_ifs <;> omega
        rw [ite_eq_right (by rw [hcv]; omega), ite_eq_right (by rw [hcv]; omega),
          ite_eq_right (by rw [hcv]; omega), ite_eq_left hcv, hpq]
        simp
      · have hp0 : p ≠ 0 := by
          intro hp
          exact h0 (by simp [hp])
        have hpred : p.pred hp0 ≠ q := by
          intro h
          apply hq
          calc
            p.val = (p.pred hp0).succ.val := by rw [Fin.succ_pred]
            _ = q.val + 1 := by simp [h, Fin.val_succ]
        have hcv : ((sigmaDiffB k q) (Fin.natAdd 4 p)).val = 4 + p.val := by
          rw [sigmaDiffB_nat_val]; split_ifs <;> omega
        have hrhs :
            (@Fin.cons (4 + k) (fun _ => TangentSpace I x) (basis i)
                (Function.update (fun p : Fin (4 + k) => basis (m p.succ)) q (basis e))) p =
              basis (m p) := by
          conv_lhs => rw [← Fin.succ_pred p hp0]
          rw [Fin.cons_succ, Function.update_apply, ite_eq_right hpred, Fin.succ_pred]
        rw [ite_eq_right (by rw [hcv]; omega), ite_eq_right (by rw [hcv]; omega),
          ite_eq_right (by rw [hcv]; omega), ite_eq_right (by rw [hcv]; omega), hrhs]
        congr 2
        have hidx :
            ((sigmaDiffB k q) (Fin.natAdd (4 + 0) p)).val - 4 = p.val := by
          change ((sigmaDiffB k q) (Fin.natAdd 4 p)).val - 4 = p.val
          rw [hcv]
          omega
        exact Fin.ext hidx
  rw [hL, hR]

def tfRic1 (k : ℕ) (q : Fin (4 + k)) :
    Fin (((4 + 1) + (4 + k)) + 2 * 0) →
      Fin ((4 + (k + 1)) + 2 * (2 + 0)) :=
  fun a =>
    if a.val = 0 then ⟨4, by omega⟩
    else if a.val = 1 then ⟨0, by omega⟩
    else if a.val = 2 then ⟨5 + q.val, by omega⟩
    else if a.val = 3 then ⟨2, by omega⟩
    else if a.val = 4 then ⟨1, by omega⟩
    else if a.val = 5 + q.val then ⟨3, by omega⟩
    else ⟨a.val, by omega⟩

def sigmaRic1 (k : ℕ) (q : Fin (4 + k)) :
    Fin (((4 + 1) + (4 + k)) + 2 * 0) ≃
      Fin ((4 + (k + 1)) + 2 * (2 + 0)) :=
  Equiv.ofBijective (tfRic1 k q) (by
    let inv : Fin ((4 + (k + 1)) + 2 * (2 + 0)) →
        Fin (((4 + 1) + (4 + k)) + 2 * 0) := fun a =>
      if a.val = 0 then ⟨1, by omega⟩
      else if a.val = 1 then ⟨4, by omega⟩
      else if a.val = 2 then ⟨3, by omega⟩
      else if a.val = 3 then ⟨5 + q.val, by have := q.isLt; omega⟩
      else if a.val = 4 then ⟨0, by omega⟩
      else if a.val = 5 + q.val then ⟨2, by omega⟩
      else ⟨a.val, by omega⟩
    apply fin_bijective_of_leftInverse (tfRic1 k q) inv
    · intro a
      have hq0 : 5 + q.val ≠ 0 := by omega
      have hq1 : 5 + q.val ≠ 1 := by omega
      have hq2 : 5 + q.val ≠ 2 := by omega
      have hq3 : 5 + q.val ≠ 3 := by omega
      have hq4 : 5 + q.val ≠ 4 := by omega
      apply Fin.ext
      rcases eq_or_ne a.val 0 with h0 | h0
      · simp [tfRic1, inv, *]
      rcases eq_or_ne a.val 1 with h1 | h1
      · simp [tfRic1, inv, *]
      rcases eq_or_ne a.val 2 with h2 | h2
      · simp [tfRic1, inv, *]
      rcases eq_or_ne a.val 3 with h3 | h3
      · simp [tfRic1, inv, *]
      rcases eq_or_ne a.val 4 with h4 | h4
      · simp [tfRic1, inv, *]
      rcases eq_or_ne a.val (5 + q.val) with hq | hq
      · simp [tfRic1, inv, *]
      · simp [tfRic1, inv, *]
    · omega)

theorem sigmaRic1_cast_val (k : ℕ) (q : Fin (4 + k)) (p : Fin (4 + 1)) :
    ((sigmaRic1 k q) (Fin.castAdd (4 + k) p)).val =
      if p.val = 0 then 4
      else if p.val = 1 then 0
      else if p.val = 2 then 5 + q.val
      else if p.val = 3 then 2
      else 1 := by
  have hplt := p.isLt
  have hqlt := q.isLt
  simp only [sigmaRic1, Equiv.ofBijective_apply, tfRic1, Fin.val_castAdd]
  split_ifs <;> first | rfl | omega

theorem sigmaRic1_nat_val (k : ℕ) (q : Fin (4 + k)) (p : Fin (4 + k)) :
    ((sigmaRic1 k q) (Fin.natAdd (4 + 1) p)).val =
      if p.val = q.val then 3 else 5 + p.val := by
  have hplt := p.isLt
  have hqlt := q.isLt
  simp only [sigmaRic1, Equiv.ofBijective_apply, tfRic1, Fin.val_natAdd]
  split_ifs <;> first | rfl | omega

omit [Module.Finite ℝ E] in
omit [I.Boundaryless] in
omit [SigmaCompactSpace M] in
theorem slotRic1
    [Module.Finite ℝ E]
    {Idx : Type*} [Fintype Idx] [DecidableEq Idx]
    (S : SolutionOn (I := I) (M := M) D) (t : Real) (k : ℕ) (q : Fin (4 + k))
    {x : M} (basis : Module.Basis Idx Real (TangentSpace I x))
    (horth : ∀ i j : Idx, (S.family.metric t).inner x (basis i) (basis j) =
      if i = j then (1 : Real) else 0)
    (m : Fin (4 + (k + 1)) → Idx) :
    starBaseField (I := I) S t (k + 1) 1 k 0 (sigmaRic1 k q) x
        (fun p => basis (m p)) =
      ∑ e : Idx, ∑ i : Idx,
        nablaKRm04Field (I := I) S t 1 x
          (vec5 (I := I) (basis (m 0)) (basis i) (basis (m q.succ)) (basis e) (basis i)) *
        nablaKRm04Field (I := I) S t k x
          (Function.update (fun p : Fin (4 + k) => basis (m p.succ)) q (basis e)) := by
  rw [starBaseProd_eq (I := I) S t (k + 1) 1 k basis horth (sigmaRic1 k q) m]
  refine Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun i _ => ?_
  have hL :
      (fun p => metricTraceInput (I := I) (basis i) (basis i)
        (metricTraceInput (I := I) (basis e) (basis e) (fun p => basis (m p)))
        ((sigmaRic1 k q) (Fin.castAdd (4 + k) p)))
        = vec5 (I := I) (basis (m 0)) (basis i) (basis (m q.succ)) (basis e) (basis i) := by
    funext p
    rw [wRoute_val basis k i e m, vec5]
    rcases eq_or_ne p.val 0 with h0 | h0
    · have hcv : ((sigmaRic1 k q) (Fin.castAdd (4 + k) p)).val = 4 := by
        rw [sigmaRic1_cast_val]; split_ifs ; omega
      rw [ite_eq_right (by rw [hcv]; omega), ite_eq_right (by rw [hcv]; omega),
        ite_eq_right (by rw [hcv]; omega), ite_eq_right (by rw [hcv]; omega), ite_eq_left (Fin.ext h0)]
      congr 2
      have hidx :
          ((sigmaRic1 k q) (Fin.castAdd (4 + k) p)).val - 4 =
            (0 : Fin (4 + (k + 1))).val := by
        rw [hcv]; norm_num
      exact Fin.ext hidx
    · rcases eq_or_ne p.val 1 with h1 | h1
      · have hcv : ((sigmaRic1 k q) (Fin.castAdd (4 + k) p)).val = 0 := by
          rw [sigmaRic1_cast_val]; split_ifs <;> omega
        rw [ite_eq_left hcv, ite_eq_right (Fin.ne_of_val_ne h0), ite_eq_left (Fin.ext h1)]
      · rcases eq_or_ne p.val 2 with h2 | h2
        · have hcv : ((sigmaRic1 k q) (Fin.castAdd (4 + k) p)).val = 5 + q.val := by
            rw [sigmaRic1_cast_val]; split_ifs <;> omega
          rw [ite_eq_right (by rw [hcv]; omega), ite_eq_right (by rw [hcv]; omega),
            ite_eq_right (by rw [hcv]; omega), ite_eq_right (by rw [hcv]; omega),
            ite_eq_right (Fin.ne_of_val_ne h0), ite_eq_right (Fin.ne_of_val_ne h1), ite_eq_left (Fin.ext h2)]
          congr 2
          have hidx :
              ((sigmaRic1 k q) (Fin.castAdd (4 + k) p)).val - 4 = q.succ.val := by
            rw [hcv, Fin.val_succ]; omega
          exact Fin.ext hidx
        · rcases eq_or_ne p.val 3 with h3 | h3
          · have hcv : ((sigmaRic1 k q) (Fin.castAdd (4 + k) p)).val = 2 := by
              rw [sigmaRic1_cast_val]; split_ifs <;> omega
            rw [ite_eq_right (by rw [hcv]; omega), ite_eq_right (by rw [hcv]; omega), ite_eq_left hcv,
              ite_eq_right (Fin.ne_of_val_ne h0), ite_eq_right (Fin.ne_of_val_ne h1),
              ite_eq_right (Fin.ne_of_val_ne h2), ite_eq_left (Fin.ext h3)]
          · have hcv : ((sigmaRic1 k q) (Fin.castAdd (4 + k) p)).val = 1 := by
              rw [sigmaRic1_cast_val]; split_ifs <;> omega
            rw [ite_eq_right (by rw [hcv]; omega), ite_eq_left hcv,
              ite_eq_right (Fin.ne_of_val_ne h0), ite_eq_right (Fin.ne_of_val_ne h1),
              ite_eq_right (Fin.ne_of_val_ne h2), ite_eq_right (Fin.ne_of_val_ne h3)]
  have hR :
      (fun p => metricTraceInput (I := I) (basis i) (basis i)
        (metricTraceInput (I := I) (basis e) (basis e) (fun p => basis (m p)))
        ((sigmaRic1 k q) (Fin.natAdd (4 + 1) p)))
        = Function.update (fun p : Fin (4 + k) => basis (m p.succ)) q (basis e) := by
    funext p
    rw [wRoute_val basis k i e m, Function.update_apply]
    rcases eq_or_ne p.val q.val with hp | hp
    · have hpq : p = q := Fin.ext hp
      have hcv : ((sigmaRic1 k q) (Fin.natAdd 5 p)).val = 3 := by
        rw [sigmaRic1_nat_val]; split_ifs ; omega
      rw [ite_eq_right (by rw [hcv]; omega), ite_eq_right (by rw [hcv]; omega),
        ite_eq_right (by rw [hcv]; omega), ite_eq_left hcv, ite_eq_left hpq]
    · have hpq : p ≠ q := by
        intro h
        exact hp (by simp [h])
      have hcv : ((sigmaRic1 k q) (Fin.natAdd 5 p)).val = 5 + p.val := by
        rw [sigmaRic1_nat_val]; split_ifs <;> omega
      rw [ite_eq_right (by rw [hcv]; omega), ite_eq_right (by rw [hcv]; omega),
        ite_eq_right (by rw [hcv]; omega), ite_eq_right (by rw [hcv]; omega), ite_eq_right hpq]
      congr 2
      have hidx :
          ((sigmaRic1 k q) (Fin.natAdd (4 + 1) p)).val - 4 = p.succ.val := by
        change ((sigmaRic1 k q) (Fin.natAdd 5 p)).val - 4 = p.succ.val
        rw [hcv, Fin.val_succ]; omega
      exact Fin.ext hidx
  rw [hL, hR]

def tfRic2 (k : ℕ) (q : Fin (4 + k)) :
    Fin (((4 + 1) + (4 + k)) + 2 * 0) →
      Fin ((4 + (k + 1)) + 2 * (2 + 0)) :=
  fun a =>
    if a.val = 0 then ⟨5 + q.val, by omega⟩
    else if a.val = 1 then ⟨0, by omega⟩
    else if a.val = 2 then ⟨4, by omega⟩
    else if a.val = 3 then ⟨2, by omega⟩
    else if a.val = 4 then ⟨1, by omega⟩
    else if a.val = 5 + q.val then ⟨3, by omega⟩
    else ⟨a.val, by omega⟩

def sigmaRic2 (k : ℕ) (q : Fin (4 + k)) :
    Fin (((4 + 1) + (4 + k)) + 2 * 0) ≃
      Fin ((4 + (k + 1)) + 2 * (2 + 0)) :=
  Equiv.ofBijective (tfRic2 k q) (by
    let inv : Fin ((4 + (k + 1)) + 2 * (2 + 0)) →
        Fin (((4 + 1) + (4 + k)) + 2 * 0) := fun a =>
      if a.val = 0 then ⟨1, by omega⟩
      else if a.val = 1 then ⟨4, by omega⟩
      else if a.val = 2 then ⟨3, by omega⟩
      else if a.val = 3 then ⟨5 + q.val, by have := q.isLt; omega⟩
      else if a.val = 4 then ⟨2, by omega⟩
      else if a.val = 5 + q.val then ⟨0, by omega⟩
      else ⟨a.val, by omega⟩
    apply fin_bijective_of_leftInverse (tfRic2 k q) inv
    · intro a
      have hq0 : 5 + q.val ≠ 0 := by omega
      have hq1 : 5 + q.val ≠ 1 := by omega
      have hq2 : 5 + q.val ≠ 2 := by omega
      have hq3 : 5 + q.val ≠ 3 := by omega
      have hq4 : 5 + q.val ≠ 4 := by omega
      apply Fin.ext
      rcases eq_or_ne a.val 0 with h0 | h0
      · simp [tfRic2, inv, *]
      rcases eq_or_ne a.val 1 with h1 | h1
      · simp [tfRic2, inv, *]
      rcases eq_or_ne a.val 2 with h2 | h2
      · simp [tfRic2, inv, *]
      rcases eq_or_ne a.val 3 with h3 | h3
      · simp [tfRic2, inv, *]
      rcases eq_or_ne a.val 4 with h4 | h4
      · simp [tfRic2, inv, *]
      rcases eq_or_ne a.val (5 + q.val) with hq | hq
      · simp [tfRic2, inv, *]
      · simp [tfRic2, inv, *]
    · omega)

theorem sigmaRic2_cast_val (k : ℕ) (q : Fin (4 + k)) (p : Fin (4 + 1)) :
    ((sigmaRic2 k q) (Fin.castAdd (4 + k) p)).val =
      if p.val = 0 then 5 + q.val
      else if p.val = 1 then 0
      else if p.val = 2 then 4
      else if p.val = 3 then 2
      else 1 := by
  have hplt := p.isLt
  have hqlt := q.isLt
  simp only [sigmaRic2, Equiv.ofBijective_apply, tfRic2, Fin.val_castAdd]
  split_ifs <;> first | rfl | omega

theorem sigmaRic2_nat_val (k : ℕ) (q : Fin (4 + k)) (p : Fin (4 + k)) :
    ((sigmaRic2 k q) (Fin.natAdd (4 + 1) p)).val =
      if p.val = q.val then 3 else 5 + p.val := by
  have hplt := p.isLt
  have hqlt := q.isLt
  simp only [sigmaRic2, Equiv.ofBijective_apply, tfRic2, Fin.val_natAdd]
  split_ifs <;> first | rfl | omega

omit [Module.Finite ℝ E] in
omit [I.Boundaryless] in
omit [SigmaCompactSpace M] in
theorem slotRic2
    [Module.Finite ℝ E]
    {Idx : Type*} [Fintype Idx] [DecidableEq Idx]
    (S : SolutionOn (I := I) (M := M) D) (t : Real) (k : ℕ) (q : Fin (4 + k))
    {x : M} (basis : Module.Basis Idx Real (TangentSpace I x))
    (horth : ∀ i j : Idx, (S.family.metric t).inner x (basis i) (basis j) =
      if i = j then (1 : Real) else 0)
    (m : Fin (4 + (k + 1)) → Idx) :
    starBaseField (I := I) S t (k + 1) 1 k 0 (sigmaRic2 k q) x
        (fun p => basis (m p)) =
      ∑ e : Idx, ∑ i : Idx,
        nablaKRm04Field (I := I) S t 1 x
          (vec5 (I := I) (basis (m q.succ)) (basis i) (basis (m 0)) (basis e) (basis i)) *
        nablaKRm04Field (I := I) S t k x
          (Function.update (fun p : Fin (4 + k) => basis (m p.succ)) q (basis e)) := by
  rw [starBaseProd_eq (I := I) S t (k + 1) 1 k basis horth (sigmaRic2 k q) m]
  refine Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun i _ => ?_
  have hL :
      (fun p => metricTraceInput (I := I) (basis i) (basis i)
        (metricTraceInput (I := I) (basis e) (basis e) (fun p => basis (m p)))
        ((sigmaRic2 k q) (Fin.castAdd (4 + k) p)))
        = vec5 (I := I) (basis (m q.succ)) (basis i) (basis (m 0)) (basis e) (basis i) := by
    funext p
    rw [wRoute_val basis k i e m, vec5]
    rcases eq_or_ne p.val 0 with h0 | h0
    · have hcv : ((sigmaRic2 k q) (Fin.castAdd (4 + k) p)).val = 5 + q.val := by
        rw [sigmaRic2_cast_val]; split_ifs ; omega
      rw [ite_eq_right (by rw [hcv]; omega), ite_eq_right (by rw [hcv]; omega),
        ite_eq_right (by rw [hcv]; omega), ite_eq_right (by rw [hcv]; omega), ite_eq_left (Fin.ext h0)]
      congr 2
      have hidx :
          ((sigmaRic2 k q) (Fin.castAdd (4 + k) p)).val - 4 = q.succ.val := by
        rw [hcv, Fin.val_succ]; omega
      exact Fin.ext hidx
    · rcases eq_or_ne p.val 1 with h1 | h1
      · have hcv : ((sigmaRic2 k q) (Fin.castAdd (4 + k) p)).val = 0 := by
          rw [sigmaRic2_cast_val]; split_ifs <;> omega
        rw [ite_eq_left hcv, ite_eq_right (Fin.ne_of_val_ne h0), ite_eq_left (Fin.ext h1)]
      · rcases eq_or_ne p.val 2 with h2 | h2
        · have hcv : ((sigmaRic2 k q) (Fin.castAdd (4 + k) p)).val = 4 := by
            rw [sigmaRic2_cast_val]; split_ifs <;> omega
          rw [ite_eq_right (by rw [hcv]; omega), ite_eq_right (by rw [hcv]; omega),
            ite_eq_right (by rw [hcv]; omega), ite_eq_right (by rw [hcv]; omega),
            ite_eq_right (Fin.ne_of_val_ne h0), ite_eq_right (Fin.ne_of_val_ne h1), ite_eq_left (Fin.ext h2)]
          congr 2
          have hidx :
              ((sigmaRic2 k q) (Fin.castAdd (4 + k) p)).val - 4 =
                (0 : Fin (4 + (k + 1))).val := by
            rw [hcv]; norm_num
          exact Fin.ext hidx
        · rcases eq_or_ne p.val 3 with h3 | h3
          · have hcv : ((sigmaRic2 k q) (Fin.castAdd (4 + k) p)).val = 2 := by
              rw [sigmaRic2_cast_val]; split_ifs <;> omega
            rw [ite_eq_right (by rw [hcv]; omega), ite_eq_right (by rw [hcv]; omega), ite_eq_left hcv,
              ite_eq_right (Fin.ne_of_val_ne h0), ite_eq_right (Fin.ne_of_val_ne h1),
              ite_eq_right (Fin.ne_of_val_ne h2), ite_eq_left (Fin.ext h3)]
          · have hcv : ((sigmaRic2 k q) (Fin.castAdd (4 + k) p)).val = 1 := by
              rw [sigmaRic2_cast_val]; split_ifs <;> omega
            rw [ite_eq_right (by rw [hcv]; omega), ite_eq_left hcv,
              ite_eq_right (Fin.ne_of_val_ne h0), ite_eq_right (Fin.ne_of_val_ne h1),
              ite_eq_right (Fin.ne_of_val_ne h2), ite_eq_right (Fin.ne_of_val_ne h3)]
  have hR :
      (fun p => metricTraceInput (I := I) (basis i) (basis i)
        (metricTraceInput (I := I) (basis e) (basis e) (fun p => basis (m p)))
        ((sigmaRic2 k q) (Fin.natAdd (4 + 1) p)))
        = Function.update (fun p : Fin (4 + k) => basis (m p.succ)) q (basis e) := by
    funext p
    rw [wRoute_val basis k i e m, Function.update_apply]
    rcases eq_or_ne p.val q.val with hp | hp
    · have hpq : p = q := Fin.ext hp
      have hcv : ((sigmaRic2 k q) (Fin.natAdd 5 p)).val = 3 := by
        rw [sigmaRic2_nat_val]; split_ifs ; omega
      rw [ite_eq_right (by rw [hcv]; omega), ite_eq_right (by rw [hcv]; omega),
        ite_eq_right (by rw [hcv]; omega), ite_eq_left hcv, ite_eq_left hpq]
    · have hpq : p ≠ q := by
        intro h
        exact hp (by simp [h])
      have hcv : ((sigmaRic2 k q) (Fin.natAdd 5 p)).val = 5 + p.val := by
        rw [sigmaRic2_nat_val]; split_ifs <;> omega
      rw [ite_eq_right (by rw [hcv]; omega), ite_eq_right (by rw [hcv]; omega),
        ite_eq_right (by rw [hcv]; omega), ite_eq_right (by rw [hcv]; omega), ite_eq_right hpq]
      congr 2
      have hidx :
          ((sigmaRic2 k q) (Fin.natAdd (4 + 1) p)).val - 4 = p.succ.val := by
        change ((sigmaRic2 k q) (Fin.natAdd 5 p)).val - 4 = p.succ.val
        rw [hcv, Fin.val_succ]; omega
      exact Fin.ext hidx
  rw [hL, hR]

def tfRic3 (k : ℕ) (q : Fin (4 + k)) :
    Fin (((4 + 1) + (4 + k)) + 2 * 0) →
      Fin ((4 + (k + 1)) + 2 * (2 + 0)) :=
  fun a =>
    if a.val = 0 then ⟨2, by omega⟩
    else if a.val = 1 then ⟨0, by omega⟩
    else if a.val = 2 then ⟨4, by omega⟩
    else if a.val = 3 then ⟨5 + q.val, by omega⟩
    else if a.val = 4 then ⟨1, by omega⟩
    else if a.val = 5 + q.val then ⟨3, by omega⟩
    else ⟨a.val, by omega⟩

def sigmaRic3 (k : ℕ) (q : Fin (4 + k)) :
    Fin (((4 + 1) + (4 + k)) + 2 * 0) ≃
      Fin ((4 + (k + 1)) + 2 * (2 + 0)) :=
  Equiv.ofBijective (tfRic3 k q) (by
    let inv : Fin ((4 + (k + 1)) + 2 * (2 + 0)) →
        Fin (((4 + 1) + (4 + k)) + 2 * 0) := fun a =>
      if a.val = 0 then ⟨1, by omega⟩
      else if a.val = 1 then ⟨4, by omega⟩
      else if a.val = 2 then ⟨0, by omega⟩
      else if a.val = 3 then ⟨5 + q.val, by have := q.isLt; omega⟩
      else if a.val = 4 then ⟨2, by omega⟩
      else if a.val = 5 + q.val then ⟨3, by omega⟩
      else ⟨a.val, by omega⟩
    apply fin_bijective_of_leftInverse (tfRic3 k q) inv
    · intro a
      have hq0 : 5 + q.val ≠ 0 := by omega
      have hq1 : 5 + q.val ≠ 1 := by omega
      have hq2 : 5 + q.val ≠ 2 := by omega
      have hq3 : 5 + q.val ≠ 3 := by omega
      have hq4 : 5 + q.val ≠ 4 := by omega
      apply Fin.ext
      rcases eq_or_ne a.val 0 with h0 | h0
      · simp [tfRic3, inv, *]
      rcases eq_or_ne a.val 1 with h1 | h1
      · simp [tfRic3, inv, *]
      rcases eq_or_ne a.val 2 with h2 | h2
      · simp [tfRic3, inv, *]
      rcases eq_or_ne a.val 3 with h3 | h3
      · simp [tfRic3, inv, *]
      rcases eq_or_ne a.val 4 with h4 | h4
      · simp [tfRic3, inv, *]
      rcases eq_or_ne a.val (5 + q.val) with hq | hq
      · simp [tfRic3, inv, *]
      · simp [tfRic3, inv, *]
    · omega)

theorem sigmaRic3_cast_val (k : ℕ) (q : Fin (4 + k)) (p : Fin (4 + 1)) :
    ((sigmaRic3 k q) (Fin.castAdd (4 + k) p)).val =
      if p.val = 0 then 2
      else if p.val = 1 then 0
      else if p.val = 2 then 4
      else if p.val = 3 then 5 + q.val
      else 1 := by
  have hplt := p.isLt
  have hqlt := q.isLt
  simp only [sigmaRic3, Equiv.ofBijective_apply, tfRic3, Fin.val_castAdd]
  split_ifs <;> first | rfl | omega

theorem sigmaRic3_nat_val (k : ℕ) (q : Fin (4 + k)) (p : Fin (4 + k)) :
    ((sigmaRic3 k q) (Fin.natAdd (4 + 1) p)).val =
      if p.val = q.val then 3 else 5 + p.val := by
  have hplt := p.isLt
  have hqlt := q.isLt
  simp only [sigmaRic3, Equiv.ofBijective_apply, tfRic3, Fin.val_natAdd]
  split_ifs <;> first | rfl | omega

omit [Module.Finite ℝ E] in
omit [I.Boundaryless] in
omit [SigmaCompactSpace M] in
theorem slotRic3
    [Module.Finite ℝ E]
    {Idx : Type*} [Fintype Idx] [DecidableEq Idx]
    (S : SolutionOn (I := I) (M := M) D) (t : Real) (k : ℕ) (q : Fin (4 + k))
    {x : M} (basis : Module.Basis Idx Real (TangentSpace I x))
    (horth : ∀ i j : Idx, (S.family.metric t).inner x (basis i) (basis j) =
      if i = j then (1 : Real) else 0)
    (m : Fin (4 + (k + 1)) → Idx) :
    starBaseField (I := I) S t (k + 1) 1 k 0 (sigmaRic3 k q) x
        (fun p => basis (m p)) =
      ∑ e : Idx, ∑ i : Idx,
        nablaKRm04Field (I := I) S t 1 x
          (vec5 (I := I) (basis e) (basis i) (basis (m 0)) (basis (m q.succ)) (basis i)) *
        nablaKRm04Field (I := I) S t k x
          (Function.update (fun p : Fin (4 + k) => basis (m p.succ)) q (basis e)) := by
  rw [starBaseProd_eq (I := I) S t (k + 1) 1 k basis horth (sigmaRic3 k q) m]
  refine Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun i _ => ?_
  have hL :
      (fun p => metricTraceInput (I := I) (basis i) (basis i)
        (metricTraceInput (I := I) (basis e) (basis e) (fun p => basis (m p)))
        ((sigmaRic3 k q) (Fin.castAdd (4 + k) p)))
        = vec5 (I := I) (basis e) (basis i) (basis (m 0)) (basis (m q.succ)) (basis i) := by
    funext p
    rw [wRoute_val basis k i e m, vec5]
    rcases eq_or_ne p.val 0 with h0 | h0
    · have hcv : ((sigmaRic3 k q) (Fin.castAdd (4 + k) p)).val = 2 := by
        rw [sigmaRic3_cast_val]; split_ifs ; omega
      rw [ite_eq_right (by rw [hcv]; omega), ite_eq_right (by rw [hcv]; omega), ite_eq_left hcv,
        ite_eq_left (Fin.ext h0)]
    · rcases eq_or_ne p.val 1 with h1 | h1
      · have hcv : ((sigmaRic3 k q) (Fin.castAdd (4 + k) p)).val = 0 := by
          rw [sigmaRic3_cast_val]; split_ifs <;> omega
        rw [ite_eq_left hcv, ite_eq_right (Fin.ne_of_val_ne h0), ite_eq_left (Fin.ext h1)]
      · rcases eq_or_ne p.val 2 with h2 | h2
        · have hcv : ((sigmaRic3 k q) (Fin.castAdd (4 + k) p)).val = 4 := by
            rw [sigmaRic3_cast_val]; split_ifs <;> omega
          rw [ite_eq_right (by rw [hcv]; omega), ite_eq_right (by rw [hcv]; omega),
            ite_eq_right (by rw [hcv]; omega), ite_eq_right (by rw [hcv]; omega),
            ite_eq_right (Fin.ne_of_val_ne h0), ite_eq_right (Fin.ne_of_val_ne h1), ite_eq_left (Fin.ext h2)]
          congr 2
          have hidx :
              ((sigmaRic3 k q) (Fin.castAdd (4 + k) p)).val - 4 =
                (0 : Fin (4 + (k + 1))).val := by
            rw [hcv]; norm_num
          exact Fin.ext hidx
        · rcases eq_or_ne p.val 3 with h3 | h3
          · have hcv : ((sigmaRic3 k q) (Fin.castAdd (4 + k) p)).val = 5 + q.val := by
              rw [sigmaRic3_cast_val]; split_ifs <;> omega
            rw [ite_eq_right (by rw [hcv]; omega), ite_eq_right (by rw [hcv]; omega),
              ite_eq_right (by rw [hcv]; omega), ite_eq_right (by rw [hcv]; omega),
              ite_eq_right (Fin.ne_of_val_ne h0), ite_eq_right (Fin.ne_of_val_ne h1),
              ite_eq_right (Fin.ne_of_val_ne h2), ite_eq_left (Fin.ext h3)]
            congr 2
            have hidx :
                ((sigmaRic3 k q) (Fin.castAdd (4 + k) p)).val - 4 = q.succ.val := by
              rw [hcv, Fin.val_succ]; omega
            exact Fin.ext hidx
          · have hcv : ((sigmaRic3 k q) (Fin.castAdd (4 + k) p)).val = 1 := by
              rw [sigmaRic3_cast_val]; split_ifs <;> omega
            rw [ite_eq_right (by rw [hcv]; omega), ite_eq_left hcv,
              ite_eq_right (Fin.ne_of_val_ne h0), ite_eq_right (Fin.ne_of_val_ne h1),
              ite_eq_right (Fin.ne_of_val_ne h2), ite_eq_right (Fin.ne_of_val_ne h3)]
  have hR :
      (fun p => metricTraceInput (I := I) (basis i) (basis i)
        (metricTraceInput (I := I) (basis e) (basis e) (fun p => basis (m p)))
        ((sigmaRic3 k q) (Fin.natAdd (4 + 1) p)))
        = Function.update (fun p : Fin (4 + k) => basis (m p.succ)) q (basis e) := by
    funext p
    rw [wRoute_val basis k i e m, Function.update_apply]
    rcases eq_or_ne p.val q.val with hp | hp
    · have hpq : p = q := Fin.ext hp
      have hcv : ((sigmaRic3 k q) (Fin.natAdd 5 p)).val = 3 := by
        rw [sigmaRic3_nat_val]; split_ifs ; omega
      rw [ite_eq_right (by rw [hcv]; omega), ite_eq_right (by rw [hcv]; omega),
        ite_eq_right (by rw [hcv]; omega), ite_eq_left hcv, ite_eq_left hpq]
    · have hpq : p ≠ q := by
        intro h
        exact hp (by simp [h])
      have hcv : ((sigmaRic3 k q) (Fin.natAdd 5 p)).val = 5 + p.val := by
        rw [sigmaRic3_nat_val]; split_ifs <;> omega
      rw [ite_eq_right (by rw [hcv]; omega), ite_eq_right (by rw [hcv]; omega),
        ite_eq_right (by rw [hcv]; omega), ite_eq_right (by rw [hcv]; omega), ite_eq_right hpq]
      congr 2
      have hidx :
          ((sigmaRic3 k q) (Fin.natAdd (4 + 1) p)).val - 4 = p.succ.val := by
        change ((sigmaRic3 k q) (Fin.natAdd 5 p)).val - 4 = p.succ.val
        rw [hcv, Fin.val_succ]; omega
      exact Fin.ext hidx
  rw [hL, hR]

end DifferentialGeometry.PDE.RicciFlow
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Evolution/Curvature/Derivatives/StarSum/Routing.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Evolution/Curvature/Derivatives/StarSum/SpatialCommutator.lean ======
section

open DifferentialGeometry.Tensor.RSTensor
open DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.PDE.RicciFlow

open Bundle DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Tensor.Coordinates DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff BigOperators

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
variable [FiniteDimensional Real E]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H} [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [IsManifold I 1 M] [IsManifold I 2 M]
variable [CompleteSpace E] [SigmaCompactSpace M] [T2Space M]

variable {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}

omit [Module.Finite ℝ E] in
omit [I.Boundaryless] [IsManifold I 2 M] [CompleteSpace E]
    [SigmaCompactSpace M] [T2Space M] in
private theorem cotangentSharp_ortho_expand
    [Module.Finite ℝ E]
    {Idx : Type*} [Fintype Idx] [DecidableEq Idx]
    (g : SmoothRiemannianMetric I M) {x : M}
    (basis : Module.Basis Idx Real (TangentSpace I x))
    (horth : ∀ i j : Idx, g.inner x (basis i) (basis j) =
      if i = j then (1 : Real) else 0)
    (β : Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) 1 x) :
    cotangentSharp (I := I) g x β =
      ∑ e : Idx, (β (fun _ : Fin 1 => basis e)) • basis e := by
  classical
  have hinv := metricInverseInBasis_identity_of_orthonormal (I := I) g basis horth
  rw [cotangentSharp_eq_sum_inv (I := I) g x basis
    (identityInvMetric (Idx := Idx)) hinv β]
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 1
  rw [Finset.sum_eq_single i]
  · rw [identityInvMetric_apply_self, one_mul, cotangentToDual_apply]
  · intro j _ hj
    rw [identityInvMetric, diagonalInvMetric_eq_zero_of_ne (fun h => hj h.symm), zero_mul]
  · intro h
    exact absurd (Finset.mem_univ i) h

omit [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ M]
    [IsManifold I 2 M] [CompleteSpace E] [SigmaCompactSpace M] [T2Space M] in
private theorem tensor_zero_five_vec_five_sum_last_idx
    {Idx : Type*} [Fintype Idx] {x : M}
    (T : Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) 5 x)
    (A B C D : TangentSpace I x)
    (coef : Idx → Real) (vecs : Idx → TangentSpace I x) :
    T (vec5 (I := I) A B C D (∑ e : Idx, coef e • vecs e)) =
      ∑ e : Idx, coef e * T (vec5 (I := I) A B C D (vecs e)) := by
  classical
  have hupd : ∀ Z : TangentSpace I x,
      vec5 (I := I) A B C D Z =
        Function.update (vec5 (I := I) A B C D (0 : TangentSpace I x)) 4 Z := by
    intro Z
    funext i
    fin_cases i <;> simp [vec5, Function.update]
  rw [hupd]
  rw [show T (Function.update (vec5 (I := I) A B C D (0 : TangentSpace I x)) 4
        (∑ e : Idx, coef e • vecs e)) =
      T.toMultilinearMap (Function.update
        (vec5 (I := I) A B C D (0 : TangentSpace I x)) 4
        (∑ e : Idx, coef e • vecs e)) from rfl]
  rw [T.toMultilinearMap.map_update_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [show T.toMultilinearMap (Function.update
        (vec5 (I := I) A B C D (0 : TangentSpace I x)) 4 (coef e • vecs e)) =
      T (Function.update (vec5 (I := I) A B C D (0 : TangentSpace I x)) 4
        (coef e • vecs e)) from rfl]
  rw [T.map_update_smul, ← hupd]
  simp [smul_eq_mul]

omit [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ M]
    [IsManifold I 2 M] [CompleteSpace E] [SigmaCompactSpace M] [T2Space M] in
private theorem tensor04_vec4_sum_last_idx
    {Idx : Type*} [Fintype Idx] {x : M}
    (T : Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) 4 x)
    (A B C : TangentSpace I x)
    (coef : Idx → Real) (vecs : Idx → TangentSpace I x) :
    T (vec4 (I := I) A B C (∑ e : Idx, coef e • vecs e)) =
      ∑ e : Idx, coef e * T (vec4 (I := I) A B C (vecs e)) := by
  classical
  have hupd : ∀ Z : TangentSpace I x,
      vec4 (I := I) A B C Z =
        Function.update (vec4 (I := I) A B C (0 : TangentSpace I x)) 3 Z := by
    intro Z
    funext i
    fin_cases i <;> simp [vec4, Function.update]
  rw [hupd]
  rw [show T (Function.update (vec4 (I := I) A B C (0 : TangentSpace I x)) 3
        (∑ e : Idx, coef e • vecs e)) =
      T.toMultilinearMap (Function.update
        (vec4 (I := I) A B C (0 : TangentSpace I x)) 3
        (∑ e : Idx, coef e • vecs e)) from rfl]
  rw [T.toMultilinearMap.map_update_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [show T.toMultilinearMap (Function.update
        (vec4 (I := I) A B C (0 : TangentSpace I x)) 3 (coef e • vecs e)) =
      T (Function.update (vec4 (I := I) A B C (0 : TangentSpace I x)) 3
        (coef e • vecs e)) from rfl]
  rw [T.map_update_smul, ← hupd]
  simp [smul_eq_mul]

omit [Module.Finite ℝ E] in
omit [SigmaCompactSpace M] in
omit [I.Boundaryless] in
private theorem slotdiffBasisEq
    [Module.Finite ℝ E]
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D)
    (t : DifferentialGeometry.Geometry.Curvature.RealTimeInterval.RegularTime D)
    (k : ℕ) {x : M}
    {Idx : Type*} [Fintype Idx] [DecidableEq Idx]
    (basis : Module.Basis Idx Real (TangentSpace I x))
    (horth : ∀ i j : Idx,
      (S.base.metric (t : Real)).inner x (basis i) (basis j) =
        if i = j then (1 : Real) else 0)
    (a b c : Idx) (m : Fin (4 + k) → Idx) :
    nablaKRm04Field (I := I) S (t : Real) (k + 3) x
        (Fin.cons (basis a)
          (metricTraceInput (I := I) (basis b) (basis c)
            (fun i : Fin (4 + k) => basis (m i)))) -
      nablaKRm04Field (I := I) S (t : Real) (k + 3) x
        (Fin.cons (basis a)
          (metricTraceInput (I := I) (basis c) (basis b)
            (fun i : Fin (4 + k) => basis (m i)))) =
      -∑ q : Fin (4 + k),
        ((∑ e : Idx,
            nablaKRm04Field (I := I) S (t : Real) 1 x
              (vec5 (I := I) (basis a) (basis b) (basis c) (basis (m q)) (basis e)) *
            nablaKRm04Field (I := I) S (t : Real) k x
              (Function.update (fun i : Fin (4 + k) => basis (m i)) q (basis e))) +
          (∑ e : Idx,
            nablaKRm04Field (I := I) S (t : Real) 0 x
              (vec4 (I := I) (basis b) (basis c) (basis (m q)) (basis e)) *
            nablaKRm04Field (I := I) S (t : Real) (k + 1) x
              (Fin.cons (basis a)
                (Function.update (fun i : Fin (4 + k) => basis (m i)) q (basis e))))) := by
  classical
  obtain ⟨Xa, hXa, hXacov⟩ := TensorLieDeriv.exists_cov_zero_at_apply (I := I)
    (S.family.connection (t : Real)) x (basis a)
  obtain ⟨Vb, hVb, hVbcov⟩ := TensorLieDeriv.exists_cov_zero_at_apply (I := I)
    (S.family.connection (t : Real)) x (basis b)
  obtain ⟨Vc, hVc, hVccov⟩ := TensorLieDeriv.exists_cov_zero_at_apply (I := I)
    (S.family.connection (t : Real)) x (basis c)
  choose Vm hVm hVmcov using fun i : Fin (4 + k) =>
    TensorLieDeriv.exists_cov_zero_at_apply (I := I)
      (S.family.connection (t : Real)) x (basis (m i))
  have hraw := nablaK_antisym_eq_rm04_raise_leibniz (I := I) S t k x Xa Vb Vc Vm
    (hVbcov Xa) (hVccov Xa) (fun i => hVmcov i Xa)
  have hq : ∀ q : Fin (4 + k),
      nablaRm04Field (I := I) S (t : Real) x
          (vec5 (I := I) (Xa x) (Vb x) (Vc x) (Vm q x)
            (cotangentSharp (I := I) (S.base.metric (t : Real)) x
              (nablaKRmFrozenSlotField (I := I) S (t : Real) k q Vm x))) +
        S.base.rm04 (t : Real) x
          (vec4 (I := I) (Vb x) (Vc x) (Vm q x)
            (cotangentSharp (I := I) (S.base.metric (t : Real)) x
              (tensor0SCurry (I := I) (𝕜 := Real) (M := M) 1 x
                (nablaKRmNablaFrozenSlotField (I := I) S (t : Real) k q Vm x) (Xa x)))) =
        (∑ e : Idx,
            nablaKRm04Field (I := I) S (t : Real) 1 x
              (vec5 (I := I) (basis a) (basis b) (basis c) (basis (m q)) (basis e)) *
            nablaKRm04Field (I := I) S (t : Real) k x
              (Function.update (fun i : Fin (4 + k) => basis (m i)) q (basis e))) +
          (∑ e : Idx,
            nablaKRm04Field (I := I) S (t : Real) 0 x
              (vec4 (I := I) (basis b) (basis c) (basis (m q)) (basis e)) *
            nablaKRm04Field (I := I) S (t : Real) (k + 1) x
              (Fin.cons (basis a)
                (Function.update (fun i : Fin (4 + k) => basis (m i)) q (basis e)))) := by
    intro q
    have hsharpA := cotangentSharp_ortho_expand (I := I) (S.base.metric (t : Real))
      basis horth (nablaKRmFrozenSlotField (I := I) S (t : Real) k q Vm x)
    have hA :
        nablaRm04Field (I := I) S (t : Real) x
            (vec5 (I := I) (Xa x) (Vb x) (Vc x) (Vm q x)
              (cotangentSharp (I := I) (S.base.metric (t : Real)) x
                (nablaKRmFrozenSlotField (I := I) S (t : Real) k q Vm x))) =
          ∑ e : Idx,
            nablaKRm04Field (I := I) S (t : Real) 1 x
              (vec5 (I := I) (basis a) (basis b) (basis c) (basis (m q)) (basis e)) *
            nablaKRm04Field (I := I) S (t : Real) k x
              (Function.update (fun i : Fin (4 + k) => basis (m i)) q (basis e)) := by
      rw [hsharpA, tensor_zero_five_vec_five_sum_last_idx]
      refine Finset.sum_congr rfl fun e _ => ?_
      rw [nablaKRmFrozenSlotField_apply_vec (I := I) S (t : Real) k q Vm x (basis e)]
      rw [hXa, hVb, hVc, hVm q]
      have hslot :
          Function.update (fun i : Fin (4 + k) => Vm i x) q (basis e) =
            Function.update (fun i : Fin (4 + k) => basis (m i)) q (basis e) := by
        funext p
        by_cases hp : p = q
        · subst hp
          simp [Function.update]
        · simp [Function.update, hp, hVm p]
      rw [hslot]
      change
        nablaKRm04Field (I := I) S (t : Real) k x
            (Function.update (fun i : Fin (4 + k) => basis (m i)) q (basis e)) *
          nablaKRm04Field (I := I) S (t : Real) 1 x
            (vec5 (I := I) (basis a) (basis b) (basis c) (basis (m q)) (basis e)) =
        nablaKRm04Field (I := I) S (t : Real) 1 x
            (vec5 (I := I) (basis a) (basis b) (basis c) (basis (m q)) (basis e)) *
          nablaKRm04Field (I := I) S (t : Real) k x
            (Function.update (fun i : Fin (4 + k) => basis (m i)) q (basis e))
      ring
    have hsharpB := cotangentSharp_ortho_expand (I := I) (S.base.metric (t : Real))
      basis horth
      (tensor0SCurry (I := I) (𝕜 := Real) (M := M) 1 x
        (nablaKRmNablaFrozenSlotField (I := I) S (t : Real) k q Vm x) (Xa x))
    have hB :
        S.base.rm04 (t : Real) x
            (vec4 (I := I) (Vb x) (Vc x) (Vm q x)
              (cotangentSharp (I := I) (S.base.metric (t : Real)) x
                (tensor0SCurry (I := I) (𝕜 := Real) (M := M) 1 x
                  (nablaKRmNablaFrozenSlotField (I := I) S (t : Real) k q Vm x) (Xa x)))) =
          ∑ e : Idx,
            nablaKRm04Field (I := I) S (t : Real) 0 x
              (vec4 (I := I) (basis b) (basis c) (basis (m q)) (basis e)) *
            nablaKRm04Field (I := I) S (t : Real) (k + 1) x
              (Fin.cons (basis a)
                (Function.update (fun i : Fin (4 + k) => basis (m i)) q (basis e))) := by
      rw [hsharpB, tensor04_vec4_sum_last_idx]
      refine Finset.sum_congr rfl fun e _ => ?_
      rw [tensor0S_curry_apply_cons]
      have hvec :
          (Fin.cons (Xa x) (fun _ : Fin 1 => basis e) : Fin 2 → TangentSpace I x) =
            vec2 (I := I) (Xa x) (basis e) := by
        funext p
        fin_cases p <;> rfl
      rw [hvec, nablaKRmFrozenSlot_eval (I := I) S t k q Xa Vm x
        (fun i _ => hVmcov i Xa) (basis e)]
      rw [hVb, hVc, hVm q, hXa]
      have hslot :
          Function.update (fun i : Fin (4 + k) => Vm i x) q (basis e) =
            Function.update (fun i : Fin (4 + k) => basis (m i)) q (basis e) := by
        funext p
        by_cases hp : p = q
        · subst hp
          simp [Function.update]
        · simp [Function.update, hp, hVm p]
      rw [hslot]
      change
        nablaKRm04Field (I := I) S (t : Real) (k + 1) x
            (Fin.cons (basis a)
              (Function.update (fun i : Fin (4 + k) => basis (m i)) q (basis e))) *
          nablaKRm04Field (I := I) S (t : Real) 0 x
            (vec4 (I := I) (basis b) (basis c) (basis (m q)) (basis e)) =
        nablaKRm04Field (I := I) S (t : Real) 0 x
            (vec4 (I := I) (basis b) (basis c) (basis (m q)) (basis e)) *
          nablaKRm04Field (I := I) S (t : Real) (k + 1) x
            (Fin.cons (basis a)
              (Function.update (fun i : Fin (4 + k) => basis (m i)) q (basis e)))
      ring
    rw [hA, hB]
  calc
    nablaKRm04Field (I := I) S (t : Real) (k + 3) x
          (Fin.cons (basis a)
            (metricTraceInput (I := I) (basis b) (basis c)
              (fun i : Fin (4 + k) => basis (m i)))) -
        nablaKRm04Field (I := I) S (t : Real) (k + 3) x
          (Fin.cons (basis a)
            (metricTraceInput (I := I) (basis c) (basis b)
              (fun i : Fin (4 + k) => basis (m i)))) =
        -∑ q : Fin (4 + k),
          (nablaRm04Field (I := I) S (t : Real) x
              (vec5 (I := I) (Xa x) (Vb x) (Vc x) (Vm q x)
                (cotangentSharp (I := I) (S.base.metric (t : Real)) x
                  (nablaKRmFrozenSlotField (I := I) S (t : Real) k q Vm x))) +
            S.base.rm04 (t : Real) x
              (vec4 (I := I) (Vb x) (Vc x) (Vm q x)
                (cotangentSharp (I := I) (S.base.metric (t : Real)) x
                  (tensor0SCurry (I := I) (𝕜 := Real) (M := M) 1 x
                    (nablaKRmNablaFrozenSlotField (I := I) S (t : Real) k q Vm x) (Xa x))))) := by
          simpa [hXa, hVb, hVc, hVm] using hraw
    _ = -∑ q : Fin (4 + k),
        ((∑ e : Idx,
            nablaKRm04Field (I := I) S (t : Real) 1 x
              (vec5 (I := I) (basis a) (basis b) (basis c) (basis (m q)) (basis e)) *
            nablaKRm04Field (I := I) S (t : Real) k x
              (Function.update (fun i : Fin (4 + k) => basis (m i)) q (basis e))) +
          (∑ e : Idx,
            nablaKRm04Field (I := I) S (t : Real) 0 x
              (vec4 (I := I) (basis b) (basis c) (basis (m q)) (basis e)) *
            nablaKRm04Field (I := I) S (t : Real) (k + 1) x
              (Fin.cons (basis a)
                (Function.update (fun i : Fin (4 + k) => basis (m i)) q (basis e))))) := by
          congr 1
          exact Finset.sum_congr rfl (fun q _ => hq q)

omit [Module.Finite ℝ E] in
omit [I.Boundaryless] [SigmaCompactSpace M] in
private theorem curvactReduce
    [Module.Finite ℝ E]
    (S : SolutionOn (I := I) (M := M) D) (t : Real) (k : ℕ) {x : M}
    {Idx : Type*} [Fintype Idx] [DecidableEq Idx]
    (basis : Module.Basis Idx Real (TangentSpace I x))
    (horth : ∀ i j : Idx, (S.base.metric t).inner x (basis i) (basis j)
        = if i = j then (1 : Real) else 0)
    (I0 : Fin (4 + (k + 1)) → Idx) :
    ∑ i : Idx, curvatureAction0SAt (I := I) (S.base.rm13 t)
        (nablaKRm04Field (I := I) S t (k + 1) x) (basis i) (basis (I0 0))
        (Fin.cons (basis i) (fun p : Fin (4 + k) => basis (I0 p.succ)))
      = -∑ q : Fin (4 + (k + 1)), ∑ p : Idx, ∑ i : Idx,
          nablaKRm04Field (I := I) S t (k + 1) x
              (Function.update
                (@Fin.cons (4 + k) (fun _ => TangentSpace I x) (basis i)
                  (fun l : Fin (4 + k) => basis (I0 l.succ))) q (basis p))
            * nablaKRm04Field (I := I) S t 0 x
              (vec4 (I := I) (basis i) (basis (I0 0))
                (@Fin.cons (4 + k) (fun _ => TangentSpace I x) (basis i)
                  (fun l : Fin (4 + k) => basis (I0 l.succ)) q) (basis p)) := by
  classical
  have hinv : MetricInverseInBasis (I := I) (M := M) (S.base.metric t) x basis
      (identityInvMetric (Idx := Idx)) :=
    metricInverseInBasis_identity_of_orthonormal (I := I) (S.base.metric t) basis horth
  have hcompi : ∀ i : Idx,
      curvatureAction0SAt (I := I) (S.base.rm13 t)
          (nablaKRm04Field (I := I) S t (k + 1) x) (basis i) (basis (I0 0))
          (Fin.cons (basis i) (fun l : Fin (4 + k) => basis (I0 l.succ)))
        = -∑ q : Fin (4 + (k + 1)), ∑ p : Idx,
            nablaKRm04Field (I := I) S t (k + 1) x
                (Function.update
                  (Fin.cons (basis i) (fun l : Fin (4 + k) => basis (I0 l.succ))) q (basis p))
              * nablaKRm04Field (I := I) S t 0 x
                (vec4 (I := I) (basis i) (basis (I0 0))
                  (@Fin.cons (4 + k) (fun _ => TangentSpace I x) (basis i)
                    (fun l : Fin (4 + k) => basis (I0 l.succ)) q) (basis p)) := by
    intro i
    rw [curvatureAction0SAt_eq_rm04 (I := I) (S.base.metric t) basis
      (identityInvMetric (Idx := Idx)) hinv (S.base.rm13 t) (S.base.rm04 t x)
      (solution_rm04LowersRm13At (I := I) S t x)
      (nablaKRm04Field (I := I) S t (k + 1) x) (basis i) (basis (I0 0))
      (Fin.cons (basis i) (fun l : Fin (4 + k) => basis (I0 l.succ)))]
    congr 1
    refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun p _ => ?_
    congr 1
    rw [Finset.sum_eq_single p]
    · rw [identityInvMetric_apply_self, one_mul]
    · intro r _ hr
      rw [identityInvMetric, diagonalInvMetric_eq_zero_of_ne (fun h => hr h.symm), zero_mul]
    · intro h; exact absurd (Finset.mem_univ p) h
  rw [Finset.sum_congr rfl fun i _ => hcompi i]
  rw [Finset.sum_neg_distrib]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [Finset.sum_comm]

omit [Module.Finite ℝ E] in
omit [SigmaCompactSpace M] in
omit [I.Boundaryless] in
private theorem slotdiffReduce
    [Module.Finite ℝ E]
    (S : SolutionOn (I := I) (M := M) D)
    (t : DifferentialGeometry.Geometry.Curvature.RealTimeInterval.RegularTime D)
    (k : ℕ) {x : M}
    {Idx : Type*} [Fintype Idx] [DecidableEq Idx]
    (basis : Module.Basis Idx Real (TangentSpace I x))
    (horth : ∀ i j : Idx,
      (S.base.metric (t : Real)).inner x (basis i) (basis j) =
        if i = j then (1 : Real) else 0)
    (I0 : Fin (4 + (k + 1)) → Idx) :
    ∑ i : Idx,
        (nablaKRm04Field (I := I) S (t : Real) (k + 3) x
            (metricTraceInput (I := I) (basis i) (basis i)
              (Fin.cons (basis (I0 0))
                (fun l : Fin (4 + k) => basis (I0 l.succ)))) -
          nablaKRm04Field (I := I) S (t : Real) (k + 3) x
            (metricTraceInput (I := I) (basis i) (basis (I0 0))
              (Fin.cons (basis i)
                (fun l : Fin (4 + k) => basis (I0 l.succ))))) =
      -∑ q : Fin (4 + k),
        (starBaseField (I := I) S (t : Real) (k + 1) 1 k 0 (sigmaDiffA k q) x
            (fun p => basis (I0 p)) +
          starBaseField (I := I) S (t : Real) (k + 1) 0 (k + 1) 0 (sigmaDiffB k q) x
            (fun p => basis (I0 p))) := by
  classical
  have horth' : ∀ i j : Idx,
      (S.family.metric (t : Real)).inner x (basis i) (basis j) =
        if i = j then (1 : Real) else 0 := by
    simpa using horth
  have hterm : ∀ i : Idx,
      (nablaKRm04Field (I := I) S (t : Real) (k + 3) x
          (metricTraceInput (I := I) (basis i) (basis i)
            (Fin.cons (basis (I0 0))
              (fun l : Fin (4 + k) => basis (I0 l.succ)))) -
        nablaKRm04Field (I := I) S (t : Real) (k + 3) x
          (metricTraceInput (I := I) (basis i) (basis (I0 0))
            (Fin.cons (basis i)
              (fun l : Fin (4 + k) => basis (I0 l.succ))))) =
        -∑ q : Fin (4 + k),
          ((∑ e : Idx,
              nablaKRm04Field (I := I) S (t : Real) 1 x
                (vec5 (I := I) (basis i) (basis i) (basis (I0 0)) (basis (I0 q.succ))
                  (basis e)) *
              nablaKRm04Field (I := I) S (t : Real) k x
                (Function.update (fun l : Fin (4 + k) => basis (I0 l.succ)) q
                  (basis e))) +
            (∑ e : Idx,
              nablaKRm04Field (I := I) S (t : Real) 0 x
                (vec4 (I := I) (basis i) (basis (I0 0)) (basis (I0 q.succ)) (basis e)) *
              nablaKRm04Field (I := I) S (t : Real) (k + 1) x
                (Fin.cons (basis i)
                  (Function.update (fun l : Fin (4 + k) => basis (I0 l.succ)) q
                    (basis e))))) := by
    intro i
    have hinput₁ :
        metricTraceInput (I := I) (basis i) (basis i)
            (Fin.cons (basis (I0 0)) (fun l : Fin (4 + k) => basis (I0 l.succ))) =
          Fin.cons (basis i)
            (metricTraceInput (I := I) (basis i) (basis (I0 0))
              (fun l : Fin (4 + k) => basis (I0 l.succ))) := by
      funext j
      refine Fin.cases rfl (fun j => ?_) j
      refine Fin.cases rfl (fun _ => rfl) j
    have hinput₂ :
        metricTraceInput (I := I) (basis i) (basis (I0 0))
            (Fin.cons (basis i) (fun l : Fin (4 + k) => basis (I0 l.succ))) =
          Fin.cons (basis i)
            (metricTraceInput (I := I) (basis (I0 0)) (basis i)
              (fun l : Fin (4 + k) => basis (I0 l.succ))) := by
      funext j
      refine Fin.cases rfl (fun j => ?_) j
      refine Fin.cases rfl (fun _ => rfl) j
    rw [hinput₁, hinput₂]
    exact slotdiffBasisEq (I := I) S t k basis horth i i (I0 0)
      (fun q : Fin (4 + k) => I0 q.succ)
  rw [Finset.sum_congr rfl fun i _ => hterm i]
  rw [Finset.sum_neg_distrib]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [Finset.sum_add_distrib]
  congr 1
  · rw [Finset.sum_comm]
    rw [← slotdiffStarA (I := I) S (t : Real) k q basis horth' I0]
  · rw [Finset.sum_comm]
    rw [← slotdiffStarB (I := I) S (t : Real) k q basis horth' I0]

private theorem sumDiag {Idx : Type*} [Fintype Idx] [DecidableEq Idx]
    (X : Idx → Idx → Real) :
    (∑ i : Idx, ∑ j : Idx, identityInvMetric (Idx := Idx) i j * X i j)
      = ∑ i : Idx, X i i := by
  classical
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_eq_single i]
  · rw [identityInvMetric_apply_self, one_mul]
  · intro j _ hj
    rw [identityInvMetric, diagonalInvMetric_eq_zero_of_ne (fun h => hj h.symm), zero_mul]
  · intro h; exact absurd (Finset.mem_univ i) h

omit [Module.Finite ℝ E] in
omit [I.Boundaryless] [SigmaCompactSpace M] in
private theorem curvRoute
    [Module.Finite ℝ E]
    (S : SolutionOn (I := I) (M := M) D) (t : Real) (k : ℕ) {x : M}
    {Idx : Type*} [Fintype Idx] [DecidableEq Idx]
    (basis : Module.Basis Idx Real (TangentSpace I x))
    (horth : ∀ i j : Idx,
      (S.base.metric t).inner x (basis i) (basis j) =
        if i = j then (1 : Real) else 0)
    (I0 : Fin (4 + (k + 1)) → Idx) :
    ∑ i : Idx, curvatureAction0SAt (I := I) (S.base.rm13 t)
        (nablaKRm04Field (I := I) S t (k + 1) x) (basis i) (basis (I0 0))
        (Fin.cons (basis i) (fun l : Fin (4 + k) => basis (I0 l.succ)))
      =
      -∑ q : Fin (4 + (k + 1)),
        (if hq : q.val = 0 then
          starBaseField (I := I) S t (k + 1) (k + 1) 0 0 (sigmaCurv0 k) x
            (fun p => basis (I0 p))
        else
          starBaseField (I := I) S t (k + 1) (k + 1) 0 0 (sigmaCurvPos k q hq) x
            (fun p => basis (I0 p))) := by
  classical
  have horth' : ∀ i j : Idx,
      (S.family.metric t).inner x (basis i) (basis j) =
        if i = j then (1 : Real) else 0 := by
    simpa using horth
  rw [curvactReduce (I := I) S t k basis horth I0]
  congr 1
  refine Finset.sum_congr rfl fun q _ => ?_
  by_cases hq : q.val = 0
  · have hq0 : q = 0 := Fin.ext hq
    subst q
    rw [dite_eq_left (by simp)]
    simpa using (curvactStar0 (I := I) S t k basis horth' I0).symm
  · rw [dite_eq_right hq]
    simpa using (curvactStarPos (I := I) S t k q hq basis horth' I0).symm

def commStarCost (n k : ℕ) : Real :=
  (n : Real) ^ 2 * (13 + 3 * k)

def commStarField
    (S : SolutionOn (I := I) (M := M) D)
    (t : RealTimeInterval.RegularTime D) (k : ℕ) :
    Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (n := (∞ : WithTop ℕ∞)) (4 + (k + 1)) :=
  let TA :=
    (∑ q : Fin (4 + k),
      starBaseField (I := I) S (t : Real) (k + 1) 1 k 0 (sigmaDiffA k q))
  let TB :=
    (∑ q : Fin (4 + k),
      starBaseField (I := I) S (t : Real) (k + 1) 0 (k + 1) 0 (sigmaDiffB k q))
  let TC :=
    (∑ q : Fin (4 + (k + 1)),
      if hq : q.val = 0 then
        starBaseField (I := I) S (t : Real) (k + 1) (k + 1) 0 0 (sigmaCurv0 k)
      else
        starBaseField (I := I) S (t : Real) (k + 1) (k + 1) 0 0
          (sigmaCurvPos k q hq))
  (-1 : Real) • (TA + TB + TC)


omit [I.Boundaryless] in
omit [SigmaCompactSpace M] in
private theorem commStarField_data
    (S : SolutionOn (I := I) (M := M) D)
    (t : RealTimeInterval.RegularTime D) (k : ℕ)
    {Idx : Type*} [Fintype Idx] [DecidableEq Idx] :
    StarSum2Cost (I := I) Idx S (t : Real) (k + 1)
        (commStarField (I := I) S t k) (commStarCost (Fintype.card Idx) k) ∧
      ∀ (x : M) (basis : Module.Basis Idx Real (TangentSpace I x))
        (_horth : ∀ i j : Idx, (S.base.metric (t : Real)).inner x (basis i) (basis j)
            = if i = j then (1 : Real) else 0)
        (I0 : Fin (4 + (k + 1)) → Idx),
        metricTraceFirstTwo0STensor (I := I) (S.base.metric (t : Real))
              (nablaKRm04Field (I := I) S (t : Real) (k + 3) x) (fun p => basis (I0 p))
            - totalNabla0SFun (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
                (4 + k) (S.family.connection (t : Real))
                (metricTraceFirstTwoField (I := I) (M := M) (S.base.metric (t : Real))
                  (nablaKRm04Field (I := I) S (t : Real) (k + 2))) x (fun p => basis (I0 p))
          = tensor0SComponent (I := I) (commStarField (I := I) S t k x)
              (fun i => basis i) I0 := by
  classical
  let TA :=
    (∑ q : Fin (4 + k),
      starBaseField (I := I) S (t : Real) (k + 1) 1 k 0 (sigmaDiffA k q))
  let TB :=
    (∑ q : Fin (4 + k),
      starBaseField (I := I) S (t : Real) (k + 1) 0 (k + 1) 0 (sigmaDiffB k q))
  let TC :=
    (∑ q : Fin (4 + (k + 1)),
      if hq : q.val = 0 then
        starBaseField (I := I) S (t : Real) (k + 1) (k + 1) 0 0 (sigmaCurv0 k)
      else
        starBaseField (I := I) S (t : Real) (k + 1) (k + 1) 0 0
          (sigmaCurvPos k q hq))
  let T := (-1 : Real) • (TA + TB + TC)
  change StarSum2Cost (I := I) Idx S (t : Real) (k + 1) T
      (commStarCost (Fintype.card Idx) k) ∧
    ∀ (x : M) (basis : Module.Basis Idx Real (TangentSpace I x)),
      (∀ i j : Idx, (S.base.metric (t : Real)).inner x (basis i) (basis j) =
        if i = j then (1 : Real) else 0) →
      ∀ I0 : Fin (4 + (k + 1)) → Idx,
        metricTraceFirstTwo0STensor (I := I) (S.base.metric (t : Real))
              (nablaKRm04Field (I := I) S (t : Real) (k + 3) x) (fun p => basis (I0 p))
            - totalNabla0SFun (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
                (4 + k) (S.family.connection (t : Real))
                (metricTraceFirstTwoField (I := I) (M := M) (S.base.metric (t : Real))
                  (nablaKRm04Field (I := I) S (t : Real) (k + 2))) x (fun p => basis (I0 p))
          = tensor0SComponent (I := I) (T x) (fun i => basis i) I0
  refine ⟨?_, ?_⟩
  · have hTA : StarSum2Cost (I := I) Idx S (t : Real) (k + 1) TA
        (∑ _q : Fin (4 + k), (Fintype.card Idx : Real) ^ 2) := by
      dsimp [TA]
      refine starSum2Cost_sum (I := I) (Idx := Idx) (S := S) (t := (t : Real))
        (Finset.univ : Finset (Fin (4 + k)))
        (fun q => starBaseField (I := I) S (t : Real) (k + 1) 1 k 0 (sigmaDiffA k q))
        (fun _q => (Fintype.card Idx : Real) ^ 2)
        ?_
      intro q _
      exact StarSum2Cost.base (I := I) (Idx := Idx) (S := S) (t := (t : Real))
        (k + 1) 1 k 0
        (sigmaDiffA k q)
    have hTB : StarSum2Cost (I := I) Idx S (t : Real) (k + 1) TB
        (∑ _q : Fin (4 + k), (Fintype.card Idx : Real) ^ 2) := by
      dsimp [TB]
      refine starSum2Cost_sum (I := I) (Idx := Idx) (S := S) (t := (t : Real))
        (Finset.univ : Finset (Fin (4 + k)))
        (fun q => starBaseField (I := I) S (t : Real) (k + 1) 0 (k + 1) 0
          (sigmaDiffB k q))
        (fun _q => (Fintype.card Idx : Real) ^ 2) ?_
      intro q _
      exact StarSum2Cost.base (I := I) (Idx := Idx) (S := S) (t := (t : Real))
        (k + 1) 0 (k + 1) 0
        (sigmaDiffB k q)
    have hTC : StarSum2Cost (I := I) Idx S (t : Real) (k + 1) TC
        (∑ _q : Fin (4 + (k + 1)), (Fintype.card Idx : Real) ^ 2) := by
      dsimp [TC]
      refine starSum2Cost_sum (I := I) (Idx := Idx) (S := S) (t := (t : Real))
        (Finset.univ : Finset (Fin (4 + (k + 1))))
        (fun q =>
          if hq : q.val = 0 then
            starBaseField (I := I) S (t : Real) (k + 1) (k + 1) 0 0 (sigmaCurv0 k)
          else
            starBaseField (I := I) S (t : Real) (k + 1) (k + 1) 0 0
              (sigmaCurvPos k q hq))
        (fun _q => (Fintype.card Idx : Real) ^ 2) ?_
      intro q _
      by_cases hq : q.val = 0
      · simpa [hq] using
          (StarSum2Cost.base (I := I) (Idx := Idx) (S := S) (t := (t : Real))
            (k + 1) (k + 1) 0 0
            (sigmaCurv0 k))
      · simpa [hq] using
          (StarSum2Cost.base (I := I) (Idx := Idx) (S := S) (t := (t : Real))
            (k + 1) (k + 1) 0 0
            (sigmaCurvPos k q hq))
    convert StarSum2Cost.smul (I := I) (Idx := Idx) (S := S) (t := (t : Real)) (-1)
      (StarSum2Cost.add (StarSum2Cost.add hTA hTB) hTC) using 1
    simp only [abs_neg, abs_one, one_mul, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, commStarCost]
    push_cast
    ring
  · intro x basis horth I0
    let tail : Fin (4 + k) → TangentSpace I x := fun p => basis (I0 p.succ)
    have hinvId : MetricInverseInBasis (I := I) (M := M)
        (S.base.metric (t : Real)) x basis (identityInvMetric (Idx := Idx)) :=
      metricInverseInBasis_identity_of_orthonormal (I := I) (S.base.metric (t : Real)) basis horth
    have hslots :
        (fun p : Fin (4 + (k + 1)) => basis (I0 p)) =
          Fin.cons (basis (I0 0)) tail := by
      funext p
      refine Fin.cases ?_ (fun q => ?_) p <;> rfl
    have hslots' :
        (fun p : Fin (4 + k + 1) => basis (I0 p)) =
          Fin.cons (basis (I0 0)) tail := by
      funext p
      refine Fin.cases ?_ (fun q => ?_) p <;> rfl
    have hTAp :
        (TA x) (fun p => basis (I0 p)) =
          ∑ q : Fin (4 + k),
            (starBaseField (I := I) S (t : Real) (k + 1) 1 k 0 (sigmaDiffA k q) x)
              (fun p => basis (I0 p)) := by
      dsimp [TA]
      let Sset : Finset (Fin (4 + k)) := Finset.univ
      change (((∑ q ∈ Sset,
          starBaseField (I := I) S (t : Real) (k + 1) 1 k 0 (sigmaDiffA k q)) :
          Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
            (n := (∞ : WithTop ℕ∞)) (4 + (k + 1))) x) (fun p => basis (I0 p)) =
        ∑ q ∈ Sset,
          (starBaseField (I := I) S (t : Real) (k + 1) 1 k 0 (sigmaDiffA k q) x)
            (fun p => basis (I0 p))
      induction Sset using Finset.induction_on with
      | empty =>
          simp
      | insert a Sset ha ih =>
          rw [Finset.sum_insert ha, Finset.sum_insert ha]
          simp [ih]
    have hTBp :
        (TB x) (fun p => basis (I0 p)) =
          ∑ q : Fin (4 + k),
            (starBaseField (I := I) S (t : Real) (k + 1) 0 (k + 1) 0 (sigmaDiffB k q) x)
              (fun p => basis (I0 p)) := by
      dsimp [TB]
      let Sset : Finset (Fin (4 + k)) := Finset.univ
      change (((∑ q ∈ Sset,
          starBaseField (I := I) S (t : Real) (k + 1) 0 (k + 1) 0 (sigmaDiffB k q)) :
          Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
            (n := (∞ : WithTop ℕ∞)) (4 + (k + 1))) x) (fun p => basis (I0 p)) =
        ∑ q ∈ Sset,
          (starBaseField (I := I) S (t : Real) (k + 1) 0 (k + 1) 0 (sigmaDiffB k q) x)
            (fun p => basis (I0 p))
      induction Sset using Finset.induction_on with
      | empty =>
          simp
      | insert a Sset ha ih =>
          rw [Finset.sum_insert ha, Finset.sum_insert ha]
          simp [ih]
    have hTCp :
        (TC x) (fun p => basis (I0 p)) =
          ∑ q : Fin (4 + (k + 1)),
            (if hq : q.val = 0 then
              (starBaseField (I := I) S (t : Real) (k + 1) (k + 1) 0 0 (sigmaCurv0 k) x)
                (fun p => basis (I0 p))
            else
              (starBaseField (I := I) S (t : Real) (k + 1) (k + 1) 0 0
                (sigmaCurvPos k q hq) x) (fun p => basis (I0 p))) := by
      dsimp [TC]
      let Sset : Finset (Fin (4 + (k + 1))) := Finset.univ
      change (((∑ q ∈ Sset,
          if hq : q.val = 0 then
            starBaseField (I := I) S (t : Real) (k + 1) (k + 1) 0 0 (sigmaCurv0 k)
          else
            starBaseField (I := I) S (t : Real) (k + 1) (k + 1) 0 0
              (sigmaCurvPos k q hq)) :
          Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
            (n := (∞ : WithTop ℕ∞)) (4 + (k + 1))) x) (fun p => basis (I0 p)) =
        ∑ q ∈ Sset,
          (if hq : q.val = 0 then
            (starBaseField (I := I) S (t : Real) (k + 1) (k + 1) 0 0 (sigmaCurv0 k) x)
              (fun p => basis (I0 p))
          else
            (starBaseField (I := I) S (t : Real) (k + 1) (k + 1) 0 0
              (sigmaCurvPos k q hq) x) (fun p => basis (I0 p)))
      induction Sset using Finset.induction_on with
      | empty =>
          simp
      | insert a Sset ha ih =>
          rw [Finset.sum_insert ha, Finset.sum_insert ha]
          simp only [ContMDiffSection.coe_add, Pi.add_apply, Tensor0SSpace.add_apply]
          rw [ih]
          by_cases ha0 : a.val = 0 <;> simp [ha0]
    have hsplit :
        metricTraceFirstTwo0STensor (I := I) (S.base.metric (t : Real))
              (nablaKRm04Field (I := I) S (t : Real) (k + 3) x) (fun p => basis (I0 p))
            - totalNabla0SFun (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
                (4 + k) (S.family.connection (t : Real))
                (metricTraceFirstTwoField (I := I) (M := M) (S.base.metric (t : Real))
                  (nablaKRm04Field (I := I) S (t : Real) (k + 2))) x
                (fun p => basis (I0 p))
          =
          ∑ i : Idx,
            ((nablaKRm04Field (I := I) S (t : Real) (k + 3) x
                (metricTraceInput (I := I) (basis i) (basis i)
                  (Fin.cons (basis (I0 0))
                    (fun l : Fin (4 + k) => basis (I0 l.succ)))) -
              nablaKRm04Field (I := I) S (t : Real) (k + 3) x
                (metricTraceInput (I := I) (basis i) (basis (I0 0))
                  (Fin.cons (basis i)
                    (fun l : Fin (4 + k) => basis (I0 l.succ))))) +
              curvatureAction0SAt (I := I) (S.base.rm13 (t : Real))
                (nablaKRm04Field (I := I) S (t : Real) (k + 1) x)
                (basis i) (basis (I0 0))
                (Fin.cons (basis i) (fun l : Fin (4 + k) => basis (I0 l.succ)))) := by
      have hraw := spatialComm_nablaKRm_split (I := I) S t k basis
        (identityInvMetric (Idx := Idx)) hinvId (basis (I0 0)) tail
      rw [sumDiag] at hraw
      simpa [tail, hslots, hslots'] using hraw
    rw [hsplit]
    rw [Finset.sum_add_distrib]
    rw [slotdiffReduce (I := I) S t k basis horth I0]
    rw [curvRoute (I := I) S (t : Real) k basis horth I0]
    simp [T, tensor0SComponent_apply, hTAp, hTBp, hTCp, Finset.sum_add_distrib]
    ring_nf

omit [I.Boundaryless] in
omit [SigmaCompactSpace M] in
theorem commStarField_cost
    (S : SolutionOn (I := I) (M := M) D)
    (t : RealTimeInterval.RegularTime D) (k : ℕ)
    {Idx : Type*} [Fintype Idx] :
    StarSum2Cost (I := I) Idx S (t : Real) (k + 1)
      (commStarField (I := I) S t k) (commStarCost (Fintype.card Idx) k) := by
  classical
  exact (commStarField_data (I := I) S t k).1

omit [I.Boundaryless] in
omit [SigmaCompactSpace M] in
theorem commStarField_spec
    (S : SolutionOn (I := I) (M := M) D)
    (t : RealTimeInterval.RegularTime D) (k : ℕ)
    {Idx : Type*} [Finite Idx] [DecidableEq Idx]
    (x : M) (basis : Module.Basis Idx Real (TangentSpace I x))
    (horth : ∀ i j : Idx, (S.base.metric (t : Real)).inner x (basis i) (basis j)
      = if i = j then (1 : Real) else 0)
    (I0 : Fin (4 + (k + 1)) → Idx) :
    metricTraceFirstTwo0STensor (I := I) (S.base.metric (t : Real))
          (nablaKRm04Field (I := I) S (t : Real) (k + 3) x) (fun p => basis (I0 p))
        - totalNabla0SFun (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
            (4 + k) (S.family.connection (t : Real))
            (metricTraceFirstTwoField (I := I) (M := M) (S.base.metric (t : Real))
              (nablaKRm04Field (I := I) S (t : Real) (k + 2))) x (fun p => basis (I0 p))
      = tensor0SComponent (I := I) (commStarField (I := I) S t k x)
          (fun i => basis i) I0 := by
  let : Fintype Idx := Fintype.ofFinite Idx
  exact (commStarField_data (I := I) S t k).2 x basis horth I0

omit [I.Boundaryless] in
omit [SigmaCompactSpace M] in
theorem spatialCommStarSum
    (S : SolutionOn (I := I) (M := M) D)
    (t : RealTimeInterval.RegularTime D) (k : ℕ)
    {Idx : Type*} [Fintype Idx] [DecidableEq Idx] :
    ∃ T : Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
        (n := (∞ : WithTop ℕ∞)) (4 + (k + 1)),
      StarSum2Cost (I := I) Idx S (t : Real) (k + 1) T
          (commStarCost (Fintype.card Idx) k) ∧
      ∀ (x : M) (basis : Module.Basis Idx Real (TangentSpace I x))
        (gInv : Idx → Idx → Real)
        (_hinv : MetricInverseInBasis (I := I) (M := M)
          (S.base.metric (t : Real)) x basis gInv)
        (_horth : ∀ i j : Idx, (S.base.metric (t : Real)).inner x (basis i) (basis j)
            = if i = j then (1 : Real) else 0)
        (I0 : Fin (4 + (k + 1)) → Idx),
        metricTraceFirstTwo0STensor (I := I) (S.base.metric (t : Real))
              (nablaKRm04Field (I := I) S (t : Real) (k + 3) x) (fun p => basis (I0 p))
            - totalNabla0SFun (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
                (4 + k) (S.family.connection (t : Real))
                (metricTraceFirstTwoField (I := I) (M := M) (S.base.metric (t : Real))
                  (nablaKRm04Field (I := I) S (t : Real) (k + 2))) x (fun p => basis (I0 p))
          = tensor0SComponent (I := I) (T x) (fun i => basis i) I0 := by
  refine ⟨commStarField (I := I) S t k,
    commStarField_cost (I := I) S t k, ?_⟩
  intro x basis _gInv _hinv horth I0
  exact commStarField_spec (I := I) S t k x basis horth I0

end DifferentialGeometry.PDE.RicciFlow
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Evolution/Curvature/Derivatives/StarSum/SpatialCommutator.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Evolution/Curvature/Derivatives/StarSum/ResidualDecomposition.lean ======
section

open DifferentialGeometry.PDE.RicciFlow

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.PDE.RicciFlow

def rmGammaCost (d k : ℕ) : Real :=
  (d : Real) ^ 2 * (12 + 3 * k)

theorem commStarCost_nonneg (d k : ℕ) :
    0 ≤ commStarCost d k := by
  unfold commStarCost
  positivity

theorem rmGammaCost_nonneg (d k : ℕ) :
    0 ≤ rmGammaCost d k := by
  unfold rmGammaCost
  positivity

def rmResidualCost (d : ℕ) : ℕ → Real
  | 0 => 12 * (d : Real) ^ 2
  | k + 1 =>
      2 * rmResidualCost d k + commStarCost d k + rmGammaCost d k

theorem rmResidualCost_nonneg (d k : ℕ) :
    0 ≤ rmResidualCost d k := by
  induction k with
  | zero =>
      simp only [rmResidualCost]
      positivity
  | succ k ih =>
      simp only [rmResidualCost]
      have hcomm := commStarCost_nonneg d k
      have hgamma := rmGammaCost_nonneg d k
      positivity

end DifferentialGeometry.PDE.RicciFlow
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Evolution/Curvature/Derivatives/StarSum/ResidualDecomposition.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Evolution/Curvature/Derivatives/StarSum/TimeRecursion.lean ======
section

open DifferentialGeometry.Tensor.RSTensor
open DifferentialGeometry.Tensor.RicciIdentity
open DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.PDE.RicciFlow

open Bundle DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Tensor.Coordinates DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff BigOperators

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
variable [FiniteDimensional Real E]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H} [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [IsManifold I 1 M] [IsManifold I 2 M]
variable [CompleteSpace E] [SigmaCompactSpace M] [T2Space M]

variable {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
variable {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}

omit [I.Boundaryless] in
omit [SigmaCompactSpace M] in
theorem nablaRicReal_frame
    (S : SolutionOn (I := I) (M := M) D) (t : Real) {x : M} {u : Set M}
    {Idx : Type*} [Finite Idx]
    (frame : Idx → (y : M) → TangentSpace I y)
    (hframe : IsLocalFrameOn I E (1 : WithTop ℕ∞) frame u) (hu : IsOpen u) (hx : x ∈ u)
    (d a b : Idx) :
    nablaRicComp (I := I) S frame t x d a b = ricciCovDerivCompInFrame (I := I) S frame t x d a
      b := by
  let _ := (inferInstance : (Finite Idx))
  classical
  let := Fintype.ofFinite Idx
  have hcov :
      CovariantDerivative.ContMDiffCovariantDerivativeLocally
        (S.family.connection t) (∞ : WithTop ℕ∞) := by
    simpa [SolutionFamily.connection, metricCov] using
      metricCov_smooth (I := I) (M := M) (S.base.metric t)
  let derivs :=
    CanonicalSpatialDerivs0S.ofSmoothConnection
      (E := E) (H := H) (I := I) (M := M)
      (S.family.connection t) hcov (S.ricci t)
  let V : Fin 2 → (y : M) → TangentSpace I y :=
    fun q y => if q = 0 then frame a y else frame b y
  let X : ContMDiffSection I E (∞ : WithTop ℕ∞) (TangentSpace I : M → Type _) :=
    (ContMDiffSection.exists_eq_at
      (I := I) (F := E) (V := TangentSpace I) (n := (⊤ : ℕ∞))
      x (frame d x)).choose
  have hX : X x = frame d x :=
    (ContMDiffSection.exists_eq_at
      (I := I) (F := E) (V := TangentSpace I) (n := (⊤ : ℕ∞))
      x (frame d x)).choose_spec
  have hframeAt (r : Idx) :
      ContMDiffAt I (I.prod 𝓘(Real, E)) (1 : WithTop ℕ∞)
        (fun y : M => (⟨y, frame r y⟩ : TotalSpace E (TangentSpace I : M → Type _)))
        x :=
    hframe.contMDiffAt hu hx r
  have hV_at : ∀ q : Fin 2,
      ContMDiffAt I (I.prod 𝓘(Real, E)) (1 : WithTop ℕ∞)
        (fun y : M => (⟨y, V q y⟩ : TotalSpace E (TangentSpace I : M → Type _)))
        x := by
    intro q
    fin_cases q
    · simpa [V] using hframeAt a
    · simpa [V] using hframeAt b
  have hslots : ∀ y,
      (fun q : Fin 2 => V q y) =
        DifferentialGeometry.Geometry.Curvature.vec2 (I := I) (frame a y) (frame b y) := by
    intro y
    funext q
    fin_cases q <;> simp [V, DifferentialGeometry.Geometry.Curvature.vec2]
  have heval :=
    TotalNabla0SRealizes.eval_C1_slots (I := I) (s := 2)
      (h := (derivs.first)) X V x hV_at
  have hcons :
      Fin.cons (X x) (fun q : Fin 2 => V q x) =
        DifferentialGeometry.Geometry.Curvature.vec3 (I := I) (frame d x) (frame a x)
          (frame b x) := by
    rw [hX, hslots x]
    funext q
    fin_cases q <;> rfl
  rw [hcons] at heval
  rw [hX] at heval
  have hleft :
      derivs.nablaA x
          (DifferentialGeometry.Geometry.Curvature.vec3 (I := I) (frame d x) (frame a x)
            (frame b x)) =
        nablaRicComp (I := I) S frame t x d a b := by
    simp [nablaRicComp, derivs, CanonicalSpatialDerivs0S.ofSmoothConnection]
  have hfun :
      (fun p : M => S.ricci t p (fun a : Fin 2 => V a p)) =
        fun p : M => ricciCompInFrame (I := I) S frame t p a b := by
    funext p
    rw [hslots p]
    rfl
  have hterm0 :
      S.ricci t x
          (Function.update (fun q : Fin 2 => V q x) (0 : Fin 2)
            ((S.family.connection t) (V 0) x (frame d x))) =
        S.ricciAt t x
          (DifferentialGeometry.Geometry.Curvature.vec2
            ((S.family.connection t) (frame a) x (frame d x))
            (frame b x)) := by
    have harg :
        Function.update (fun q : Fin 2 => V q x) (0 : Fin 2)
            ((S.family.connection t) (V 0) x (frame d x)) =
          DifferentialGeometry.Geometry.Curvature.vec2
            ((S.family.connection t) (frame a) x (frame d x))
            (frame b x) := by
      funext q
      fin_cases q <;> simp [Function.update, V, DifferentialGeometry.Geometry.Curvature.vec2]
    rw [harg]
    simp [SolutionOn.ricciAt_eq]
  have hterm1 :
      S.ricci t x
          (Function.update (fun q : Fin 2 => V q x) (1 : Fin 2)
            ((S.family.connection t) (V 1) x (frame d x))) =
        S.ricciAt t x
          (DifferentialGeometry.Geometry.Curvature.vec2
            (frame a x)
            ((S.family.connection t) (frame b) x (frame d x))) := by
    have harg :
        Function.update (fun q : Fin 2 => V q x) (1 : Fin 2)
            ((S.family.connection t) (V 1) x (frame d x)) =
          DifferentialGeometry.Geometry.Curvature.vec2
            (frame a x)
            ((S.family.connection t) (frame b) x (frame d x)) := by
      funext q
      fin_cases q <;> simp [Function.update, V, DifferentialGeometry.Geometry.Curvature.vec2]
    rw [harg]
    simp [SolutionOn.ricciAt_eq]
  rw [hleft, hfun] at heval
  rw [Fin.sum_univ_two, hterm0, hterm1] at heval
  simpa [ricciCovDerivCompInFrame, sub_eq_add_neg, add_assoc, add_comm, add_left_comm]
    using heval

omit [I.Boundaryless] in
omit [Module.Finite ℝ E] in
omit [SigmaCompactSpace M] in
theorem ricciCovDeriv_trace_nablaRm
    [Module.Finite ℝ E]
    (S : SolutionOn (I := I) (M := M) D) (t : Real) {x : M} {u : Set M}
    {Idx : Type*} [Fintype Idx] [DecidableEq Idx]
    (frame : Idx → (y : M) → TangentSpace I y)
    (hframe : IsLocalFrameOn I E (1 : WithTop ℕ∞) frame u) (hu : IsOpen u) (hx : x ∈ u)
    (basis : Module.Basis Idx Real (TangentSpace I x))
    (hbasis : ∀ i, frame i x = basis i)
    (horth : ∀ i j : Idx,
      (S.family.metric t).inner x (basis i) (basis j) = if i = j then (1 : Real) else 0)
    (d a b : Idx) :
    ricciCovDerivCompInFrame (I := I) S frame t x d a b
      = ∑ e : Idx, nablaKRm04Field (I := I) S t 1 x
          (vec5 (I := I) (frame d x) (frame e x) (frame a x) (frame b x) (frame e x)) := by
  classical
  have hcollapse : ∀ f : Idx → Idx → Real,
      (∑ i : Idx, ∑ j : Idx, identityInvMetric i j * f i j) = ∑ e : Idx, f e e := by
    intro f
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_eq_single i]
    · rw [identityInvMetric_apply_self, one_mul]
    · intro j _ hj
      rw [identityInvMetric, diagonalInvMetric_eq_zero_of_ne (fun h => hj h.symm), zero_mul]
    · intro h; exact absurd (Finset.mem_univ i) h
  have hk : ∀ e : Idx,
      nablaKRm04Field (I := I) S t 1 x
          (vec5 (I := I) (frame d x) (frame e x) (frame a x) (frame b x) (frame e x))
        = totalNabla0SFun (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
            4 (S.family.connection t) (S.base.rm04 t) x
            (vec5 (I := I) (frame d x) (frame e x) (frame a x) (frame b x) (frame e x)) := by
    intro e
    rw [nablaKRm04Field_succ, totalNabla0S_apply, nablaKRm04Field_zero]
  rw [← nablaRicReal_frame S t frame hframe hu hx d a b, nablaRicComp_apply]
  simp_rw [hk]
  simp only [hbasis]
  have hinv :=
    metricInverseInBasis_identity_of_orthonormal (I := I) (S.family.metric t) basis horth
  have heq :=
    (levi_civita_bianchi_trace_identities (I := I) (S.family.metric t) basis identityInvMetric hinv).2.2
      (frame d x) (frame a x) (frame b x)
  simp only [hbasis] at heq
  exact heq.trans
    (hcollapse fun i j => totalNabla0SFun (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      4 (S.family.connection t) (S.base.rm04 t) x
      (vec5 (I := I) (basis d) (basis i) (basis a) (basis b) (basis j)))

def lfBase
    {Idx : Type*}
    (S : SolutionOn (I := I) (M := M) D)
    (frame : Idx → (y : M) → TangentSpace I y) :
    Real → M → (Fin 4 → Idx) → Real :=
  fun s => frameComp0S (I := I) (S.base.rm04 s) frame

def lfChr
    {Idx : Type*}
    (S : SolutionOn (I := I) (M := M) D)
    (frame : Idx → (y : M) → TangentSpace I y) {u : Set M}
    (hframe : IsLocalFrameOn I E (1 : WithTop ℕ∞) frame u) :
    Real → M → Idx → Idx → Idx → Real :=
  fun s y =>
    christoffelSymbolInFrame (S.family.connection s) frame hframe y

omit [Module.Finite ℝ E] in
omit [I.Boundaryless] [IsManifold I 2 M] [CompleteSpace E]
    [SigmaCompactSpace M] [T2Space M] in
private theorem traceOrthoEq
    [Module.Finite ℝ E]
    (g : SmoothRiemannianMetric I M) {Idx : Type*} [Fintype Idx] [DecidableEq Idx]
    {x : M} (basis : Module.Basis Idx Real (TangentSpace I x))
    (horth : ∀ i j : Idx, g.inner x (basis i) (basis j) = if i = j then (1 : Real) else 0)
    {s : ℕ}
    (T : Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) (s + 2) x)
    (tail : Fin s → TangentSpace I x) :
    metricTrace0S2TensorInBasis (I := I) basis (identityInvMetric (Idx := Idx)) T tail
      = metricTraceFirstTwo0STensor (I := I) g T tail := by
  rw [metricTrace0S2TensorInBasis_apply, metricTraceFirstTwo0STensor_apply]
  exact metricTrace0S2InBasis_eq_metricTrace (I := I) g basis (identityInvMetric (Idx := Idx))
    (metricInverseInBasis_identity_of_orthonormal (I := I) g basis horth) T tail


def gammaStarCost (k : ℕ) : Real :=
  9 * (12 + 3 * k)

def gammaStarField
    (S : SolutionOn (I := I) (M := M) D) (t : Real) (k : ℕ) :
    Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (n := (∞ : WithTop ℕ∞)) (4 + (k + 1)) :=
  (-1 : Real) •
      (∑ q : Fin (4 + k),
        starBaseField (I := I) S t (k + 1) 1 k 0 (sigmaRic1 k q)) +
    (-1 : Real) •
      (∑ q : Fin (4 + k),
        starBaseField (I := I) S t (k + 1) 1 k 0 (sigmaRic2 k q)) +
    ∑ q : Fin (4 + k),
      starBaseField (I := I) S t (k + 1) 1 k 0 (sigmaRic3 k q)

omit [I.Boundaryless] [SigmaCompactSpace M] in
theorem gammaStarField_cost
    (S : SolutionOn (I := I) (M := M) D) (t : Real) (k : ℕ)
    {Idx : Type*} [Fintype Idx] :
    StarSum2Cost (I := I) Idx S t (k + 1)
      (gammaStarField (I := I) S t k)
      (rmGammaCost (Fintype.card Idx) k) := by
  classical
  let TA := ∑ q : Fin (4 + k), starBaseField (I := I) S t (k + 1) 1 k 0 (sigmaRic1 k q)
  let TB := ∑ q : Fin (4 + k), starBaseField (I := I) S t (k + 1) 1 k 0 (sigmaRic2 k q)
  let TC := ∑ q : Fin (4 + k), starBaseField (I := I) S t (k + 1) 1 k 0 (sigmaRic3 k q)
  have hTA : StarSum2Cost (I := I) Idx S t (k + 1) TA
      (∑ _q : Fin (4 + k), ((Fintype.card Idx : Real) ^ 2)) := by
    dsimp only [TA]
    refine starSum2Cost_sum (I := I) (Idx := Idx) (S := S) (t := t) Finset.univ
      (fun q => starBaseField (I := I) S t (k + 1) 1 k 0 (sigmaRic1 k q))
      (fun _q => (Fintype.card Idx : Real) ^ 2) ?_
    intro q _
    exact StarSum2Cost.base (I := I) (Idx := Idx) (k + 1) 1 k 0 (sigmaRic1 k q)
  have hTB : StarSum2Cost (I := I) Idx S t (k + 1) TB
      (∑ _q : Fin (4 + k), ((Fintype.card Idx : Real) ^ 2)) := by
    dsimp only [TB]
    refine starSum2Cost_sum (I := I) (Idx := Idx) (S := S) (t := t) Finset.univ
      (fun q => starBaseField (I := I) S t (k + 1) 1 k 0 (sigmaRic2 k q))
      (fun _q => (Fintype.card Idx : Real) ^ 2) ?_
    intro q _
    exact StarSum2Cost.base (I := I) (Idx := Idx) (k + 1) 1 k 0 (sigmaRic2 k q)
  have hTC : StarSum2Cost (I := I) Idx S t (k + 1) TC
      (∑ _q : Fin (4 + k), ((Fintype.card Idx : Real) ^ 2)) := by
    dsimp only [TC]
    refine starSum2Cost_sum (I := I) (Idx := Idx) (S := S) (t := t) Finset.univ
      (fun q => starBaseField (I := I) S t (k + 1) 1 k 0 (sigmaRic3 k q))
      (fun _q => (Fintype.card Idx : Real) ^ 2) ?_
    intro q _
    exact StarSum2Cost.base (I := I) (Idx := Idx) (k + 1) 1 k 0 (sigmaRic3 k q)
  change StarSum2Cost (I := I) Idx S t (k + 1)
    ((-1 : Real) • TA + (-1 : Real) • TB + TC)
    (rmGammaCost (Fintype.card Idx) k)
  convert ((hTA.smul (-1)).add (hTB.smul (-1))).add hTC using 1
  simp only [abs_neg, abs_one, one_mul, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, rmGammaCost]
  push_cast
  ring

omit [I.Boundaryless] in
omit [FiniteDimensional Real E] in
omit [SigmaCompactSpace M] in
private theorem gammaStarU
    [Module.Finite ℝ E]
    (S : SolutionOn (I := I) (M := M) D) (t : Real) (k : ℕ)
    {Idx : Type*} [Fintype Idx] [DecidableEq Idx]
    {u : Set M}
    (frame : Idx → (y : M) → TangentSpace I y)
    (hframe : IsLocalFrameOn I E (1 : WithTop ℕ∞) frame u) (hu : IsOpen u)
    (horthU : ∀ y : M, y ∈ u → ∀ i j : Idx,
      (S.base.metric t).inner y (frame i y) (frame j y) = if i = j then (1 : Real) else 0)
    (chrDt : Real → M → Idx → Idx → Idx → Real)
    (hchrIdU : ∀ y : M, y ∈ u → ∀ i j p : Idx,
      chrDt t y i j p =
        - ricciCovDerivCompInFrame (I := I) S frame t y i j p
        - ricciCovDerivCompInFrame (I := I) S frame t y j i p
        + ricciCovDerivCompInFrame (I := I) S frame t y p i j) :
    ∀ (y : M), y ∈ u → ∀ I0 : Fin (4 + (k + 1)) → Idx,
      covDerivStepDt (chrDt t y)
          (fun m : Fin (4 + k) → Idx =>
            nablaKRm04Field (I := I) S t k y (fun q => frame (m q) y)) I0
        = tensor0SComponent (I := I)
            (gammaStarField (I := I) S t k y) (fun i => frame i y) I0 := by
  classical
  let TA := ∑ q : Fin (4 + k), starBaseField (I := I) S t (k + 1) 1 k 0 (sigmaRic1 k q)
  let TB := ∑ q : Fin (4 + k), starBaseField (I := I) S t (k + 1) 1 k 0 (sigmaRic2 k q)
  let TC := ∑ q : Fin (4 + k), starBaseField (I := I) S t (k + 1) 1 k 0 (sigmaRic3 k q)
  change ∀ (y : M), y ∈ u → ∀ I0 : Fin (4 + (k + 1)) → Idx,
    covDerivStepDt (chrDt t y)
        (fun m : Fin (4 + k) → Idx =>
          nablaKRm04Field (I := I) S t k y (fun q => frame (m q) y)) I0 =
      tensor0SComponent (I := I)
        (((-1 : Real) • TA + (-1 : Real) • TB + TC) y) (fun i => frame i y) I0
  · intro y hy I0
    have hbasis_y : ∀ i : Idx, frame i y = (hframe.toBasisAt hy) i :=
      fun i => (hframe.toBasisAt_coe hy i).symm
    have horth_y : ∀ i j : Idx,
        (S.family.metric t).inner y ((hframe.toBasisAt hy) i) ((hframe.toBasisAt hy) j)
          = if i = j then (1 : Real) else 0 := by
      intro i j
      rw [← hbasis_y i, ← hbasis_y j, SolutionOn.family_metric]
      exact horthU y hy i j
    have hbridge_y : ∀ d a b : Idx,
        ricciCovDerivCompInFrame (I := I) S frame t y d a b
          = ∑ e : Idx, nablaKRm04Field (I := I) S t 1 y
              (vec5 (I := I) (frame d y) (frame e y) (frame a y) (frame b y) (frame e y)) :=
      fun d a b =>
        ricciCovDeriv_trace_nablaRm (I := I) S t frame hframe hu hy
          (hframe.toBasisAt hy) hbasis_y horth_y d a b
    have hLHS_y : ∀ I0' : Fin (4 + (k + 1)) → Idx,
        covDerivStepDt (chrDt t y)
            (fun m : Fin (4 + k) → Idx =>
              nablaKRm04Field (I := I) S t k y (fun q => (hframe.toBasisAt hy) (m q))) I0'
          = ∑ s : Fin (4 + k), ∑ p : Idx,
              (( - ∑ e : Idx, nablaKRm04Field (I := I) S t 1 y
                    (vec5 (I := I) (frame (I0' 0) y) (frame e y)
                      (frame (Fin.tail I0' s) y) (frame p y) (frame e y)))
               - (∑ e : Idx, nablaKRm04Field (I := I) S t 1 y
                    (vec5 (I := I) (frame (Fin.tail I0' s) y) (frame e y)
                      (frame (I0' 0) y) (frame p y) (frame e y)))
               + (∑ e : Idx, nablaKRm04Field (I := I) S t 1 y
                    (vec5 (I := I) (frame p y) (frame e y)
                      (frame (I0' 0) y) (frame (Fin.tail I0' s) y) (frame e y))))
              * nablaKRm04Field (I := I) S t k y
                  (fun q => (hframe.toBasisAt hy) (Function.update (Fin.tail I0') s p q)) := by
      intro I0'
      simp only [covDerivStepDt]
      refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun p _ => ?_
      rw [hchrIdU y hy (I0' 0) (Fin.tail I0' s) p,
        hbridge_y (I0' 0) (Fin.tail I0' s) p,
        hbridge_y (Fin.tail I0' s) (I0' 0) p,
        hbridge_y p (I0' 0) (Fin.tail I0' s)]
    simp only [hbasis_y]
    rw [hLHS_y I0]
    have hDeq : ∀ (s : Fin (4 + k)) (p : Idx),
        (fun q' : Fin (4 + k) => (hframe.toBasisAt hy) (Function.update (Fin.tail I0) s p q')) =
          Function.update (fun p' : Fin (4 + k) => (hframe.toBasisAt hy) (I0 p'.succ)) s
            ((hframe.toBasisAt hy) p) := by
      intro s p
      funext q'
      rw [Function.update_apply, Function.update_apply]
      rcases eq_or_ne q' s with h | h
      · simp [h]
      · simp [h, Fin.tail]
    have hTAp : (TA y) (fun p => (hframe.toBasisAt hy) (I0 p)) =
        ∑ q : Fin (4 + k),
          (starBaseField (I := I) S t (k + 1) 1 k 0 (sigmaRic1 k q) y)
            (fun p => (hframe.toBasisAt hy) (I0 p)) := by
      dsimp only [TA]
      let Sset : Finset (Fin (4 + k)) := Finset.univ
      change (((∑ q ∈ Sset,
          starBaseField (I := I) S t (k + 1) 1 k 0 (sigmaRic1 k q)) :
          Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
            (n := (∞ : WithTop ℕ∞)) (4 + (k + 1))) y) (fun p => (hframe.toBasisAt hy) (I0 p)) =
        ∑ q ∈ Sset,
          (starBaseField (I := I) S t (k + 1) 1 k 0 (sigmaRic1 k q) y)
            (fun p => (hframe.toBasisAt hy) (I0 p))
      induction Sset using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
          rw [Finset.sum_insert ha, Finset.sum_insert ha]
          simp only [ContMDiffSection.coe_add, Pi.add_apply, Tensor0SSpace.add_apply]
          rw [ih]
    have hTBp : (TB y) (fun p => (hframe.toBasisAt hy) (I0 p)) =
        ∑ q : Fin (4 + k),
          (starBaseField (I := I) S t (k + 1) 1 k 0 (sigmaRic2 k q) y)
            (fun p => (hframe.toBasisAt hy) (I0 p)) := by
      dsimp only [TB]
      let Sset : Finset (Fin (4 + k)) := Finset.univ
      change (((∑ q ∈ Sset,
          starBaseField (I := I) S t (k + 1) 1 k 0 (sigmaRic2 k q)) :
          Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
            (n := (∞ : WithTop ℕ∞)) (4 + (k + 1))) y) (fun p => (hframe.toBasisAt hy) (I0 p)) =
        ∑ q ∈ Sset,
          (starBaseField (I := I) S t (k + 1) 1 k 0 (sigmaRic2 k q) y)
            (fun p => (hframe.toBasisAt hy) (I0 p))
      induction Sset using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
          rw [Finset.sum_insert ha, Finset.sum_insert ha]
          simp only [ContMDiffSection.coe_add, Pi.add_apply, Tensor0SSpace.add_apply]
          rw [ih]
    have hTCp : (TC y) (fun p => (hframe.toBasisAt hy) (I0 p)) =
        ∑ q : Fin (4 + k),
          (starBaseField (I := I) S t (k + 1) 1 k 0 (sigmaRic3 k q) y)
            (fun p => (hframe.toBasisAt hy) (I0 p)) := by
      dsimp only [TC]
      let Sset : Finset (Fin (4 + k)) := Finset.univ
      change (((∑ q ∈ Sset,
          starBaseField (I := I) S t (k + 1) 1 k 0 (sigmaRic3 k q)) :
          Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
            (n := (∞ : WithTop ℕ∞)) (4 + (k + 1))) y) (fun p => (hframe.toBasisAt hy) (I0 p)) =
        ∑ q ∈ Sset,
          (starBaseField (I := I) S t (k + 1) 1 k 0 (sigmaRic3 k q) y)
            (fun p => (hframe.toBasisAt hy) (I0 p))
      induction Sset using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
          rw [Finset.sum_insert ha, Finset.sum_insert ha]
          simp only [ContMDiffSection.coe_add, Pi.add_apply, Tensor0SSpace.add_apply]
          rw [ih]
    simp only [tensor0SComponent_apply, ContMDiffSection.coe_add, Pi.add_apply,
      Tensor0SSpace.add_apply, ContMDiffSection.coe_smul, Pi.smul_apply,
      Tensor0SSpace.smul_apply, hTAp, hTBp, hTCp]
    rw [Finset.smul_sum, Finset.smul_sum]
    simp only [neg_one_smul]
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [slotRic1 (I := I) S t k s (hframe.toBasisAt hy) horth_y I0,
      slotRic2 (I := I) S t k s (hframe.toBasisAt hy) horth_y I0,
      slotRic3 (I := I) S t k s (hframe.toBasisAt hy) horth_y I0]
    simp only [hbasis_y, hDeq, Finset.sum_mul, sub_mul, add_mul, neg_mul,
      ← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    simp only [show Fin.tail I0 s = I0 s.succ from rfl]
    ring

omit [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ M]
    [IsManifold I 1 M] [IsManifold I 2 M] [CompleteSpace E] [SigmaCompactSpace M] [T2Space M] in
private theorem frameExtGerm {Idx : Type*} {r : ℕ}
    (frame : Idx → (x : M) → TangentSpace I x)
    {A1 A2 : M → (Fin r → Idx) → Real} {y : M}
    (hfield : A1 =ᶠ[nhds y] A2) :
    frameDirectionalDerivatives (I := I) frame A1 y = frameDirectionalDerivatives (I := I) frame A2 y := by
  funext m d
  simp only [frameDirectionalDerivatives]
  exact mvfderiv_eventuallyEq_congr (I := I) (frame d y) (hfield.mono fun z hz => congrFun hz m)

def resStarNext
    (S : SolutionOn (I := I) (M := M) D)
    (t : RealTimeInterval.RegularTime D) (k : ℕ)
    (Tk : Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (n := (∞ : WithTop ℕ∞)) (4 + k)) :
    Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (n := (∞ : WithTop ℕ∞)) (4 + (k + 1)) :=
  stNabla (I := I) S (t : Real) Tk +
    (-1 : Real) • commStarField (I := I) S t k +
    (-1 : Real) • gammaStarField (I := I) S (t : Real) k

omit [I.Boundaryless] in
omit [SigmaCompactSpace M] in
theorem resStarNext_cost
    (S : SolutionOn (I := I) (M := M) D)
    (k : ℕ) (t : RealTimeInterval.RegularTime D)
    {Idx : Type*} [Fintype Idx]
    (Tk : Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (n := (∞ : WithTop ℕ∞)) (4 + k))
    (hTk : StarSum2Cost (I := I) Idx S (t : Real) k Tk
      (rmResidualCost (Fintype.card Idx) k)) :
    StarSum2Cost (I := I) Idx S (t : Real) (k + 1)
      (resStarNext (I := I) S t k Tk)
      (rmResidualCost (Fintype.card Idx) (k + 1)) := by
  classical
  have hcomm := commStarField_cost (I := I) S t k (Idx := Idx)
  have hgamma := gammaStarField_cost (I := I) S (t : Real) k (Idx := Idx)
  unfold resStarNext
  convert ((hTk.nabla).add (hcomm.smul (-1))).add (hgamma.smul (-1)) using 1
  simp only [abs_neg, abs_one, one_mul, rmResidualCost]


omit [I.Boundaryless] in
omit [SigmaCompactSpace M] in
theorem resStarNext_spec
    (S : SolutionOn (I := I) (M := M) D)
    (k : ℕ) (t : RealTimeInterval.RegularTime D)
    {Idx : Type*} [Fintype Idx] [DecidableEq Idx]
    {u : Set M}
    (frame : Idx → (y : M) → TangentSpace I y)
    (hframe : IsLocalFrameOn I E (1 : WithTop ℕ∞) frame u)
    (hu : IsOpen u)
    (horthU : ∀ y : M, y ∈ u → ∀ i j : Idx,
      (S.base.metric (t : Real)).inner y (frame i y) (frame j y) = if i = j then (1 : Real) else 0)
    (baseDt : Real → M → (Fin 4 → Idx) → Real)
    (chrDt : Real → M → Idx → Idx → Idx → Real)
    (hrm : ∀ (y : M), y ∈ u → ∀ m : Fin 4 → Idx,
      HasDerivWithinAt (fun s : Real => lfBase (I := I) S frame s y m)
        (baseDt (t : Real) y m) D.carrier (t : Real))
    (hchr : ∀ (y : M), y ∈ u → ∀ i a p : Idx,
      HasDerivWithinAt (fun s : Real => lfChr (I := I) S frame hframe s y i a p)
        (chrDt (t : Real) y i a p) D.carrier (t : Real))
    (hchrId : ∀ (y : M), y ∈ u → ∀ i j p : Idx,
      chrDt (t : Real) y i j p =
        - ricciCovDerivCompInFrame (I := I) S frame (t : Real) y i j p
        - ricciCovDerivCompInFrame (I := I) S frame (t : Real) y j i p
        + ricciCovDerivCompInFrame (I := I) S frame (t : Real) y p i j)
    (hswap : ∀ (y : M), y ∈ u → ∀ (k' : ℕ) (d : Idx) (m : Fin (4 + k') → Idx),
      HasDerivWithinAt
        (fun s : Real =>
          mvfderiv (I := I)
            (fun z : M =>
              iteratedRmComp (I := I) frame (lfChr (I := I) S frame hframe)
                (lfBase (I := I) S frame) k' s z m) y (frame d y))
        (mvfderiv (I := I)
          (fun z : M =>
            iteratedRmCompDt (I := I) frame (lfChr (I := I) S frame hframe) chrDt
              (lfBase (I := I) S frame) baseDt k' (t : Real) z m) y (frame d y))
        D.carrier (t : Real))
    (Tk : Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (n := (∞ : WithTop ℕ∞)) (4 + k))
    (hTk : StarSum2Cost (I := I) Idx S (t : Real) k Tk
      (rmResidualCost (Fintype.card Idx) k))
    (hIH : ∀ (y : M) (hy : y ∈ u) (I0 : Fin (4 + k) → Idx),
      HasDerivWithinAt
        (fun r : Real =>
          tensor0SComponent (I := I) (nablaKRm04Field (I := I) S r k y)
            (fun i => frame i y) I0)
        (tensor0SComponent (I := I)
          (metricTrace0S2TensorInBasis (I := I) (hframe.toBasisAt hy)
              (identityInvMetric (Idx := Idx))
              (nablaKRm04Field (I := I) S (t : Real) (k + 2) y) + Tk y)
          (fun i => frame i y) I0)
        D.carrier (t : Real)) :
      StarSum2Cost (I := I) Idx S (t : Real) (k + 1)
          (resStarNext (I := I) S t k Tk)
          (rmResidualCost (Fintype.card Idx) (k + 1)) ∧
      ∀ (y : M) (hy : y ∈ u) (I0 : Fin (4 + (k + 1)) → Idx),
        HasDerivWithinAt
          (fun r : Real =>
            tensor0SComponent (I := I) (nablaKRm04Field (I := I) S r (k + 1) y)
              (fun i => frame i y) I0)
          (tensor0SComponent (I := I)
            (metricTrace0S2TensorInBasis (I := I) (hframe.toBasisAt hy)
                (identityInvMetric (Idx := Idx))
                (nablaKRm04Field (I := I) S (t : Real) (k + 1 + 2) y) +
              resStarNext (I := I) S t k Tk y)
            (fun i => frame i y) I0)
          D.carrier (t : Real) := by
  classical
  let Tcomm := commStarField (I := I) S t k
  have hTcomm : StarSum2Cost (I := I) Idx S (t : Real) (k + 1) Tcomm
      (commStarCost (Fintype.card Idx) k) :=
    commStarField_cost (I := I) S t k
  let Tgamma := gammaStarField (I := I) S (t : Real) k
  have hTgamma : StarSum2Cost (I := I) Idx S (t : Real) (k + 1) Tgamma
      (rmGammaCost (Fintype.card Idx) k) :=
    gammaStarField_cost (I := I) S (t : Real) k
  have hgamma :=
    gammaStarU (I := I) S (t : Real) k frame hframe hu horthU chrDt hchrId
  change StarSum2Cost (I := I) Idx S (t : Real) (k + 1)
        (stNabla (I := I) S (t : Real) Tk + (-1 : Real) • Tcomm + (-1 : Real) • Tgamma)
        (rmResidualCost (Fintype.card Idx) (k + 1)) ∧ _
  refine ⟨?_, ?_⟩
  · convert ((hTk.nabla).add (hTcomm.smul (-1))).add (hTgamma.smul (-1)) using 1
    simp only [abs_neg, abs_one, one_mul, rmResidualCost]
  · intro y hy I0
    have hLHSfun : (fun r : Real =>
          tensor0SComponent (I := I) (nablaKRm04Field (I := I) S r (k + 1) y)
            (fun i => frame i y) I0)
        = (fun s : Real =>
          iteratedRmComp (I := I) frame (lfChr (I := I) S frame hframe)
            (lfBase (I := I) S frame) (k + 1) s y I0) := by
      funext s
      rw [show iteratedRmComp (I := I) frame (lfChr (I := I) S frame hframe)
            (lfBase (I := I) S frame) (k + 1) s y I0
          = nablaKRm04Field (I := I) S s (k + 1) y (frameTuple (I := I) frame y I0) from
        iterRmLF_eq_nabla (I := I) S s frame hframe hu (k + 1) hy I0]
      rfl
    have hderiv :=
      iteratedRmComp_hasDerivWithinAt (I := I) frame (lfChr (I := I) S frame hframe) chrDt
        (lfBase (I := I) S frame) baseDt y (hrm y hy) (hchr y hy) (hswap y hy) (k + 1) I0
    rw [hLHSfun]
    have hval :
        tensor0SComponent (I := I)
            (metricTrace0S2TensorInBasis (I := I) (hframe.toBasisAt hy)
                (identityInvMetric (Idx := Idx))
                (nablaKRm04Field (I := I) S (t : Real) (k + 1 + 2) y)
              + (stNabla (I := I) S (t : Real) Tk
                  + (-1 : Real) • Tcomm + (-1 : Real) • Tgamma) y)
            (fun i => frame i y) I0
          = iteratedRmCompDt (I := I) frame (lfChr (I := I) S frame hframe) chrDt
              (lfBase (I := I) S frame) baseDt (k + 1) (t : Real) y I0 := by
      have hmem : D.carrier ∈ nhds (t : Real) := D.regular_mem_nhds t.2
      have hfieldU : ∀ z, z ∈ u →
          (fun m : Fin (4 + k) → Idx =>
            iteratedRmCompDt (I := I) frame (lfChr (I := I) S frame hframe) chrDt
              (lfBase (I := I) S frame) baseDt k (t : Real) z m)
            = frameComp0S (I := I)
                (metricTraceFirstTwoField (I := I) (S.base.metric (t : Real))
                    (nablaKRm04Field (I := I) S (t : Real) (k + 2)) + Tk) frame z := by
        intro z hz
        funext m
        have hfun_z : (fun s : Real =>
              iteratedRmComp (I := I) frame (lfChr (I := I) S frame hframe)
                (lfBase (I := I) S frame) k s z m)
            = (fun r : Real =>
              tensor0SComponent (I := I) (nablaKRm04Field (I := I) S r k z)
                (fun i => frame i z) m) := by
          funext s
          rw [show iteratedRmComp (I := I) frame (lfChr (I := I) S frame hframe)
                (lfBase (I := I) S frame) k s z m
              = nablaKRm04Field (I := I) S s k z (frameTuple (I := I) frame z m) from
            iterRmLF_eq_nabla (I := I) S s frame hframe hu k hz m]
          rfl
        have hd1 := iteratedRmComp_hasDerivWithinAt (I := I) frame
          (lfChr (I := I) S frame hframe) chrDt (lfBase (I := I) S frame) baseDt z
          (hrm z hz) (hchr z hz) (hswap z hz) k m
        rw [hfun_z] at hd1
        have huniq := (hd1.hasDerivAt hmem).unique ((hIH z hz m).hasDerivAt hmem)
        have horth_z : ∀ i j : Idx,
            (S.base.metric (t : Real)).inner z ((hframe.toBasisAt hz) i) ((hframe.toBasisAt hz) j)
              = if i = j then (1 : Real) else 0 := by
          intro i j
          rw [hframe.toBasisAt_coe hz i, hframe.toBasisAt_coe hz j]
          exact horthU z hz i j
        rw [huniq, frameComp0S_apply]
        simp only [tensor0SComponent_apply, Tensor0SSpace.add_apply,
          ContMDiffSection.coe_add, Pi.add_apply, metricTraceFirstTwoField_apply]
        rw [traceOrthoEq (I := I) (S.base.metric (t : Real)) (hframe.toBasisAt hz) horth_z
          (nablaKRm04Field (I := I) S (t : Real) (k + 2) z) (fun a => frame (m a) z)]
      have horth_y : ∀ i j : Idx,
          (S.base.metric (t : Real)).inner y ((hframe.toBasisAt hy) i) ((hframe.toBasisAt hy) j)
            = if i = j then (1 : Real) else 0 := by
        intro i j
        rw [hframe.toBasisAt_coe hy i, hframe.toBasisAt_coe hy j]
        exact horthU y hy i j
      have hgam : covDerivStepDt (chrDt (t : Real) y)
            (iteratedRmComp (I := I) frame (lfChr (I := I) S frame hframe)
              (lfBase (I := I) S frame) k (t : Real) y) I0
          = tensor0SComponent (I := I) (Tgamma y) (fun i => frame i y) I0 := by
        have hiter : (iteratedRmComp (I := I) frame (lfChr (I := I) S frame hframe)
              (lfBase (I := I) S frame) k (t : Real) y)
            = (fun m : Fin (4 + k) → Idx =>
                nablaKRm04Field (I := I) S (t : Real) k y (fun q => frame (m q) y)) := by
          funext m
          exact iterRmLF_eq_nabla (I := I) S (t : Real) frame hframe hu k hy m
        rw [hiter]
        exact hgamma y hy I0
      have hExtEq : (fun z : M =>
            iteratedRmCompDt (I := I) frame (lfChr (I := I) S frame hframe) chrDt
              (lfBase (I := I) S frame) baseDt k (t : Real) z)
          =ᶠ[nhds y] frameComp0S (I := I)
              (metricTraceFirstTwoField (I := I) (S.base.metric (t : Real))
                  (nablaKRm04Field (I := I) S (t : Real) (k + 2)) + Tk) frame := by
        filter_upwards [hu.mem_nhds hy] with z hz
        exact hfieldU z hz
      have hcs : covDerivStepComp
            (frameDirectionalDerivatives (I := I) frame
              (fun z : M => iteratedRmCompDt (I := I) frame (lfChr (I := I) S frame hframe)
                chrDt (lfBase (I := I) S frame) baseDt k (t : Real) z) y)
            (lfChr (I := I) S frame hframe (t : Real) y)
            (iteratedRmCompDt (I := I) frame (lfChr (I := I) S frame hframe) chrDt
              (lfBase (I := I) S frame) baseDt k (t : Real) y) I0
          = tensor0SComponent (I := I)
              (stNabla (I := I) S (t : Real)
                (metricTraceFirstTwoField (I := I) (S.base.metric (t : Real))
                    (nablaKRm04Field (I := I) S (t : Real) (k + 2)) + Tk) y)
              (fun i => frame i y) I0 := by
        rw [frameExtGerm (I := I) frame hExtEq,
          show (iteratedRmCompDt (I := I) frame (lfChr (I := I) S frame hframe) chrDt
                (lfBase (I := I) S frame) baseDt k (t : Real) y)
              = frameComp0S (I := I)
                  (metricTraceFirstTwoField (I := I) (S.base.metric (t : Real))
                      (nablaKRm04Field (I := I) S (t : Real) (k + 2)) + Tk) frame y from
            hfieldU y hy]
        exact covDerivStepComp_frameComp_eq (I := I) (S.family.connection (t : Real))
          (metricTraceFirstTwoField (I := I) (S.base.metric (t : Real))
              (nablaKRm04Field (I := I) S (t : Real) (k + 2)) + Tk)
          (stNabla (I := I) S (t : Real)
            (metricTraceFirstTwoField (I := I) (S.base.metric (t : Real))
                (nablaKRm04Field (I := I) S (t : Real) (k + 2)) + Tk))
          (stNabla_realizes (I := I) S (t : Real) _) frame hframe hu hy I0
      have hsplit : tensor0SComponent (I := I)
            (stNabla (I := I) S (t : Real)
              (metricTraceFirstTwoField (I := I) (S.base.metric (t : Real))
                  (nablaKRm04Field (I := I) S (t : Real) (k + 2)) + Tk) y)
            (fun i => frame i y) I0
          = tensor0SComponent (I := I)
              (stNabla (I := I) S (t : Real)
                (metricTraceFirstTwoField (I := I) (S.base.metric (t : Real))
                    (nablaKRm04Field (I := I) S (t : Real) (k + 2))) y)
              (fun i => frame i y) I0
            + tensor0SComponent (I := I) (stNabla (I := I) S (t : Real) Tk y)
                (fun i => frame i y) I0 := by
        rw [stNabla_add]
        simp [tensor0SComponent_apply]
      have hc' : tensor0SComponent (I := I)
            (metricTraceFirstTwo0STensor (I := I) (S.base.metric (t : Real))
              (nablaKRm04Field (I := I) S (t : Real) (k + 3) y)) (fun i => frame i y) I0
          - tensor0SComponent (I := I)
            (totalNabla0SFun (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) (4 + k)
              (S.family.connection (t : Real))
              (metricTraceFirstTwoField (I := I) (S.base.metric (t : Real))
                (nablaKRm04Field (I := I) S (t : Real) (k + 2))) y) (fun i => frame i y) I0
          = tensor0SComponent (I := I) (Tcomm y) (fun i => frame i y) I0 := by
        have hc := commStarField_spec (I := I) S t k y
          (hframe.toBasisAt hy) horth_y I0
        simpa only [tensor0SComponent_apply, hframe.toBasisAt_coe hy] using hc
      have htrace : tensor0SComponent (I := I)
            (metricTrace0S2TensorInBasis (I := I) (hframe.toBasisAt hy)
              (identityInvMetric (Idx := Idx))
              (nablaKRm04Field (I := I) S (t : Real) (k + 1 + 2) y)) (fun i => frame i y) I0
          = tensor0SComponent (I := I)
            (metricTraceFirstTwo0STensor (I := I) (S.base.metric (t : Real))
              (nablaKRm04Field (I := I) S (t : Real) (k + 3) y)) (fun i => frame i y) I0 := by
        simp only [tensor0SComponent_apply]
        exact traceOrthoEq (I := I) (S.base.metric (t : Real)) (hframe.toBasisAt hy) horth_y
          (nablaKRm04Field (I := I) S (t : Real) (k + 1 + 2) y) (fun a => frame (I0 a) y)
      have hLHS : tensor0SComponent (I := I)
            (metricTrace0S2TensorInBasis (I := I) (hframe.toBasisAt hy)
                (identityInvMetric (Idx := Idx))
                (nablaKRm04Field (I := I) S (t : Real) (k + 1 + 2) y)
              + (stNabla (I := I) S (t : Real) Tk + (-1 : Real) • Tcomm
                  + (-1 : Real) • Tgamma) y)
            (fun i => frame i y) I0
          = tensor0SComponent (I := I)
                (metricTrace0S2TensorInBasis (I := I) (hframe.toBasisAt hy)
                  (identityInvMetric (Idx := Idx))
                  (nablaKRm04Field (I := I) S (t : Real) (k + 1 + 2) y))
                (fun i => frame i y) I0
            + tensor0SComponent (I := I) (stNabla (I := I) S (t : Real) Tk y)
                (fun i => frame i y) I0
            + (-1 : Real) * tensor0SComponent (I := I) (Tcomm y) (fun i => frame i y) I0
            + (-1 : Real) * tensor0SComponent (I := I) (Tgamma y) (fun i => frame i y) I0 := by
        simp only [tensor0SComponent_apply]
        simp
        ring
      have hMfeval : tensor0SComponent (I := I)
            (stNabla (I := I) S (t : Real)
              (metricTraceFirstTwoField (I := I) (S.base.metric (t : Real))
                (nablaKRm04Field (I := I) S (t : Real) (k + 2))) y) (fun i => frame i y) I0
          = tensor0SComponent (I := I)
            (totalNabla0SFun (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) (4 + k)
              (S.family.connection (t : Real))
              (metricTraceFirstTwoField (I := I) (S.base.metric (t : Real))
                (nablaKRm04Field (I := I) S (t : Real) (k + 2))) y) (fun i => frame i y) I0 := rfl
      rw [hLHS, htrace, iteratedRmCompDt_succ, Pi.sub_apply, hcs, hgam, hsplit, hMfeval]
      linarith [hc']
    unfold resStarNext
    exact hderiv.congr_deriv hval.symm

omit [I.Boundaryless] in
omit [SigmaCompactSpace M] in
theorem resStarSucc
    (S : SolutionOn (I := I) (M := M) D)
    (k : ℕ) (t : RealTimeInterval.RegularTime D)
    {Idx : Type*} [Fintype Idx] [DecidableEq Idx]
    {u : Set M}
    (frame : Idx → (y : M) → TangentSpace I y)
    (hframe : IsLocalFrameOn I E (1 : WithTop ℕ∞) frame u)
    (hu : IsOpen u)
    (horthU : ∀ y : M, y ∈ u → ∀ i j : Idx,
      (S.base.metric (t : Real)).inner y (frame i y) (frame j y) =
        if i = j then (1 : Real) else 0)
    (baseDt : Real → M → (Fin 4 → Idx) → Real)
    (chrDt : Real → M → Idx → Idx → Idx → Real)
    (hrm : ∀ (y : M), y ∈ u → ∀ m : Fin 4 → Idx,
      HasDerivWithinAt (fun s : Real => lfBase (I := I) S frame s y m)
        (baseDt (t : Real) y m) D.carrier (t : Real))
    (hchr : ∀ (y : M), y ∈ u → ∀ i a p : Idx,
      HasDerivWithinAt (fun s : Real => lfChr (I := I) S frame hframe s y i a p)
        (chrDt (t : Real) y i a p) D.carrier (t : Real))
    (hchrId : ∀ (y : M), y ∈ u → ∀ i j p : Idx,
      chrDt (t : Real) y i j p =
        - ricciCovDerivCompInFrame (I := I) S frame (t : Real) y i j p
        - ricciCovDerivCompInFrame (I := I) S frame (t : Real) y j i p
        + ricciCovDerivCompInFrame (I := I) S frame (t : Real) y p i j)
    (hswap : ∀ (y : M), y ∈ u → ∀ (k' : ℕ) (d : Idx)
        (m : Fin (4 + k') → Idx),
      HasDerivWithinAt
        (fun s : Real =>
          mvfderiv (I := I)
            (fun z : M =>
              iteratedRmComp (I := I) frame (lfChr (I := I) S frame hframe)
                (lfBase (I := I) S frame) k' s z m) y (frame d y))
        (mvfderiv (I := I)
          (fun z : M =>
            iteratedRmCompDt (I := I) frame (lfChr (I := I) S frame hframe) chrDt
              (lfBase (I := I) S frame) baseDt k' (t : Real) z m) y (frame d y))
        D.carrier (t : Real))
    (Tk : Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (n := (∞ : WithTop ℕ∞)) (4 + k))
    (hTk : StarSum2Cost (I := I) Idx S (t : Real) k Tk
      (rmResidualCost (Fintype.card Idx) k))
    (hIH : ∀ (y : M) (hy : y ∈ u) (I0 : Fin (4 + k) → Idx),
      HasDerivWithinAt
        (fun r : Real =>
          tensor0SComponent (I := I) (nablaKRm04Field (I := I) S r k y)
            (fun i => frame i y) I0)
        (tensor0SComponent (I := I)
          (metricTrace0S2TensorInBasis (I := I) (hframe.toBasisAt hy)
              (identityInvMetric (Idx := Idx))
              (nablaKRm04Field (I := I) S (t : Real) (k + 2) y) + Tk y)
          (fun i => frame i y) I0)
        D.carrier (t : Real)) :
    ∃ T : Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
        (n := (∞ : WithTop ℕ∞)) (4 + (k + 1)),
      StarSum2Cost (I := I) Idx S (t : Real) (k + 1) T
          (rmResidualCost (Fintype.card Idx) (k + 1)) ∧
      ∀ (y : M) (hy : y ∈ u) (I0 : Fin (4 + (k + 1)) → Idx),
        HasDerivWithinAt
          (fun r : Real =>
            tensor0SComponent (I := I) (nablaKRm04Field (I := I) S r (k + 1) y)
              (fun i => frame i y) I0)
          (tensor0SComponent (I := I)
            (metricTrace0S2TensorInBasis (I := I) (hframe.toBasisAt hy)
                (identityInvMetric (Idx := Idx))
                (nablaKRm04Field (I := I) S (t : Real) (k + 1 + 2) y) + T y)
            (fun i => frame i y) I0)
          D.carrier (t : Real) := by
  refine ⟨resStarNext (I := I) S t k Tk, ?_⟩
  exact resStarNext_spec (I := I) S k t frame hframe hu horthU
    baseDt chrDt hrm hchr hchrId hswap Tk hTk hIH


def resStarCost : ℕ → Real
  | 0 => 108
  | k + 1 => 2 * resStarCost k + commStarCost 3 k + gammaStarCost k

private theorem gammaCost_eq (k : ℕ) :
    gammaStarCost k = rmGammaCost 3 k := by
  norm_num [gammaStarCost, rmGammaCost]

private theorem resCost_eq (k : ℕ) :
    resStarCost k = rmResidualCost 3 k := by
  induction k with
  | zero => norm_num [resStarCost, rmResidualCost]
  | succ k ih =>
      simp only [resStarCost, rmResidualCost]
      rw [ih, gammaCost_eq]

open DifferentialGeometry.Dim3Reaction in
omit [I.Boundaryless] in
omit [Module.Finite ℝ E] in
omit [SigmaCompactSpace M] in
theorem resStarLFU
    [Module.Finite ℝ E]
    (S : SolutionOn (I := I) (M := M) D)
    (k : ℕ) (t : RealTimeInterval.RegularTime D)
    {u : Set M}
    (frame : Fin 3 → (y : M) → TangentSpace I y)
    (hframe : IsLocalFrameOn I E (1 : WithTop ℕ∞) frame u)
    (hu : IsOpen u)
    (hdim : ∀ y : M, Module.finrank Real (TangentSpace I y) = 3)
    (horthU : ∀ y : M, y ∈ u → ∀ i j : Fin 3,
      (S.base.metric (t : Real)).inner y (frame i y) (frame j y) = if i = j then (1 : Real) else 0)
    (hbase : ∀ (y : M) (bas : Module.Basis (Fin 3) Real (TangentSpace I y))
        (_horth : ∀ i j : Fin 3,
          (S.base.metric (t : Real)).inner y (bas i) (bas j) = if i = j then (1 : Real) else 0)
        (I0 : Fin 4 → Fin 3),
        HasDerivWithinAt
          (fun r : Real => S.base.rm04 r y (fun p => bas (I0 p)))
          (tensor0SComponent (I := I)
              (metricTrace0S2TensorInBasis (I := I) bas (identityInvMetric (Idx := Fin 3))
                (nablaKRm04Field (I := I) S (t : Real) 2 y)) (fun i => bas i) I0
            + (-2 * (Bt (fun i j => S.ricciAt (t : Real) y (vec2 (I := I) (bas i) (bas j)))
                      (I0 0) (I0 1) (I0 2) (I0 3)
                    - Bt (fun i j => S.ricciAt (t : Real) y (vec2 (I := I) (bas i) (bas j)))
                      (I0 0) (I0 1) (I0 3) (I0 2)
                    + Bt (fun i j => S.ricciAt (t : Real) y (vec2 (I := I) (bas i) (bas j)))
                      (I0 0) (I0 2) (I0 1) (I0 3)
                    - Bt (fun i j => S.ricciAt (t : Real) y (vec2 (I := I) (bas i) (bas j)))
                      (I0 0) (I0 3) (I0 1) (I0 2))
                - drift (fun i j => S.ricciAt (t : Real) y (vec2 (I := I) (bas i) (bas j)))
                      (I0 0) (I0 1) (I0 2) (I0 3)))
          D.carrier (t : Real))
    (baseDt : Real → M → (Fin 4 → Fin 3) → Real)
    (chrDt : Real → M → Fin 3 → Fin 3 → Fin 3 → Real)
    (hrm : ∀ (y : M), y ∈ u → ∀ m : Fin 4 → Fin 3,
      HasDerivWithinAt (fun s : Real => lfBase (I := I) S frame s y m)
        (baseDt (t : Real) y m) D.carrier (t : Real))
    (hchr : ∀ (y : M), y ∈ u → ∀ i a p : Fin 3,
      HasDerivWithinAt (fun s : Real => lfChr (I := I) S frame hframe s y i a p)
        (chrDt (t : Real) y i a p) D.carrier (t : Real))
    (hchrId : ∀ (y : M), y ∈ u → ∀ i j p : Fin 3,
      chrDt (t : Real) y i j p =
        - ricciCovDerivCompInFrame (I := I) S frame (t : Real) y i j p
        - ricciCovDerivCompInFrame (I := I) S frame (t : Real) y j i p
        + ricciCovDerivCompInFrame (I := I) S frame (t : Real) y p i j)
    (hswap : ∀ (y : M), y ∈ u → ∀ (k' : ℕ) (d : Fin 3) (m : Fin (4 + k') → Fin 3),
      HasDerivWithinAt
        (fun s : Real =>
          mvfderiv (I := I)
            (fun z : M =>
              iteratedRmComp (I := I) frame (lfChr (I := I) S frame hframe)
                (lfBase (I := I) S frame)
                k' s z m) y (frame d y))
        (mvfderiv (I := I)
          (fun z : M =>
            iteratedRmCompDt (I := I) frame (lfChr (I := I) S frame hframe) chrDt
              (lfBase (I := I) S frame) baseDt k' (t : Real) z m) y (frame d y))
        D.carrier (t : Real)) :
    ∃ T : Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
        (n := (∞ : WithTop ℕ∞)) (4 + k),
      StarSum2Cost (I := I) (Fin 3) S (t : Real) k T (resStarCost k) ∧
      ∀ (y : M) (hy : y ∈ u) (I0 : Fin (4 + k) → Fin 3),
        HasDerivWithinAt
          (fun r : Real =>
            tensor0SComponent (I := I) (nablaKRm04Field (I := I) S r k y) (fun i => frame i y) I0)
          (tensor0SComponent (I := I)
            (metricTrace0S2TensorInBasis (I := I) (hframe.toBasisAt hy)
                (identityInvMetric (Idx := Fin 3))
                (nablaKRm04Field (I := I) S (t : Real) (k + 2) y) + T y)
            (fun i => frame i y) I0)
          D.carrier (t : Real) := by
  classical
  induction k with
  | zero =>
      refine ⟨e0Field (I := I) S (t : Real), ?_, fun y hy I0 => ?_⟩
      · simpa [resStarCost] using e0Field_cost (I := I) S (t : Real)
      obtain ⟨_, _, hcomp⟩ := residualStarSum_zero (I := I) S t hdim hbase
      have horthy : ∀ i j : Fin 3,
          (S.base.metric (t : Real)).inner y ((hframe.toBasisAt hy) i) ((hframe.toBasisAt hy) j)
            = if i = j then (1 : Real) else 0 := by
        intro i j
        rw [hframe.toBasisAt_coe hy i, hframe.toBasisAt_coe hy j]
        exact horthU y hy i j
      have hb := hcomp y (hframe.toBasisAt hy) horthy I0
      simpa only [hframe.toBasisAt_coe hy] using hb
  | succ k _ih =>
      obtain ⟨Tk, hTk, hIH⟩ := _ih
      have hTk' : StarSum2Cost (I := I) (Fin 3) S (t : Real) k Tk
          (rmResidualCost (Fintype.card (Fin 3)) k) := by
        rw [Fintype.card_fin, ← resCost_eq]
        exact hTk
      obtain ⟨T, hT, hderiv⟩ :=
        resStarSucc (I := I) S k t frame hframe hu horthU baseDt chrDt
          hrm hchr hchrId hswap Tk hTk' hIH
      refine ⟨T, ?_, hderiv⟩
      rw [resCost_eq]
      simpa only [Fintype.card_fin] using hT

end DifferentialGeometry.PDE.RicciFlow
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Evolution/Curvature/Derivatives/StarSum/TimeRecursion.lean ======
