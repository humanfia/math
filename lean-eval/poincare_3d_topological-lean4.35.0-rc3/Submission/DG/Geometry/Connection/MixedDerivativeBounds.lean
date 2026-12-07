-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Geometry/Metric/Convergence/Coordinates/ConnectionComparison.lean, DifferentialGeometry/Geometry/Connection/MixedDerivativeBounds.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Geometry.Metric.Convergence.CovariantDerivative.IteratedComponents
import Submission.DG.Geometry.Metric.Convergence.Coordinates.Control
import Submission.DG.Geometry.Connection.LeviCivita.LoweredDifference
import Submission.DG.Geometry.Metric.Convergence.CovariantDerivative.Self
import Submission.DG.Geometry.Metric.Convergence.Coordinates.GoodFrame
import Submission.DG.Geometry.Metric.Convergence.DerivativeNorm.Arity
import Submission.DG.Geometry.Metric.Convergence.DerivativeNorm.Product
import Submission.DG.Geometry.Metric.TensorInner.Cotangent.Riemannian
import Submission.DG.Geometry.Coordinates.Connection.Christoffel

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Geometry/Metric/Convergence/Coordinates/ConnectionComparison.lean ======
section

open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.PDE.RicciFlow

open Bundle DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Tensor.Coordinates
open DifferentialGeometry.CheegerGromovCompactness

open scoped Manifold ContDiff BigOperators

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
variable [FiniteDimensional Real E]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H} [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [IsManifold I 1 M] [IsManifold I 2 M]
variable [CompleteSpace E] [SigmaCompactSpace M] [T2Space M]
variable {Idx : Type*} [Fintype Idx] [DecidableEq Idx]

def akAct {q : ℕ} (A : (Fin (2 + 1) → Idx) → Real) (B : (Fin q → Idx) → Real) :
    (Fin (q + 1) → Idx) → Real :=
  fun n => ∑ s : Fin q, ∑ p : Idx,
    A ![n 0, Fin.tail n s, p] * B (Function.update (Fin.tail n) s p)

omit [DecidableEq Idx] in
theorem covStep_chr_convert {q : ℕ}
    (ext : (Fin q → Idx) → Idx → Real)
    (chrR chrK : Idx → Idx → Idx → Real)
    (B : (Fin q → Idx) → Real) (n : Fin (q + 1) → Idx) :
    covDerivStepComp ext chrR B n =
      covDerivStepComp ext chrK B n +
        akAct (fun m => chrK (m 0) (m 1) (m 2) - chrR (m 0) (m 1) (m 2)) B n := by
  unfold covDerivStepComp akAct
  have hdiff : (∑ s : Fin q, ∑ p : Idx,
        (fun m : Fin (2 + 1) → Idx =>
            chrK (m 0) (m 1) (m 2) - chrR (m 0) (m 1) (m 2))
          ![n 0, Fin.tail n s, p] * B (Function.update (Fin.tail n) s p)) =
      (∑ s : Fin q, ∑ p : Idx,
        chrK (n 0) (Fin.tail n s) p * B (Function.update (Fin.tail n) s p)) -
      (∑ s : Fin q, ∑ p : Idx,
        chrR (n 0) (Fin.tail n s) p * B (Function.update (Fin.tail n) s p)) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun p _ => ?_
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
      Matrix.cons_val_two, Matrix.tail_cons]
    ring
  rw [hdiff]
  ring

def akInnerPerm {q : ℕ} (s : Fin (q + 1)) : Equiv.Perm (Fin (q + 1)) :=
  ((finRotate (q + 1)).symm).trans (Equiv.swap s (Fin.last q))

theorem akInnerPerm_zero {q : ℕ} (s : Fin (q + 1)) :
    akInnerPerm s 0 = s := by
  have h0 : (finRotate (q + 1)).symm 0 = Fin.last q := by
    rw [Equiv.symm_apply_eq, finRotate_apply, Fin.last_add_one]
  rcases eq_or_ne s (Fin.last q) with rfl | hs
  · simp [akInnerPerm, h0]
  · simp [akInnerPerm, h0, Equiv.swap_apply_right]

theorem akInnerPerm_succ {q : ℕ} (s : Fin (q + 1)) (i : Fin q) :
    akInnerPerm s i.succ =
      if Fin.castSucc i = s then Fin.last q else Fin.castSucc i := by
  have hrot : (finRotate (q + 1)).symm i.succ = Fin.castSucc i := by
    rw [Equiv.symm_apply_eq, finRotate_apply]
    exact Fin.ext (by
      rw [Fin.val_add_one_of_lt (Fin.castSucc_lt_last i)]
      simp)
  rcases eq_or_ne (Fin.castSucc i) s with h | h
  · simp [akInnerPerm, hrot, h]
  · have hlast : Fin.castSucc i ≠ Fin.last q := (Fin.castSucc_lt_last i).ne
    simp [akInnerPerm, hrot, Equiv.swap_apply_of_ne_of_ne h hlast, h]

def akSlotEquiv {q : ℕ} (s : Fin (q + 1)) : Fin (2 + q) ≃ Fin (q + 1 + 1) :=
  (finCongr (show 2 + q = q + 1 + 1 by omega)).trans (frontExtendEquiv (akInnerPerm s))

theorem akSlotEquiv_castAdd0 {q : ℕ} (s : Fin (q + 1)) :
    akSlotEquiv s (Fin.castAdd q (0 : Fin 2)) = 0 := by
  have h : (finCongr (show 2 + q = q + 1 + 1 by omega)
      (Fin.castAdd q (0 : Fin 2)) : Fin (q + 1 + 1)) = 0 := Fin.ext (by simp)
  simp [akSlotEquiv, h, frontExtendEquiv_zero]

theorem akSlotEquiv_castAdd1 {q : ℕ} (s : Fin (q + 1)) :
    akSlotEquiv s (Fin.castAdd q (1 : Fin 2)) = s.succ := by
  have h : (finCongr (show 2 + q = q + 1 + 1 by omega)
      (Fin.castAdd q (1 : Fin 2)) : Fin (q + 1 + 1)) = (0 : Fin (q + 1)).succ :=
    Fin.ext (by simp)
  rw [akSlotEquiv, Equiv.trans_apply, h, frontExtendEquiv_succ, akInnerPerm_zero]

theorem akSlotEquiv_natAdd {q : ℕ} (s : Fin (q + 1)) (i : Fin q) :
    akSlotEquiv s (Fin.natAdd 2 i) =
      (if Fin.castSucc i = s then Fin.last q else Fin.castSucc i).succ := by
  have h : (finCongr (show 2 + q = q + 1 + 1 by omega)
      (Fin.natAdd 2 i) : Fin (q + 1 + 1)) = (i.succ).succ :=
    Fin.ext (by simp)
  rw [akSlotEquiv, Equiv.trans_apply, h, frontExtendEquiv_succ, akInnerPerm_succ]

omit [DecidableEq Idx] in
theorem akActTerm_eq {q : ℕ} (A : (Fin (2 + 1) → Idx) → Real)
    (B : (Fin (q + 1) → Idx) → Real) (s : Fin (q + 1)) (n : Fin (q + 1 + 1) → Idx) :
    (∑ p : Idx, A ![n 0, Fin.tail n s, p] * B (Function.update (Fin.tail n) s p)) =
      contrTail A (fun w => B (fun j => w (Equiv.swap s (Fin.last q) j)))
        (fun j => n (akSlotEquiv s j)) := by
  classical
  rw [contrTail_apply]
  refine Finset.sum_congr rfl fun c _ => ?_
  congr 1
  · congr 1
    funext m
    refine Fin.lastCases ?_ (fun m' => ?_) m
    · rw [Fin.snoc_last]
      rfl
    · rw [Fin.snoc_castSucc]
      refine Fin.cases ?_ (fun m'' => ?_) m'
      · change (![n 0, Fin.tail n s, c] : Fin 3 → Idx) 0 =
          n (akSlotEquiv s (Fin.castAdd q (0 : Fin 2)))
        rw [akSlotEquiv_castAdd0]
        rfl
      · have hm : m'' = 0 := Subsingleton.elim _ _
        subst hm
        change (![n 0, Fin.tail n s, c] : Fin 3 → Idx) 1 =
          n (akSlotEquiv s (Fin.castAdd q (1 : Fin 2)))
        rw [akSlotEquiv_castAdd1]
        rfl
  · congr 1
    funext j
    rcases eq_or_ne j s with rfl | hjs
    · rw [Function.update_self, Equiv.swap_apply_left, Fin.snoc_last]
    · rw [Function.update_of_ne hjs]
      rcases Fin.eq_castSucc_or_eq_last j with ⟨j', rfl⟩ | rfl
      · have hjl : Fin.castSucc j' ≠ Fin.last q := (Fin.castSucc_lt_last j').ne
        rw [Equiv.swap_apply_of_ne_of_ne hjs hjl, Fin.snoc_castSucc,
          show n (akSlotEquiv s (Fin.natAdd 2 j')) = n ((Fin.castSucc j').succ) from by
            rw [akSlotEquiv_natAdd, ite_eq_right hjs]]
        rfl
      · rw [Equiv.swap_apply_right]
        have hs : s ≠ Fin.last q := fun h => hjs h.symm
        rcases Fin.eq_castSucc_or_eq_last s with ⟨s', rfl⟩ | rfl
        · rw [Fin.snoc_castSucc,
            show n (akSlotEquiv (Fin.castSucc s') (Fin.natAdd 2 s')) =
              n ((Fin.last q).succ) from by
              rw [akSlotEquiv_natAdd, ite_eq_left rfl]]
          rfl
        · exact absurd rfl hs

omit [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ M] [IsManifold I 1 M]
    [IsManifold I 2 M] [CompleteSpace E] [SigmaCompactSpace M] [T2Space M] in
private theorem contMDiffOn_finsetSum' {ι : Type*} {u : Set M} (t : Finset ι)
    (F : ι → M → Real)
    (hF : ∀ i ∈ t, ContMDiffOn I 𝓘(ℝ, ℝ) ∞ (F i) u) :
    ContMDiffOn I 𝓘(ℝ, ℝ) ∞ (fun y => ∑ i ∈ t, F i y) u := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using contMDiffOn_const (c := (0 : ℝ))
  | insert a s has ih =>
    have hsum : (fun y => ∑ i ∈ insert a s, F i y) =
        fun y => F a y + ∑ i ∈ s, F i y := by
      funext y
      rw [Finset.sum_insert has]
    rw [hsum]
    exact (hF a (Finset.mem_insert_self a s)).add
      (ih fun i hi => hF i (Finset.mem_insert_of_mem hi))

omit [I.Boundaryless] [IsManifold I 2 M] [CompleteSpace E] [SigmaCompactSpace M]
    [DecidableEq Idx] in
theorem iterCovComp_sum {r : ℕ} {u : Set M} (hu : IsOpen u)
    (frame : Idx → (x : M) → TangentSpace I x)
    (chr : M → Idx → Idx → Idx → Real)
    {ι : Type*} (t : Finset ι) (F : ι → M → (Fin r → Idx) → Real)
    (hframe : ∀ d : Idx, ContMDiffOn I (I.prod 𝓘(ℝ, E)) ∞
      (fun y => TotalSpace.mk' E (E := TangentSpace I) y (frame d y)) u)
    (hchr : ∀ d i j : Idx, ContMDiffOn I 𝓘(ℝ, ℝ) ∞ (fun y => chr y d i j) u)
    (hF : ∀ i ∈ t, ∀ m : Fin r → Idx, ContMDiffOn I 𝓘(ℝ, ℝ) ∞ (fun y => F i y m) u)
    (a : ℕ) :
    ∀ y ∈ u, ∀ n : Fin (r + a) → Idx,
      iterCovComp (I := I) frame chr (fun z k => ∑ i ∈ t, F i z k) a y n =
        ∑ i ∈ t, iterCovComp (I := I) frame chr (F i) a y n := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    intro y hy n
    have hzero : (fun (z : M) (k : Fin r → Idx) => ∑ i ∈ (∅ : Finset ι), F i z k) =
        fun z k => (0 : ℝ) * (0 : ℝ) := by
      funext z k
      simp
    rw [hzero,
      iterCovComp_smul hu frame chr 0 (fun _ _ => (0 : ℝ)) hframe hchr
        (fun m => contMDiffOn_const) a y hy n]
    simp
  | insert b s hbs ih =>
    intro y hy n
    have hsplit : (fun (z : M) (k : Fin r → Idx) => ∑ i ∈ insert b s, F i z k) =
        fun z k => F b z k + ∑ i ∈ s, F i z k := by
      funext z k
      rw [Finset.sum_insert hbs]
    rw [hsplit,
      iterCovComp_add hu frame chr (F b) (fun z k => ∑ i ∈ s, F i z k) hframe hchr
        (hF b (Finset.mem_insert_self b s))
        (fun m => contMDiffOn_finsetSum' s (fun i y => F i y m)
          (fun i hi => hF i (Finset.mem_insert_of_mem hi) m)) a y hy n,
      ih (fun i hi => hF i (Finset.mem_insert_of_mem hi)) y hy n,
      Finset.sum_insert hbs]

omit [DecidableEq Idx] in
theorem compL2_sum_le {r : ℕ} {ι : Type*} (t : Finset ι)
    (F : ι → (Fin r → Idx) → Real) :
    compL2 (fun n => ∑ i ∈ t, F i n) ≤ ∑ i ∈ t, compL2 (F i) := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    have : compL2 (fun _ : Fin r → Idx => (0 : ℝ)) = 0 := by
      simp [compL2, compL2Sq]
    exact le_of_eq this
  | insert b s hbs ih =>
    simp only [Finset.sum_insert hbs]
    exact le_trans (compL2_add_le (F b) (fun n => ∑ i ∈ s, F i n))
      (add_le_add le_rfl ih)

omit [I.Boundaryless] [IsManifold I 2 M] [CompleteSpace E] [SigmaCompactSpace M]
    [DecidableEq Idx] in
theorem compL2_akAct_le {q : ℕ} {u : Set M} (hu : IsOpen u)
    (frame : Idx → (x : M) → TangentSpace I x)
    (chr : M → Idx → Idx → Idx → Real)
    (hframe : ∀ d : Idx, ContMDiffOn I (I.prod 𝓘(ℝ, E)) ∞
      (fun y => TotalSpace.mk' E (E := TangentSpace I) y (frame d y)) u)
    (hchr : ∀ d i j : Idx, ContMDiffOn I 𝓘(ℝ, ℝ) ∞ (fun y => chr y d i j) u)
    (A : M → (Fin (2 + 1) → Idx) → Real) (B : M → (Fin (q + 1) → Idx) → Real)
    (hA : ∀ k : Fin (2 + 1) → Idx, ContMDiffOn I 𝓘(ℝ, ℝ) ∞ (fun y => A y k) u)
    (hB : ∀ k : Fin (q + 1) → Idx, ContMDiffOn I 𝓘(ℝ, ℝ) ∞ (fun y => B y k) u)
    (a : ℕ) {y : M} (hy : y ∈ u) :
    compL2 (iterCovComp (I := I) frame chr (fun z => akAct (A z) (B z)) a y) ≤
      (q + 1 : ℝ) * ∑ c ∈ Finset.range (a + 1), (a.choose c : Real) *
        compL2 (iterCovCompU (I := I) frame chr A c y) *
        compL2 (iterCovComp (I := I) frame chr B (a - c) y) := by
  classical
  have hbase : (fun z => akAct (A z) (B z)) =
      fun z (n : Fin (q + 1 + 1) → Idx) => ∑ s : Fin (q + 1),
        contrTail (A z) (fun w => B z (fun j => w (Equiv.swap s (Fin.last q) j)))
          (fun j => n (akSlotEquiv s j)) := by
    funext z n
    unfold akAct
    exact Finset.sum_congr rfl fun s _ => akActTerm_eq (A z) (B z) s n
  have hFsm : ∀ s : Fin (q + 1), ∀ k : Fin (q + 1 + 1) → Idx,
      ContMDiffOn I 𝓘(ℝ, ℝ) ∞
        (fun z => contrTail (A z)
          (fun w => B z (fun j => w (Equiv.swap s (Fin.last q) j)))
          (fun j => k (akSlotEquiv s j))) u :=
    fun s k => contMDiffOn_contrTail _ _ hA
      (fun k' => hB (fun j => k' (Equiv.swap s (Fin.last q) j))) _
  rw [hbase]
  have htower := iterCovComp_sum hu frame chr Finset.univ
    (fun (s : Fin (q + 1)) (z : M) (n : Fin (q + 1 + 1) → Idx) =>
      contrTail (A z) (fun w => B z (fun j => w (Equiv.swap s (Fin.last q) j)))
        (fun j => n (akSlotEquiv s j)))
    hframe hchr (fun s _ => hFsm s) a y hy
  calc compL2 (iterCovComp (I := I) frame chr
        (fun z n => ∑ s : Fin (q + 1),
          contrTail (A z) (fun w => B z (fun j => w (Equiv.swap s (Fin.last q) j)))
            (fun j => n (akSlotEquiv s j))) a y)
      = compL2 (fun n : Fin (q + 1 + 1 + a) → Idx => ∑ s : Fin (q + 1),
          iterCovComp (I := I) frame chr
            (fun z (nn : Fin (q + 1 + 1) → Idx) =>
              contrTail (A z) (fun w => B z (fun j => w (Equiv.swap s (Fin.last q) j)))
                (fun j => nn (akSlotEquiv s j))) a y n) :=
        congrArg compL2 (funext fun n => htower n)
    _ ≤ ∑ s : Fin (q + 1), compL2 (iterCovComp (I := I) frame chr
          (fun z (nn : Fin (q + 1 + 1) → Idx) =>
            contrTail (A z) (fun w => B z (fun j => w (Equiv.swap s (Fin.last q) j)))
              (fun j => nn (akSlotEquiv s j))) a y) :=
        compL2_sum_le Finset.univ _
    _ ≤ ∑ _s : Fin (q + 1), ∑ c ∈ Finset.range (a + 1), (a.choose c : Real) *
          compL2 (iterCovCompU (I := I) frame chr A c y) *
          compL2 (iterCovComp (I := I) frame chr B (a - c) y) := by
        refine Finset.sum_le_sum fun s _ => ?_
        rw [compL2_iterCovComp_compReindex (akSlotEquiv s) frame chr
          (fun z => contrTail (A z)
            (fun w => B z (fun j => w (Equiv.swap s (Fin.last q) j)))) a y]
        refine le_trans (compL2_iterCovComp_contrTail_le hu frame chr hframe hchr a A
          (fun z (w : Fin (q + 1) → Idx) => B z (fun j => w (Equiv.swap s (Fin.last q) j)))
          hA (fun k' => hB (fun j => k' (Equiv.swap s (Fin.last q) j))) hy)
          (le_of_eq ?_)
        refine Finset.sum_congr rfl fun c _ => ?_
        rw [compL2_iterCovComp_compReindex (Equiv.swap s (Fin.last q)) frame chr B (a - c) y]
    _ = (q + 1 : ℝ) * ∑ c ∈ Finset.range (a + 1), (a.choose c : Real) *
          compL2 (iterCovCompU (I := I) frame chr A c y) *
          compL2 (iterCovComp (I := I) frame chr B (a - c) y) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        push_cast
        ring

omit [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ M] [IsManifold I 1 M]
    [IsManifold I 2 M] [CompleteSpace E] [SigmaCompactSpace M] [T2Space M] in
omit [DecidableEq Idx] in
theorem iterCov_chr_convert {q : ℕ}
    (frame : Idx → (x : M) → TangentSpace I x)
    (chrR chrK : M → Idx → Idx → Idx → Real)
    (B : M → (Fin q → Idx) → Real) (y : M) (n : Fin (q + 1) → Idx) :
    iterCovComp (I := I) frame chrR B 1 y n =
      iterCovComp (I := I) frame chrK B 1 y n +
        akAct (fun m => chrK y (m 0) (m 1) (m 2) - chrR y (m 0) (m 1) (m 2)) (B y) n := by
  simp only [iterCovComp_succ, iterCovComp_zero]
  exact covStep_chr_convert _ _ _ _ n

omit [I.Boundaryless] [IsManifold I 2 M] [CompleteSpace E] [SigmaCompactSpace M]
    [DecidableEq Idx] in
theorem exists_iterated_covariant_component_bound_of_connection_change {u : Set M} (hu : IsOpen u)
    (frame : Idx → (x : M) → TangentSpace I x)
    (chrR chrK : M → Idx → Idx → Idx → Real)
    (hframe : ∀ d : Idx, ContMDiffOn I (I.prod 𝓘(ℝ, E)) ∞
      (fun y => TotalSpace.mk' E (E := TangentSpace I) y (frame d y)) u)
    (hchrR : ∀ d i j : Idx, ContMDiffOn I 𝓘(ℝ, ℝ) ∞ (fun y => chrR y d i j) u)
    (hchrK : ∀ d i j : Idx, ContMDiffOn I 𝓘(ℝ, ℝ) ∞ (fun y => chrK y d i j) u)
    (L : ℕ) (CA : ℕ → ℝ) (hCA0 : ∀ c, 0 ≤ CA c)
    (hCA : ∀ c, c < L → ∀ y ∈ u,
      compL2 (iterCovCompU (I := I) frame chrR
        (fun z (m : Fin (2 + 1) → Idx) =>
          chrK z (m 0) (m 1) (m 2) - chrR z (m 0) (m 1) (m 2)) c y) ≤ CA c)
    (a : ℕ) :
    a ≤ L → ∀ {Q : ℕ} (B : M → (Fin (Q + 1) → Idx) → Real),
      (∀ k : Fin (Q + 1) → Idx, ContMDiffOn I 𝓘(ℝ, ℝ) ∞ (fun y => B y k) u) →
      ∀ (S : ℕ → ℝ),
      (∀ j, j ≤ a → ∀ y ∈ u, compL2 (iterCovComp (I := I) frame chrK B j y) ≤ S j) →
      ∃ C, 0 ≤ C ∧ ∀ y ∈ u,
        compL2 (iterCovComp (I := I) frame chrR B a y) ≤ C := by
  induction a using Nat.strong_induction_on with
  | _ a ih =>
    intro haL Q B hB S hKt
    classical
    cases a with
    | zero =>
      refine ⟨max (S 0) 0, le_max_right _ _, fun y hy => ?_⟩
      have h := hKt 0 le_rfl y hy
      rw [iterCovComp_zero] at h ⊢
      exact le_trans h (le_max_left _ _)
    | succ a' =>
      have hakSm : ∀ k : Fin (2 + 1) → Idx, ContMDiffOn I 𝓘(ℝ, ℝ) ∞
          (fun y => chrK y (k 0) (k 1) (k 2) - chrR y (k 0) (k 1) (k 2)) u :=
        fun k => (hchrK (k 0) (k 1) (k 2)).sub (hchrR (k 0) (k 1) (k 2))
      have hB'sm : ∀ k : Fin (Q + 1 + 1) → Idx, ContMDiffOn I 𝓘(ℝ, ℝ) ∞
          (fun y => iterCovComp (I := I) frame chrK B 1 y k) u :=
        iterCovComp_contMDiffOn hu frame chrK B hframe hchrK hB 1
      have hakActSm : ∀ k : Fin (Q + 1 + 1) → Idx, ContMDiffOn I 𝓘(ℝ, ℝ) ∞
          (fun y => akAct
            (fun m => chrK y (m 0) (m 1) (m 2) - chrR y (m 0) (m 1) (m 2)) (B y) k) u := by
        intro k
        have hexp : (fun y => akAct
            (fun m => chrK y (m 0) (m 1) (m 2) - chrR y (m 0) (m 1) (m 2)) (B y) k) =
          fun y => ∑ s : Fin (Q + 1), ∑ p : Idx,
            (chrK y ((![k 0, Fin.tail k s, p] : Fin 3 → Idx) 0)
                ((![k 0, Fin.tail k s, p] : Fin 3 → Idx) 1)
                ((![k 0, Fin.tail k s, p] : Fin 3 → Idx) 2) -
              chrR y ((![k 0, Fin.tail k s, p] : Fin 3 → Idx) 0)
                ((![k 0, Fin.tail k s, p] : Fin 3 → Idx) 1)
                ((![k 0, Fin.tail k s, p] : Fin 3 → Idx) 2)) *
              B y (Function.update (Fin.tail k) s p) := rfl
        rw [hexp]
        exact contMDiffOn_finsetSum' _ _ fun s _ =>
          contMDiffOn_finsetSum' _ _ fun p _ =>
            (hakSm ![k 0, Fin.tail k s, p]).mul (hB _)
      have hKt' : ∀ j, j ≤ a' → ∀ y ∈ u,
          compL2 (iterCovComp (I := I) frame chrK
            (fun z => iterCovComp (I := I) frame chrK B 1 z) j y) ≤ S (j + 1) := by
        intro j hj y hy
        rw [← compL2_iterCovComp_shift frame chrK B j y]
        exact hKt (j + 1) (by omega) y hy
      obtain ⟨C1, hC10, hC1⟩ := ih a' (Nat.lt_succ_self a') (by omega)
        (fun z => iterCovComp (I := I) frame chrK B 1 z) hB'sm (fun j => S (j + 1)) hKt'
      have hmixc : ∀ c, c ≤ a' → ∃ C, 0 ≤ C ∧ ∀ y ∈ u,
          compL2 (iterCovComp (I := I) frame chrR B (a' - c) y) ≤ C :=
        fun c hc => ih (a' - c) (by omega) (by omega) B hB S (fun j hj => hKt j (by omega))
      choose! Cm hCm0 hCmB using hmixc
      have hsumnn : (0 : ℝ) ≤ ∑ c ∈ Finset.range (a' + 1),
          (a'.choose c : ℝ) * CA c * Cm c :=
        Finset.sum_nonneg fun c hc =>
          mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hCA0 c))
            (hCm0 c (Nat.lt_succ_iff.mp (Finset.mem_range.mp hc)))
      refine ⟨C1 + (Q + 1 : ℝ) * ∑ c ∈ Finset.range (a' + 1),
        (a'.choose c : ℝ) * CA c * Cm c,
        add_nonneg hC10 (mul_nonneg (by positivity) hsumnn), fun y hy => ?_⟩
      calc compL2 (iterCovComp (I := I) frame chrR B (a' + 1) y)
          = compL2 (iterCovComp (I := I) frame chrR
              (fun z => iterCovComp (I := I) frame chrR B 1 z) a' y) :=
            compL2_iterCovComp_shift frame chrR B a' y
        _ = compL2 (iterCovComp (I := I) frame chrR
              (fun z (n : Fin (Q + 1 + 1) → Idx) =>
                iterCovComp (I := I) frame chrK B 1 z n +
                  akAct (fun m => chrK z (m 0) (m 1) (m 2) - chrR z (m 0) (m 1) (m 2))
                    (B z) n) a' y) := by
            refine congrArg compL2 (iterCovComp_congr_on hu frame chrR ?_ a' y hy)
            intro z _
            funext n
            exact iterCov_chr_convert frame chrR chrK B z n
        _ = compL2 (fun n : Fin (Q + 1 + 1 + a') → Idx =>
              iterCovComp (I := I) frame chrR
                (fun z => iterCovComp (I := I) frame chrK B 1 z) a' y n +
              iterCovComp (I := I) frame chrR
                (fun z => akAct
                  (fun m => chrK z (m 0) (m 1) (m 2) - chrR z (m 0) (m 1) (m 2)) (B z))
                a' y n) :=
            congrArg compL2 (funext fun n => iterCovComp_add hu frame chrR _ _ hframe hchrR
              hB'sm hakActSm a' y hy n)
        _ ≤ compL2 (iterCovComp (I := I) frame chrR
              (fun z => iterCovComp (I := I) frame chrK B 1 z) a' y) +
            compL2 (iterCovComp (I := I) frame chrR
              (fun z => akAct
                (fun m => chrK z (m 0) (m 1) (m 2) - chrR z (m 0) (m 1) (m 2)) (B z))
              a' y) := compL2_add_le _ _
        _ ≤ C1 + (Q + 1 : ℝ) * ∑ c ∈ Finset.range (a' + 1),
              (a'.choose c : ℝ) * CA c * Cm c := by
            refine add_le_add (hC1 y hy) ?_
            refine le_trans (compL2_akAct_le hu frame chrR hframe hchrR
              (fun z (m : Fin (2 + 1) → Idx) =>
                chrK z (m 0) (m 1) (m 2) - chrR z (m 0) (m 1) (m 2)) B
              hakSm hB a' hy) ?_
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            refine Finset.sum_le_sum fun c hc => ?_
            have hc' : c ≤ a' := Nat.lt_succ_iff.mp (Finset.mem_range.mp hc)
            have h1 := hCA c (by omega) y hy
            have h2 := hCmB c hc' y hy
            calc (a'.choose c : ℝ) *
                  compL2 (iterCovCompU (I := I) frame chrR
                    (fun z (m : Fin (2 + 1) → Idx) =>
                      chrK z (m 0) (m 1) (m 2) - chrR z (m 0) (m 1) (m 2)) c y) *
                  compL2 (iterCovComp (I := I) frame chrR B (a' - c) y)
                ≤ (a'.choose c : ℝ) * CA c *
                  compL2 (iterCovComp (I := I) frame chrR B (a' - c) y) :=
                  mul_le_mul_of_nonneg_right
                    (mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)) (compL2_nonneg _)
              _ ≤ (a'.choose c : ℝ) * CA c * Cm c :=
                  mul_le_mul_of_nonneg_left h2
                    (mul_nonneg (Nat.cast_nonneg _) (hCA0 c))


omit [I.Boundaryless] in
omit [SigmaCompactSpace M] in
theorem exists_iterated_covariant_component_bound_under_metric_connection_change
    (e₀ : Trivialization E (TotalSpace.proj : TotalSpace E (TangentSpace I : M → Type _) → M))
    [MemTrivializationAtlas e₀]
    (gK gRef : SmoothRiemannianMetric I M) (basisE : Module.Basis Idx Real E)
    (C0 K : Real) (hK0 : 0 ≤ K)
    (hGinv : ∀ y ∈ e₀.baseSet, compL2 (ginvCompField (I := I) e₀ gK basisE y) ≤ C0)
    (L : ℕ)
    (hgK : ∀ y ∈ e₀.baseSet, ∀ j, 1 ≤ j → j ≤ L →
      compL2 (iterCovComp (I := I) (fun a y' => e₀.localFrame basisE a y')
        (fun y' => christoffelSymbolInFrame (leviCivitaConnectionOfMetric (I := I) gRef)
          (fun a y'' => e₀.localFrame basisE a y'')
          (e₀.isLocalFrameOn_localFrame_baseSet I 1 basisE) y')
        (frameComp0S (I := I) (metricTensorField (I := I) gK)
          (fun a y' => e₀.localFrame basisE a y')) j y) ≤ K)
    {Q : ℕ} (B : M → (Fin (Q + 1) → Idx) → Real)
    (hB : ∀ k : Fin (Q + 1) → Idx, ContMDiffOn I 𝓘(ℝ, ℝ) ∞ (fun y => B y k) e₀.baseSet)
    (a : ℕ) (haL : a ≤ L) (S : ℕ → ℝ)
    (hBk : ∀ j, j ≤ a → ∀ y ∈ e₀.baseSet,
      compL2 (iterCovComp (I := I) (fun a' y' => e₀.localFrame basisE a' y')
        (fun y' => christoffelSymbolInFrame (leviCivitaConnectionOfMetric (I := I) gK)
          (fun a'' y'' => e₀.localFrame basisE a'' y'')
          (e₀.isLocalFrameOn_localFrame_baseSet I 1 basisE) y') B j y) ≤ S j) :
    ∃ C, 0 ≤ C ∧ ∀ y ∈ e₀.baseSet,
      compL2 (iterCovComp (I := I) (fun a' y' => e₀.localFrame basisE a' y')
        (fun y' => christoffelSymbolInFrame (leviCivitaConnectionOfMetric (I := I) gRef)
          (fun a'' y'' => e₀.localFrame basisE a'' y'')
          (e₀.isLocalFrameOn_localFrame_baseSet I 1 basisE) y') B a y) ≤ C := by
  classical
  set frame : Idx → (x : M) → TangentSpace I x :=
    fun a' y' => e₀.localFrame basisE a' y' with hframedef
  set chrRf : M → Idx → Idx → Idx → Real := fun y' =>
    christoffelSymbolInFrame (leviCivitaConnectionOfMetric (I := I) gRef) frame
      (e₀.isLocalFrameOn_localFrame_baseSet I 1 basisE) y' with hchrRdef
  set chrKf : M → Idx → Idx → Idx → Real := fun y' =>
    christoffelSymbolInFrame (leviCivitaConnectionOfMetric (I := I) gK) frame
      (e₀.isLocalFrameOn_localFrame_baseSet I 1 basisE) y' with hchrKdef
  have hframeSm : ∀ d : Idx, ContMDiffOn I (I.prod 𝓘(ℝ, E)) ∞
      (fun y => TotalSpace.mk' E (E := TangentSpace I) y (frame d y)) e₀.baseSet :=
    fun d => frame_e_mdiffOn e₀ basisE d
  have hchrRsm : ∀ d i j : Idx, ContMDiffOn I 𝓘(ℝ, ℝ) ∞ (fun y => chrRf y d i j) e₀.baseSet :=
    fun d i j => lcChrist_e_mdiffOn e₀ gRef basisE d i j
  have hchrKsm : ∀ d i j : Idx, ContMDiffOn I 𝓘(ℝ, ℝ) ∞ (fun y => chrKf y d i j) e₀.baseSet :=
    fun d i j => lcChrist_e_mdiffOn e₀ gK basisE d i j
  have hCAex : ∀ c, c < L → ∃ Cc, 0 ≤ Cc ∧ ∀ y ∈ e₀.baseSet,
      compL2 (iterCovCompU (I := I) frame chrRf
        (fun z (m : Fin (2 + 1) → Idx) =>
          chrKf z (m 0) (m 1) (m 2) - chrRf z (m 0) (m 1) (m 2)) c y) ≤ Cc := by
    intro c hcL
    obtain ⟨Cc, hCc0, hCc⟩ := exists_connection_difference_component_bound_in_trivialization e₀ gK gRef basisE C0 K hGinv c
      (fun y' hy' j h1 h2 => hgK y' hy' j h1 (by omega))
    refine ⟨Cc * (1 + K), mul_nonneg hCc0 (by linarith), fun y hy => ?_⟩
    refine le_trans (hCc y hy) ?_
    refine mul_le_mul_of_nonneg_left ?_ hCc0
    have hgkc := hgK y hy (c + 1) (by omega) (by omega)
    linarith
  choose! CA hCA0 hCA using hCAex
  exact exists_iterated_covariant_component_bound_of_connection_change e₀.open_baseSet frame chrRf chrKf hframeSm hchrRsm hchrKsm
    L (fun c => max (CA c) 0) (fun c => le_max_right _ _)
    (fun c hc y hy => le_trans (hCA c hc y hy) (le_max_left _ _)) a haL B hB S hBk

end DifferentialGeometry.PDE.RicciFlow
end
end
-- ====== end DifferentialGeometry/Geometry/Metric/Convergence/Coordinates/ConnectionComparison.lean ======

-- ====== begin DifferentialGeometry/Geometry/Connection/MixedDerivativeBounds.lean ======
section


open Bundle Manifold Set Filter DifferentialGeometry
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.Tensor.Coordinates
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.CheegerGromovCompactness
open scoped Manifold ContDiff BigOperators Topology

set_option autoImplicit false
noncomputable section

namespace DifferentialGeometry.Geometry.Connection

private def mixedRecurrence (r : ℕ) (a b : ℝ) : ℕ → ℕ → ℝ
  | 0, _ => b
  | k + 1, l => mixedRecurrence r a b k (l + 1) +
      ((r + k : ℕ) : ℝ) * ∑ c ∈ Finset.range (l + 1),
        (l.choose c : ℝ) * a * mixedRecurrence r a b k (l - c)

private theorem mixedRecurrence_nonneg (r : ℕ) (a b : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (k l : ℕ) :
    0 ≤ mixedRecurrence r a b k l := by
  induction k generalizing l with
  | zero => exact hb
  | succ k ih =>
    change 0 ≤ mixedRecurrence r a b k (l + 1) +
      ((r + k : ℕ) : ℝ) * ∑ c ∈ Finset.range (l + 1),
        (l.choose c : ℝ) * a * mixedRecurrence r a b k (l - c)
    exact add_nonneg (ih (l + 1)) (mul_nonneg (by positivity)
      (Finset.sum_nonneg fun c _ => mul_nonneg
        (mul_nonneg (Nat.cast_nonneg _) ha) (ih (l - c))))

section Local

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [BoundarylessManifold I M] [T2Space M]
  {Idx : Type*} [Fintype Idx] [DecidableEq Idx]

omit [DecidableEq Idx] in
private theorem lowered_component_contraction
    (G g : SmoothRiemannianMetric I M)
    (frame : Idx → (x : M) → TangentSpace I x) {u : Set M}
    (hframe : IsLocalFrameOn I E 1 frame u) (hu : IsOpen u)
    {x : M} (hx : x ∈ u) (idx : Fin 3 → Idx) :
    frameComp0S (metricLoweredConnectionDifferenceField G g) frame x
        (fun i => idx (Equiv.swap (0 : Fin 3) 1 i)) =
      contrTail
        (fun m : Fin 3 → Idx =>
          christoffelSymbolInFrame (leviCivitaConnectionOfMetric g) frame hframe x
              (m 0) (m 1) (m 2) -
            christoffelSymbolInFrame (leviCivitaConnectionOfMetric G) frame hframe x
              (m 0) (m 1) (m 2))
        (frameComp0S (metricTensorField G) frame x) idx := by
  classical
  have hmd := ((hframe.contMDiffOn (idx 1)).contMDiffAt (hu.mem_nhds hx)).mdifferentiableAt
    (show (1 : WithTop ℕ∞) ≠ 0 by simp)
  rw [frameComp0S_apply]
  change G.inner x (PDE.DeTurck.connectionDifference g G x
    (frame (idx (Equiv.swap (0 : Fin 3) 1 0)) x)
    (frame (idx (Equiv.swap (0 : Fin 3) 1 1)) x))
    (frame (idx (Equiv.swap (0 : Fin 3) 1 2)) x) = _
  simp only [Equiv.swap_apply_left, Equiv.swap_apply_right,
    Equiv.swap_apply_of_ne_of_ne (by decide : (2 : Fin 3) ≠ 0) (by decide : (2 : Fin 3) ≠ 1)]
  change G.inner x
    ((CovariantDerivative.difference (leviCivitaConnectionOfMetric g)
      (leviCivitaConnectionOfMetric G) x (frame (idx 1) x)) (frame (idx 0) x))
    (frame (idx 2) x) = _
  rw [DifferentialGeometry.Tensor.Coordinates.christoffelSymbolDifference_expansion _ _ frame hframe hx,
    map_sum, sum_apply, contrTail_apply]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [ContinuousLinearMap.map_smul, smul_apply, smul_eq_mul]
  rw [DifferentialGeometry.Tensor.Coordinates.christoffelSymbolDifferenceInFrame_eq_sub _ _ frame hframe
    (idx 0) (idx 1) d hmd]
  change _ * G.inner x (frame d x) (frame (idx 2) x) =
    _ * G.inner x (frame (idx 2) x) (frame d x)
  rw [G.symm]
  rfl

private theorem component_tower_le_lowered
    (e : Trivialization E (TotalSpace.proj : TotalSpace E (TangentSpace I : M → Type _) → M))
    [MemTrivializationAtlas e]
    (G g : SmoothRiemannianMetric I M) (basis : Module.Basis Idx ℝ E)
    {x : M} (hx : x ∈ e.baseSet)
    (hON : ∀ i j : Idx,
      G.inner x (e.localFrame basis i x) (e.localFrame basis j x) =
        if i = j then 1 else 0) (m : ℕ) :
    compL2 (iterCovCompU (I := I) (fun d y => e.localFrame basis d y)
      (fun y => christoffelSymbolInFrame (leviCivitaConnectionOfMetric G)
        (fun d z => e.localFrame basis d z)
        (e.isLocalFrameOn_localFrame_baseSet I 1 basis) y)
      (akCompField e g G basis) m x) ≤
    Real.sqrt (normSq0S G x (3 + m)
      (iterCov G 3 (metricLoweredConnectionDifferenceField G g) m x)) *
      Real.sqrt (Fintype.card Idx : ℝ) := by
  classical
  let frame := fun d y => e.localFrame basis d y
  let hf := e.isLocalFrameOn_localFrame_baseSet I 1 basis
  let chr := fun y => christoffelSymbolInFrame (leviCivitaConnectionOfMetric G) frame hf y
  let F := frameComp0S (metricLoweredConnectionDifferenceField G g) frame
  let B := frameComp0S (metricTensorField G) frame
  let A := akCompField e g G basis
  have hinv : MetricInverseInBasis G x (hf.toBasisAt hx)
      (identityInvMetric (Idx := Idx)) := by
    apply metricInverseInBasis_identity_of_orthonormal
    intro i j
    simpa only [IsLocalFrameOn.toBasisAt_coe] using hON i j
  have hcomp : ∀ y ∈ e.baseSet,
      (fun k : Fin 3 → Idx => F y (fun i => k (Equiv.swap (0 : Fin 3) 1 i))) =
        contrTail (A y) (B y) := by
    intro y hy
    funext k
    exact lowered_component_contraction G g frame hf e.open_baseSet hy k
  have hnorm : compL2 (iterCovComp (I := I) frame chr
      (fun y => contrTail (A y) (B y)) m x) =
      Real.sqrt (normSq0S G x (3 + m)
        (iterCov G 3 (metricLoweredConnectionDifferenceField G g) m x)) := by
    rw [← compL2_tower_eq G (metricLoweredConnectionDifferenceField G g)
      frame hf e.open_baseSet hx hinv m]
    change _ = compL2 (iterCovComp (I := I) frame chr F m x)
    rw [← compL2_iterCovComp_compReindex (Equiv.swap (0 : Fin 3) 1) frame chr F m x,
      iterCovComp_congr_on e.open_baseSet frame chr hcomp m x hx]
  have hzero : ∀ s, compL2 (iterCovComp (I := I) frame chr B (s + 1) x) = 0 := by
    intro s
    rw [compL2_tower_eq G (metricTensorField G) frame hf e.open_baseSet hx hinv (s + 1),
      ← metricCovDerivNorm_eq_iterCov G G (s + 1) (hf.toBasisAt hx) hinv,
      covNorm_self_succ]
  have htop := compL2_contrTail_topU_le e.open_baseSet frame chr
    (fun d => frame_e_mdiffOn e basis d)
    (fun d i j => lcChrist_e_mdiffOn e G basis d i j)
    B (fun k => gCompField_mdiffOn e G basis k) m A
    (fun k => akCompField_mdiffOn e g G basis k) hx
  have hres : (∑ c ∈ Finset.range m, (m.choose c : ℝ) *
      compL2 (iterCovCompU (I := I) frame chr A c x) *
      compL2 (iterCovComp (I := I) frame chr B (m - c) x)) = 0 := by
    apply Finset.sum_eq_zero
    intro c hc
    obtain ⟨s, hs⟩ := Nat.exists_eq_succ_of_ne_zero
      (show m - c ≠ 0 by have := Finset.mem_range.mp hc; omega)
    rw [hs, hzero]
    simp
  rw [hres, add_zero, hnorm] at htop
  have hraise := compL2_le_contrTail_inv
    (iterCovCompU (I := I) frame chr A m x) (B x) (ginvCompField e G basis x)
    (ginv_hinv e G basis hx)
  have hginv : compL2 (ginvCompField e G basis x) ≤
      Real.sqrt (Fintype.card Idx : ℝ) := by
    have h := ginv_compL2_le e G basis (1 : ℝ) zero_lt_one (fun v => by
      rw [gramE_eq_one e G basis hON, Matrix.one_mulVec, one_mul])
    simpa only [div_one] using h
  exact hraise.trans (mul_le_mul htop hginv (compL2_nonneg _)
    (Real.sqrt_nonneg _))

private theorem forward_step_bound (G g : SmoothRiemannianMetric I M)
    {r : ℕ} (hr : 0 < r)
    (S : Tensor0SField (I := I) (n := (∞ : WithTop ℕ∞)) r)
    (x : M) (l : ℕ) (a : ℝ)
    (hA : ∀ c, c ≤ l → Real.sqrt (normSq0S G x (3 + c)
      (iterCov G 3 (metricLoweredConnectionDifferenceField G g) c x)) ≤ a) :
    Real.sqrt (normSq0S G x ((r + 1) + l)
      (iterCov G (r + 1) (covStep g r S) l x)) ≤
    Real.sqrt (normSq0S G x (r + (l + 1)) (iterCov G r S (l + 1) x)) +
      (r : ℝ) * ∑ c ∈ Finset.range (l + 1), (l.choose c : ℝ) *
        (Real.sqrt (Module.finrank ℝ E : ℝ) * a) *
          Real.sqrt (normSq0S G x (r + (l - c)) (iterCov G r S (l - c) x)) := by
  classical
  obtain ⟨R, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hr)
  obtain ⟨basis, hON⟩ := exists_trivONBasis G x
  let e := trivializationAt E (TangentSpace I : M → Type _) x
  let frame := fun d y => e.localFrame basis d y
  let hf := e.isLocalFrameOn_localFrame_baseSet I 1 basis
  let chrG := fun y => christoffelSymbolInFrame (leviCivitaConnectionOfMetric G) frame hf y
  let chrg := fun y => christoffelSymbolInFrame (leviCivitaConnectionOfMetric g) frame hf y
  let F := frameComp0S S frame
  let A := akCompField e g G basis
  let Act := fun y => akAct (A y) (F y)
  let Fg := fun y => iterCovComp (I := I) frame chrg F 1 y
  let FG := fun y => iterCovComp (I := I) frame chrG F 1 y
  have hx : x ∈ e.baseSet := mem_baseSet_trivializationAt E (TangentSpace I) x
  have hinv : MetricInverseInBasis G x (hf.toBasisAt hx)
      (identityInvMetric (Idx := Fin (Module.finrank ℝ E))) := by
    apply metricInverseInBasis_identity_of_orthonormal
    intro i j
    simpa only [IsLocalFrameOn.toBasisAt_coe] using hON i j
  have hframe := fun d => frame_e_mdiffOn e basis d
  have hchrG := fun d i j => lcChrist_e_mdiffOn e G basis d i j
  have hchrg := fun d i j => lcChrist_e_mdiffOn e g basis d i j
  have hF := fun m => tensorComp_mdiffOn e S basis m
  have hA_sm := fun m => akCompField_mdiffOn e g G basis m
  have hFg := iterCovComp_contMDiffOn e.open_baseSet frame chrg F hframe hchrg hF 1
  have hAct : ∀ m, ContMDiffOn I 𝓘(ℝ, ℝ) ∞ (fun y => Act y m) e.baseSet := by
    intro m
    change ContMDiffOn I 𝓘(ℝ, ℝ) ∞
      (fun y => ∑ s : Fin (R + 1), ∑ p : Fin (Module.finrank ℝ E),
        A y ![m 0, Fin.tail m s, p] * F y (Function.update (Fin.tail m) s p)) e.baseSet
    exact contMDiffOn_finsetSum (fun s _ =>
      contMDiffOn_finsetSum (fun p _ =>
        (hA_sm ![m 0, Fin.tail m s, p]).mul (hF _)))
  have hconvert : ∀ y ∈ e.baseSet, FG y = fun m => Fg y m + Act y m := by
    intro y _
    funext m
    exact iterCov_chr_convert frame chrG chrg F y m
  have htower : iterCovComp (I := I) frame chrG FG l x =
      fun m => iterCovComp (I := I) frame chrG Fg l x m +
        iterCovComp (I := I) frame chrG Act l x m := by
    rw [iterCovComp_congr_on e.open_baseSet frame chrG hconvert l x hx]
    funext m
    exact iterCovComp_add e.open_baseSet frame chrG Fg Act hframe hchrG hFg hAct l x hx m
  have hsub : iterCovComp (I := I) frame chrG Fg l x =
      fun m => iterCovComp (I := I) frame chrG FG l x m -
        iterCovComp (I := I) frame chrG Act l x m := by
    funext m
    have hm := congrFun htower m
    linarith
  have hFg_actual : ∀ y ∈ e.baseSet,
      Fg y = frameComp0S (covStep g (R + 1) S) frame y := by
    intro y hy
    funext m
    exact iterCovComp_eq_iterCov g S frame hf e.open_baseSet 1 hy m
  have hnormg : compL2 (iterCovComp (I := I) frame chrG Fg l x) =
      Real.sqrt (normSq0S G x ((R + 1 + 1) + l)
        (iterCov G (R + 1 + 1) (covStep g (R + 1) S) l x)) := by
    rw [iterCovComp_congr_on e.open_baseSet frame chrG hFg_actual l x hx]
    exact compL2_tower_eq G (covStep g (R + 1) S) frame hf e.open_baseSet hx hinv l
  have hnormG : compL2 (iterCovComp (I := I) frame chrG FG l x) =
      Real.sqrt (normSq0S G x ((R + 1) + (l + 1))
        (iterCov G (R + 1) S (l + 1) x)) := by
    rw [← compL2_iterCovComp_shift frame chrG F l x]
    exact compL2_tower_eq G S frame hf e.open_baseSet hx hinv (l + 1)
  have hcompA : ∀ c, c ≤ l →
      compL2 (iterCovCompU (I := I) frame chrG A c x) ≤
        Real.sqrt (Module.finrank ℝ E : ℝ) * a := by
    intro c hc
    have h := component_tower_le_lowered e G g basis hx hON c
    simp only [Fintype.card_fin] at h
    have h' := mul_le_mul_of_nonneg_right (hA c hc)
      (Real.sqrt_nonneg (Module.finrank ℝ E : ℝ))
    simpa only [Fintype.card_fin, mul_comm] using h.trans h'
  have hactbound := compL2_akAct_le e.open_baseSet frame chrG hframe hchrG
    A F hA_sm hF l hx
  have hact : compL2 (iterCovComp (I := I) frame chrG Act l x) ≤
      (R + 1 : ℝ) * ∑ c ∈ Finset.range (l + 1), (l.choose c : ℝ) *
        (Real.sqrt (Module.finrank ℝ E : ℝ) * a) *
          Real.sqrt (normSq0S G x ((R + 1) + (l - c))
            (iterCov G (R + 1) S (l - c) x)) := by
    refine hactbound.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    refine Finset.sum_le_sum fun c hc => ?_
    rw [← compL2_tower_eq G S frame hf e.open_baseSet hx hinv (l - c)]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hcompA c (by have := Finset.mem_range.mp hc; omega))
        (Nat.cast_nonneg _)) (compL2_nonneg _)
  rw [← hnormg, hsub]
  simpa only [Nat.cast_add, Nat.cast_one, Nat.cast_succ] using
    (compL2_sub_le _ _).trans (add_le_add (le_of_eq hnormG) hact)

private theorem mixed_actual_bound (G g : SmoothRiemannianMetric I M)
    {r : ℕ} (hr : 0 < r)
    (T : Tensor0SField (I := I) (n := (∞ : WithTop ℕ∞)) r)
    (x : M) (j : ℕ) (a b : ℝ) (ha : 0 ≤ a)
    (hA : ∀ s, s < j → Real.sqrt (normSq0S G x (3 + s)
      (iterCov G 3 (metricLoweredConnectionDifferenceField G g) s x)) ≤ a)
    (hT : ∀ s, s ≤ j → Real.sqrt (normSq0S G x (r + s)
      (iterCov G r T s x)) ≤ b) :
    ∀ k l, k + l ≤ j →
      Real.sqrt (normSq0S G x ((r + k) + l)
        (iterCov G (r + k) (iterCov g r T k) l x)) ≤
      mixedRecurrence r (Real.sqrt (Module.finrank ℝ E : ℝ) * a) b k l := by
  intro k
  induction k with
  | zero =>
    intro l hl
    exact hT l (by omega)
  | succ k ih =>
    intro l hkl
    rw [iterCov_succ]
    have hstep := forward_step_bound G g (by omega : 0 < r + k)
      (iterCov g r T k) x l a (fun c hc => hA c (by omega))
    refine hstep.trans ?_
    change _ ≤ mixedRecurrence r (Real.sqrt (Module.finrank ℝ E : ℝ) * a) b k (l + 1) +
      ((r + k : ℕ) : ℝ) * ∑ c ∈ Finset.range (l + 1), (l.choose c : ℝ) *
        (Real.sqrt (Module.finrank ℝ E : ℝ) * a) *
          mixedRecurrence r (Real.sqrt (Module.finrank ℝ E : ℝ) * a) b k (l - c)
    refine add_le_add (ih (l + 1) (by omega))
      (mul_le_mul_of_nonneg_left ?_ (by positivity))
    refine Finset.sum_le_sum fun c _ => ?_
    exact mul_le_mul_of_nonneg_left (ih (l - c) (by omega))
      (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) ha))

end Local

section ManifoldBounds

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [BoundarylessManifold I M] [T2Space M]

private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E

theorem exists_mixed_iterCov_bound
    (r j : ℕ) (hr : 0 < r) (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    ∃ C > 0, ∀ (G g : SmoothRiemannianMetric I M)
      (T : Tensor0SField (I := I) (M := M) (n := (∞ : WithTop ℕ∞)) r) (q : M),
      (∀ s, s < j → Real.sqrt (normSq0S G q (3 + s)
        (iterCov G 3 (metricLoweredConnectionDifferenceField G g) s q)) ≤ a) →
      (∀ s, s ≤ j → Real.sqrt (normSq0S G q (r + s) (iterCov G r T s q)) ≤ b) →
      ∀ k l, k + l ≤ j → Real.sqrt (normSq0S G q ((r + k) + l)
        (iterCov G (r + k) (iterCov g r T k) l q)) ≤ C := by
  let ae := Real.sqrt (Module.finrank ℝ E : ℝ) * a
  have hae : 0 ≤ ae := mul_nonneg (Real.sqrt_nonneg _) ha
  let P := mixedRecurrence r ae b
  have hP : ∀ k l, 0 ≤ P k l := mixedRecurrence_nonneg r ae b hae hb
  let C := 1 + ∑ k ∈ Finset.range (j + 1), ∑ l ∈ Finset.range (j + 1), P k l
  have hC : 0 < C := by
    have hsum : 0 ≤ ∑ k ∈ Finset.range (j + 1),
        ∑ l ∈ Finset.range (j + 1), P k l :=
      Finset.sum_nonneg fun k _ => Finset.sum_nonneg fun l _ => hP k l
    dsimp only [C]
    linarith
  refine ⟨C, hC, ?_⟩
  intro G g T q hA hT k l hkl
  have h := mixed_actual_bound G g hr T q j a b ha hA hT k l hkl
  have hk : k ∈ Finset.range (j + 1) := Finset.mem_range.mpr (by omega)
  have hl : l ∈ Finset.range (j + 1) := Finset.mem_range.mpr (by omega)
  have hinner : P k l ≤ ∑ t ∈ Finset.range (j + 1), P k t :=
    Finset.single_le_sum (fun t _ => hP k t) hl
  have houter : (∑ t ∈ Finset.range (j + 1), P k t) ≤
      ∑ s ∈ Finset.range (j + 1), ∑ t ∈ Finset.range (j + 1), P s t :=
    Finset.single_le_sum (fun s _ => Finset.sum_nonneg fun t _ => hP s t) hk
  exact h.trans ((hinner.trans houter).trans (by dsimp only [C]; linarith))


end ManifoldBounds

section Euclidean

open TopologicalSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E

theorem exists_mixed_iterCov_bound_on_opens
    (r j : ℕ) (hr : 0 < r) (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    ∃ C > 0, ∀ (U : Opens E)
      (G g : SmoothRiemannianMetric 𝓘(ℝ, E) U)
      (T : Tensor0SField (I := 𝓘(ℝ, E)) (M := U) (n := (∞ : WithTop ℕ∞)) r) (q : U),
      (∀ s, s < j → Real.sqrt (normSq0S G q (3 + s)
        (iterCov G 3 (metricLoweredConnectionDifferenceField G g) s q)) ≤ a) →
      (∀ s, s ≤ j → Real.sqrt (normSq0S G q (r + s) (iterCov G r T s q)) ≤ b) →
      ∀ k l, k + l ≤ j → Real.sqrt (normSq0S G q ((r + k) + l)
        (iterCov G (r + k) (iterCov g r T k) l q)) ≤ C := by
  let ae := Real.sqrt (Module.finrank ℝ E : ℝ) * a
  have hae : 0 ≤ ae := mul_nonneg (Real.sqrt_nonneg _) ha
  let P := mixedRecurrence r ae b
  have hP : ∀ k l, 0 ≤ P k l := mixedRecurrence_nonneg r ae b hae hb
  let C := 1 + ∑ k ∈ Finset.range (j + 1), ∑ l ∈ Finset.range (j + 1), P k l
  have hC : 0 < C := by
    have hsum : 0 ≤ ∑ k ∈ Finset.range (j + 1),
        ∑ l ∈ Finset.range (j + 1), P k l :=
      Finset.sum_nonneg fun k _ => Finset.sum_nonneg fun l _ => hP k l
    dsimp only [C]
    linarith
  refine ⟨C, hC, ?_⟩
  intro U G g T q hA hT k l hkl
  have h := mixed_actual_bound G g hr T q j a b ha hA hT k l hkl
  have hk : k ∈ Finset.range (j + 1) := Finset.mem_range.mpr (by omega)
  have hl : l ∈ Finset.range (j + 1) := Finset.mem_range.mpr (by omega)
  have hinner : P k l ≤ ∑ t ∈ Finset.range (j + 1), P k t :=
    Finset.single_le_sum (fun t _ => hP k t) hl
  have houter : (∑ t ∈ Finset.range (j + 1), P k t) ≤
      ∑ s ∈ Finset.range (j + 1), ∑ t ∈ Finset.range (j + 1), P s t :=
    Finset.single_le_sum (fun s _ => Finset.sum_nonneg fun t _ => hP s t) hk
  exact h.trans ((hinner.trans houter).trans (by dsimp only [C]; linarith))

end Euclidean

end DifferentialGeometry.Geometry.Connection
end
end
-- ====== end DifferentialGeometry/Geometry/Connection/MixedDerivativeBounds.lean ======
