import Submission.Lib.CliffordNewton.Separation
import Submission.Lib.CliffordNewton.Curvature
import Submission.Lib.CliffordNewton.Limit

/-! # Newton iteration on the fixed triangle from sparse signed row estimates

A trial uses a compact convex set of d real coefficients. To pass from accuracy
r(n) to r(n+1) it suffices to pass one-sided tests on combinations of at most
d + 1 rows of the linearized equation. One may choose a different coefficient
vector for every combination. At each iteration only centers from successful
earlier linear steps with small residuals have to be tested.

The quadratic loss involves just the six spatial jet entries. The increment
bounds D, in contrast, control joint derivatives including the scale variable.
No bounded inverse on an infinite dimensional space is assumed.
-/

open Filter Set
open scoped ContDiff Topology
open Submission.Lib.CliffordSupport.Quadratic
set_option autoImplicit false
noncomputable section
namespace Submission.Lib.CliffordNewton

structure Trial where
  d : ℕ
  K : Set (Fin d → ℝ)
  compact : IsCompact K
  convex : Convex ℝ K
  B : (Fin d → ℝ) →ₗ[ℝ] Family
  smooth : ∀ x, ContDiff ℝ ∞ (B x)
  even : ∀ x ∈ K, Sym (B x)

variable {N : ℕ}

def Trial.row (T : Trial) (a : Family) (i : Sample N) : (Fin T.d → ℝ) →ₗ[ℝ] ℝ :=
  (jac (point i) (jets a (point i))).toLinearMap.comp (jetMap T.B T.smooth (point i))

def Accurate (r : Sample N → ℝ) (a : Family) := ∀ i, |sample i a| ≤ r i

/-- The tolerated error after linearization can depend on the row. -/
def Trial.linear (T : Trial) (a : Family) (e : Sample N → ℝ) (x : Fin T.d → ℝ) :=
  ∀ i : Sample N, |sample i a + T.row a i x| ≤ e i

/-- Bounds needed only for those coefficients that pass the linear test. -/
structure Room (T : Trial) (a : Family) (e r : Sample N → ℝ) (b : ℕ → ℝ)
    (M C : ℝ) : Prop where
  growth : ∀ x ∈ T.K, T.linear a e x → ∀ j z, ‖iteratedFDeriv ℝ j (T.B x) z‖ ≤ b j
  allowance : ∀ x ∈ T.K, T.linear a e x → ∀ i : Sample N,
    let w := CliffordNewton.jets a (point i)
    let u := CliffordNewton.jets (T.B x) (point i)
    ‖w‖ ≤ M ∧ ‖w + u‖ ≤ M ∧ e i + C * ‖u‖^2 ≤ r i

theorem Room.improves {T : Trial} {a : Family} {e r : Sample N → ℝ} {b : ℕ → ℝ}
    {M C : ℝ} (h : Room T a e r b M C) (hN : 2 ≤ N) (hc : curvature M C)
    (ha : ContDiff ℝ ∞ a) {x} (hx : x ∈ T.K) (hl : T.linear a e x) :
    Accurate r (a + T.B x) := by
  intro i
  obtain ⟨hw,hv,hr⟩ := h.allowance x hx hl i
  let w := jets a (point i)
  let u := jets (T.B x) (point i)
  have hq := hc.bound (in_box hN i) hw hv
  have hy : |symbol (point i) w + jac (point i) w u| ≤ e i := hl i
  change |symbol (point i) (jets (a+T.B x) (point i))| ≤ r i
  rw [jets_add ha (T.smooth x)]
  change |symbol (point i) (w+u)| ≤ r i
  rw [show symbol (point i) (w+u) = (symbol (point i) w + jac (point i) w u) +
      (symbol (point i) (w+u) - symbol (point i) w - jac (point i) w u) by ring]
  exact (abs_add_le _ _).trans ((add_le_add hy hq).trans hr)

structure Plan (N : ℕ) where
  a : Family
  T : ℕ → Trial
  r : ℕ → Sample N → ℝ
  e : ℕ → Sample N → ℝ
  D : ℕ → ℕ → ℝ
  M : ℝ
  C : ℝ

/-- An iterate obtainable by successful steps. The step checks use only the
residual at the input and the Jacobian evaluated there. -/
inductive Walk (P : Plan N) : ℕ → Family → Prop
  | start : Walk P 0 P.a
  | step {n : ℕ} {a : Family} (prev : Walk P n a) (small : Accurate (P.r n) a)
      (x : Fin (P.T n).d → ℝ) (mem : x ∈ (P.T n).K)
      (lin : (P.T n).linear a (P.e n) x) : Walk P (n+1) (a + (P.T n).B x)

structure Checks (P : Plan N) : Prop where
  large : 2 ≤ N
  smooth : ContDiff ℝ ∞ P.a
  even : Sym P.a
  margin : Margin N P.a (∑' n, P.D 0 n)
  small : Accurate (P.r 0) P.a
  summable : ∀ j, Summable (P.D j)
  tends : ∀ i, Tendsto (fun n => P.r n i) atTop (𝓝 0)
  nonneg : ∀ n i, 0 ≤ P.e n i
  quadratic : curvature P.M P.C
  room : ∀ n a, Walk P n a → Accurate (P.r n) a →
    Room (P.T n) a (P.e n) (P.r (n+1)) (fun j => P.D j n) P.M P.C
  adjoint : ∀ n a, Walk P n a → Accurate (P.r n) a →
    Tests (P.T n).K (fun i => sample i a) (P.e n) ((P.T n).row a)

variable {P : Plan N}

def valid (P : Plan N) (n : ℕ) (a : Family) :=
  Walk P n a ∧ Accurate (P.r n) a ∧ ContDiff ℝ ∞ a ∧ Sym a

theorem Checks.next (h : Checks P) (n : ℕ) (a : {a // valid P n a}) :
    ∃ b : {b // valid P (n+1) b}, ∀ j z,
      ‖iteratedFDeriv ℝ j (b.val - a.val) z‖ ≤ P.D j n := by
  obtain ⟨w,r,sm,sy⟩ := a.property
  obtain ⟨x,hx,hl⟩ := common (P.T n).convex (P.T n).compact (h.nonneg n)
    (h.adjoint n a w r)
  have room := h.room n a w r
  have hy : Sym (a.val + (P.T n).B x) := fun l t q => by
    rw [Pi.add_apply,Pi.add_apply,sy l t q,(P.T n).even x hx l t q]
  refine ⟨⟨_,Walk.step w r x hx hl,room.improves h.large h.quadratic sm hx hl,
    sm.add ((P.T n).smooth x),hy⟩,?_⟩
  simp only [add_sub_cancel_left]
  exact room.growth x hx hl

theorem Checks.iteration (h : Checks P) : ∃ a : ℕ → Family,
    a 0 = P.a ∧ Rapid a P.D ∧ ∀ n, Accurate (P.r n) (a n) := by
  classical
  choose f hf using h.next
  let y : ∀ n, {a // valid P n a} := Nat.rec
    (motive := fun n => {a // valid P n a}) ⟨P.a,Walk.start,h.small,h.smooth,h.even⟩ f
  refine ⟨fun n => (y n).val,rfl,
    ⟨fun n => (y n).property.2.2.1,fun n => (y n).property.2.2.2,h.summable,?_⟩,
    fun n => (y n).property.2.1⟩
  exact fun j n z => hf n (y n) j z

theorem Checks.support (h : Checks P) : Supported N := by
  obtain ⟨a,h₀,ha,hr⟩ := h.iteration
  apply ha.support (by rw [h₀]; exact h.margin)
  intro i
  exact squeeze_zero_norm (fun n => by rw [Real.norm_eq_abs]; exact hr n i) (h.tends i)

/-- Explicit adjoint test on the cube, using the one-norm of the transposed rows. -/
theorem cube {I : Type*} {d : ℕ} {r e : I → ℝ} {L : I → (Fin d → ℝ) →ₗ[ℝ] ℝ}
    {K : Set (Fin d → ℝ)} (hk : ∀ x, (∀ j, |x j| ≤ 1) → x ∈ K)
    (h : ∀ s : Finset I, s.card ≤ d+1 → ∀ w : s → ℝ,
      ∑ i : s, w i * r i ≤ (∑ i : s, |w i| * e i) +
        ∑ j, |∑ i : s, w i * L i (Pi.basisFun ℝ (Fin d) j)|) :
    Tests K r e L := by
  intro s hs w
  have hh := h s (by simpa [Module.finrank_pi] using hs) w
  let a (j : Fin d) := ∑ i : s, w i * L i (Pi.basisFun ℝ (Fin d) j)
  let x : Fin d → ℝ := fun j => if 0 ≤ a j then -1 else 1
  refine ⟨x,hk x (fun j => by dsimp [x]; split <;> simp),?_⟩
  have hx (j : Fin d) : x j * a j = -|a j| := by
    dsimp only [x]
    split
    · rw [abs_of_nonneg (by assumption)]
      ring
    · rw [abs_of_neg (lt_of_not_ge (by assumption))]
      ring
  have eq : ∑ i : s, w i * L i x = -∑ j, |a j| := by
    have hL (i : s) : L i x = ∑ j, x j * L i (Pi.basisFun ℝ (Fin d) j) := by
      simpa only [map_sum,map_smul,Pi.basisFun_repr,smul_eq_mul] using
        (congrArg (L i) ((Pi.basisFun ℝ (Fin d)).sum_repr x)).symm
    simp_rw [hL,Finset.mul_sum]
    rw [Finset.sum_comm,← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro j _
    rw [← hx]
    dsimp only [a]
    simp_rw [Finset.mul_sum,mul_left_comm (x j)]
  simp_rw [mul_add,Finset.sum_add_distrib,eq]
  rw [← sub_eq_add_neg,sub_le_iff_le_add]
  exact hh

theorem certificate (h : ∃ (N : ℕ) (P : Plan N), Checks P) :
    ∃ (U : Type) (_ : NormedAddCommGroup U) (_ : NormedSpace ℝ U) (N m : ℕ)
      (a : Family) (b : Triple → U) (L : Sample N → U),
      Tube N a b ∧ CliffordSupport.Variational.ErrorBound (test m a b) L := by
  obtain ⟨N,P,hP⟩ := h
  obtain ⟨a,ha,he⟩ := hP.support
  exact ⟨ℝ,inferInstance,inferInstance,N,0,a,0,0,ha,he⟩

end Submission.Lib.CliffordNewton
