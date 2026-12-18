import Submission.Lib.CliffordRotations.RotationLinear

/-! # Uniform energy bounds for polynomial projections on the sphere

Adapted from: here:o021

The bound is independent of polynomial degree and holds simultaneously
at every order, both for the projections and for their kernel tests.
-/

open CliffordGaussianReturn MeasureTheory Set Filter
open scoped ContDiff Topology ENNReal
set_option autoImplicit false
noncomputable section

namespace Submission.Lib.CliffordRotations
open Submission.Lib.CliffordSobolev.Angular
open Submission.Lib.CliffordRound (Spin Fn Pt shell Energy PolynomialTrace Orthogonal Smooth UnitBall)

variable {k : ℕ} {α : Type*}
open Submission.Lib.CliffordRound (Args Operator Regular applyOp linear Projected Test Edge avg)
open Submission.Lib.CliffordProfile (dot_def dot_nonneg dot_eq_zero)
variable {Q : Operator k}

structure Trial (P : Patch Q) where
  a : ℝ
  b : ℝ
  n : ℕ
  u : Fn k
  pos : 0 < a
  small : a ≤ P.radius
  forcing : |b| ≤ a
  sol : Projected Q a b n u

structure KernelTrial (P : Patch Q) extends Trial P where
  v : Fn k
  unit : UnitBall v
  trace : PolynomialTrace n v
  kernel : Orthogonal n (linear Q (a*b) (a • u) v)

/-- All orders are controlled on one fixed interval of amplitudes. -/
theorem roundEnergy (k : ℕ) (Q : Operator k) (hQ : Regular Q) :
    ∃ M : ℕ → ℝ, ∀ᶠ a in 𝓝[>] (0 : ℝ), ∀ b : ℝ, |b| ≤ a →
      ∀ (n : ℕ) (u : Fn k), Projected Q a b n u →
        Energy M u ∧ ∀ v : Fn k, Test Q a b n u v → Energy M v := by
  obtain ⟨P⟩ := patch_exists hQ
  have hs : Data P Trial.a Trial.b Trial.u :=
    ⟨Trial.pos,Trial.small,Trial.forcing,fun x => x.sol.1⟩
  obtain ⟨A,hA⟩ := hs.projected_energy hQ (fun x => ⟨x.n,x.sol⟩)
  have ht : Data P (fun x : KernelTrial P => x.a) (fun x => x.b) (fun x => x.u) :=
    ⟨fun x => x.pos,fun x => x.small,fun x => x.forcing,fun x => x.sol.1⟩
  obtain ⟨B,hB⟩ := ht.linear_energy (fun x => hA x.toTrial) KernelTrial.unit
    (fun x => ⟨x.n,x.trace,x.kernel⟩)
  refine ⟨fun i => max (A i) (B i),?_⟩
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds P.pos)]
    with a ha ha'
  intro b hb n u hu
  let x : Trial P := ⟨a,b,n,u,ha,le_of_lt ha',hb,hu⟩
  have he : Energy (fun i => max (A i) (B i)) u :=
    fun I => (hA x I).trans (le_max_left _ _)
  refine ⟨he,?_⟩
  rintro v ⟨hv,hp,rfl|ho⟩
  · exact he
  let y : KernelTrial P := ⟨x,v,hv.1,hp,ho⟩
  exact fun I => (hB y I).trans (le_max_right _ _)

end Submission.Lib.CliffordRotations
