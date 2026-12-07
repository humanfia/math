-- Model and boundary lemmas adapted from o005/x0068, 3f67366, Submission/Obl/Disk__framedTetrahedronPeriod/TypeIPush.lean.
import Submission.Lib.StaticSurgeryCoordinates
import Submission.Lib.MeridianWinding
import Mathlib.Analysis.InnerProductSpace.ProdL2

/-!
# A point-pushing map for the type-I vertex

Work in three-space with two parallel drilled tubes and one interior marked
ball. Move the ball along the commutator of the two meridians, fixing a
neighborhood of each tube and of the outer boundary throughout.
-/

namespace Submission.Obl.Surgery__localizedTetrahedronTori.TypeIPush

open Set Metric
open Submission.Lib.MeridianLinks.PlaneMeridians
open scoped unitInterval ContDiff Manifold

noncomputable section

abbrev V := WithLp 2 (ℂ × ℝ)
abbrev word := Submission.Lib.MeridianLinks.PlaneMeridians.commutator

def center (t : I) : V := WithLp.toLp 2 ((word t).val, 0)

theorem continuous_center : Continuous center :=
  (WithLp.prod_continuous_toLp 2 ℂ ℝ).comp
    ((continuous_subtype_val.comp word.continuous).prodMk continuous_const)

@[simp] theorem center_zero : center 0 = 0 := by
  simp only [center, Path.source]
  rfl

@[simp] theorem center_one : center 1 = 0 := by
  simp only [center, Path.target]
  rfl

structure Model where
  r : ℝ
  R : ℝ
  positive : 0 < r
  small : r ≤ 1/4
  room : 1 + r < R
  move : I → Equiv.Perm V
  continuous : Continuous (fun z : I × V ↦ move z.1 z.2)
  continuous_inv : Continuous (fun z : I × V ↦ (move z.1).symm z.2)
  smooth : ∀ t, ContDiff ℝ ∞ (move t)
  smooth_inv : ∀ t, ContDiff ℝ ∞ (move t).symm
  start : move 0 = Equiv.refl V
  translate : ∀ t x, ‖x‖ ≤ r → move t x = center t + x
  exterior : ∀ t x, R-r ≤ ‖x‖ → move t x = x
  tunnels : ∀ t x a, a = 1 ∨ a = -1 → ‖x.fst-a‖ ≤ 2*r → move t x = x

/-- The three individual fillings of a type-I vertex. A tunnel filling keeps
the tunnel at `kept b`; the ball filling keeps both tunnels. -/
inductive Filling where
  | ball
  | tunnel (b : Bool)
  deriving DecidableEq

def Filling.keeps : Filling → ℂ → Prop
  | .ball, z => z = 1 ∨ z = -1
  | .tunnel b, z => z = kept b

/-- After any single filling, the same switch is smoothly isotopic to the
identity, fixing all the remaining leaves throughout. -/
structure Cancellations (M : Model) where
  motion : Filling → Submission.Lib.StaticSurgeryCoordinates.Motion V
  start : ∀ l, (motion l).perm 0 = Equiv.refl V
  finish : ∀ l, (motion l).perm 1 = M.move 1
  -- Translation clause from o012/x0151, c7f25e3, TypeIPush.lean.
  translates_ball : ∀ (t : I), ∃ a, ∀ x, ‖x‖ ≤ M.r → (motion .ball).perm t x = a + x
  marked : ∀ b (s : I) x, ‖x‖ ≤ M.r → (motion (.tunnel b)).perm s x = x
  exterior : ∀ l (s : I) x, M.R-M.r ≤ ‖x‖ → (motion l).perm s x = x
  tunnel : ∀ l (s : I) x z, l.keeps z → ‖x.fst-z‖ ≤ 2*M.r → (motion l).perm s x = x

namespace Model

variable (M : Model)

/-- The drilled three-ball with the smaller marked ball removed. -/
def region : Set V := {x | ‖x‖ ≤ M.R ∧ M.r ≤ ‖x.fst-1‖ ∧ M.r ≤ ‖x.fst-(-1)‖ ∧ M.r/2 ≤ ‖x‖}

theorem isClosed_region : IsClosed M.region := by
  have hc := WithLp.continuous_fst 2 ℂ ℝ
  exact (isClosed_le continuous_norm continuous_const).inter
    ((isClosed_le continuous_const (hc.sub continuous_const).norm).inter
    ((isClosed_le continuous_const (hc.sub continuous_const).norm).inter
      (isClosed_le continuous_const continuous_norm)))

theorem isCompact_region : IsCompact M.region :=
  (isCompact_closedBall (0 : V) M.R).of_isClosed_subset M.isClosed_region
    (fun _ hx ↦ mem_closedBall_zero_iff.mpr hx.1)

/-- The end of the push as a smooth diffeomorphism of the ambient three-space. -/
def push : V ≃ₘ[ℝ] V where
  toEquiv := M.move 1
  contMDiff_toFun := (M.smooth 1).contMDiff
  contMDiff_invFun := (M.smooth_inv 1).contMDiff

/-- The open collar on which the returning ball map is pointwise fixed. -/
def collar : Set V := {x | M.R-M.r < ‖x‖ ∨ ‖x.fst-1‖ < 2*M.r ∨
    ‖x.fst-(-1)‖ < 2*M.r ∨ ‖x‖ < M.r}

theorem isOpen_collar : IsOpen M.collar := by
  have hc := WithLp.continuous_fst 2 ℂ ℝ
  exact (isOpen_lt continuous_const continuous_norm).union
    ((isOpen_lt (hc.sub continuous_const).norm continuous_const).union
    ((isOpen_lt (hc.sub continuous_const).norm continuous_const).union
      (isOpen_lt continuous_norm continuous_const)))

theorem push_collar : M.collar.EqOn M.push id := by
  intro x hx
  change M.move 1 x = x
  rcases hx with h | h | h | h
  · exact M.exterior _ _ h.le
  · exact M.tunnels _ _ 1 (Or.inl rfl) h.le
  · exact M.tunnels _ _ (-1) (Or.inr rfl) h.le
  · rw [M.translate _ _ h.le, center_one, zero_add]

theorem interior_of_not_mem_collar {x : V} (hx : x ∉ M.collar) : x ∈ interior M.region := by
  have hx' : M.R - M.r ≥ ‖x‖ ∧ ‖x.fst-1‖ ≥ 2*M.r ∧ ‖x.fst-(-1)‖ ≥ 2*M.r ∧ ‖x‖ ≥ M.r := by
    simpa only [collar, mem_ofPred_eq, not_or, not_lt] using hx
  have hc := WithLp.continuous_fst 2 ℂ ℝ
  let U : Set V := {y | ‖y‖ < M.R ∧ M.r < ‖y.fst-1‖ ∧ M.r < ‖y.fst-(-1)‖ ∧ M.r/2 < ‖y‖}
  have ho : IsOpen U := (isOpen_lt continuous_norm continuous_const).inter
    ((isOpen_lt continuous_const (hc.sub continuous_const).norm).inter
    ((isOpen_lt continuous_const (hc.sub continuous_const).norm).inter
      (isOpen_lt continuous_const continuous_norm)))
  apply interior_maximal (fun y (h : y ∈ U) ↦
    show y ∈ M.region from ⟨h.1.le, h.2.1.le, h.2.2.1.le, h.2.2.2.le⟩) ho
  exact ⟨by linarith [hx'.1, M.positive], by linarith [hx'.2.1, M.positive],
    by linarith [hx'.2.2.1, M.positive], by linarith [hx'.2.2.2, M.positive]⟩

theorem frontier_subset_collar : frontier M.region ⊆ M.collar := by
  intro x hx
  by_contra h
  exact hx.2 (M.interior_of_not_mem_collar h)

theorem push_outside : M.regionᶜ.EqOn M.push id := by
  apply M.push_collar.mono
  intro x hx
  by_contra h
  exact hx (interior_subset (M.interior_of_not_mem_collar h))

theorem mapsTo_push : MapsTo M.push M.region M.region := by
  intro x hx
  by_contra ho
  have eq : M.push x = x := M.push.injective (M.push_outside (x := M.push x) ho)
  exact ho (eq.symm ▸ hx)

theorem mapsTo_push_inv : MapsTo M.push.symm M.region M.region := by
  intro x hx
  by_contra ho
  have eq := M.push_outside ho
  rw [M.push.apply_symm_apply] at eq
  apply ho
  change x = M.push.symm x at eq
  rwa [← eq]

end Model
end
end Submission.Obl.Surgery__localizedTetrahedronTori.TypeIPush
