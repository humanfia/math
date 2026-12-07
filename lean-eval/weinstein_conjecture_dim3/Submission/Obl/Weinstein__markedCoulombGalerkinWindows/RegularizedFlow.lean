-- Adapted from this LOT tree, o070/x0171 at deb4397, RegularizedFlow.lean.
-- Adapted from this LOT tree, o063/1f97b20 at 1f97b20, RegularizedFlow.lean.
-- Adapted from this LOT tree, o060/x0156 at 79d6eb7, RegularizedFlow.lean.
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Topology.Homeomorph.Defs

/-! # Complete time-dependent flows for the cutoff finite continuation vector fields -/

noncomputable section
namespace Submission.Obl.Weinstein__markedCoulombGalerkinWindows.RegularizedFlow

open Set Filter Metric Function
open scoped Topology NNReal

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
  (f : ℝ → V → V) (K B : ℝ≥0) (lip : ∀ t, LipschitzWith K (f t))
  (ct : ∀ x, Continuous (fun t => f t x)) (bound : ∀ t x, ‖f t x‖ ≤ B)

include lip ct bound in
private theorem picard (s : ℝ) (x : V) (r R : ℝ≥0) :
    IsPicardLindelof f (⟨s,⟨sub_le_self _ R.coe_nonneg,le_add_of_nonneg_right R.coe_nonneg⟩⟩ : Icc (s-R) (s+R)) x (B*R+r) r B K := by
  refine ⟨fun t _ => (lip t).lipschitzOnWith,fun v _ => (ct v).continuousOn,fun t _ v _ => bound t v,?_⟩
  push_cast
  simp

include lip ct bound in
private theorem local_curves (s : ℝ) (x : V) (n : ℕ) :
    ∃ u : ℝ → V, u s = x ∧ ∀ t ∈ Ioo (s-(n+1:ℕ)) (s+(n+1:ℕ)), HasDerivAt u (f t (u t)) t := by
  let R : ℝ≥0 := n+1
  obtain ⟨u,hu,d⟩ := (picard f K B lip ct bound s x 0 R).exists_eq_forall_mem_Icc_hasDerivWithinAt₀
  refine ⟨u,hu,fun t ht => ?_⟩
  have hc : (R:ℝ) = ((n+1:ℕ):ℝ) := by simp [R]
  have h : t ∈ Ioo (s-R) (s+R) := by simpa only [hc] using ht
  exact (d t (Ioo_subset_Icc_self h)).hasDerivAt (Icc_mem_nhds h.1 h.2)

include lip in
private theorem unique {u v : ℝ → V} {s : ℝ} (du : ∀ t, HasDerivAt u (f t (u t)) t)
    (dv : ∀ t, HasDerivAt v (f t (v t)) t) (eqn : u s = v s) : u = v :=
  ODE_solution_unique_univ (s := fun _ => univ) (fun t => (lip t).lipschitzOnWith)
    (fun t => ⟨du t,mem_univ _⟩) (fun t => ⟨dv t,mem_univ _⟩) eqn

include lip ct bound in
/-- Complete solutions exist from any prescribed initial time and state. -/
theorem entire_curve (s : ℝ) (x : V) :
    ∃ u : ℝ → V, u s = x ∧ ∀ t, HasDerivAt u (f t (u t)) t := by
  choose u init der using local_curves f K B lip ct bound s x
  let I (n : ℕ) := Ioo (s-(n+1:ℕ)) (s+(n+1:ℕ))
  have center (n : ℕ) : s ∈ I n := by
    change _ < s ∧ s < _
    constructor <;> linarith [show (0:ℝ) < (n+1:ℕ) by positivity]
  have compat {m n : ℕ} (hmn : m ≤ n) : EqOn (u m) (u n) (I m) := by
    have hm : ((m+1:ℕ):ℝ) ≤ ((n+1:ℕ):ℝ) := by exact_mod_cast Nat.succ_le_succ hmn
    have inc : I m ⊆ I n := Ioo_subset_Ioo (sub_le_sub_left hm _) (add_le_add_right hm _)
    exact ODE_solution_unique_of_mem_Ioo (s := fun _ => univ) (fun t _ => (lip t).lipschitzOnWith)
      (center m) (fun t ht => ⟨der m t ht,mem_univ _⟩) (fun t ht => ⟨der n t (inc ht),mem_univ _⟩)
      ((init m).trans (init n).symm)
  let ix (t : ℝ) := ⌈|t-s|⌉₊
  have inside (t : ℝ) : t ∈ I (ix t) := by
    have h : |t-s| ≤ (ix t : ℝ) := Nat.le_ceil _
    obtain ⟨hm,hp⟩ := abs_le.mp h
    change _ < t ∧ t < _
    push_cast
    constructor <;> linarith
  let w (t : ℝ) := u (ix t) t
  have local_eq (n : ℕ) : EqOn w (u n) (I n) := by
    intro t ht
    rcases le_total (ix t) n with h|h
    · exact compat h (inside t)
    · exact (compat h ht).symm
  refine ⟨w,init (ix s),fun t => ?_⟩
  let n := ix t
  have h := inside t
  have eqn : w =ᶠ[𝓝 t] u n := by
    filter_upwards [Ioo_mem_nhds h.1 h.2] with z hz
    exact local_eq n hz
  rw [eqn.self_of_nhds]
  exact (der n t h).congr_of_eventuallyEq eqn

/-- Evolution between arbitrary times with the cocycle law, continuous dependence
on the initial state and time, and a homeomorphism at each endpoint. -/
structure Evolution where
  path : ℝ → V → ℝ → V
  start : ∀ s x, path s x s = x
  derivative : ∀ s x t, HasDerivAt (path s x) (f t (path s x t)) t
  compose : ∀ s x t q, path t (path s x t) q = path s x q
  continuous : ∀ s, Continuous (fun p : V × ℝ => path s p.1 p.2)

include lip ct bound in
/-- A bounded vector field uniformly Lipschitz in space generates continuous global evolution. -/
theorem exists_evolution : Nonempty (Evolution f) := by
  choose u init der using entire_curve f K B lip ct bound
  refine ⟨⟨u,init,der,fun s x t q => congrFun (unique f K lip (der t (u s x t)) (der s x) (init t _)) q,?_⟩⟩
  intro s
  apply continuous_iff_continuousAt.mpr
  rintro ⟨x,t⟩
  let R := (|t-s|+1).toNNReal
  have hR : (R:ℝ) = |t-s|+1 := Real.coe_toNNReal _ (by positivity)
  have ht : t ∈ Ioo (s-R) (s+R) := by
    rw [hR]
    constructor <;> linarith [le_abs_self (t-s),neg_abs_le (t-s)]
  have h0 : s ∈ Ioo (s-R) (s+R) := by rw [hR]; constructor <;> linarith [abs_nonneg (t-s)]
  obtain ⟨v,hv,cv⟩ := (picard f K B lip ct bound s x 1 R).exists_forall_mem_closedBall_eq_hasDerivWithinAt_continuousOn
  have mem : closedBall x (1:ℝ) ×ˢ Icc (s-R) (s+R) ∈ 𝓝 (x,t) :=
    prod_mem_nhds (closedBall_mem_nhds _ zero_lt_one) (Icc_mem_nhds ht.1 ht.2)
  apply (cv.continuousAt mem).congr_of_eventuallyEq
  filter_upwards [prod_mem_nhds (closedBall_mem_nhds x zero_lt_one) (Ioo_mem_nhds ht.1 ht.2)] with p hp
  have eqn := ODE_solution_unique_of_mem_Ioo (s := fun _ => univ) (fun t _ => (lip t).lipschitzOnWith)
    h0 (f := u s p.1) (fun q _ => ⟨der s p.1 q,mem_univ _⟩)
    (g := fun z => v (p.1,z)) (fun q hq => ⟨((hv p.1 hp.1).2 q (Ioo_subset_Icc_self hq)).hasDerivAt (Icc_mem_nhds hq.1 hq.2),mem_univ _⟩)
    ((init s p.1).trans (hv p.1 hp.1).1.symm)
  exact eqn hp.2

def Evolution.homeomorph (u : Evolution f) (s t : ℝ) : V ≃ₜ V where
  toFun x := u.path s x t
  invFun x := u.path t x s
  left_inv x := (u.compose s x t s).trans (u.start s x)
  right_inv x := (u.compose t x s t).trans (u.start t x)
  continuous_toFun := (u.continuous s).comp (continuous_id.prodMk continuous_const)
  continuous_invFun := (u.continuous t).comp (continuous_id.prodMk continuous_const)

include lip in
theorem Evolution.equivariant (u : Evolution f) (P : V →L[ℝ] V)
    (comm : ∀ t x, P (f t x) = f t (P x)) (s : ℝ) (x : V) (t : ℝ) :
    P (u.path s x t) = u.path s (P x) t := by
  apply congrFun (unique f K lip (u := fun q => P (u.path s x q)) (v := u.path s (P x))
    (fun q => (P.hasFDerivAt.comp_hasDerivAt q (u.derivative s x q)).congr_deriv (comm _ _))
    (u.derivative s (P x)) (by rw [u.start,u.start])) t

end Submission.Obl.Weinstein__markedCoulombGalerkinWindows.RegularizedFlow
