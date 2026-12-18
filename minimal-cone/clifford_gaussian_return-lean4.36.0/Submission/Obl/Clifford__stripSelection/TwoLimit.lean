import Mathlib

/-! # Second derivatives at moving points under finite regularity -/

open Filter
open scoped Topology ContDiff

namespace Submission.Obl.Clifford__stripSelection

variable {E F G : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- The trial functions need only be twice differentiable with continuous
derivatives near each point at which we evaluate a residual. -/
structure TwoLimit (L : Filter ℕ) (P : ℕ → E → F) (A : E → F) (p : ℕ → E) (x : E) : Prop where
  trials : ∀ᶠ i in L, ContDiffAt ℝ 2 (P i) (p i)
  regular : ContDiffAt ℝ 2 A x
  conv : ∀ j : ℕ, j ≤ 2 → Tendsto (fun i => iteratedFDeriv ℝ j (P i) (p i))
    L (𝓝 (iteratedFDeriv ℝ j A x))

namespace TwoLimit

variable {L : Filter ℕ} {P : ℕ → E → F} {A : E → F} {p : ℕ → E} {x : E}

theorem fixed (hp : Tendsto p L (𝓝 x)) (ha : ContDiffAt ℝ 2 A x) :
    TwoLimit L (fun _ => A) A p x := by
  refine ⟨hp.eventually (ha.eventually (by norm_num)), ha, fun j hj => ?_⟩
  exact (ha.continuousAt_iteratedFDeriv (by exact_mod_cast hj)).tendsto.comp hp

theorem moving (hP : ∀ i, ContDiff ℝ 4 (P i)) (ha : ContDiff ℝ 3 A)
    (h : ∀ j : ℕ, j ≤ 3 → TendstoLocallyUniformly
      (fun i => iteratedFDeriv ℝ j (P i)) (iteratedFDeriv ℝ j A) L)
    (hp : Tendsto p L (𝓝 x)) : TwoLimit L P A p x := by
  refine ⟨Eventually.of_forall (fun i => ((hP i).of_le (by norm_num : (2 : WithTop ℕ∞) ≤ 4)).contDiffAt),
    (ha.of_le (by norm_num : (2 : WithTop ℕ∞) ≤ 3)).contDiffAt, fun j hj => ?_⟩
  have hj' : j ≤ 3 := by omega
  exact (h j hj').tendsto_comp (ha.continuous_iteratedFDeriv (by exact_mod_cast hj')).continuousAt hp

theorem eval (h : TwoLimit L P A p x) {j : ℕ} (hj : j ≤ 2) (v : Fin j → E) :
    Tendsto (fun i => iteratedFDeriv ℝ j (P i) (p i) v) L (𝓝 (iteratedFDeriv ℝ j A x v)) :=
  ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin j => E) F v).continuous.tendsto _).comp (h.conv j hj)

theorem value (h : TwoLimit L P A p x) : Tendsto (fun i => P i (p i)) L (𝓝 (A x)) := by
  simpa only [iteratedFDeriv_zero_apply] using h.eval (j := 0) (by decide) Fin.elim0

theorem first (h : TwoLimit L P A p x) (v : E) :
    Tendsto (fun i => fderiv ℝ (P i) (p i) v) L (𝓝 (fderiv ℝ A x v)) := by
  simpa only [iteratedFDeriv_one_apply] using h.eval (j := 1) (by decide) (fun _ => v)

theorem second (h : TwoLimit L P A p x) (v w : E) :
    Tendsto (fun i => fderiv ℝ (fun y => fderiv ℝ (P i) y w) (p i) v)
      L (𝓝 (fderiv ℝ (fun y => fderiv ℝ A y w) x v)) := by
  have eq {f : E → F} {z : E} (hf : ContDiffAt ℝ 2 f z) :
      fderiv ℝ (fun y => fderiv ℝ f y w) z v = iteratedFDeriv ℝ 2 f z ![v,w] := by
    let a := ContinuousLinearMap.apply ℝ F w
    have hd := (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)
    change fderiv ℝ (a ∘ fderiv ℝ f) z v = _
    rw [fderiv_comp _ a.differentiableAt hd, a.fderiv, iteratedFDeriv_two_apply]
    rfl
  rw [eq h.regular]
  exact (h.eval le_rfl ![v,w]).congr' (h.trials.mono fun i hi => (eq hi).symm)

theorem comp {Q : ℕ → F → G} {B : F → G}
    (outer : TwoLimit L Q B (fun i => P i (p i)) (A x))
    (inner : TwoLimit L P A p x) :
    TwoLimit L (fun i => Q i ∘ P i) (B ∘ A) p x := by
  refine ⟨(outer.trials.and inner.trials).mono (fun i hi => hi.1.comp (p i) hi.2),
    outer.regular.comp x inner.regular, fun j hj => ?_⟩
  have hj' : (j : WithTop ℕ∞) ≤ 2 := by exact_mod_cast hj
  -- The j-th Taylor coefficient uses only orders through j.
  rw [iteratedFDeriv_comp outer.regular inner.regular hj']
  refine Tendsto.congr' (f₁ := fun i =>
    (ftaylorSeries ℝ (Q i) (P i (p i))).taylorComp (ftaylorSeries ℝ (P i) (p i)) j) ?_ ?_
  · filter_upwards [outer.trials, inner.trials] with i ho hi
    exact (iteratedFDeriv_comp ho hi hj').symm
  apply tendsto_finsetSum
  intro c _
  have parts : Tendsto (fun i a => iteratedFDeriv ℝ (c.partSize a) (P i) (p i))
      L (𝓝 fun a => iteratedFDeriv ℝ (c.partSize a) A x) :=
    tendsto_pi_nhds.mpr fun a => inner.conv _ ((c.partSize_le a).trans hj)
  have terms := (outer.conv c.length (c.length_le.trans hj)).prodMk_nhds parts
  exact ((c.compAlongOrderedFinpartitionL ℝ E F G).continuous_uncurry_of_multilinear.tendsto _).comp terms

theorem mul {U V : ℕ → E → ℝ} {a b : E → ℝ} (hu : TwoLimit L U a p x)
    (hv : TwoLimit L V b p x) :
    TwoLimit L (fun i y => U i y * V i y) (fun y => a y * b y) p x := by
  have pair : TwoLimit L (fun i y => (U i y,V i y)) (fun y => (a y,b y)) p x := by
    refine ⟨(hu.trials.and hv.trials).mono fun _ h => h.1.prodMk h.2,
      hu.regular.prodMk hv.regular, fun j hj => ?_⟩
    have hj' : (j : WithTop ℕ∞) ≤ 2 := by exact_mod_cast hj
    rw [iteratedFDeriv_prodMk hu.regular hv.regular hj']
    let e := ContinuousMultilinearMap.prodL ℝ (fun _ : Fin j => E) ℝ ℝ
    apply ((e.continuous.tendsto _).comp
      ((hu.conv j hj).prodMk_nhds (hv.conv j hj))).congr'
    filter_upwards [hu.trials, hv.trials] with i hi hk
    exact (iteratedFDeriv_prodMk hi hk hj').symm
  exact comp (P := fun i y => (U i y,V i y)) (A := fun y => (a y,b y))
    (fixed pair.value (A := fun z : ℝ × ℝ => z.1 * z.2) (by fun_prop)) pair

end TwoLimit

end Submission.Obl.Clifford__stripSelection
