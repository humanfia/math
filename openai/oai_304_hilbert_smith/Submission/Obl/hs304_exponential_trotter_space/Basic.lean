import Mathlib

/- From LOT session x0207, o056 split glue, commit 683957b. -/

noncomputable section

set_option linter.unusedSectionVars false

namespace Submission.Obl.hs304_exponential_trotter_space

open Filter Topology

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

abbrev Curves (G : Type*) [Group G] [TopologicalSpace G] :=
  ContinuousMonoidHom (Multiplicative ℝ) G

def approximant (v w : Curves G) (t : ℝ) (n : ℕ) : G :=
  (v (Multiplicative.ofAdd (t / ((n + 1 : ℕ) : ℝ))) *
    w (Multiplicative.ofAdd (t / ((n + 1 : ℕ) : ℝ)))) ^ (n + 1)

def TrotterLaw (A : Curves G → Curves G → Curves G) : Prop :=
  ∀ v w t, Tendsto (approximant v w t) atTop
    (nhds ((A v w) (Multiplicative.ofAdd t)))

def scale (s : ℝ) (v : Curves G) : Curves G where
  toFun x := v (Multiplicative.ofAdd (s * Multiplicative.toAdd x))
  map_one' := by simp
  map_mul' x y := by
    simp only [toAdd_mul, mul_add, ofAdd_add, map_mul]
  continuous_toFun := v.continuous.comp (by fun_prop)

@[simp]
theorem scale_apply (s : ℝ) (v : Curves G) (t : ℝ) :
    scale s v (Multiplicative.ofAdd t) = v (Multiplicative.ofAdd (s * t)) := rfl

theorem continuous_scale : Continuous (fun p : ℝ × Curves G => scale p.1 p.2) := by
  apply ContinuousMonoidHom.continuous_of_continuous_uncurry
  change Continuous (fun p : (ℝ × Curves G) × Multiplicative ℝ =>
    p.1.2 (Multiplicative.ofAdd (p.1.1 * Multiplicative.toAdd p.2)))
  fun_prop

def ofRealCurve (f : ContinuousMap ℝ G)
    (hf : ∀ s t, f (s + t) = f s * f t) : Curves G where
  toFun x := f (Multiplicative.toAdd x)
  map_one' := by
    have h := hf 0 0
    simp only [add_zero] at h
    exact (mul_left_cancel (show f 0 * 1 = f 0 * f 0 by simpa using h)).symm
  map_mul' x y := hf _ _
  continuous_toFun := f.continuous.comp (by fun_prop)

@[simp]
theorem ofRealCurve_apply (f : ContinuousMap ℝ G)
    (hf : ∀ s t, f (s + t) = f s * f t) (t : ℝ) :
    ofRealCurve f hf (Multiplicative.ofAdd t) = f t := rfl

theorem curve_power (v : Curves G) (t : ℝ) (n : ℕ) :
    v (Multiplicative.ofAdd (t / ((n + 1 : ℕ) : ℝ))) ^ (n + 1) =
      v (Multiplicative.ofAdd t) := by
  rw [← map_pow]
  congr 1
  apply Multiplicative.toAdd.injective
  simp only [toAdd_pow, toAdd_ofAdd, nsmul_eq_mul]
  have hn : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  field_simp

variable [T2Space G]

theorem TrotterLaw.unique (A : Curves G → Curves G → Curves G) (hA : TrotterLaw A)
    (v w u : Curves G)
    (hu : ∀ t, Tendsto (approximant v w t) atTop (nhds (u (Multiplicative.ofAdd t)))) :
    A v w = u := by
  apply ContinuousMonoidHom.ext
  intro t
  exact tendsto_nhds_unique (hA v w (Multiplicative.toAdd t))
    (hu (Multiplicative.toAdd t))

theorem TrotterLaw.one_left (A : Curves G → Curves G → Curves G) (hA : TrotterLaw A)
    (v : Curves G) : A 1 v = v := by
  apply TrotterLaw.unique A hA 1 v v
  intro t
  have heq : approximant (1 : Curves G) v t = fun _ => v (Multiplicative.ofAdd t) := by
    funext n
    simp only [approximant, ContinuousMonoidHom.one_toFun, one_mul, curve_power]
  rw [heq]
  exact tendsto_const_nhds

theorem TrotterLaw.neg_left (A : Curves G → Curves G → Curves G) (hA : TrotterLaw A)
    (v : Curves G) : A (scale (-1) v) v = 1 := by
  apply TrotterLaw.unique A hA (scale (-1) v) v 1
  intro t
  have heq : approximant (scale (-1) v) v t = fun _ => (1 : G) := by
    funext n
    simp only [approximant, scale_apply, neg_one_mul, ofAdd_neg, map_inv, inv_mul_cancel, one_pow]
  rw [heq]
  exact tendsto_const_nhds

end Submission.Obl.hs304_exponential_trotter_space
