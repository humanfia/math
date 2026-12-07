-- Adapted from this LOT tree, o070/x0171 at deb4397, WallIsolation.lean.
-- Adapted from this LOT tree, o063/1f97b20 at 1f97b20, WallIsolation.lean.
import Submission.Obl.Weinstein__markedCoulombGalerkinWindows.HarmonicTransition
import Submission.Lib.FiniteMorseApproximation.Family

/-! Uniform collars for the block cut by the auxiliary scalar and the harmonic height. -/

noncomputable section
namespace Submission.Obl.Weinstein__markedCoulombGalerkinWindows.HarmonicWall

open Set Filter
open Submission.Lib.IsolatedRampIndex.FiniteIsolation
open Submission.Lib.FiniteMorseApproximation
open scoped Topology

variable {X P : Type*} [TopologicalSpace X] [T2Space X] [TopologicalSpace P] [CompactSpace P]

def block (S : Set X) (h z : X → ℝ) (radius : ℝ) : Set X :=
  S ∩ (h ⁻¹' Iic radius ∩ z ⁻¹' Icc (-2:ℝ) 2)

/-- The two scalar faces and the harmonic face are excluded uniformly over
all parameters and time translates. Only interior confinement in the other
physical directions and a harmonic speed estimate enter as hypotheses. -/
theorem uniform_window {A R η D W : ℝ} (p : Transition A R η) (hA : 5 ≤ A) (hD : 0 ≤ D)
    {φ : P → Flow ℝ X} (U : RampFamily φ W) (S : Set X) {h z : X → ℝ}
    (hc : Continuous h) (zc : Continuous z)
    (compact : IsCompact (block S h z (p.outer+D)))
    (bounds : ∀ i j s x, let path := fun v => (U.ramp i j).evolve () s v x
      (∀ v, path v ∈ block S h z (p.outer+D)) →
      x ∈ interior S ∧ (∀ t u, |h (path t)-h (path u)| ≤ D*|t-u|) ∧
      ∀ t, HasDerivAt (fun u => z (path u)) (velocity A (p.k (h (path t))) (z (path t))) t) :
    ∃ T ≥ (0:ℝ), U.Window (block S h z (p.outer+D)) T := by
  apply U.uniform_window compact compact.isClosed
  intro i j s x inside
  obtain ⟨intS,speed,ode⟩ := bounds i j s x inside
  let path := fun v => (U.ramp i j).evolve () s v x
  have hst := interior_of_entire (height := fun t => h (path t)) (s := fun t => z (path t))
    (k := fun t => p.k (h (path t))) hA hD (fun t => (p.range _).1) (fun t => p.outer_eq _)
    speed (fun u => (inside u).2.2) ode s
  have self : path s = x := (U.ramp i j).refl () s x
  rw [self] at hst
  rw [block,interior_inter,interior_inter]
  refine ⟨intS,?_,?_⟩
  · have nb : h ⁻¹' Iio (p.outer+D) ∈ 𝓝 x := hc.continuousAt (Iio_mem_nhds hst.2)
    apply mem_interior_iff_mem_nhds.mpr (Filter.mem_of_superset nb ?_)
    intro y hy
    exact (show h y < p.outer+D from hy).le
  · have nb : z ⁻¹' Ioo (-2:ℝ) 2 ∈ 𝓝 x := zc.continuousAt (Ioo_mem_nhds hst.1.1 hst.1.2)
    apply mem_interior_iff_mem_nhds.mpr (Filter.mem_of_superset nb ?_)
    intro y hy
    exact ⟨(show -2 < z y from hy.1).le,(show z y < 2 from hy.2).le⟩

/-- A pointwise bound on parameter work over the unit profile gives the
same cost on every complete capped leg, for arbitrary collar lengths. -/
theorem leg_cost {a b C : ℝ} (ha : a ≤ 0) (hb : 1 ≤ b) (F F' : ℝ → ℝ)
    (dF : ∀ t ∈ Icc a b, HasDerivAt F (F' t) t)
    (budget : ∀ t ∈ Icc a b, F' t ≤ C*deriv CappedProfile.step t) :
    F b ≤ F a + C := by
  let J (t : ℝ) := F t-C*CappedProfile.step t
  have dJ (t : ℝ) (ht : t ∈ Icc a b) : HasDerivAt J (F' t-C*deriv CappedProfile.step t) t :=
    (dF t ht).sub (((CappedProfile.smooth.differentiable (by simp) t).hasDerivAt).const_mul C)
  have anti : AntitoneOn J (Icc a b) := antitoneOn_of_deriv_nonpos (convex_Icc ..)
    (fun t ht => (dJ t ht).continuousAt.continuousWithinAt)
    (fun t ht => (dJ t (interior_subset ht)).differentiableAt.differentiableWithinAt)
    (fun t ht => (dJ t (interior_subset ht)).deriv ▸ sub_nonpos.mpr (budget t (interior_subset ht)))
  have ab : a ≤ b := by linarith
  have cost := anti (left_mem_Icc.mpr ab) (right_mem_Icc.mpr ab) ab
  simpa [J,CappedProfile.left ha,CappedProfile.right hb,sub_le_iff_le_add] using cost

end Submission.Obl.Weinstein__markedCoulombGalerkinWindows.HarmonicWall
