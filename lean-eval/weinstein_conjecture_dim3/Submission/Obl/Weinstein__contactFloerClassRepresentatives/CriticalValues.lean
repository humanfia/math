import Submission.Lib.FloerMinmax
import Submission.Lib.FramedMonopole

/-! A scalar formulation of the fixed-degree construction. The filtration data
can be recovered from one continuous critical value, including at exceptional
parameters. Its derivative must be realized by the same configuration that
realizes its value. -/

noncomputable section

namespace Submission.Obl.Weinstein__contactFloerClassRepresentatives

open LeanEval.Geometry.WeinsteinConjecture3DProblem
open Submission.Lib.ContactMonopole Submission.Lib.FramedMonopole Submission.Lib.FloerMinmax
open Set Filter
open scoped Manifold ContDiff Topology

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M] [MeasurableSpace M]
  {a : OneForm I (M := M)} {c : BoxCover I M} (g : Background a c)
  (h : OneForm I (M := M))

/-- A continuous choice of unshifted critical value. On the regular set
both its value and its derivative come from a solution of degree `d`. -/
def IsCriticalValueFamily (d : ℤ) (S : Set ℝ) (T : ℝ) (A : ℝ → ℝ) : Prop :=
  (∀ x y, (S ∩ Icc x y).Finite) ∧
  (∀ r ≥ T, ContinuousAt A r) ∧
  ∀ r ≥ T, r ∉ S → ∃ u : Configuration I M,
    Solves g h r u ∧ HasGrading g r u d ∧
    2 * A r = charge g h u - r * energy g 0 u ∧
    HasDerivAt A (-(energy g 0 u) / 2) r

/-- The representative data at a fixed degree, exceptional set, threshold and
energy shift. -/
def HasRepresentatives (d : ℤ) (S : Set ℝ) (T b : ℝ) : Prop :=
  ∃ (n : ℝ → ℕ) (u : (r : ℝ) → Fin (n r) → Configuration I M)
    (f : (r : ℝ) → FilteredClass (Fin (n r))),
    (∀ x y, (S ∩ Icc x y).Finite) ∧
    (∀ r ≥ T, ∀ η > (0 : ℝ), ∀ᶠ s in 𝓝 r,
      (f r).ContinuesTo (f s) η ∧ (f s).ContinuesTo (f r) η) ∧
    (∀ r ≥ T, r ∉ S → Nonempty (RegularSpectrum f (fun s i => energy g b (u s i)) r)) ∧
    ∀ r ≥ T, r ∉ S → ∀ i : Fin (n r),
      Solves g h r (u r i) ∧ HasGrading g r (u r i) d ∧
      2 * (f r).action i = charge g h (u r i) - r * energy g b (u r i)

private def singletonClass (v : ℝ) : FilteredClass (Fin 1) where
  action _ := v
  supports := {{0}}
  represented := singleton_nonempty _
  nonzero := by simp
  finiteSpectrum := toFinite _

private theorem singletonClass_level (v : ℝ) (z : (singletonClass v).supports) :
    (singletonClass v).level z = v := by
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup' ((singletonClass v).nonzero z.val z.property)
    (singletonClass v).action
  exact hi

private theorem singletonClass_continues {x y η : ℝ} (hxy : y ≤ x + η) :
    (singletonClass x).ContinuesTo (singletonClass y) η := by
  intro z
  obtain ⟨w, hw⟩ := (singletonClass y).represented
  exact ⟨⟨w, hw⟩, by simpa only [singletonClass_level] using hxy⟩

private theorem singletonClass_continuation {v : ℝ → ℝ} {r : ℝ} (hv : ContinuousAt v r)
    (η : ℝ) (hη : 0 < η) : ∀ᶠ s in 𝓝 r,
      (singletonClass (v r)).ContinuesTo (singletonClass (v s)) η ∧
      (singletonClass (v s)).ContinuesTo (singletonClass (v r)) η := by
  filter_upwards [Metric.tendsto_nhds.mp hv η hη] with s hs
  rw [Real.dist_eq, abs_lt] at hs
  exact ⟨singletonClass_continues (by linarith), singletonClass_continues (by linarith)⟩

private def singletonSpectrum {v e : ℝ → ℝ} {r : ℝ} (hv : HasDerivAt v (-(e r) / 2) r) :
    RegularSpectrum (fun s => singletonClass (v s)) (fun s _ => e s) r where
  count := 1
  value _ := v
  point _ := 0
  atPoint _ := rfl
  derivative _ := hv
  distinct := Function.injective_of_subsingleton _
  lists := Eventually.of_forall fun _ _ _ _ => ⟨0, rfl⟩

variable {g h} {d : ℤ} {S : Set ℝ} {T : ℝ}

/-- Apply any energy shift to a scalar critical value. A single support with
one label gives the required filtration at every parameter. -/
theorem IsCriticalValueFamily.representatives {A : ℝ → ℝ}
    (hf : IsCriticalValueFamily g h d S T A) (b : ℝ) :
    HasRepresentatives g h d S T b := by
  classical
  obtain ⟨hS, hcont, hreg⟩ := hf
  let : ∀ x : M, ContinuousAdd (TangentSpace I x →L[ℝ] ℝ) := fun _ =>
    inferInstanceAs (ContinuousAdd (E →L[ℝ] ℝ))
  let u (r : ℝ) : Configuration I M :=
    if hr : T ≤ r ∧ r ∉ S then (hreg r hr.1 hr.2).choose else ⟨0, 0, 0⟩
  have hu (r : ℝ) (hr : T ≤ r) (hs : r ∉ S) :
      Solves g h r (u r) ∧ HasGrading g r (u r) d ∧
      2 * A r = charge g h (u r) - r * energy g 0 (u r) ∧
      HasDerivAt A (-(energy g 0 (u r)) / 2) r := by
    simpa only [u, dite_eq_left (And.intro hr hs)] using (hreg r hr hs).choose_spec
  let v (r : ℝ) := A r - r * (b / 2)
  refine ⟨fun _ => 1, fun r _ => u r, fun r => singletonClass (v r), hS, ?_, ?_, ?_⟩
  · intro r hr
    apply singletonClass_continuation
    exact (hcont r hr).sub (continuousAt_id.mul continuousAt_const)
  · intro r hr hs
    refine ⟨singletonSpectrum (v := v) (e := fun s => energy g b (u s)) ?_⟩
    have hd := (hu r hr hs).2.2.2.sub ((hasDerivAt_id r).mul_const (b / 2))
    convert hd using 1
    · rfl
    · dsimp [energy]
      ring
  · intro r hr hs i
    obtain ⟨hsol, hdeg, hval, _⟩ := hu r hr hs
    refine ⟨hsol, hdeg, ?_⟩
    change 2 * (A r - r * (b / 2)) = _
    simp only [energy] at hval ⊢
    linarith only [hval]

/-- In the opposite direction the min-max of the unshifted filtration gives
the scalar critical value, without any estimate on the charge. -/
theorem HasRepresentatives.exists_criticalValueFamily (hf : HasRepresentatives g h d S T 0) :
    ∃ A, IsCriticalValueFamily g h d S T A := by
  classical
  obtain ⟨n, u, f, hS, hcont, hreg, hu⟩ := hf
  let A (s : ℝ) := (f s).minmax
  have hA (r : ℝ) (hr : T ≤ r) : ContinuousAt A r :=
    FilteredClass.continuousAt_minmax_of_continuation f (hcont r hr)
  refine ⟨A, hS, hA, ?_⟩
  intro r hr hs
  obtain ⟨w⟩ := hreg r hr hs
  have hnear : ∀ᶠ s in 𝓝 r, ∃ i, A s = w.value i s := by
    filter_upwards [w.lists] with s hlist
    obtain ⟨z, i, hi, _, hval⟩ := (f s).exists_active_generator
    obtain ⟨j, hj⟩ := hlist z i hi
    exact ⟨j, hval.symm.trans hj⟩
  obtain ⟨i, hi⟩ := exists_active_branch w.value (hA r hr)
    (fun j => (w.derivative j).continuousAt) hnear w.distinct
  obtain ⟨hsol, hdeg, hval⟩ := hu r hr hs (w.point i)
  exact ⟨u r (w.point i), hsol, hdeg,
    hi.self_of_nhds.trans (w.atPoint i) ▸ hval,
    hi.hasDerivAt_iff.mpr (w.derivative i)⟩

end Submission.Obl.Weinstein__contactFloerClassRepresentatives
