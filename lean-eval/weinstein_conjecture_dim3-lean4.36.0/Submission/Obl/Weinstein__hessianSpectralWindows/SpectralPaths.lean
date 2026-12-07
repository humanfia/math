-- Adapted from this LOT tree, o008/x0023 at cdadef8, SpectralPaths.lean.
import Submission.Obl.Weinstein__hessianSpectralWindows.SpectralTransport
import Mathlib.Topology.LocallyConstant.Basic

/-! # Constant band ranks on paths with discrete smooth eigenfunction resolutions -/

noncomputable section

namespace Submission.Obl.Weinstein__hessianSpectralWindows.DiscreteSpectral

open Set Module Filter
open scoped RealInnerProductSpace Topology

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

theorem Resolution.gap_of_value_ne {A : V →ₗ[ℝ] V} (b : Resolution A) (hA : A.IsSymmetric)
    {e : ℝ} (hn : ∀ i, b.value i ≠ e) : Gap A e := by
  intro v hv
  have he (i : b.Index) : inner ℝ (b.vector i) v = 0 := b.orthogonal_eigen hA hv (hn i)
  have h := (b.parseval v).tsum_eq
  simp only [he,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,tsum_zero] at h
  exact norm_eq_zero.mp (eq_zero_of_pow_eq_zero h.symm)

theorem Resolution.symmetric_window {A : V →ₗ[ℝ] V} (b : Resolution A) (hA : A.IsSymmetric) :
    ∃ w > (0 : ℝ), Gap A w ∧ Gap A (-w) := by
  have s := (b.finite 2).image (fun i => |b.value i|)
  obtain ⟨w,hw,hout⟩ := (Ioo_infinite (show (1:ℝ) < 2 by norm_num)).exists_notMem_finite s
  have hw₀ : 0 < w := zero_lt_one.trans hw.1
  have ne (i : b.Index) : |b.value i| ≠ w := fun he =>
    hout ⟨i,show |b.value i| ≤ 2 from he ▸ hw.2.le,he⟩
  refine ⟨w,hw₀,b.gap_of_value_ne hA ?_,b.gap_of_value_ne hA ?_⟩
  · intro i hi
    exact ne i (by rw [hi,abs_of_pos hw₀])
  · intro i hi
    exact ne i (by rw [hi,abs_neg,abs_of_pos hw₀])

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- Continuity for a family of unbounded operators on a common domain means that
the difference between nearby members is bounded there with norm tending to zero. -/
def ContinuousDifference (A : X → V →ₗ[ℝ] V) : Prop :=
  ∀ x : X, ∀ ε > (0 : ℝ), ∀ᶠ y in 𝓝 x, ∀ v : V, ‖A y v-A x v‖ ≤ ε*‖v‖

theorem ContinuousDifference.comp {A : X → V →ₗ[ℝ] V} (h : ContinuousDifference A)
    {f : Y → X} (hf : Continuous f) : ContinuousDifference (A ∘ f) :=
  fun y ε he => hf.continuousAt.eventually (h (f y) ε he)

/-- A symmetric gap window exists on an open neighborhood of every parameter. -/
theorem local_window {A : X → V →ₗ[ℝ] V} (hs : ∀ x, (A x).IsSymmetric)
    (hparam : ContinuousDifference A) (x : X) (b : Resolution (A x)) :
    ∃ w > (0 : ℝ), ∀ᶠ y in 𝓝 x, Gap (A y) w ∧ Gap (A y) (-w) := by
  obtain ⟨w,hw,hp,hn⟩ := b.symmetric_window (hs x)
  obtain ⟨d,hd,pg⟩ := b.gap_stable (hs x) hp
  obtain ⟨δ,hδ,ng⟩ := b.gap_stable (hs x) hn
  refine ⟨w,hw,?_⟩
  filter_upwards [hparam x d hd,hparam x δ hδ] with y hy hy'
  exact ⟨pg (A y) w hy (by simpa using hd.le),ng (A y) (-w) hy' (by simpa using hδ.le)⟩

/-- On a connected parameter set, the algebraic rank of a half-open spectral
band stays constant whenever its two endpoints avoid the spectrum. -/
theorem constant_rank [PreconnectedSpace X] {A : X → V →ₗ[ℝ] V}
    (hs : ∀ x, (A x).IsSymmetric) (hb : ∀ x, Nonempty (Resolution (A x)))
    (hparam : ContinuousDifference A) {a z : ℝ} (haz : a < z)
    (hg : ∀ x, Gap (A x) a ∧ Gap (A x) z) (x y : X) :
    finrank ℝ (band (A x) (Ico a z)) = finrank ℝ (band (A y) (Ico a z)) := by
  let f (x : X) := finrank ℝ (band (A x) (Ico a z))
  have loc : IsLocallyConstant f := (IsLocallyConstant.iff_eventually_eq f).mpr (by
    intro p
    obtain ⟨b⟩ := hb p
    obtain ⟨δ,hδ,stable⟩ := b.rank_stable (hs p) haz (hg p).1 (hg p).2
    filter_upwards [hparam p δ hδ] with q hdiff
    exact (stable (A q) (hs q) (hb q).some hdiff).symm)
  exact loc.apply_eq_of_isPreconnected isPreconnected_univ (mem_univ x) (mem_univ y)

end Submission.Obl.Weinstein__hessianSpectralWindows.DiscreteSpectral
