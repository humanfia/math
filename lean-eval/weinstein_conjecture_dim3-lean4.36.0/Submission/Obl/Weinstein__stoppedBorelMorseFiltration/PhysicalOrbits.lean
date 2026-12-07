-- Adapted from this LOT tree, o064/x0160 at 1fe4f52, PhysicalOrbits.lean.
import Submission.Obl.Weinstein__stoppedBorelMorseFiltration.AutonomousFiber
import Submission.Obl.Weinstein__stoppedBorelMorseFiltration.SelectorSlope

/-! Compactness and phase-slice isolation give finitely many critical
orbits in a tested closed action sublevel. -/

noncomputable section

namespace Submission.Obl.Weinstein__stoppedBorelMorseFiltration.AutonomousFiber

open Set Filter Topology
open Submission.Lib.FiniteMorseApproximation Submission.Lib.FiniteBorelFiltration
open scoped ContDiff Classical

variable {b c : ℕ} {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]

theorem isolated_derivative (f : V → ℝ) (hf : ContDiff ℝ ∞ f) (x : V) (hx : fderiv ℝ f x = 0)
    (hr : (fderiv ℝ (fderiv ℝ f) x).IsInvertible) : ∀ᶠ y in 𝓝 x, fderiv ℝ f y = 0 → y = x := by
  obtain ⟨e,he⟩ := hr
  have hd := (hf.fderiv_right (m := ∞) (by simp)).contDiffAt (x := x)
  have h : HasFDerivAt (fderiv ℝ f) (e : V →L[ℝ] (V →L[ℝ] ℝ)) x := by
    rw [he]
    exact (hd.differentiableAt (by simp)).hasFDerivAt
  have h₀ : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  let k := hd.toOpenPartialHomeomorph _ h h₀
  have hmem := hd.mem_toOpenPartialHomeomorph_source h h₀
  filter_upwards [k.open_source.mem_nhds hmem] with y hy hzero
  exact k.injOn hy hmem (hzero.trans hx.symm)

theorem critical_rotated (f : State b c → ℝ) (hf : ContDiff ℝ ∞ f)
    (inv : ∀ z : ℂ, ‖z‖ = 1 → ∀ y, f (rotate z y) = f y)
    {x : State b c} (hx : critical f x) {z : ℂ} (hz : ‖z‖ = 1) : critical f (rotate z x) := by
  let R := SelectorSlope.rotation (b := b) (c := c) z⁻¹
  have he : R (rotate z x) = x := by
    change rotate z⁻¹ (rotate z x) = x
    have hn : z ≠ 0 := by intro hh; simp [hh] at hz
    rw [rotate_mul,inv_mul_cancel₀ hn,rotate_one]
  have h : HasFDerivAt f (0 : State b c →L[ℝ] ℝ) (R (rotate z x)) := by
    rw [he,← hx]
    exact (hf.differentiable (by simp) x).hasFDerivAt
  have comp : f ∘ R = f := funext fun y => inv z⁻¹ (by simp [hz]) y
  have h' := h.comp (rotate z x) R.hasFDerivAt
  rw [comp] at h'
  exact h'.fderiv.trans (ContinuousLinearMap.zero_comp _)

/-- A phase coordinate scaled to be one at the center. Its normalization
and the resulting transverse point depend continuously on the nonzero chart. -/
structure PhaseSlice (b c : ℕ) where
  coord : (Fin c → ℂ) →L[ℂ] ℂ

namespace PhaseSlice

variable (s : PhaseSlice b c)

def form : State b c →L[ℝ] ℝ := Complex.imCLM.comp ((s.coord.restrictScalars ℝ).comp (ContinuousLinearMap.snd ℝ _ _))

def scalar (y : State b c) := (‖s.coord y.2‖ : ℂ) / s.coord y.2

def normal (y : State b c) : s.form.ker := ⟨rotate (s.scalar y) y,by
  change (s.coord (s.scalar y • y.2)).im = 0
  rw [map_smul,smul_eq_mul]
  by_cases he : s.coord y.2 = 0
  · rw [he,mul_zero]; rfl
  · rw [show s.scalar y * s.coord y.2 = (‖s.coord y.2‖:ℂ) from div_mul_cancel₀ _ he]; rfl⟩

theorem scalar_unit {y : State b c} (h : s.coord y.2 ≠ 0) : ‖s.scalar y‖ = 1 := by
  simp [scalar,div_self (norm_ne_zero_iff.mpr h)]

theorem scalar_cont {y : State b c} (h : s.coord y.2 ≠ 0) : ContinuousAt s.scalar y :=
  (Complex.continuous_ofReal.comp (s.coord.continuous.comp continuous_snd).norm).continuousAt.div
    (s.coord.continuous.comp continuous_snd).continuousAt h

theorem normal_cont {y : State b c} (h : s.coord y.2 ≠ 0) : ContinuousAt s.normal y :=
  IsInducing.subtypeVal.continuousAt_iff.mpr (continuous_fst.continuousAt.prodMk ((s.scalar_cont h).smul continuous_snd.continuousAt))

theorem normal_self {x : State b c} (hx : s.coord x.2 = 1) : (s.normal x).val = x := by
  change rotate (s.scalar x) x = x
  simp [scalar,hx,rotate_one]

theorem transverse {x : State b c} (hx : s.coord x.2 = 1) : s.form (phase x) ≠ 0 := by
  change (s.coord (Complex.I • x.2)).im ≠ 0
  rw [map_smul,hx,smul_eq_mul,mul_one]
  exact one_ne_zero

end PhaseSlice

theorem critical_isolated (f : State b c → ℝ) (hf : ContDiff ℝ ∞ f)
    (inv : ∀ z : ℂ, ‖z‖ = 1 → ∀ y, f (rotate z y) = f y) {x : State b c}
    (hx : critical f x) (reg : regularOrbit f x) : ∀ᶠ y in 𝓝 x, critical f y → y ∈ orbit x := by
  by_cases h : x.2 = 0
  · have ker (v : State b c) (hv : fderiv ℝ (fderiv ℝ f) x v = 0) : v = 0 := by
      have h' := (reg v).mp hv
      have hp : phase x = 0 := by apply Prod.ext <;> simp [phase,h]
      simpa [hp] using h'
    have iso := isolated_derivative f hf x hx (SliceHessian.invertible_of_ker _ ker)
    exact iso.mono (fun y hy h => (hy h).symm ▸ orbit_self x)
  · obtain ⟨j,hj⟩ : ∃ j, x.2 j ≠ 0 := Classical.byContradiction fun hn =>
      h (funext fun j => not_not.mp (not_exists.mp hn j))
    let s : PhaseSlice b c := ⟨(x.2 j)⁻¹ • ContinuousLinearMap.proj j⟩
    have hs : s.coord x.2 = 1 := inv_mul_cancel₀ hj
    have ne₀ : s.coord x.2 ≠ 0 := hs ▸ one_ne_zero
    let z := s.normal x
    have he : z.val = x := s.normal_self hs
    let g (w : s.form.ker) := f w.val
    have hd {w : s.form.ker} (hc : critical f w.val) : fderiv ℝ g w = 0 := by
      have hw : HasFDerivAt f (0 : State b c →L[ℝ] ℝ) w.val := hc ▸ (hf.differentiable (by simp) w.val).hasFDerivAt
      exact (hw.comp w s.form.ker.subtypeL.hasFDerivAt).fderiv.trans (ContinuousLinearMap.zero_comp _)
    have hi := SliceHessian.hessian_slice f hf (phase x) s.form (s.transverse hs) z (he.symm ▸ reg)
    have hlocal := isolated_derivative g (hf.comp s.form.ker.subtypeL.contDiff) z (hd (he.symm ▸ hx)) hi
    have hv := (s.normal_cont ne₀).tendsto.eventually hlocal
    filter_upwards [hv, (isOpen_ne_fun (s.coord.continuous.comp continuous_snd) continuous_const).mem_nhds ne₀] with y hy hy₀ hcrit
    have crit : critical f (s.normal y).val := critical_rotated f hf inv hcrit (s.scalar_unit hy₀)
    have same : (s.normal y).val = x := (congrArg Subtype.val (hy (hd crit))).trans he
    apply orbit_symm
    exact ⟨s.scalar y,s.scalar_unit hy₀,same⟩

structure Representatives (K : Set (State b c)) (f : State b c → ℝ) (v : ℝ) where
  all : Finset (State b c)
  valid : ∀ i ∈ all, i ∈ K ∧ critical f i ∧ f i ≤ v
  covers : ∀ x ∈ K, critical f x → f x ≤ v → ∃ i ∈ all, i ∈ orbit x
  separate : ∀ i ∈ all, ∀ j ∈ all, i ∈ orbit j → i = j

theorem representatives {f : State b c → ℝ} {K : Set (State b c)} (hf : ContDiff ℝ ∞ f)
    (inv : ∀ z : ℂ, ‖z‖ = 1 → ∀ y, f (rotate z y) = f y) (hc : IsCompact K) {v : ℝ}
    (reg : ∀ x ∈ K, critical f x → f x ≤ v → regularOrbit f x) : Nonempty (Representatives K f v) := by
  let A := K ∩ ({x | critical f x} ∩ f ⁻¹' Iic v)
  have ha : IsCompact A := hc.inter_right ((isClosed_eq ((hf.fderiv_right (m := ∞) (by simp)).continuous) continuous_const).inter
    (isClosed_Iic.preimage hf.continuous))
  have nb (x : A) : ∃ U, IsOpen U ∧ x.val ∈ U ∧ ∀ y ∈ U, critical f y → y ∈ orbit x.val := by
    obtain ⟨U,hu,ho,hx⟩ := mem_nhds_iff.mp (critical_isolated f hf inv x.property.2.1
      (reg x.val x.property.1 x.property.2.1 x.property.2.2))
    exact ⟨U,ho,hx,fun _ hy => hu hy⟩
  choose U ho hx hu using nb
  obtain ⟨I,hI⟩ := ha.elim_finite_subcover U ho (fun x h => mem_iUnion.mpr ⟨⟨x,h⟩,hx _⟩)
  let J := I.image (fun x => orbit x.val)
  have pick (j : J) : ∃ x : A, orbit x.val = j.val := by
    obtain ⟨x,_,h⟩ := Finset.mem_image.mp j.property
    exact ⟨x,h⟩
  choose a eqn using pick
  let R := Finset.univ.image (fun j : J => (a j).val)
  refine ⟨⟨R,?_,?_,?_⟩⟩
  · rintro _ hi
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hi
    exact (a j).property
  · intro x hk hc' hv
    obtain ⟨y,hy,hh⟩ := mem_iUnion₂.mp (hI (show x ∈ A from ⟨hk,hc',hv⟩))
    have horb := orbit_congr (hu y x hh hc')
    let j : J := ⟨orbit y.val,Finset.mem_image_of_mem _ hy⟩
    exact ⟨(a j).val,Finset.mem_image_of_mem _ (Finset.mem_univ j),
      show (a j).val ∈ orbit x from (eqn j |>.trans horb.symm) ▸ orbit_self _⟩
  · rintro _ hi _ hj h
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hi
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hj
    have he : i = j := Subtype.ext ((eqn i).symm.trans ((orbit_congr h).trans (eqn j)))
    rw [he]

end Submission.Obl.Weinstein__stoppedBorelMorseFiltration.AutonomousFiber
