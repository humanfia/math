-- Adapted from this LOT tree, o074/x0186 at 7b8c284, CompareFamilies.lean.
import Submission.Lib.FiniteMorseApproximation.Family
import Submission.Obl.Weinstein__markedCoulombGalerkinWindows.FiniteFamilyCoordinates

/-! Transport isolation between different global caps that agree on the physical block. -/

noncomputable section
open Submission.Obl.Weinstein__markedCoulombGalerkinWindows
namespace Submission.Obl.Weinstein__cofinalCoulombWallCrossings

open Submission.Lib.FiniteMorseApproximation Set
open scoped ContDiff

variable {Q Q' : Type*} (P : Family Q) (R : Family Q')
  (e : P.Space ≃L[ℝ] R.Space)

/-- A surviving segment can be tested using either cap. Both directions
are needed since a critical point may a priori leave the presented block. -/
def CompareSegments : Prop :=
  ∀ i j : Parameter, ∀ a b s : ℝ, s ∈ Icc a b → ∀ x : P.Space,
    let f := fun t => (P.ramps.ramp i j).evolve () s t x
    let g := fun t => (R.ramps.ramp i j).evolve () s t (e x)
    ((∀ t ∈ Icc a b, f t ∈ P.block) ∨ (∀ t ∈ Icc a b, g t ∈ R.block)) →
    ∀ t ∈ Icc a b, e (f t) = g t

theorem isolated_of_compare {L C : ℝ}
    (base : ∀ i x, P.base i x = R.base i (e x))
    (height : ∀ x, P.height x = R.height (e x))
    (block : ∀ x, x ∈ P.block ↔ e x ∈ R.block)
    (rot : ∀ z : ℂ, ‖z‖ = 1 → ∀ x, e (rotate z x) = rotate z (e x))
    (equivariant : ∀ i j s t (z : ℂ), ‖z‖ = 1 → ∀ x,
      (P.ramps.ramp i j).evolve () s t (rotate z x) =
        rotate z ((P.ramps.ramp i j).evolve () s t x))
    (agree : CompareSegments P R e) (iso : R.Isolated L C) : P.Isolated L C := by
  have act (i : Parameter) (x : P.Space) : P.action L i x = R.action L i (e x) := by
    rw [Family.action,Family.action,base,Family.penalty,Family.penalty,height]
  have crit (i : Parameter) (x : P.Space) : critical (P.action L i) x ↔ critical (R.action L i) (e x) := by
    change fderiv ℝ (P.action L i) x = 0 ↔ _
    have diff : DifferentiableAt ℝ (R.action L i) (e x) :=
      ((iso.base_smooth i.2).differentiable (by simp) _).add
        ((iso.height_smooth.differentiable (by simp) _).const_mul _)
    have test := FlowCoordinates.critical_comp e.symm diff
    rw [e.symm_apply_apply] at test
    simpa only [funext (act i),Function.comp_def,ContinuousLinearEquiv.symm_symm,critical] using test
  have blocks : P.block = e ⁻¹' R.block := Set.ext block
  have interior_eq : interior P.block = e ⁻¹' interior R.block := by
    rw [blocks]
    exact (e.toHomeomorph.preimage_interior R.block).symm
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,equivariant,?_,?_,?_⟩
  · rw [blocks]
    exact e.toHomeomorph.isCompact_preimage.mpr iso.compact
  · intro z hz x hx
    exact (block _).mpr (rot z hz x ▸ iso.invariant z hz _ ((block _).mp hx))
  · have h := iso.base_cont.comp (continuous_fst.prodMk (e.continuous.comp continuous_snd))
    exact h.congr fun x => (base x.1 x.2).symm
  · intro i
    rw [funext (base i)]
    exact (iso.base_smooth i).comp e.contDiff
  · intro i z hz x
    rw [base,base,rot z hz,iso.base_invariant i z hz]
  · intro x
    rw [height]
    exact iso.height_nonneg _
  · rw [funext height]
    exact iso.height_smooth.comp e.contDiff
  · intro z hz x
    rw [height,height,rot z hz,iso.height_invariant z hz]
  · intro i x hx hc t
    have fixed := iso.resting i (e x) ((block _).mp hx) ((crit i x).mp hc)
    have inc (u : ℝ) : (R.ramps.ramp i i).evolve () 0 u (e x) ∈ R.block := by
      rw [R.ramps.diagonal,sub_zero,fixed]
      exact (block x).mp hx
    have cmp := agree i i (min 0 t) (max 0 t) 0 left_mem_uIcc x (.inr fun u _ => inc u) t right_mem_uIcc
    simpa only [P.ramps.diagonal,R.ramps.diagonal,sub_zero,fixed,e.injective.eq_iff] using cmp
  · intro i x t ht inside
    have ic (u : ℝ) (hu : u ∈ Icc 0 t) :
        (P.ramps.ramp i i).evolve () 0 u x ∈ P.block := by simpa [P.ramps.diagonal] using inside u hu
    have cmp (u : ℝ) (hu : u ∈ Icc 0 t) := agree i i 0 t 0 (left_mem_Icc.mpr ht.le) x (.inl ic) u hu
    simp only [P.ramps.diagonal,R.ramps.diagonal,sub_zero] at cmp
    have rd := iso.descent i (e x) t ht (fun u hu => (cmp u hu) ▸ (block _).mp (inside u hu))
    rwa [act,act,cmp t (right_mem_Icc.mpr ht.le),crit]
  · obtain ⟨T,hT,win,k,hk,cost⟩ := iso.collars
    refine ⟨T,hT,?_,k,hk,?_⟩
    · intro i j u s x hx
      cases u
      have hs : s ∈ Icc (s-T) (s+T) := ⟨by linarith,by linarith⟩
      have cmp := agree i j (s-T) (s+T) s hs x (.inl hx)
      rw [interior_eq]
      apply win i j () s (e x)
      intro t ht
      simp only at cmp
      rw [← cmp t ht]
      exact (block _).mp (hx t ht)
    · have leg (i j : Parameter) (c : ℝ) (h : R.LegBound L T i j c) : P.LegBound L T i j c := by
        intro a b ha hb x hx
        have hab : a ≤ b := by linarith
        have cmp := agree i j a b a (left_mem_Icc.mpr hab) x (.inl hx)
        rw [act,act,cmp b (right_mem_Icc.mpr hab)]
        apply h a b ha hb (e x)
        intro t ht
        simp only at cmp
        rw [← cmp t ht]
        exact (block _).mp (hx t ht)
      intro i j near
      obtain ⟨pos,down⟩ := cost i j near
      exact ⟨leg i j C pos,fun h₁ h₂ => leg i j 0 (down h₁ h₂)⟩

end Submission.Obl.Weinstein__cofinalCoulombWallCrossings
