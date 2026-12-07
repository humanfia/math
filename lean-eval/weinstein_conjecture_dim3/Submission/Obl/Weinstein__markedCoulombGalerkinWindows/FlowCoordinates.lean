-- Adapted from this LOT tree, o070/x0171 at deb4397, FlowCoordinates.lean.
-- Adapted from this LOT tree, o063/1f97b20 at 1f97b20, FlowCoordinates.lean.
-- Adapted from this LOT tree, o060/x0156 at bc5c39d, FlowCoordinates.lean.
import Submission.Lib.IsolatedRampIndex.RampFamily

/-! # Conjugating the finite flows, their ramps and the isolating window -/

noncomputable section
namespace Submission.Obl.Weinstein__markedCoulombGalerkinWindows.FlowCoordinates

open Set Submission.Lib.IsolatedRampIndex.FiniteIsolation

variable {X Y P A : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace A]
  [TopologicalSpace P] (e : X ≃ₜ Y) {W : ℝ}

def flow (φ : Flow ℝ X) : Flow ℝ Y where
  toFun t x := e (φ t (e.symm x))
  cont' := e.continuous.comp (φ.cont'.comp (continuous_fst.prodMk (e.symm.continuous.comp continuous_snd)))
  map_add' s t x := by simp only [φ.map_add,e.symm_apply_apply]
  map_zero' x := by simp only [φ.map_zero_apply,e.apply_symm_apply]

def process {φ ψ : Flow ℝ X} (R : RampProcess P φ ψ W) : RampProcess P (flow e φ) (flow e ψ) W where
  evolve p t u y := e (R.evolve p t u (e.symm y))
  continuous := e.continuous.comp (R.continuous.comp
    (continuous_fst.prodMk ((continuous_fst.comp continuous_snd).prodMk
      (e.symm.continuous.comp (continuous_snd.comp continuous_snd)))))
  refl p t y := by rw [R.refl,e.apply_symm_apply]
  trans p s t u y := by rw [e.symm_apply_apply,R.trans]
  left p s t y hs ht := congrArg e (R.left p s t (e.symm y) hs ht)
  right p s t y hs ht := congrArg e (R.right p s t (e.symm y) hs ht)

def ramps {φ : A → Flow ℝ X} (R : RampFamily φ W) : RampFamily (fun p => flow e (φ p)) W where
  ramp p q := process e (R.ramp p q)
  continuous := e.continuous.comp (R.continuous.comp
    (continuous_fst.prodMk ((continuous_fst.comp continuous_snd).prodMk
      (e.symm.continuous.comp (continuous_snd.comp continuous_snd)))))
  diagonal p s t y := congrArg e (R.diagonal p s t (e.symm y))

theorem window {φ : A → Flow ℝ X} {R : RampFamily φ W} {N : Set X} {T : ℝ} (h : R.Window N T) :
    (ramps e R).Window (e '' N) T := by
  intro p q _ c y stay
  have hi := h p q () c (e.symm y) fun t ht => by
    have hy := stay t ht
    change e ((R.ramp p q).evolve () c t (e.symm y)) ∈ e '' N at hy
    exact e.injective.mem_set_image.mp hy
  exact e.isOpenMap.image_interior_subset N ⟨_,hi,e.apply_symm_apply y⟩

end Submission.Obl.Weinstein__markedCoulombGalerkinWindows.FlowCoordinates
