import Submission.Lib.RankedDilation
import Submission.Lib.StationaryArcKernels
import Submission.Lib.SublinearAnchors
import Submission.Lib.WideBandCells
import Submission.Obl.E197__exists_sublinear_anchor_in_kernel_coset.AnchorCoset

open Submission.Lib.RankedDilation Submission.Lib.StationaryArcKernels
open Submission.Lib.SublinearAnchors Submission.Lib.WideBandCells

theorem Submission.E197.exists_sublinear_anchor_in_kernel_coset :
    ∀ (e : Bool → ℕ → ℕ) (m : Model), AvoidingPartition e → m.Full e →
      (∃ d : ℝ, 0 < d ∧ LowerProportions e 1 3 d) →
      ∀ (γ : ℕ →₀ ℤ) (C : KernelChart m γ), characterValue γ m.shift = 0 →
        PositiveSamples m γ → ∀ (c : Bool) (h : angleKernel m γ), (h : Phase) ∈ shiftOrbit m →
        ∀ ε : ℝ, 0 < ε → ∃ (τ ρ : ℝ) (v : angleKernel m γ),
          τ ∈ Set.Ioo 0 ε ∧ v ∈ connectedComponent 0 ∧
          Attainable e m c (C.lift τ + (h : Phase) + (v : Phase)) ρ := by
  rintro e m he hm ⟨d,hd,hprop⟩ γ C hshift hs c h hfix ε hε
  exact Submission.Obl.E197__exists_sublinear_anchor_in_kernel_coset.exists_attainable_kernel_component
    hm.1 he hd hprop C hshift hs c h hfix hε
