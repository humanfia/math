import Submission.Obl.br3_rw_uncapped_point_window_transfer_interior.MI.Incidence
import Submission.Lib.BR3PacketFinite.InformationRepayment

/-!
Pencil prefixes are kept under the original incidence law.  Refining a
prefix costs its actual conditional pencil entropy; the rest of the
new prefix entropy is information about the point.  In particular a flat
pencil interval can be conditioned away without an information loss.

The three finite population calculations below are adapted from this LOT
tree, o209/x0826, `PencilEntropy.lean` at commit 8250c2af.  That file proves
the coarse entropy formula for the original uniform incidence law.  Its
local product-instance workaround records o157/x0782, `TubeChain.lean`
(a4e524d1); that provenance is retained here.  The refinement identities
and the near-flat estimate are own deductions of o005/x0114.
-/

set_option autoImplicit false

namespace Submission.Obl.br3_ren_wang.PencilInformation

open Finset MeasureTheory
open Submission.Lib.BR3Incidence (Plane)
open Submission.Lib.BR3PacketFinite.Information
open Submission.Obl.br3_rw_uncapped_point_window_transfer_interior.MI

section Refinement

variable {Ω S T U : Type*} [MeasurableSpace Ω]
  [MeasurableSpace S] [MeasurableSpace T] [MeasurableSpace U]
  [Fintype S] [Fintype T] [Fintype U]
  [MeasurableSingletonClass S] [MeasurableSingletonClass T]
  [MeasurableSingletonClass U]

/-- The new prefix entropy splits into point information and the true
pencil entropy increment.  Every term uses the same original law. -/
theorem information_refinement (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : Ω → S) (C : Ω → T) (F : Ω → U)
    (hX : Measurable X) (hC : Measurable C) (hF : Measurable F)
    (coarse : U → T) (hcoarse : ∀ ω, C ω = coarse (F ω)) :
    information μ X F C = conditional μ F C -
      (conditional μ F X - conditional μ C X) := by
  have hpair : conditional μ (fun ω => (F ω, C ω)) X = conditional μ F X := by
    unfold conditional
    congr 1
    exact entropy_eq_of_maps μ ((hF.prodMk hC).prodMk hX) (hF.prodMk hX)
      (fun p => (p.1.1, p.2)) (fun p => ((p.1, coarse p.1), p.2))
      (fun _ => rfl) (fun ω => by simp [hcoarse ω])
  have hchain := conditional_chain μ hF hC hX
  rw [hpair] at hchain
  have hswap := conditional_comp_injective μ hF (hC.prodMk hX)
    Prod.swap Prod.swap_injective
  rw [information_symm μ hX hF hC, information_eq_conditional]
  change conditional μ F (fun ω => (X ω, C ω)) =
    conditional μ F (fun ω => (C ω, X ω)) at hswap
  rw [hswap]
  linarith only [hchain]

/-- Only an actual pencil entropy increment is lost by a deeper tube
conditioning.  No positive angular dimension is required. -/
theorem information_refinement_ge (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : Ω → S) (C : Ω → T) (F : Ω → U)
    (hX : Measurable X) (hC : Measurable C) (hF : Measurable F)
    (coarse : U → T) (hcoarse : ∀ ω, C ω = coarse (F ω))
    {δ : ℝ} (hδ : conditional μ F X - conditional μ C X ≤ δ) :
    conditional μ F C - δ ≤ information μ X F C := by
  rw [information_refinement μ X C F hX hC hF coarse hcoarse]
  linarith only [hδ]

/-- A flat pencil interval reveals only point information. -/
theorem information_refinement_of_flat (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : Ω → S) (C : Ω → T) (F : Ω → U)
    (hX : Measurable X) (hC : Measurable C) (hF : Measurable F)
    (coarse : U → T) (hcoarse : ∀ ω, C ω = coarse (F ω))
    (hflat : conditional μ F X = conditional μ C X) :
    information μ X F C = conditional μ F C := by
  rw [information_refinement μ X C F hX hC hF coarse hcoarse, hflat,
    sub_self, sub_zero]

/-- On a retained law it suffices to keep an upper bound at the fine
prefix and a lower bound at the coarse prefix.  A common domination
loss is paid once, even when the original pencil entropy is flat. -/
theorem information_refinement_ge_of_bounds (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : Ω → S) (C : Ω → T) (F : Ω → U)
    (hX : Measurable X) (hC : Measurable C) (hF : Measurable F)
    (coarse : U → T) (hcoarse : ∀ ω, C ω = coarse (F ω))
    {HC HF L : ℝ} (hupper : conditional μ F X ≤ HF)
    (hlower : HC - L ≤ conditional μ C X) :
    conditional μ F C - (HF - HC) - L ≤ information μ X F C := by
  have hcost : conditional μ F X - conditional μ C X ≤ HF - HC + L := by
    linarith only [hupper, hlower]
  have h := information_refinement_ge μ X C F hX hC hF coarse hcoarse hcost
  linarith only [h]

end Refinement

local instance pencilPairMSC (P : Finset Plane) (T : Plane → Finset Plane) :
    MeasurableSingletonClass (IΩ P T × IΩ P T) := Prod.instMeasurableSingletonClass

local instance pencilTripleMSC (P : Finset Plane) (T : Plane → Finset Plane) :
    MeasurableSingletonClass ((IΩ P T × IΩ P T) × IΩ P T) :=
  Prod.instMeasurableSingletonClass

noncomputable def pencilLabel {K : Type*} (tag : Plane → K)
    (P : Finset Plane) (T : Plane → Finset Plane) [Nonempty (IΩ P T)] :
    IΩ P T → IΩ P T := lab (fun ω : IΩ P T => tag ω.1.2)

private theorem card_point_tag {K : Type*} [DecidableEq K]
    (P : Finset Plane) (T : Plane → Finset Plane) (tag : Plane → K)
    (x l : Plane) (hx : x ∈ P) :
    ((incPairs P T).filter (fun q => (tag q.2, q.1) = (tag l, x))).card =
      ((T x).filter (fun v => tag v = tag l)).card := by
  classical
  rw [card_filter_incPairs, sum_eq_single x]
  · simp
  · intro y _ hy
    simp [hy]
  · exact fun h => (h hx).elim

/-- The point marginal is the original uniform marginal. -/
theorem point_fiber_mass {P : Finset Plane} {T : Plane → Finset Plane} {m : ℕ}
    [Nonempty (IΩ P T)] (hT : ∀ x ∈ P, (T x).card = m) (ω : IΩ P T) :
    fiberMass (fun _ => unif P m) (pointLab P T) (pointLab P T ω) =
      (m : ℝ) * unif P m := by
  have hω := mem_incPairs.mp ω.2
  rw [fiberMass_uniform (fun q => ((), q.1)) (pointLab P T)
    (by intro u v; simp [pointLab, lab_eq_iff]) ω,
    card_point_tag P T (fun _ => ()) ω.1.1 ω.1.2 hω.1]
  simp [hT _ hω.1]

/-- A tagged pencil atom has its actual original population. -/
theorem pencil_point_fiber_mass {K : Type*} [DecidableEq K]
    {P : Finset Plane} {T : Plane → Finset Plane} {m : ℕ}
    [Nonempty (IΩ P T)] (tag : Plane → K) (ω : IΩ P T) :
    fiberMass (fun _ => unif P m)
      (fun v => (pencilLabel tag P T v, pointLab P T v))
      (pencilLabel tag P T ω, pointLab P T ω) =
        (((T ω.1.1).filter (fun l => tag l = tag ω.1.2)).card : ℝ) * unif P m := by
  have hω := mem_incPairs.mp ω.2
  rw [fiberMass_uniform (fun q => (tag q.2, q.1))
    (fun v => (pencilLabel tag P T v, pointLab P T v))
    (by intro u v; simp [pencilLabel, pointLab, lab_eq_iff]) ω,
    card_point_tag P T tag ω.1.1 ω.1.2 hω.1]

/-- Exact original prefix entropy, with no proxy for the tag count. -/
theorem conditional_pencilLabel_of_population {K : Type*} [DecidableEq K]
    {P : Finset Plane} {T : Plane → Finset Plane} {m r : ℕ}
    [Nonempty (IΩ P T)] (hP : P.Nonempty) (hm : 0 < m) (hr : 0 < r)
    (hT : ∀ x ∈ P, (T x).card = m) (tag : Plane → K)
    (hpop : ∀ x ∈ P, ∀ l ∈ T x,
      ((T x).filter (fun v => tag v = tag l)).card = r) :
    conditional (incLaw P T m) (pencilLabel tag P T) (pointLab P T) =
      Real.log (m : ℝ) - Real.log (r : ℝ) := by
  classical
  unfold incLaw
  rw [conditional_table_eq_sum _ (fun _ => (unif_pos hP hm).le) (sum_unif hP hm hT)]
  have htag : ∀ ω : IΩ P T,
      fiberMass (fun _ => unif P m)
        (fun v => (pencilLabel tag P T v, pointLab P T v))
        (pencilLabel tag P T ω, pointLab P T ω) = (r : ℝ) * unif P m := by
    intro ω
    rw [pencil_point_fiber_mass]
    have hω := mem_incPairs.mp ω.2
    rw [hpop ω.1.1 hω.1 ω.1.2 hω.2]
  simp_rw [point_fiber_mass hT, htag]
  rw [Real.log_mul (Nat.cast_pos.mpr hm).ne' (unif_pos hP hm).ne',
    Real.log_mul (Nat.cast_pos.mpr hr).ne' (unif_pos hP hm).ne']
  simp_rw [show Real.log (m : ℝ) + Real.log (unif P m) -
      (Real.log (r : ℝ) + Real.log (unif P m)) =
      Real.log (m : ℝ) - Real.log (r : ℝ) by ring]
  rw [← sum_mul, sum_unif hP hm hT, one_mul]

/-- Canonical finite labels retain an actual refinement of line tags. -/
theorem pencilLabel_refines {K J : Type*} {P : Finset Plane}
    {T : Plane → Finset Plane} [Nonempty (IΩ P T)]
    (fine : Plane → K) (coarse : Plane → J) (f : K → J)
    (hf : ∀ l, coarse l = f (fine l)) (ω : IΩ P T) :
    pencilLabel coarse P T ω =
      pencilLabel coarse P T (pencilLabel fine P T ω) := by
  unfold pencilLabel
  rw [lab_eq_iff, hf, hf]
  exact congrArg f (lab_key (fun v : IΩ P T => fine v.1.2) ω).symm

/-- Exact cost of refining an original pencil prefix.  Both populations
are the actual common integer populations, and may be equal. -/
theorem pencil_information_increment {K J : Type*} [DecidableEq K] [DecidableEq J]
    {P : Finset Plane} {T : Plane → Finset Plane} {m rC rF : ℕ}
    [Nonempty (IΩ P T)] (hP : P.Nonempty) (hm : 0 < m)
    (hC : 0 < rC) (hF : 0 < rF) (hT : ∀ x ∈ P, (T x).card = m)
    (coarse : Plane → J) (fine : Plane → K) (f : K → J)
    (hf : ∀ l, coarse l = f (fine l))
    (hpopC : ∀ x ∈ P, ∀ l ∈ T x,
      ((T x).filter (fun v => coarse v = coarse l)).card = rC)
    (hpopF : ∀ x ∈ P, ∀ l ∈ T x,
      ((T x).filter (fun v => fine v = fine l)).card = rF) :
    information (incLaw P T m) (pointLab P T) (pencilLabel fine P T)
      (pencilLabel coarse P T) =
      conditional (incLaw P T m) (pencilLabel fine P T) (pencilLabel coarse P T) -
        (Real.log (rC : ℝ) - Real.log (rF : ℝ)) := by
  letI := incLaw_prob hP hm hT
  rw [information_refinement (incLaw P T m) (pointLab P T)
    (pencilLabel coarse P T) (pencilLabel fine P T) Measurable.of_discrete
    Measurable.of_discrete Measurable.of_discrete (pencilLabel coarse P T)
    (pencilLabel_refines fine coarse f hf)]
  rw [conditional_pencilLabel_of_population hP hm hF hT fine hpopF,
    conditional_pencilLabel_of_population hP hm hC hT coarse hpopC]
  ring

end Submission.Obl.br3_ren_wang.PencilInformation
