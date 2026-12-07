import Submission.Obl.TransferLabelledGraphing.BernoulliAction
import Submission.Obl.TransferLabelledGraphing.PathExtraction
import Submission.Lib.GraphingTools.Translations

namespace Submission.Obl.TransferLabelledGraphing

open MeasureTheory Set
open scoped ENNReal

/-- Displacement refinement and freeness lift relative graphing generation
to exact paths in the free group, with no increase in cost. -/
theorem labelledGraphing {Γ : Type} [Group Γ] [Countable Γ]
    (ι : FreeGroup (Fin 100) →* Γ) (hι : Function.Injective ι)
    (μ : Measure (Γ → unitInterval)) [MulAction Γ (Γ → unitInterval)]
    (hμ : μ = Measure.infinitePi (fun _ : Γ => (volume : Measure unitInterval)))
    (hshift : ∀ (g : Γ) (x : Γ → unitInterval) (h : Γ), (g • x) h = x (g⁻¹ * h))
    (J : Subgroup (FreeGroup (Fin 100))) (a : FreeGroup (Fin 100)) (E : FixedPrice.Graphing μ)
    (hsub : ∀ i x, x ∈ (E i).dom → ∃ b : FreeGroup (Fin 100), ι b • x = (E i).toFun x)
    (hconn : ∀ᵐ x ∂μ, ∀ b : FreeGroup (Fin 100), Relation.EqvGen
      (fun y z : Γ → unitInterval => (∃ j : J, ι j • y = z) ∨ FixedPrice.Graphing.Step E y z)
      x (ι b • x)) :
    IsProbabilityMeasure μ ∧ FixedPrice.IsPMPAction Γ μ ∧
    ∃ (g : ℕ → FreeGroup (Fin 100)) (L : ℕ → Set (Γ → unitInterval)),
      (∀ i, MeasurableSet (L i)) ∧ (∑' i, μ (L i)) ≤ FixedPrice.Graphing.cost E ∧
      ∀ᵐ x ∂μ, Relation.EqvGen (fun h q : FreeGroup (Fin 100) =>
        (∃ j : J, q = h * (j : FreeGroup (Fin 100))) ∨
        ∃ i : ℕ, q = h * g i ∧ (ι h⁻¹ • x) ∈ L i) 1 a := by
  classical
  have hprob : IsProbabilityMeasure μ := by rw [hμ]; infer_instance
  have hpmp : FixedPrice.IsPMPAction Γ μ := by
    rw [hμ]
    exact bernoulli_isPMP volume hshift
  have hfree : FixedPrice.IsEssentiallyFree Γ μ := by
    rw [hμ]
    exact bernoulli_unitInterval_free hshift
  letI : Countable (FreeGroup (Fin 100)) := hι.countable
  letI : MulAction (FreeGroup (Fin 100)) (Γ → unitInterval) := MulAction.compHom _ ι
  have hpmpA : FixedPrice.IsPMPAction (FreeGroup (Fin 100)) μ := fun b => hpmp (ι b)
  obtain ⟨F, hFstep, hFcost, hFtrans⟩ :=
    Submission.Lib.GraphingTools.GraphingOps.exists_translation_refinement hpmpA E hsub
  choose b hb using hFtrans
  let g : ℕ → FreeGroup (Fin 100) := fun i => (b i)⁻¹
  let L : ℕ → Set (Γ → unitInterval) := fun i => (F i).dom
  let τ : FreeGroup (Fin 100) →* Equiv.Perm (Γ → unitInterval) :=
    MulAction.toPermHom _ _
  refine ⟨hprob, hpmp, g, L, fun i => (F i).measurableSet_dom, ?_, ?_⟩
  · exact le_of_eq hFcost
  · filter_upwards [hfree, hconn] with x hxfree hxconn
    have hxright : ∀ q : FreeGroup (Fin 100), rightMove τ x q = x → q = 1 := by
      intro q hq
      have hmap : ι q⁻¹ = 1 := hxfree _ hq
      have hqone : q⁻¹ = 1 := hι (by simpa only [map_one] using hmap)
      exact inv_eq_one.mp hqone
    let R := fun y z : Γ → unitInterval =>
      (∃ j : J, ι j • y = z) ∨ FixedPrice.Graphing.Step E y z
    have hR (y z : Γ → unitInterval) (hyz : R y z) :
        ∃ s : PathLetter J ℕ, stepValid τ g L y s ∧ rightMove τ y (stepLabel g s) = z := by
      rcases hyz with ⟨j, hj⟩ | hE
      · refine ⟨.inl j⁻¹, trivial, ?_⟩
        change ι ((j⁻¹ : J) : FreeGroup (Fin 100))⁻¹ • y = z
        simpa only [Subgroup.coe_inv, inv_inv] using hj
      · obtain ⟨i, hi, hiz⟩ := (hFstep y z).mpr hE
        refine ⟨.inr (i, true), hi, ?_⟩
        change ι ((b i)⁻¹)⁻¹ • y = z
        have hbiz : b i • y = z := (hb i y hi).symm.trans hiz
        change ι (b i) • y = z at hbiz
        simpa only [inv_inv] using hbiz
    obtain ⟨p, hp, hlabel⟩ := exists_exact_path_of_eqvGen J τ g L R hR x a hxright
      (hxconn a⁻¹)
    have hgroup := group_path_of_pathValid J τ g L x p hp
    rw [hlabel] at hgroup
    exact hgroup

end Submission.Obl.TransferLabelledGraphing
