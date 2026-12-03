import Submission.Obl.hs304_torsion_pi1_fiber_cover_comparison.DeckHomotopy
import LeanPool.WhiteheadTheorem.HomotopyGroup.InducedMaps

/-!
# Evaluation loops from a homotopy-unital action

Only a continuous operation and a right-unit homotopy are needed: associativity
is irrelevant. If the orbit map is onto on pi1, every loop is the trace of a
self-homotopy of the identity. The application to homotopy fibers uses path
concatenation as the operation.
-/

namespace Submission.Obl.hs304_torsion_pi1_fiber_cover_comparison

open scoped unitInterval

universe u

variable {A B G : Type u} [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace G]

/-- The first homotopy/fundamental-group identification is natural. -/
theorem pi1_equiv_naturality (f : C(A, B)) (a : A) (b : HomotopyGroup.Pi 1 A a) :
    HomotopyGroup.pi1EquivFundamentalGroup (HomotopyGroup.inducedMap 1 a f b) =
      FundamentalGroup.map f a (HomotopyGroup.pi1EquivFundamentalGroup b) := by
  induction b using Quotient.inductionOn with
  | h b => rfl

/-- Surjectivity on cubical pi1 gives surjectivity on the fundamental group. -/
theorem fundamentalGroup_map_surjective_of_pi1 (f : C(A, B)) (a : A)
    (hf : Function.Surjective (HomotopyGroup.inducedMap 1 a f)) :
    Function.Surjective (FundamentalGroup.map f a) := by
  intro b
  obtain ⟨c, hc⟩ := hf (HomotopyGroup.pi1EquivFundamentalGroup.symm b)
  refine ⟨HomotopyGroup.pi1EquivFundamentalGroup c, ?_⟩
  rw [← pi1_equiv_naturality, hc]
  exact HomotopyGroup.pi1EquivFundamentalGroup.apply_symm_apply b

/-- Every target loop is homotopic to the image of a source loop when pi1 is onto. -/
theorem exists_path_map_homotopic_of_pi1 (f : C(A, B)) (a : A)
    (hf : Function.Surjective (HomotopyGroup.inducedMap 1 a f))
    (γ : Path (f a) (f a)) :
    ∃ p : Path a a, (p.map f.continuous).Homotopic γ := by
  obtain ⟨p, hp⟩ := fundamentalGroup_map_surjective_of_pi1 f a hf ⟦γ⟧
  induction p using Quotient.inductionOn with
  | h p => exact ⟨p, Quotient.exact hp⟩

/-- A right-unit homotopy and a pi1-surjective orbit map make the evaluation map
on loops onto. -/
theorem evaluation_loops_of_action (act : C(A × G, A)) (e : G) (a : A)
    (hunit : (act.comp ((ContinuousMap.id A).prodMk (ContinuousMap.const A e))).Homotopic
      (ContinuousMap.id A))
    (horbit : Function.Surjective (HomotopyGroup.inducedMap 1 e
      (act.comp ((ContinuousMap.const G a).prodMk (ContinuousMap.id G))))) :
    ∀ γ : Path a a, ∃ H : (ContinuousMap.id A).Homotopy (ContinuousMap.id A),
      (H.evalAt a).Homotopic γ := by
  obtain ⟨U⟩ := hunit
  apply evaluation_loops_of_homotopy U a
  intro γ
  let orbit := act.comp ((ContinuousMap.const G a).prodMk (ContinuousMap.id G))
  obtain ⟨p, hp⟩ := exists_path_map_homotopic_of_pi1 orbit e horbit γ
  let K : (act.comp ((ContinuousMap.id A).prodMk (ContinuousMap.const A e))).Homotopy
      (act.comp ((ContinuousMap.id A).prodMk (ContinuousMap.const A e))) :=
    { toFun := fun z => act (z.2, p z.1)
      continuous_toFun := by fun_prop
      map_zero_left := fun z => congrArg (fun w => act (z, w)) p.source
      map_one_left := fun z => congrArg (fun w => act (z, w)) p.target }
  refine ⟨K, ?_⟩
  have hK : K.evalAt a = p.map orbit.continuous := by
    ext t
    rfl
  exact hK ▸ hp

end Submission.Obl.hs304_torsion_pi1_fiber_cover_comparison
