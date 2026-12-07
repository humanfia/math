import Submission.P2M.Context_d38767d428654d8cab78123eb8201363
import Submission.Theorems.Thm_Geometry_Equichordal_holomorphic_compatible_fiber_product_local_branches
import Mathlib.Topology.Compactness.Lindelof
                                                                                            
                                            

open Geometry.Equichordal Set Filter Topology
open scoped Manifold ContDiff

theorem _root_.P2M_Sol_d645a2cbbc304c078ff50e54b79e9f4e.solution {X Y : Type} {E : Type*}
    [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ, ℂ) ω X]
    [SecondCountableTopology X]
    [TopologicalSpace Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ, ℂ) ω Y]
    [SecondCountableTopology Y]
    [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    (f : X → E) (g : Y → E)
    (hf : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, E) ω f)
    (hg : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, E) ω g)
    (hfn : ∀ x, ¬ ∀ᶠ z in 𝓝 x, f z = f x)
    (hgn : ∀ y, ¬ ∀ᶠ z in 𝓝 y, g z = g y) :
    let S : Set (X × Y) := {p | f p.1 = g p.2 ∧
      Filter.map f (𝓝 p.1) = Filter.map g (𝓝 p.2)}
    ∃ (I : Type) (_ : Countable I) (O : I → Set ℂ) (ν : I → ℂ → X × Y),
      (∀ i, IsOpen (O i) ∧ (O i).Nonempty ∧
        ContMDiffOn 𝓘(ℂ, ℂ) (𝓘(ℂ, ℂ).prod 𝓘(ℂ, ℂ)) ω (ν i) (O i) ∧
        InjOn (ν i) (O i)) ∧
      (⋃ i, ν i '' O i) = S ∧
      ∀ p ∈ S, ∃ W : Set (X × Y), IsOpen W ∧ p ∈ W ∧
        ∃ J : Set I, J.Finite ∧
          ∀ (q : ℂ → X × Y) (a : ℂ),
            ContMDiffAt 𝓘(ℂ, ℂ) (𝓘(ℂ, ℂ).prod 𝓘(ℂ, ℂ)) ω q a → q a ∈ S ∩ W →
            (¬ ∀ᶠ z in 𝓝 a, q z = q a) →
            (∀ᶠ z in 𝓝 a, f (q z).1 = g (q z).2) →
            ∃ i ∈ J, ∃ z ∈ O i, pointedImageGerm q a = pointedImageGerm (ν i) z := by
  classical
  dsimp only
  let S : Set (X × Y) := {p | f p.1 = g p.2 ∧
    Filter.map f (𝓝 p.1) = Filter.map g (𝓝 p.2)}
  have hlocal := fun p : S => holomorphic_compatible_fiber_product_local_branches f g hf hg hfn hgn p.val p.property
  choose R W O ν hR hWo hpW hν hcover hrep using hlocal
  have hcoverW : S ⊆ ⋃ p : S, W p := by
    intro p hp
    exact mem_iUnion.mpr ⟨⟨p, hp⟩, hpW ⟨p, hp⟩⟩
  obtain ⟨T, hTc, hTW⟩ :=
    (HereditarilyLindelofSpace.isLindelof S).elim_countable_subcover W hWo hcoverW
  let : Countable T := hTc.to_subtype
  let (j : T) : Finite (R j.val) := (hR j.val).to_subtype
  let I := Σ j : T, R j.val
  refine ⟨I, inferInstance, (fun i => O i.1.val i.2), (fun i => ν i.1.val i.2), ?_, ?_, ?_⟩
  · intro i
    exact ⟨(hν _ _).1, (hν _ _).2.1, (hν _ _).2.2.1, (hν _ _).2.2.2.1⟩
  · apply Subset.antisymm
    · intro q hq
      obtain ⟨i, z, hz, rfl⟩ := mem_iUnion.mp hq
      exact (hν i.1.val i.2).2.2.2.2 hz
    · intro q hq
      obtain ⟨p, hpT, hqp⟩ := mem_iUnion₂.mp (hTW hq)
      obtain ⟨i, z, hz, hzi⟩ := hcover p q ⟨hq, hqp⟩
      exact mem_iUnion.mpr ⟨⟨⟨p, hpT⟩, i⟩, z, hz, hzi⟩
  · intro p hp
    obtain ⟨b, hbT, hpb⟩ := mem_iUnion₂.mp (hTW hp)
    let j : T := ⟨b, hbT⟩
    let J : Set I := range (fun i : R b => (⟨j, i⟩ : I))
    let : Finite (R b) := (hR b).to_subtype
    refine ⟨W b, hWo b, hpb, J, finite_range _, ?_⟩
    intro q a hq hqa hqn hrel
    obtain ⟨i, z, hz, hgerm⟩ := hrep b q a hq hqa hqn hrel
    exact ⟨⟨j, i⟩, mem_range_self i, z, hz, hgerm⟩

