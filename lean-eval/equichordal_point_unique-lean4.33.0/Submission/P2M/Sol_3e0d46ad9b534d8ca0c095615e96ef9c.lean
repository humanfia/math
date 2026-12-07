import Submission.P2M.Context_aba4faa127c04713a581a87bfba2a6c7
import Submission.Theorems.Thm_Geometry_Equichordal_directLimit_open_embeddings
import Mathlib.Topology.Homeomorph.Defs
import Mathlib.Data.Set.Card
                                                                    
                                       
                            

open Geometry.Equichordal Set Topology Function

theorem _root_.P2M_Sol_3e0d46ad9b534d8ca0c095615e96ef9c.solution {ι : Type*} [Preorder ι] [IsDirectedOrder ι]
    (X Y : ι → Type*) [∀ i, TopologicalSpace (X i)] [∀ i, TopologicalSpace (Y i)]
    (f : ∀ i j, i ≤ j → C(X i, X j)) [DirectedSystem X (f · · ·)]
    (g : ∀ i j, i ≤ j → C(Y i, Y j)) [DirectedSystem Y (g · · ·)]
    (hf : ∀ i j h, IsOpenEmbedding (f i j h))
    (p : ∀ i, X i → Y i)
    (hcomm : ∀ i j h x, g i j h (p i x) = p j (f i j h x))
    (hpull : ∀ i j h (x : Y i) (y : X j),
      p j y = g i j h x → ∃ z : X i, p i z = x ∧ f i j h z = y) :
    let P := DirectLimit.map f g p hcomm
    (∀ i (S : Set (Y i)),
      P ⁻¹' ((fun y : Y i => (⟦⟨i, y⟩⟧ : DirectLimit Y g)) '' S) =
      (fun x : X i => (⟦⟨i, x⟩⟧ : DirectLimit X f)) '' (p i ⁻¹' S)) ∧
    (∀ i (y : Y i),
      ∃ e : {x : X i // p i x = y} ≃ₜ
        {x : DirectLimit X f // P x = ⟦⟨i, y⟩⟧},
        ∀ x, (e x).val = (⟦⟨i, x.val⟩⟧ : DirectLimit X f)) ∧
    (∀ i (y : Y i), (P ⁻¹' {(⟦⟨i, y⟩⟧ : DirectLimit Y g)}).ncard =
      (p i ⁻¹' {y}).ncard) := by
  classical
  dsimp only
  let P := DirectLimit.map f g p hcomm
  let a : ∀ i, X i → DirectLimit X f := fun i x => ⟦⟨i, x⟩⟧
  let b : ∀ i, Y i → DirectLimit Y g := fun i y => ⟦⟨i, y⟩⟧
  have ha := directLimit_open_embeddings X f hf
  have hP (i : ι) (x : X i) : P (a i x) = b i (p i x) := rfl
  -- Equality in a common stage retains the exact earlier target value.
  have hback : ∀ i (y : Y i) (x : DirectLimit X f), P x = b i y →
      ∃ z : X i, p i z = y ∧ a i z = x := by
    intro i y x hx
    obtain ⟨j, w, rfl⟩ := DirectLimit.exists_eq_mk f x
    obtain ⟨k, hjk, hik, heq⟩ := Quotient.eq.mp hx
    have hpk : p k (f j k hjk w) = g i k hik y :=
      (hcomm j k hjk w).symm.trans heq
    obtain ⟨z, hz, hzw⟩ := hpull i k hik y (f j k hjk w) hpk
    refine ⟨z, hz, ?_⟩
    exact Quotient.sound ⟨k, hik, hjk, hzw⟩
  have hpre : ∀ i (S : Set (Y i)), P ⁻¹' (b i '' S) = a i '' (p i ⁻¹' S) := by
    intro i S
    ext x
    constructor
    · rintro ⟨y, hy, hyx⟩
      obtain ⟨z, hz, hzx⟩ := hback i y x hyx.symm
      exact ⟨z, by simpa only [mem_preimage, hz] using hy, hzx⟩
    · rintro ⟨z, hz, rfl⟩
      exact ⟨p i z, hz, (hP i z).symm⟩
  refine ⟨hpre, ?_, ?_⟩
  · intro i y
    let v : {x : X i // p i x = y} →
        {x : DirectLimit X f // P x = b i y} := fun x =>
      ⟨a i x.val, by rw [hP, x.property]⟩
    have hv : IsEmbedding v :=
      ((ha i).isEmbedding.comp IsEmbedding.subtypeVal).codRestrict
        {x | P x = b i y} (fun x => by
          change P (a i x.val) = b i y
          rw [hP, x.property])
    have hs : Surjective v := by
      intro x
      obtain ⟨z, hz, hzx⟩ := hback i y x.val x.property
      exact ⟨⟨z, hz⟩, Subtype.ext hzx⟩
    exact ⟨(Equiv.ofBijective v ⟨hv.injective, hs⟩).toHomeomorphOfIsInducing
      hv.isInducing, fun _ => rfl⟩
  · intro i y
    have he := hpre i {y}
    rw [image_singleton] at he
    rw [he, ncard_image_of_injective _ (ha i).injective]

