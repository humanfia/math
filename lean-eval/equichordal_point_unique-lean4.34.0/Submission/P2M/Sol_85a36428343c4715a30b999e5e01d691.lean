import Submission.P2M.Context_6d7aee361b134ad8b79cca1519bf7526
import Submission.Theorems.Thm_Geometry_Equichordal_sequential_directLimit_shift_fiber_homeomorph
import Submission.Theorems.Thm_Geometry_Equichordal_directLimit_open_embeddings
import Mathlib.Topology.Maps.Proper.Basic
import Mathlib.Data.Set.Card
                                                                                      
                                                                    
                                         
                            

open Geometry.Equichordal Set Topology

theorem _root_.P2M_Sol_85a36428343c4715a30b999e5e01d691.solution (X : ℕ → Type*) [∀ n, TopologicalSpace (X n)]
    (f : ∀ i j, i ≤ j → C(X i, X j)) [DirectedSystem X (f · · ·)]
    (hf : ∀ i j h, IsOpenEmbedding (f i j h))
    (d : ∀ n, X (n + 1) → X n)
    (hpull : ∀ n (x : X n) (y : X (n + 2)),
      d (n + 1) y = f n (n + 1) (by omega) x →
      ∃ z : X (n + 1), d n z = x ∧ f (n + 1) (n + 2) (by omega) z = y)
    (σ : DirectLimit X f → DirectLimit X f) (hc : Continuous σ)
    (hσ : ∀ n (x : X (n + 1)), σ ⟦⟨n + 1, x⟩⟧ = ⟦⟨n, d n x⟩⟧)
    (hd : ∀ n, IsProperMap (d n)) :
    IsProperMap σ ∧
    (∀ n (S : Set (X n)),
      σ ⁻¹' ((fun x : X n => (⟦⟨n, x⟩⟧ : DirectLimit X f)) '' S) =
      (fun x : X (n + 1) => (⟦⟨n + 1, x⟩⟧ : DirectLimit X f)) '' (d n ⁻¹' S)) ∧
    (∀ n (x : X n), (σ ⁻¹' {(⟦⟨n, x⟩⟧ : DirectLimit X f)}).ncard =
      (d n ⁻¹' {x}).ncard) := by
  let q : ∀ n, X n → DirectLimit X f := fun n x => ⟦⟨n, x⟩⟧
  have hqo := directLimit_open_embeddings X f hf
  have hshift : ∀ n x, σ (q (n + 1) x) = q n (d n x) := hσ
  have hback : ∀ n (x : X n) (y : DirectLimit X f), σ y = q n x →
      ∃ z : X (n + 1), d n z = x ∧ q (n + 1) z = y := by
    intro n x y hy
    obtain ⟨e, he⟩ := sequential_directLimit_shift_fiber_homeomorph X f hf d hpull σ hσ n x
    obtain ⟨z, hz⟩ := e.surjective ⟨y, hy⟩
    exact ⟨z.val, z.property, (he z).symm.trans (congrArg Subtype.val hz)⟩
  have hpre : ∀ n (S : Set (X n)), σ ⁻¹' (q n '' S) = q (n + 1) '' (d n ⁻¹' S) := by
    intro n S
    ext y
    constructor
    · rintro ⟨x, hx, hxy⟩
      obtain ⟨z, hz, hzy⟩ := hback n x y hxy.symm
      exact ⟨z, by simpa only [mem_preimage, hz] using hx, hzy⟩
    · rintro ⟨z, hz, rfl⟩
      exact ⟨d n z, hz, (hshift n z).symm⟩
  have hclosed : IsClosedMap σ := by
    intro S hS
    apply isQuotientMap_quotient_mk'.isCoinducing.isClosed_preimage.mp
    apply isClosed_sigma_iff.mpr
    intro n
    change IsClosed (q n ⁻¹' (σ '' S))
    have him : q n ⁻¹' (σ '' S) = d n '' (q (n + 1) ⁻¹' S) := by
      ext x
      constructor
      · rintro ⟨y, hy, hxy⟩
        obtain ⟨z, hz, hzy⟩ := hback n x y hxy
        exact ⟨z, by simpa only [mem_preimage, hzy] using hy, hz⟩
      · rintro ⟨z, hz, rfl⟩
        exact ⟨q (n + 1) z, hz, hshift n z⟩
    rw [him]
    exact (hd n).isClosedMap _ (hS.preimage (hqo (n + 1)).continuous)
  have hcompact : ∀ y, IsCompact (σ ⁻¹' {y}) := by
    intro y
    obtain ⟨n, x, rfl⟩ := DirectLimit.exists_eq_mk f y
    have he := hpre n {x}
    rw [image_singleton] at he
    rw [he]
    exact ((hd n).isCompact_preimage isCompact_singleton).image (hqo (n + 1)).continuous
  refine ⟨isProperMap_iff_isClosedMap_and_compact_fibers.mpr ⟨hc, hclosed, hcompact⟩,
    hpre, ?_⟩
  intro n x
  have he := hpre n {x}
  rw [image_singleton] at he
  rw [he, ncard_image_of_injective _ (hqo (n + 1)).injective]

