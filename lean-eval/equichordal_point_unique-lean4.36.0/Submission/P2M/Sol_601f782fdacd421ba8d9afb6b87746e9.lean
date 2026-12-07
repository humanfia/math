import Submission.P2M.Context_e0bfc2fab0404eebb9aaaf14a3d76b7d
import Submission.Theorems.Thm_Geometry_Equichordal_directLimit_map_stage_preimages_fibers
import Submission.Theorems.Thm_Geometry_Equichordal_directLimit_open_embeddings
import Mathlib.Topology.Maps.Proper.Basic
                                                                               
                                                                    
                                         

open Geometry.Equichordal Set Topology Function

theorem _root_.P2M_Sol_601f782fdacd421ba8d9afb6b87746e9.solution {ι : Type*} [Preorder ι] [IsDirectedOrder ι]
    (X Y : ι → Type*) [∀ i, TopologicalSpace (X i)] [∀ i, TopologicalSpace (Y i)]
    (f : ∀ i j, i ≤ j → C(X i, X j)) [DirectedSystem X (f · · ·)]
    (g : ∀ i j, i ≤ j → C(Y i, Y j)) [DirectedSystem Y (g · · ·)]
    (hf : ∀ i j h, IsOpenEmbedding (f i j h))
    (p : ∀ i, X i → Y i) (hp : ∀ i, IsProperMap (p i))
    (hcomm : ∀ i j h x, g i j h (p i x) = p j (f i j h x))
    (hpull : ∀ i j h (x : Y i) (y : X j),
      p j y = g i j h x → ∃ z : X i, p i z = x ∧ f i j h z = y) :
    let P := DirectLimit.map f g p hcomm
    IsProperMap P ∧
    (IsOpenMap P ↔ ∀ i, IsOpenMap (p i)) ∧
    (Surjective P ↔ ∀ i, Surjective (p i)) ∧
    ((∀ y, (P ⁻¹' {y}).Finite) ↔ ∀ i y, (p i ⁻¹' {y}).Finite) ∧
    (∀ i (S : Set (Y i)),
      P ⁻¹' ((fun y : Y i => (⟦⟨i, y⟩⟧ : DirectLimit Y g)) '' S) =
      (fun x : X i => (⟦⟨i, x⟩⟧ : DirectLimit X f)) '' (p i ⁻¹' S)) ∧
    (∀ i (y : Y i), (P ⁻¹' {(⟦⟨i, y⟩⟧ : DirectLimit Y g)}).ncard =
      (p i ⁻¹' {y}).ncard) := by
  dsimp only
  let P := DirectLimit.map f g p hcomm
  let a : ∀ i, X i → DirectLimit X f := fun i x => ⟦⟨i, x⟩⟧
  let b : ∀ i, Y i → DirectLimit Y g := fun i y => ⟦⟨i, y⟩⟧
  have ha := directLimit_open_embeddings X f hf
  have hb (i : ι) : Continuous (b i) :=
    continuous_quotient_mk'.comp continuous_sigmaMk
  have hP (i : ι) (x : X i) : P (a i x) = b i (p i x) := rfl
  obtain ⟨hpre, hfiber, hcard⟩ :=
    directLimit_map_stage_preimages_fibers X Y f g hf p hcomm hpull
  have hback : ∀ i (y : Y i) (x : DirectLimit X f), P x = b i y →
      ∃ z : X i, p i z = y ∧ a i z = x := by
    intro i y x hx
    obtain ⟨e, he⟩ := hfiber i y
    obtain ⟨z, hz⟩ := e.surjective ⟨x, hx⟩
    exact ⟨z.val, z.property, (he z).symm.trans (congrArg Subtype.val hz)⟩
  have himage : ∀ i (S : Set (DirectLimit X f)),
      b i ⁻¹' (P '' S) = p i '' (a i ⁻¹' S) := by
    intro i S
    ext y
    constructor
    · rintro ⟨x, hx, hxy⟩
      obtain ⟨z, hz, hzx⟩ := hback i y x hxy
      exact ⟨z, by simpa only [mem_preimage, hzx] using hx, hz⟩
    · rintro ⟨z, hz, rfl⟩
      exact ⟨a i z, hz, hP i z⟩
  have hc : Continuous P := by
    apply isQuotientMap_quotient_mk'.continuous_iff.mpr
    apply continuous_sigma
    intro i
    exact (hb i).comp (hp i).continuous
  have hclosed : IsClosedMap P := by
    intro S hS
    apply isQuotientMap_quotient_mk'.isCoinducing.isClosed_preimage.mp
    apply isClosed_sigma_iff.mpr
    intro i
    change IsClosed (b i ⁻¹' (P '' S))
    rw [himage]
    exact (hp i).isClosedMap _ (hS.preimage (ha i).continuous)
  have hcompact : ∀ y, IsCompact (P ⁻¹' {y}) := by
    intro y
    obtain ⟨i, y, rfl⟩ := DirectLimit.exists_eq_mk g y
    have he := hpre i {y}
    rw [image_singleton] at he
    rw [he]
    exact ((hp i).isCompact_preimage isCompact_singleton).image (ha i).continuous
  refine ⟨isProperMap_iff_isClosedMap_and_compact_fibers.mpr ⟨hc, hclosed, hcompact⟩,
    ?_, ?_, ?_, hpre, hcard⟩
  · constructor
    · intro ho i S hS
      have he := himage i (a i '' S)
      rw [preimage_image_eq _ (ha i).injective] at he
      rw [← he]
      exact (ho _ ((ha i).isOpenMap S hS)).preimage (hb i)
    · intro ho S hS
      apply isQuotientMap_quotient_mk'.isCoinducing.isOpen_preimage.mp
      apply isOpen_sigma_iff.mpr
      intro i
      change IsOpen (b i ⁻¹' (P '' S))
      rw [himage]
      exact ho i _ (hS.preimage (ha i).continuous)
  · constructor
    · intro hs i y
      obtain ⟨x, hx⟩ := hs (b i y)
      obtain ⟨z, hz, _⟩ := hback i y x hx
      exact ⟨z, hz⟩
    · intro hs y
      obtain ⟨i, y, rfl⟩ := DirectLimit.exists_eq_mk g y
      obtain ⟨x, rfl⟩ := hs i y
      exact ⟨a i x, hP i x⟩
  · constructor
    · intro hfin i y
      have he := hpre i {y}
      rw [image_singleton] at he
      exact (Set.finite_image_iff (ha i).injective.injOn).mp
        (by rw [← he]; exact hfin _)
    · intro hfin y
      obtain ⟨i, y, rfl⟩ := DirectLimit.exists_eq_mk g y
      have he := hpre i {y}
      rw [image_singleton] at he
      rw [he]
      exact (hfin i y).image _

