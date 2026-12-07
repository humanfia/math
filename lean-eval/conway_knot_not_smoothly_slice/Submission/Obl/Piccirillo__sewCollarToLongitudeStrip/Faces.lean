import Submission.Obl.Piccirillo__sewCollarToLongitudeStrip.Graphs

/-! A single-valued polyhedral graph over the plane gives the triangle list
used by KirbyPictures. Degenerate cells may be represented by repeated vertices. -/
namespace Submission.Obl.Piccirillo__sewCollarToLongitudeStrip
open Set Submission.Lib.KirbyBands
noncomputable section

variable {F : Type*} [AddCommGroup F] [Module ℚ F]

private theorem interpolate (t : Finset Plane) (hi : AffineIndependent ℚ ((↑) : t → Plane))
    (f : Plane → F) : ∃ A : Plane →ᵃ[ℚ] F, EqOn f A t := by
  classical
  obtain ⟨s,hs,hi,htop⟩ := exists_subset_affineIndependent_affineSpan_eq_top hi
  let b : AffineBasis s ℚ Plane := ⟨Subtype.val,hi,by rwa [Subtype.range_coe]⟩
  let idx (i : t) : s := ⟨i,hs i.2⟩
  let W := AffineMap.pi (fun i : t => b.coord (idx i))
  let L : (t → ℚ) →ₗ[ℚ] F := ∑ i : t, (LinearMap.proj i).smulRight (f i)
  refine ⟨L.toAffineMap.comp W, ?_⟩
  intro x hx
  let j : t := ⟨x,hx⟩
  change f x = L (fun i => b.coord (idx i) (b (idx j)))
  have hij (i : t) : idx i = idx j ↔ i = j := by simp [idx]
  simp [L, b.coord_apply, hij, ite_smul, j]

private theorem triple_of_independent (t : Finset Plane) (hne : t.Nonempty)
    (hi : AffineIndependent ℚ ((↑) : t → Plane)) :
    ∃ v : Fin 3 → Plane, range v = (t : Set Plane) := by
  classical
  have hc := hi.card_le_finrank_succ.trans (Nat.add_le_add_right (Submodule.finrank_le _) 1)
  obtain ⟨e⟩ : Nonempty (t ↪ Fin 3) := Function.Embedding.nonempty_iff_card_le.mpr <| by
    simpa [Plane, Module.finrank_prod] using hc
  let : Nonempty t := ⟨⟨hne.choose,hne.choose_spec⟩⟩
  refine ⟨Subtype.val ∘ Function.invFun e, ?_⟩
  rw [(Function.invFun_surjective e.injective).range_comp, Subtype.range_coe]

abbrev Face := Fin 3 → Plane

def HasFaces (f : Plane → F) (S : Set Plane) : Prop :=
  ∃ ts : Finset Face, (⋃ t ∈ ts, convexHull ℚ (range t)) = S ∧
    ∀ t ∈ ts, ∃ A : Plane →ᵃ[ℚ] F, EqOn f A (convexHull ℚ (range t))

private theorem hull_faces (s : Finset (Plane × F)) (f : Plane → F)
    (hf : ∀ z ∈ convexHull ℚ (s : Set (Plane × F)), z.2 = f z.1) :
    HasFaces f (Prod.fst '' convexHull ℚ (s : Set (Plane × F))) := by
  classical
  let u := s.image Prod.fst
  have hproj : Prod.fst '' convexHull ℚ (s : Set (Plane × F)) = convexHull ℚ (u : Set _) := by
    rw [show Prod.fst = ⇑(AffineMap.fst : Plane × F →ᵃ[ℚ] Plane) from rfl,
      AffineMap.image_convexHull]; simp [u]
  rw [hproj]
  let ts := (Fintype.piFinset (fun _ : Fin 3 => u)).filter
    (fun v => ∃ A : Plane →ᵃ[ℚ] F, EqOn f A (convexHull ℚ (range v)))
  refine ⟨ts, Subset.antisymm (iUnion₂_subset fun v hv => convexHull_mono ?_) ?_,
    fun v hv => (Finset.mem_filter.mp hv).2⟩
  · rintro _ ⟨i,rfl⟩
    exact Fintype.mem_piFinset.mp (Finset.mem_filter.mp hv).1 i
  · intro x hx
    rw [convexHull_eq_union] at hx
    simp only [mem_iUnion, exists_prop] at hx
    obtain ⟨t,htu,hi,hx⟩ := hx
    have ht : t.Nonempty := Finset.coe_nonempty.mp (convexHull_nonempty_iff.mp ⟨x,hx⟩)
    obtain ⟨v,hv⟩ := triple_of_independent t ht hi
    obtain ⟨A,hA⟩ := interpolate t hi f
    let B := (AffineMap.id ℚ Plane).prod A
    have hb : B '' (t : Set _) ⊆ convexHull ℚ (s : Set (Plane × F)) := by
      rintro _ ⟨p,hp,rfl⟩
      obtain ⟨⟨q,y⟩,hy,hq⟩ := Finset.mem_image.mp (htu hp)
      change q = p at hq
      subst q
      have hy' := subset_convexHull ℚ (s : Set (Plane × F)) hy
      have he : y = A p := (hf _ hy').trans (hA hp)
      change (p,A p) ∈ _
      exact he ▸ hy'
    have hb' := convexHull_min hb (convex_convexHull ℚ _)
    rw [← B.image_convexHull] at hb'
    refine mem_iUnion₂.mpr ⟨v,Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr
      (fun i => htu (hv ▸ mem_range_self i)), A,?_⟩,hv.symm ▸ hx⟩
    rw [hv]
    intro p hp
    exact (hf _ (hb' (mem_image_of_mem B hp))).symm

private theorem poly_faces {S : Set (Plane × F)} (h : Poly S) (f : Plane → F)
    (hf : ∀ z ∈ S, z.2 = f z.1) : HasFaces f (Prod.fst '' S) := by
  classical
  induction h with
  | hull s => exact hull_faces s f hf
  | union _ _ ih jh =>
    obtain ⟨t,ht,hat⟩ := ih fun z hz => hf z (Or.inl hz)
    obtain ⟨u,hu,hau⟩ := jh fun z hz => hf z (Or.inr hz)
    refine ⟨t ∪ u, ?_, fun v hv => (Finset.mem_union.mp hv).elim (hat v) (hau v)⟩
    simp [image_union, ← ht, ← hu, iUnion_or, iUnion_union_distrib]

theorem PL.faces {S : Set Plane} {f : Plane → F} (h : PL S f) : HasFaces f S := by
  have hp := poly_faces h f (fun _ hz => hz.2)
  simpa only [graphOn_eq, image_image, image_id'] using hp

end
end Submission.Obl.Piccirillo__sewCollarToLongitudeStrip
