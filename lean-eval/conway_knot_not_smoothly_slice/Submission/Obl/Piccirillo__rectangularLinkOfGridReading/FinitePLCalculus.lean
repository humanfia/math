import Submission.Lib.PolygonalMoves
import Submission.Lib.BoundaryTransport
import Submission.Obl.Piccirillo__regularPolyhedralNeighborhood

namespace Submission.Obl.Piccirillo__rectangularLinkOfGridReading

open LeanEval.KnotTheory Set Function Geometry
open Submission.Lib.PolygonalMoves Submission.Lib.AffineArrangement
open Submission.Lib.CubicalNeighborhood
open Submission.Lib.PolyhedralPairs (AffineCoverOn solid)
open Submission.Lib.BoundaryTransport (transport_triangulation)

noncomputable section

/-- Pointwise selection from a finite family of affine maps. -/
def HasPieces {E : Type*} [AddCommGroup E] [Module ℝ E] (f : R3 → E) : Prop :=
  ∃ F : Finset (R3 →ᵃ[ℝ] E), ∀ x, ∃ A ∈ F, f x = A x

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

theorem pieces_affine (A : R3 →ᵃ[ℝ] E) : HasPieces A :=
  ⟨{A}, fun _ => ⟨A, Finset.mem_singleton_self A, rfl⟩⟩

theorem HasPieces.add {f g : R3 → E} (hf : HasPieces f) (hg : HasPieces g) :
    HasPieces (fun x => f x + g x) := by
  classical
  obtain ⟨F,hF⟩ := hf
  obtain ⟨G,hG⟩ := hg
  refine ⟨(F ×ˢ G).image (fun p => p.1 + p.2), fun x => ?_⟩
  obtain ⟨A,ha,ea⟩ := hF x
  obtain ⟨B,hb,eb⟩ := hG x
  exact ⟨_, Finset.mem_image_of_mem _ (Finset.mk_mem_product ha hb), congrArg₂ (· + ·) ea eb⟩

theorem HasPieces.postcomp {D : Type*} [AddCommGroup D] [Module ℝ D]
    {f : R3 → E} (hf : HasPieces f) (B : E →ᵃ[ℝ] D) : HasPieces (B ∘ f) := by
  classical
  obtain ⟨F,hF⟩ := hf
  refine ⟨F.image B.comp, fun x => ?_⟩
  obtain ⟨A,ha,ea⟩ := hF x
  exact ⟨_, Finset.mem_image_of_mem _ ha, congrArg B ea⟩

theorem HasPieces.sum {ι : Type*} (S : Finset ι) {f : ι → R3 → E} (h : ∀ i ∈ S, HasPieces (f i)) :
    HasPieces (fun x => ∑ i ∈ S, f i x) := by
  classical
  induction S using Finset.induction with
  | empty =>
    simp only [Finset.sum_empty]
    exact pieces_affine (AffineMap.const ℝ R3 (0:E))
  | insert i S hi ih =>
    simpa [Finset.sum_insert hi] using (h i (by simp)).add (ih (fun j hj => h j (by simp [hj])))

theorem HasPieces.comp {g : R3 → E} {f : R3 → R3} (hg : HasPieces g) (hf : HasPieces f) :
    HasPieces (g ∘ f) := by
  classical
  obtain ⟨F,hF⟩ := hf
  obtain ⟨G,hG⟩ := hg
  refine ⟨(F ×ˢ G).image (fun p => p.2.comp p.1), fun x => ?_⟩
  obtain ⟨A,ha,ea⟩ := hF x
  obtain ⟨B,hb,eb⟩ := hG (f x)
  exact ⟨_, Finset.mem_image_of_mem _ (Finset.mk_mem_product ha hb), eb.trans (congrArg B ea)⟩

private theorem cell_preconnected (T : Arrangement) (x : R3) : IsPreconnected (Cc T x) := by
  apply Convex.isPreconnected
  intro y hy z hz a b ha hb hab
  rcases ha.eq_or_lt with rfl | h
  · simpa [show b = 1 by linarith] using hz
  · rw [show b = 1-a by linarith]
    exact combo_mem_Cc hy (Cc_subset_Dc _ hz) h (by linarith)

private theorem closedCell_subset_closure (T : Arrangement) (x : R3) :
    Dc T x ⊆ closure (Cc T x) := by
  intro y hy
  apply closure_mono (s := openSegment ℝ x y) _ (segment_subset_closure_openSegment (right_mem_segment ..))
  rintro z ⟨a,b,ha,hb,hab,rfl⟩
  rw [show b = 1-a by linarith]
  exact combo_mem_Cc (self_mem_Cc x) hy ha (by linarith)

private def proj (i : Fin 3) : R3 →ᵃ[ℝ] ℝ := (PiLp.proj 2 (𝕜 := ℝ) _ i).toLinearMap.toAffineMap

/-- Refine by the coordinate equality planes of pairs of formulas. Inside an open cell
all coincidences are constant, so continuity selects a single formula on its closure. -/
theorem pieces_cuts {f : R3 → R3} (hc : Continuous f) (hf : HasPieces f) :
    ∃ T : Arrangement, ∀ x : R3, ∃ A : R3 →ᵃ[ℝ] R3, EqOn f A (Dc T x) := by
  classical
  obtain ⟨F,hF⟩ := hf
  let forms := Finset.univ.image (fun p : Fin 3 × F × F =>
    (proj p.1).comp (p.2.1.val - p.2.2.val))
  let T := ofForms forms
  have le_iff {x y : R3} (hy : y ∈ Cc T x) (a b : F) (i : Fin 3) :
      (a.val y) i ≤ (b.val y) i ↔ (a.val x) i ≤ (b.val x) i := by
    have hm := hy ((proj i).comp (b.val - a.val))
      (mem_ofForms (Finset.mem_image.mpr ⟨(i,b,a), Finset.mem_univ _, rfl⟩))
    change (0 ≤ (b.val y) i - (a.val y) i) ↔ (0 ≤ (b.val x) i - (a.val x) i) at hm
    simpa using hm
  have same {x y : R3} (hy : y ∈ Cc T x) (a b : F) : a.val x = b.val x → a.val y = b.val y := by
    intro he
    ext i
    exact le_antisymm ((le_iff hy a b i).mpr (by rw [he])) ((le_iff hy b a i).mpr (by rw [he]))
  refine ⟨T, fun x => ?_⟩
  obtain ⟨A,hA,ea⟩ := hF x
  let bad := F.filter (fun B => A x ≠ B x)
  let good : Set R3 := {y | f y = A y}
  let other : Set R3 := ⋃ B ∈ bad, {y | f y = B y}
  have hcover : Cc T x ⊆ good ∪ other := by
    intro y hy
    obtain ⟨B,hB,eb⟩ := hF y
    by_cases h : A x = B x
    · exact Or.inl (eb.trans (same hy ⟨A,hA⟩ ⟨B,hB⟩ h).symm)
    · exact Or.inr (mem_iUnion₂.mpr ⟨B, Finset.mem_filter.mpr ⟨hB,h⟩, eb⟩)
  have hdisj : Cc T x ∩ (good ∩ other) = ∅ := by
    apply subset_empty_iff.mp
    rintro y ⟨hy,ha,hb⟩
    obtain ⟨B,hB,eb⟩ := mem_iUnion₂.mp hb
    obtain ⟨hm,hn⟩ := Finset.mem_filter.mp hB
    exact hn (same (fun φ hφ => (hy φ hφ).symm : x ∈ Cc T y) ⟨A,hA⟩ ⟨B,hm⟩ (ha.symm.trans eb))
  have hgood : IsClosed good := isClosed_eq hc A.continuous_of_finiteDimensional
  have hother : IsClosed other := bad.finite_toSet.isClosed_biUnion
    (fun B _ => isClosed_eq hc B.continuous_of_finiteDimensional)
  have hsub := isPreconnected_iff_subset_of_disjoint_closed.mp (cell_preconnected T x)
    good other hgood hother hcover hdisj
  refine ⟨A, (closedCell_subset_closure T x).trans (closure_minimal ?_ hgood)⟩
  rcases hsub with h | h
  · exact h
  · obtain ⟨B,hB,eb⟩ := mem_iUnion₂.mp (h (self_mem_Cc x))
    exact ((Finset.mem_filter.mp hB).2 (ea.symm.trans eb)).elim

/-- Triangulate a compact neighborhood containing the support and respecting all cuts. -/
private theorem pieces_complex {f : R3 → R3} (hc : Continuous f) (hf : HasPieces f)
    (K : Set R3) (hK : IsCompact K) :
    ∃ (P : Set R3) (J : SimplicialComplex ℝ R3), K ⊆ P ∧ J.faces.Finite ∧ J.space = P ∧
      closure (interior P) = P ∧ ∀ s ∈ J.faces, ∃ A : R3 →ᵃ[ℝ] R3,
        EqOn f A (convexHull ℝ (s : Set R3)) := by
  classical
  obtain ⟨C,r,_,hin,_,hcompact,hreg,_⟩ := exists_boxRegion hK isOpen_univ (subset_univ K)
  obtain ⟨T,ht⟩ := pieces_cuts hc hf
  obtain ⟨F,hregcut,_⟩ := boxRegion_cuts C r
  let U := ofForms (F ∪ T.forms)
  let P := boxRegion C r
  let J := complex U P
  have hP (x) (hx : x ∈ P) : Dc U x ⊆ P := fun _ hy => hregcut x hx _
    (fun L hL => hy L (mem_ofForms (Finset.mem_union_left _ hL)))
  refine ⟨P,J,hin.trans interior_subset,faces_finite ..,space_eq_of_cells hcompact.isBounded hP,
    hreg, fun s hs => ?_⟩
  obtain ⟨x,_,hx⟩ := hull_subset_cell_of_face hs
  obtain ⟨A,ha⟩ := ht x
  exact ⟨A, fun y hy => ha (fun L hL => hx hy L (mem_ofForms (Finset.mem_union_right _ hL)))⟩

private theorem finitePL_of_cover {f : R3 ≃ₜ R3} {K : Set R3} (hc : AffineCoverOn f K)
    (hfix : EqOn f id Kᶜ) : FinitePL f := by
  obtain ⟨T,hT,h⟩ := hc
  refine ⟨T,h,fun x hx => hfix ?_⟩
  rw [← hT, mem_compl_iff, mem_iUnion₂]
  exact fun ⟨c,hc,he⟩ => hx c hc he

theorem finitePL_of_pieces {f : R3 ≃ₜ R3} (hf : HasPieces f) {K : Set R3}
    (hK : IsCompact K) (hfix : EqOn f id Kᶜ) : FinitePL f := by
  obtain ⟨P,J,hKP,hfin,hspace,hreg,h⟩ := pieces_complex f.continuous hf K hK
  exact finitePL_of_cover (affineCover_of_triangulation J hfin hspace hreg h)
    (hfix.mono (compl_subset_compl.mpr hKP))

theorem pieces_of_finitePL {f : R3 ≃ₜ R3} (hf : FinitePL f) :
    HasPieces f ∧ ∃ K : Set R3, IsCompact K ∧ EqOn f id Kᶜ := by
  classical
  obtain ⟨T,hT,hoff⟩ := hf
  choose A hA using fun t : T => (hT t.val t.prop).2
  let K : Set R3 := ⋃ t : T, solid t.val
  have hc : IsCompact K := isCompact_iUnion fun t : T => (Set.finite_range t.val).isCompact_convexHull ℝ
  have hfix : EqOn f id Kᶜ := by
    intro x hx
    exact hoff x (fun t ht h => hx (mem_iUnion.mpr ⟨⟨t,ht⟩,h⟩))
  refine ⟨⟨insert (AffineMap.id ℝ R3) (Finset.univ.image A), fun x => ?_⟩, K,hc,hfix⟩
  by_cases hx : x ∈ K
  · obtain ⟨t,ht⟩ := mem_iUnion.mp hx
    exact ⟨_, Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ t)), hA t ht⟩
  · exact ⟨_, Finset.mem_insert_self .., hfix hx⟩

theorem finitePL_trans {f g : R3 ≃ₜ R3} (hf : FinitePL f) (hg : FinitePL g) :
    FinitePL (f.trans g) := by
  obtain ⟨pf,K,hK,ef⟩ := pieces_of_finitePL hf
  obtain ⟨pg,S,hS,eg⟩ := pieces_of_finitePL hg
  apply finitePL_of_pieces (f := f.trans g) (pg.comp pf) (hK.union hS)
  intro x hx
  change g (f x) = x
  rw [ef (fun h => hx (Or.inl h))]
  exact eg (fun h => hx (Or.inr h))

theorem finitePL_symm {f : R3 ≃ₜ R3} (hf : FinitePL f) : FinitePL f.symm := by
  obtain ⟨pf,K,hK,ef⟩ := pieces_of_finitePL hf
  obtain ⟨P,J,hKP,hfin,hspace,hreg,h⟩ := pieces_complex f.continuous pf K hK
  obtain ⟨M,hm,hM,hA⟩ := transport_triangulation f J hfin h
  rw [hspace] at hM
  apply finitePL_of_cover (affineCover_of_triangulation M hm hM
    (by rw [← f.image_interior, ← f.image_closure, hreg]) hA)
  intro x hx
  have hz : f.symm x ∉ K := fun hk => hx ⟨_, hKP hk, f.apply_symm_apply _⟩
  exact (ef hz).symm.trans (f.apply_symm_apply _)

theorem finitePL_refl : FinitePL (Homeomorph.refl R3) :=
  ⟨∅, by simp, fun _ _ => rfl⟩

end

end Submission.Obl.Piccirillo__rectangularLinkOfGridReading
