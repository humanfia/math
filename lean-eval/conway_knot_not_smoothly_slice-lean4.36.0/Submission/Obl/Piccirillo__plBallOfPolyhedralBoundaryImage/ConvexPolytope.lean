-- Adapted from o088, Piccirillo__plApproximationOnOpenSet/ConvexPolytope.lean.
import Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage.CellRealization
import Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage.SlabGeometry
import Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage.SetCharts

open Set Geometry LeanEval.KnotTheory Submission.Lib.AffineArrangement Submission.Lib.PolyhedralRegions
namespace Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage
namespace ConvexPolytope
open Classical

abbrev Wall := R3 →ₗ[ℝ] ℝ

/-- Intersection of halfspaces with a common, strictly feasible origin. -/
def body (F : Finset Wall) : Set R3 := {x | ∀ L ∈ F, L x ≤ 1}

private def active (F : Finset Wall) (x : R3) := ∃ L ∈ F, L x = 1

private noncomputable def offsets (F : Finset Wall) :=
  ofForms (F.image (fun L => L.toAffineMap - AffineMap.const ℝ R3 (1:ℝ)))

private theorem offset_cells (F : Finset Wall) : IsUnionOfCells (offsets F) (body F) := by
  classical
  intro x hx y hy L hL
  have hm := mem_ofForms (Finset.mem_image_of_mem (fun M : Wall => M.toAffineMap - AffineMap.const ℝ R3 (1:ℝ)) hL)
  exact sub_nonpos.mp (neg_apply_nonneg.mp (hy _ ((offsets F).neg_mem hm)
    (neg_apply_nonneg.mpr (sub_nonpos.mpr (hx L hL)))))

private theorem dc_offsets {F : Finset Wall} {x y : R3} (hx : x ∈ body F) (hy : y ∈ body F) :
    y ∈ Dc (offsets F) x ↔ ∀ L ∈ F, L x = 1 → L y = 1 := by
  classical
  let f := fun L : Wall => L.toAffineMap - AffineMap.const ℝ R3 (1:ℝ)
  constructor
  · intro hd L hL he
    exact le_antisymm (hy L hL) (sub_nonneg.mp
      (hd (f L) (mem_ofForms (Finset.mem_image_of_mem f hL)) (sub_nonneg.mpr he.ge)))
  · intro h φ hφ
    change φ ∈ F.image f ∪ _ at hφ
    rcases Finset.mem_union.mp hφ with hm | hm
    · obtain ⟨L,hL,rfl⟩ := Finset.mem_image.mp hm
      exact fun hp => sub_nonneg.mpr (h L hL (le_antisymm (hx L hL) (sub_nonneg.mp hp))).ge
    · obtain ⟨ψ,hψ,rfl⟩ := Finset.mem_image.mp hm
      obtain ⟨L,hL,rfl⟩ := Finset.mem_image.mp hψ
      exact fun _ => neg_apply_nonneg.mpr (sub_nonpos.mpr (hy L hL))

/-- A central arrangement records the order in which each ray meets the walls. -/
private noncomputable def fan (H : Finset Wall) :=
  ofForms (Finset.image₂ (fun L M : Wall => (L-M).toAffineMap) H H)

private theorem fan_scale (H : Finset Wall) (x : R3) {t : ℝ} (ht : 0 < t) :
    t • x ∈ Cc (fan H) x := by
  classical
  intro φ hφ
  let F := Finset.image₂ (fun L M : Wall => (L-M).toAffineMap) H H
  have hlin (ψ : R3 →ᵃ[ℝ] ℝ) (hψ : ψ ∈ F) : ψ (t • x) = t * ψ x := by
    obtain ⟨L,_,M,_,rfl⟩ := Finset.mem_image₂.mp hψ
    exact (L-M).map_smul t x
  change φ ∈ F ∪ _ at hφ
  have he : φ (t • x) = t * φ x := by
    rcases Finset.mem_union.mp hφ with h | h
    · exact hlin _ h
    · obtain ⟨ψ,hψ,rfl⟩ := Finset.mem_image.mp h
      change -ψ (t • x) = t * -ψ x
      rw [hlin _ hψ,mul_neg]
  rw [he,mul_nonneg_iff_of_pos_left ht]

private theorem order_on_fan {H : Finset Wall} {x y : R3} (h : y ∈ Dc (fan H) x)
    {L M : Wall} (hL : L ∈ H) (hM : M ∈ H) (hxy : M x ≤ L x) : M y ≤ L y :=
  sub_nonneg.mp (h _ (mem_ofForms (Finset.mem_image₂.mpr ⟨L,hL,M,hM,rfl⟩)) (sub_nonneg.mpr hxy))

private theorem dc_body {F H : Finset Wall} (hf : F ⊆ H) {x y : R3}
    (hx : x ∈ body F) (hy : y ∈ body F) :
    y ∈ Dc (Slab.merge (fan H) (offsets F)) x ↔
      y ∈ Dc (fan H) x ∧ (active F x → active F y) := by
  rw [Slab.dc_merge,dc_offsets hx hy]
  constructor
  · rintro ⟨hh,he⟩
    exact ⟨hh,fun ⟨L,hL,hi⟩ => ⟨L,hL,he L hL hi⟩⟩
  · rintro ⟨hh,he⟩
    refine ⟨hh,fun L hL hi => ?_⟩
    obtain ⟨M,hM,hm⟩ := he ⟨L,hL,hi⟩
    exact le_antisymm (hy L hL) (hm ▸ order_on_fan hh (hf hL) (hf hM) ((hx M hM).trans_eq hi.symm))

private theorem some_pos {F : Finset Wall} (hb : Bornology.IsBounded (body F))
    {x : R3} (hx : x ≠ 0) : ∃ L ∈ F, 0 < L x := by
  by_contra! hn
  obtain ⟨R,hR⟩ := hb.subset_closedBall 0
  let t := (|R|+1)/‖x‖
  have ht : 0 < t := div_pos (by positivity) (norm_pos_iff.mpr hx)
  have hm : t • x ∈ body F := fun L hL => by
    rw [map_smul,smul_eq_mul]
    exact (mul_nonpos_of_nonneg_of_nonpos ht.le (hn L hL)).trans zero_le_one
  have := Metric.mem_closedBall.mp (hR hm)
  rw [dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_pos ht,div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hx)] at this
  linarith [le_abs_self R]

private theorem same_direction {F G H : Finset Wall} (hb : Bornology.IsBounded (body G))
    (x : R3) : ∃ y ∈ body G, y ∈ Cc (fan H) x ∧ (active F x ↔ active G y) := by
  classical
  by_cases hz : x = 0
  · subst x
    refine ⟨0,fun L _ => by simp,self_mem_Cc _,?_⟩
    simp [active]
  obtain ⟨L,hL,hp⟩ := some_pos hb hz
  obtain ⟨M,hM,hm⟩ := G.exists_max_image (fun k => k x) ⟨L,hL⟩
  have hpos := hp.trans_le (hm L hL)
  have pick (a : ℝ) (ha : 0 < a) (ha' : a ≤ 1) :
      ∃ y ∈ body G, y ∈ Cc (fan H) x ∧ (active G y ↔ a = 1) := by
    let t := a / M x
    have ht : 0 < t := div_pos ha hpos
    have he : M (t • x) = a := by
      rw [map_smul,smul_eq_mul,div_mul_cancel₀ _ hpos.ne']
    have hle (k) (hk : k ∈ G) : k (t • x) ≤ a := by
      rw [← he,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
      exact mul_le_mul_of_nonneg_left (hm k hk) ht.le
    refine ⟨t • x,fun k hk => (hle k hk).trans ha',fan_scale H _ ht,?_,?_⟩
    · rintro ⟨k,hk,he'⟩
      exact le_antisymm ha' (he' ▸ hle k hk)
    · intro ha1
      exact ⟨M,hM,he.trans ha1⟩
  by_cases ha : active F x
  · obtain ⟨y,hy,hd,he⟩ := pick 1 zero_lt_one le_rfl
    exact ⟨y,hy,hd,iff_of_true ha (he.mpr rfl)⟩
  · obtain ⟨y,hy,hd,he⟩ := pick (1/2) (by norm_num) (by norm_num)
    exact ⟨y,hy,hd,iff_of_false ha (fun h => (by norm_num : (1/2:ℝ) ≠ 1) (he.mp h))⟩


private theorem merged_cells (F H : Finset Wall) :
    IsUnionOfCells (Slab.merge (fan H) (offsets F)) (body F) :=
  fun x hx _ hy => offset_cells F x hx (Slab.dc_merge.mp hy).2

private theorem direction_rep {F G H : Finset Wall} (hs : G ⊆ H)
    (hb : Bornology.IsBounded (body G)) (x : R3) :
    ∃ y ∈ B (Slab.merge (fan H) (offsets G)) ∩ body G,
      y ∈ Cc (fan H) x ∧ (active F x ↔ active G y) := by
  let S := Slab.merge (fan H) (offsets G)
  obtain ⟨z,hz,hd,he⟩ := same_direction (F := F) (H := H) hb x
  have hrep := rep_mem_Cc (T := S) z
  let y := rep S z
  have hzy : y ∈ Dc S z := Cc_subset_Dc z hrep
  have hyz : z ∈ Dc S y := Cc_subset_Dc _ (Slab.cc_symm hrep)
  have hy : y ∈ body G := merged_cells G H z hz hzy
  exact ⟨y,⟨rep_mem_B _,hy⟩,Slab.cc_trans (Slab.cc_merge.mp hrep).1 hd,
    he.trans ⟨((dc_body hs hz hy).mp hzy).2,((dc_body hs hy hz).mp hyz).2⟩⟩

private theorem mesh_formulas {T : Arrangement} {P Q : Set R3}
    (hb : Bornology.IsBounded P) (hc : IsUnionOfCells T P) (e : P ≃ₜ Q)
    (h : ∀ s ∈ (complex T P).faces, ∃ L : R3 →ᵃ[ℝ] R3,
      ∀ x : P, x.val ∈ convexHull ℝ (s : Set R3) → (e x).val = L x) :
    ChartFormulas e := by
  let K := complex T P
  let _ := (faces_finite T P).fintype
  choose L hL using fun s : K.faces => h s.val s.2
  refine ⟨Finset.univ.image L,fun x => ?_⟩
  obtain ⟨s,hs,hx⟩ := SimplicialComplex.mem_space_iff.mp
    ((space_eq_of_cells hb hc).symm.subset x.2)
  exact ⟨L ⟨s,hs⟩,Finset.mem_image_of_mem _ (Finset.mem_univ _),hL ⟨s,hs⟩ x hx⟩

/-- Bounded intersections of finitely many halfspaces strictly containing the
origin are PL homeomorphic. The common radial arrangement makes the face
correspondence independent of the two polytopes' face lattices. -/
theorem chart (F G : Finset Wall) (hF : Bornology.IsBounded (body F))
    (hG : Bornology.IsBounded (body G)) :
    ∃ e : body F ≃ₜ body G, ChartFormulas e ∧ ChartFormulas e.symm := by
  let H := F ∪ G
  have hf : F ⊆ H := Finset.subset_union_left
  have hg : G ⊆ H := Finset.subset_union_right
  let C := fan H
  let T := Slab.merge C (offsets F)
  let S := Slab.merge C (offsets G)
  let R (x y : R3) := x ∈ body F ∧ y ∈ body G ∧ y ∈ Cc C x ∧ (active F x ↔ active G y)
  have forward (x) (hx : x ∈ B T ∩ body F) : ∃ y ∈ B S ∩ body G, R x y := by
    obtain ⟨y,hy,hd,he⟩ := direction_rep (F := F) hg hG x
    exact ⟨y,hy,hx.2,hy.2,hd,he⟩
  have backward (y) (hy : y ∈ B S ∩ body G) : ∃ x ∈ B T ∩ body F, R x y := by
    obtain ⟨x,hx,hd,he⟩ := direction_rep (F := G) hf hF y
    exact ⟨x,hx,hx.2,hy.2,Slab.cc_symm hd,he.symm⟩
  obtain ⟨e,h₁,h₂⟩ := realize_cell_correspondence T S (body F) (body G) hF hG
    (merged_cells _ _) (merged_cells _ _) R forward backward (by
      rintro x y x' y' ⟨hx,hy,hd,he⟩ ⟨hx',hy',hd',he'⟩
      rw [dc_body hf hx' hx,dc_body hg hy' hy]
      exact and_congr (Slab.dc_congr hd hd') (imp_congr he' he))
  exact ⟨e,mesh_formulas hF (merged_cells F H) e (fun s hs => (h₁ s hs).imp fun _ hh => hh.2),
    mesh_formulas hG (merged_cells G H) e.symm (fun s hs => (h₂ s hs).imp fun _ hh => hh.2)⟩

end ConvexPolytope
end Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage
