import Submission.Obl.Piccirillo__axialMarkingOfPiercedTriangle.NormalDisk
import Submission.Obl.Piccirillo__inscribedPolygonRoundings.Ambient
import Submission.Lib.KirbyMarking
import Submission.Lib.KirbyMeridians.Shrink
import Submission.Lib.MeridianModels

namespace Submission.Obl.Piccirillo__axialMarkingOfPiercedTriangle

open Set Function Filter Metric LeanEval.KnotTheory
open Submission.Lib.KirbyBands Submission.Lib.MarkedHandles Submission.Lib.KirbyMeridians
open Submission.Lib.KirbyMarking Submission.Lib.MeridianModels
open scoped Topology unitInterval

noncomputable section

private theorem axis_smul (x : R3) {s : ℝ} (hs : s ≠ 0) :
    s • x = (s • x) 2 • vertical ↔ x = x 2 • vertical := by
  change s • x = (s * x 2) • vertical ↔ _
  rw [mul_smul,(smul_right_injective _ hs).eq_iff]

private theorem on_both_ranges {B G : Set R3} {R M : ℝ} (H : TopAmbientIsotopy)
    (hm : R ≤ M) (away : ∀ x, R ≤ ‖x‖ → H.H 1 x = x)
    (rays : ∀ x, ∃ a : ℝ, H.H 1 x = a • x)
    (local_form : ∀ x, ‖x‖ ≤ M → (x ∈ B ↔ x = x 2 • vertical) ∧ x ∉ G) :
    H.H 1 '' B = B ∧ H.H 1 '' G = G := by
  have inj := LeftInverse.injective (H.inv_left 1)
  have z : H.H 1 0 = 0 := by obtain ⟨a,ha⟩ := rays 0; simpa using ha
  have both (x : R3) : (H.H 1 x ∈ B ↔ x ∈ B) ∧ (H.H 1 x ∈ G ↔ x ∈ G) := by
    by_cases hx : R ≤ ‖x‖
    · simp [away x hx]
    have small : ‖H.H 1 x‖ < R := by
      by_contra! he
      have ex := inj (away _ he)
      exact hx (ex ▸ he)
    obtain ⟨hB,hG⟩ := local_form x ((lt_of_not_ge hx).le.trans hm)
    obtain ⟨hB',hG'⟩ := local_form _ (small.le.trans hm)
    refine ⟨hB'.trans (Iff.trans ?_ hB.symm),iff_of_false hG' hG⟩
    by_cases hx0 : x = 0
    · rw [hx0,z]
    obtain ⟨a,ha⟩ := rays x
    have ha0 : a ≠ 0 := by
      intro hz
      apply hx0
      exact inj (by rw [ha,hz,zero_smul,z])
    rw [ha,axis_smul _ ha0]
  have image {S : Set R3} (h : ∀ x, H.H 1 x ∈ S ↔ x ∈ S) : H.H 1 '' S = S := by
    ext x
    constructor
    · rintro ⟨a,ha,rfl⟩
      exact (h a).mpr ha
    · intro hx
      exact ⟨_,(h (H.Hinv 1 x)).mp (by rwa [H.inv_right]),H.inv_right 1 x⟩
  exact ⟨image fun x => (both x).1,image fun x => (both x).2⟩

private theorem mem_map_knot (A : R3 ≃L[ℝ] R3) (c : R3) {s : ℝ} (hs : 0 < s) (K : Knot) (x : R3) :
    x ∈ range (map_knot A c s⁻¹ (inv_ne_zero hs.ne') K).curve ↔ A.symm (s • x) + c ∈ range K.curve := by
  constructor
  · rintro ⟨t,rfl⟩
    refine ⟨t,?_⟩
    change _ = A.symm (s • s⁻¹ • A (K.curve t - c)) + c
    simp [smul_smul,hs.ne']
  · rintro ⟨t,ht⟩
    refine ⟨t,?_⟩
    change s⁻¹ • A (K.curve t - c) = x
    simp [ht,smul_smul,hs.ne']

/-- A valid single-piercing triangle admits an ordered smooth marking with the
piercing knot equal to the vertical diameter throughout the standard ball. -/
theorem axial_marking_of_disk {r b g : Loop} (hd : Diagram.Valid ⟨r,b,g⟩)
    (m : MeridianDisk r b g) (clearance : ∀ x ∈ b ++ g, realPoint x ∉ convexHull ℝ (loopImage r)) :
    ∃ J : Bool → Knot, Marks ⟨r,b,g⟩ J ∧ AxialPassage J := by
  obtain ⟨Jb,Jg,S,U,uo,Du,Sfix,Sb,Sg⟩ := smooth_link_at_disk hd m clearance
  obtain ⟨A,F,k,R,H,ef,hk,axis,hR,red,away,rays⟩ := normal_disk m
  have ev := axis_neighborhood m A hk axis uo (Du (center_in_disk m))
  obtain ⟨δ,hδ,hball⟩ := Metric.mem_nhds_iff.mp ev
  let M := max R 2
  have hM : 0 < M := (by norm_num : (0:ℝ)<2).trans_le (le_max_right ..)
  have hε : 0 < min 1 (δ/(M+1)) := lt_min zero_lt_one (by positivity)
  obtain ⟨s,Φ,hs,hse,Φdisk,Φfixed⟩ := m.shrink_of_displacement
    Submission.Obl.Piccirillo__inscribedPolygonRoundings.ambient_displacement hε
  have hs1 : s < 1 := hse.trans_le (min_le_left ..)
  have small : s * (M+1) < δ := (lt_div_iff₀ (by positivity)).mp (hse.trans_le (min_le_right ..))
  let J : Bool → Knot := fun i => map_knot A m.center s⁻¹ (inv_ne_zero hs.ne') (if i then Jg else Jb)
  have local_form (x : R3) (hx : ‖x‖ ≤ M) :
      (x ∈ range (J false).curve ↔ x = x 2 • vertical) ∧ x ∉ range (J true).curve := by
    have hn : s • x ∈ ball (0 : R3) δ := by
      rw [Metric.mem_ball,dist_zero_right,norm_smul,Real.norm_of_nonneg hs.le]
      exact (mul_le_mul_of_nonneg_left hx hs.le).trans_lt (by linarith)
    obtain ⟨hu,hb,hg⟩ := hball hn
    have images (K : Knot) := mem_map_knot A m.center hs K x
    change (_ ∈ range (map_knot A m.center _ _ Jb).curve ↔ _) ∧ _ ∉ range (map_knot A m.center _ _ Jg).curve
    rw [images Jb,images Jg, ← Sb,← Sg,mem_image_of_fixed S (Sfix 1) hu,mem_image_of_fixed S (Sfix 1) hu]
    exact ⟨hb.trans (axis_smul x hs.ne'),hg⟩
  let N := compIsotopy (rescaleSpace s⁻¹ (inv_pos.mpr hs)) (compIsotopy F (translateSpace (-m.center)))
  have Nend (x : R3) : N.H 1 x = s⁻¹ • A (x-m.center) := by
    change (rescaleSpace s⁻¹ (inv_pos.mpr hs)).H 1 (F.H 1 (x + (1 : ℝ) • -m.center)) = _
    rw [rescale_end,ef,one_smul,sub_eq_add_neg]
  let P := compIsotopy N (compIsotopy S Φ)
  have Pred : P.H 1 '' loopImage r = H.H 1 '' redCircle := by
    rw [red]
    apply image_congr
    intro x hx
    have hD := rim_in_disk m hx
    have hm : AffineMap.homothety m.center s x ∈ convexHull ℝ ({m.a,m.b,m.c} : Set R3) := by
      rw [AffineMap.homothety_eq_lineMap]
      exact (convex_convexHull ..).mapsTo_lineMap (center_in_disk m) hD ⟨hs.le,hs1.le⟩
    change N.H 1 (S.H 1 (Φ.H 1 x)) = _
    rw [Φdisk hD,show S.H 1 (AffineMap.homothety m.center s x) = _ from Sfix 1 (Du hm)]
    simp [Nend,AffineMap.homothety_apply,map_smul,smul_smul,hs.ne']
  have Pcolor (i) : P.H 1 '' loopImage (colored ⟨r,b,g⟩ i) = range (J i).curve := by
    have f : EqOn (Φ.H 1) id (loopImage (colored ⟨r,b,g⟩ i)) := by
      cases i
      · exact (Φfixed 1).mono subset_union_left
      · exact (Φfixed 1).mono subset_union_right
    change (N.H 1 ∘ (S.H 1 ∘ Φ.H 1)) '' _ = _
    rw [image_comp,image_comp,f.image_eq,image_id]
    cases i
    · rw [show loopImage (colored ⟨r,b,g⟩ false) = loopImage b from rfl,Sb,←range_comp]
      congr 1
      funext x
      exact Nend (Jb.curve x)
    · rw [show loopImage (colored ⟨r,b,g⟩ true) = loopImage g from rfl,Sg,←range_comp]
      congr 1
      funext x
      exact Nend (Jg.curve x)
  obtain ⟨Hb,Hg⟩ := on_both_ranges H (le_max_left R 2) (away 1) (rays 1) local_form
  have mark : Marks ⟨r,b,g⟩ J := by
    refine ⟨compIsotopy (invIsotopy P) H,?_,fun i => ?_⟩
    · change ((invIsotopy P).H 1 ∘ H.H 1) '' _ = _
      rw [image_comp]
      exact invIsotopy_image P Pred
    · change ((invIsotopy P).H 1 ∘ H.H 1) '' _ = _
      rw [image_comp,show H.H 1 '' range (J i).curve = range (J i).curve by cases i <;> assumption]
      exact invIsotopy_image P (Pcolor i)
  refine ⟨J,mark,⟨?_,?_,?_⟩⟩
  · rw [← Pcolor false,←Pcolor true]
    exact disjoint_image_of_injective (LeftInverse.injective (P.inv_left 1))
      (disjoint_loopImage hd.2.2.2.2.2)
  · ext x
    by_cases h : x ∈ closedBall (0 : R3) 2
    · have lh := local_form x ((mem_closedBall_zero_iff.mp h).trans (le_max_right ..))
      simp only [mem_inter_iff,h,and_true,lh.1]
      constructor
      · intro he
        refine ⟨x 2,?_⟩
        conv_rhs => rw [he]
        ext i
        fin_cases i <;> simp [vertical,BraidClosure.mkR3]
      · rintro ⟨t,rfl⟩
        ext i
        fin_cases i <;> simp [vertical,BraidClosure.mkR3]
    · simp [h]
  · exact Set.disjoint_left.mpr fun _ hx h => (local_form _ ((mem_closedBall_zero_iff.mp h).trans (le_max_right ..))).2 hx

end
end Submission.Obl.Piccirillo__axialMarkingOfPiercedTriangle
