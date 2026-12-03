import Submission.Obl.br3_rw_degree_controlled_collision_localization.ZoomFinish
import Submission.Obl.br3_rw_degree_controlled_collision_localization.ClassUpper
import Submission.Obl.br3_rw_degree_controlled_collision_localization.PointCounts
import Submission.Obl.br3_rw_degree_controlled_collision_localization.SlopeAtoms
import Submission.Obl.br3_rw_degree_controlled_collision_localization.Thinning
import Submission.Obl.br3_rw_degree_controlled_collision_localization.CoverRegularization
import Submission.Obl.br3_rw_degree_controlled_collision_localization.TagSupport
import Submission.Obl.br3_rw_degree_controlled_collision_localization.BoundsTransfer
import Submission.Obl.br3_rw_degree_controlled_collision_localization.ScaleInterface

set_option autoImplicit false
set_option maxHeartbeats 3000000

namespace Submission.Obl.br3_rw_degree_controlled_collision_localization

open Submission.Lib.BR3TwoSided (Upper Lower cells)
open scoped BigOperators

/-- Build actual zoomed points and canonical line representatives in one
selected original cell. -/
theorem prepare_cell {s d ε ρ η a h Γ : ℝ} {P : Finset Plane} {m : ℕ}
    {T : Plane → Finset Plane} {i : Fin 2 → ℤ}
    (hs : 0 < s) (hs1 : s ≤ 1) (hd : 0 < d) (hd2 : d ≤ 2) (hε : 0 < ε)
    (hρ : 0 < ρ) (ha : 0 < a) (hah : a ≤ h) (hh : 0 < h) (hh4 : h ≤ 1 / 4)
    (hscale : ρ = a * h) (hη : 0 ≤ η) (hb : ZoomBounds ρ η h s ε)
    (hC : ExactConfiguration ρ η s d P m T) (hLP : LowerPopulation ρ η d P)
    (hLT : ∀ x ∈ P, LowerPopulation ρ η s (T x))
    (hpop : h ^ ε * a ^ d * P.card ≤
      ((P.filter (fun x => pointTag a x = i)).card : ℝ))
    (hcollision : h ^ (s + ε) ≤
      incidenceCollision (P.filter (fun x => pointTag a x = i)) m T (slopeTag h))
    (hunion : (((P.filter (fun x => pointTag a x = i)).biUnion T).card : ℝ) ≤ Γ * m) :
    ∃ P₀ V, ZoomSystem h ε s d Γ P₀ V := by
  classical
  let Q := P.filter (fun x => pointTag a x = i)
  let L := Q.biUnion T
  let w := ρ / (8 * a)
  let tag := klass a w i
  let rep := zoomRep L a w i
  let F : Plane → Plane := fun l => rep (tag l)
  have hh1 : h ≤ 1 := by linarith
  have ha4 : a ≤ 1 / 4 := hah.trans hh4
  have ha1 : a ≤ 1 := by linarith
  have hρ1 : ρ ≤ 1 := by rw [hscale]; nlinarith
  have hρh : ρ ≤ h := by rw [hscale]; nlinarith
  have hρa : ρ ≤ a := by rw [hscale]; nlinarith
  have hquot : ρ / a = h := by rw [hscale]; field_simp
  have hδ : ρ / (2 * a) = h / 2 := by rw [hscale]; field_simp
  have hw : 0 < w := by dsimp [w]; positivity
  have hwδ : 5 * w ≥ h / 2 := by
    have he : w = h / 8 := by dsimp [w]; rw [hscale]; field_simp
    rw [he]
    linarith
  have hQP : Q ⊆ P := Finset.filter_subset _ _
  have hPpos : 0 < (P.card : ℝ) := Nat.cast_pos.mpr hC.1.card_pos
  have hQpos : 0 < (Q.card : ℝ) :=
    (show 0 < h ^ ε * a ^ d * (P.card : ℝ) by positivity).trans_le hpop
  have hQ : Q.Nonempty := Finset.card_pos.mp (Nat.cast_pos.mp hQpos)
  have hm : 0 < (m : ℝ) := Nat.cast_pos.mpr hC.2.2.2.2.1
  have hcell (x : Plane) (hx : x ∈ Q) : pointTag a x = i := (Finset.mem_filter.mp hx).2
  let J₀ := L.image (slopeTag h)
  have hcut : h ^ (s + 2 * ε) +
      2 * (4 * ρ ^ (-η) * h ^ s) * h ^ (4 * ε) ≤
      ∑ k ∈ J₀, (incidenceAtom Q m T (slopeTag h) k) ^ 2 := by
    apply le_trans ?_ hcollision
    have he : h ^ s * h ^ (4 * ε) = h ^ (s + 4 * ε) :=
      (Real.rpow_add hh _ _).symm
    simpa only [incidenceCollision, J₀, L, Q] using
      (show h ^ (s + 2 * ε) + 2 * (4 * ρ ^ (-η) * h ^ s) * h ^ (4 * ε) ≤
        h ^ (s + ε) by
        calc
          _ = h ^ (s + 2 * ε) + 8 * ρ ^ (-η) * h ^ (s + 4 * ε) := by rw [← he]; ring
          _ ≤ _ := hb.collision)
  obtain ⟨Q₁, U, J, hQ₁Q, hQ₁, hQ₁ret, hU, hJJ₀, hJcard, hJtags⟩ :=
    Submission.Lib.BR3TwoSided.retain_heavy_tags Q m T (slopeTag h) J₀ hQ hC.2.2.2.2.1
      (fun x hx => (hC.2.2.2.2.2 x (hQP hx)).1)
      (fun x hx l hl => Finset.mem_image_of_mem _ (Finset.mem_biUnion.mpr ⟨x, hx, hl⟩))
      (by positivity : 0 < 4 * ρ ^ (-η) * h ^ s)
      (Real.rpow_nonneg hh.le _) (Real.rpow_pos_of_pos hh _)
      (fun k _ => slopeAtom_le hC hρ hρ1 hη hs.le hs1 hρh hQP hQ k) hcut
  obtain ⟨Q₂, hQ₂Q₁, hQ₂sep, hQ₂ret⟩ := exists_double_separated_subset hρ Q₁
    (fun x hx y hy hxy => hC.2.2.1 x (hQP (hQ₁Q hx)) y (hQP (hQ₁Q hy)) hxy)
  have hQ₂Q := hQ₂Q₁.trans hQ₁Q
  have hQ₂P := hQ₂Q.trans hQP
  have hQ₂ : Q₂.Nonempty := by
    apply Finset.card_pos.mp
    by_contra hn
    have hz : Q₂.card = 0 := by omega
    rw [hz, Nat.cast_zero, mul_zero] at hQ₂ret
    have hp : 0 < (Q₁.card : ℝ) := Nat.cast_pos.mpr hQ₁.card_pos
    linarith
  have hQ₂ret' : h ^ (5 * ε) * Q.card ≤ (Q₂.card : ℝ) := by
    have hp := mul_le_mul_of_nonneg_left hQ₁ret (Real.rpow_nonneg hh.le ε)
    have ht := mul_le_mul_of_nonneg_left hQ₂ret (Real.rpow_nonneg hh.le ε)
    have hc := mul_le_mul_of_nonneg_right hb.points (Nat.cast_nonneg Q₂.card : (0 : ℝ) ≤ _)
    have he : h ^ ε * h ^ (4 * ε) = h ^ (5 * ε) := by
      rw [← Real.rpow_add hh]
      congr 1
      ring
    nlinarith only [hp, ht, hc, he]
  have hQ₂pop : h ^ (6 * ε) * a ^ d * P.card ≤ (Q₂.card : ℝ) := by
    calc
      _ = h ^ (5 * ε) * (h ^ ε * a ^ d * P.card) := by
        rw [← mul_assoc, ← mul_assoc, ← Real.rpow_add hh]
        congr 2
        ring
      _ ≤ h ^ (5 * ε) * Q.card := mul_le_mul_of_nonneg_left hpop (by positivity)
      _ ≤ _ := hQ₂ret'
  have hTL (x : Plane) (hx : x ∈ Q₂) : T x ⊆ L := by
    intro l hl
    exact Finset.mem_biUnion.mpr ⟨x, hQ₂Q hx, hl⟩
  let M : ℝ := h ^ (s + 10 * ε) * m
  let N : ℝ := 50000 * ρ ^ (-η) * h ^ (-s)
  let A : ℝ := 4 * ρ ^ (-η) * h ^ s * m
  let R : ℝ := h ^ (4 * ε) * m
  have hrep (x : Plane) (hx : x ∈ Q₂) : ∃ B : Finset (ℤ × ℤ),
      B ⊆ (T x).image tag ∧
      (∀ c ∈ B, M ≤ (((T x).filter (fun l => tag l = c)).card : ℝ) ∧
        ∃ l ∈ U x, tag l = c) ∧
      R / 72 ≤ A * (B.image rep).card ∧
      (∀ l ∈ B.image rep, ∀ l' ∈ B.image rep, l ≠ l' → 5 * w ≤ dist l l') := by
    have hxP := hQ₂P hx
    have hc := hC.2.2.2.2.2 x hxP
    have hT : (T x).Nonempty := Finset.card_pos.mp (by rw [hc.1]; exact hC.2.2.2.2.1)
    have hcount := pencil_class_count hρ ha (by simpa only [hquot] using hρh)
      (by simpa only [hquot] using hh1)
      (hcell x (hQ₂Q hx)) hT (hLT x hxP) hc.2.2.2.2
    rw [hquot] at hcount
    change (((T x).image tag).card : ℝ) * (ρ ^ η * h ^ s) ≤ 50000 at hcount
    have hlabels : (((T x).image tag).card : ℝ) ≤ N := by
      have he : (((T x).image tag).card : ℝ) * h ^ s * ρ ^ η ≤ 50000 := by
        nlinarith only [hcount]
      have ht := cancel_rpow_bound hh (cancel_rpow_bound hρ he)
      dsimp [N]
      nlinarith only [ht]
    have hmass : ∀ c : ℤ × ℤ,
        (((T x).filter (fun l => tag l = c)).card : ℝ) ≤ A := by
      intro c
      have hc' := pencil_class_mass_upper (i := i) hρ hρ1 ha ha1 hs.le hs1 hη
        (hC.2.1 x hxP).1 hc.2.2.2.1 hc.2.2.2.2 c
      simpa only [hquot, hc.1, tag, w] using hc'
    have hsmall : M * N ≤ R / 2 := by
      have he : h ^ (s + 10 * ε) * h ^ (-s) = h ^ (10 * ε) := by
        rw [← Real.rpow_add hh]
        congr 1
        ring
      calc
        _ = (50000 * ρ ^ (-η) * h ^ (10 * ε)) * m := by dsimp [M, N]; rw [← he]; ring
        _ ≤ (h ^ (4 * ε) / 2) * m := mul_le_mul_of_nonneg_right hb.light hm.le
        _ = _ := by dsimp [R]; ring
    exact exists_heavy_separated_labels hw (hTL x hx)
      (hU x (hQ₂Q₁ hx)).1 (by dsimp [M]; positivity) (by dsimp [N]; positivity)
      (by dsimp [A]; positivity) hlabels hmass (hU x (hQ₂Q₁ hx)).2 hsmall
  let B : Plane → Finset (ℤ × ℤ) := fun x => if hx : x ∈ Q₂ then (hrep x hx).choose else ∅
  have hB (x : Plane) (hx : x ∈ Q₂) := by
    have he : B x = (hrep x hx).choose := by simp only [B, dite_eq_left hx]
    exact he.symm ▸ (hrep x hx).choose_spec
  let P₀ := Q₂.image (pointZoom a i)
  let V : Plane → Finset Plane := fun y => (B (pointUnzoom a i y)).image rep
  have hV (x : Plane) (hx : x ∈ Q₂) : V (pointZoom a i x) = (B x).image rep := by
    simp only [V, pointUnzoom_pointZoom ha]
  have hBsub (x : Plane) (hx : x ∈ Q₂) : B x ⊆ L.image tag :=
    (hB x hx).1.trans (Finset.image_subset_image (hTL x hx))
  have hrowmin (x : Plane) (hx : x ∈ Q₂) :
      h ^ (-s + 7 * ε) ≤ (((B x).image rep).card : ℝ) := by
    have hr := (hB x hx).2.2.1
    have hr' : h ^ (4 * ε) ≤
        (288 * ρ ^ (-η) * h ^ s) * ((B x).image rep).card := by
      apply (mul_le_mul_iff_right₀ hm).mp
      have ht := (div_le_iff₀ (by norm_num : (0 : ℝ) < 72)).mp hr
      dsimp [R, A] at ht
      nlinarith only [ht]
    have he : (288 * ρ ^ (-η) * h ^ s) * h ^ (-s + 7 * ε) =
        (288 * ρ ^ (-η) * h ^ (3 * ε)) * h ^ (4 * ε) := by
      have he₁ : h ^ s * h ^ (-s + 7 * ε) = h ^ (7 * ε) := by
        rw [← Real.rpow_add hh]
        congr 1
        ring
      have he₂ : h ^ (3 * ε) * h ^ (4 * ε) = h ^ (7 * ε) := by
        rw [← Real.rpow_add hh]
        congr 1
        ring
      calc
        _ = (288 * ρ ^ (-η)) * (h ^ s * h ^ (-s + 7 * ε)) := by ring
        _ = (288 * ρ ^ (-η)) * h ^ (7 * ε) := by rw [he₁]
        _ = _ := by rw [← he₂]; ring
    apply (mul_le_mul_iff_right₀ (by positivity : 0 < 288 * ρ ^ (-η) * h ^ s)).mp
    calc
      _ = (288 * ρ ^ (-η) * h ^ (3 * ε)) * h ^ (4 * ε) := he
      _ ≤ h ^ (4 * ε) := mul_le_of_le_one_left (Real.rpow_nonneg hh.le _) hb.row
      _ ≤ _ := hr'
  -- The remaining fields transfer the checked geometric and counting bounds.
  refine ⟨P₀, V, ?_⟩
  refine ⟨hQ₂.image _, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro y hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
    have hsupp := pointZoom_support ha (hcell x (hQ₂Q hx))
    constructor <;> rw [abs_of_nonneg (by linarith [hsupp.1.1, hsupp.2.1])]
    · linarith [hsupp.1.2]
    · linarith [hsupp.2.2]
  · intro y hy y' hy' hyy'
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨x', hx', rfl⟩ := Finset.mem_image.mp hy'
    have hxx' : x ≠ x' := fun he => hyy' (congrArg (pointZoom a i) he)
    have hsep := hQ₂sep x hx x' hx' hxx'
    have hd' := pointZoom_dist_lower ha i x x'
    have hδ' : h / 2 = (2 * ρ) / (4 * a) := by rw [hscale]; field_simp; ring
    rw [hδ']
    exact (div_le_div_of_nonneg_right hsep (by positivity : 0 ≤ 4 * a)).trans hd'
  · let C : ℝ := ρ ^ (-η) * h ^ (-6 * ε)
    have hC1 : 1 ≤ C := by
      apply one_le_mul_of_one_le_of_one_le
      · exact Real.one_le_rpow_of_pos_of_le_one_of_nonpos hρ hρ1 (by linarith)
      · exact Real.one_le_rpow_of_pos_of_le_one_of_nonpos hh hh1 (by linarith)
    have hbudget : ρ ^ (-η) ≤ C * h ^ (6 * ε) := by
      dsimp [C]
      rw [mul_assoc, ← Real.rpow_add hh, show -6 * ε + 6 * ε = 0 by ring,
        Real.rpow_zero, mul_one]
    have hupper := pointZoom_upper hρ ha ha1 hd.le hC1 i hC.2.2.2.1 hQ₂P hQ₂pop hbudget
    rw [hδ] at hupper
    intro z r hδr hr1
    have ht := hupper z r hδr hr1
    have hfour : (4 : ℝ) ^ d ≤ 16 := by
      have ht := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 4) hd2
      norm_num at ht
      exact ht
    have hc : C * (4 : ℝ) ^ d ≤ (h / 2) ^ (-20 * ε) := by
      calc
        _ ≤ C * 16 := mul_le_mul_of_nonneg_left hfour (by dsimp [C]; positivity)
        _ = 16 * ρ ^ (-η) * h ^ (-6 * ε) := by dsimp [C]; ring
        _ ≤ _ := hb.point_upper
    have hr : 0 < r := (by positivity : 0 < h / 2).trans_le hδr
    have hg := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hc (Real.rpow_nonneg hr.le d))
      (Nat.cast_nonneg (Q₂.image (pointZoom a i)).card : (0 : ℝ) ≤ _)
    simpa only [neg_mul] using ht.trans hg
  · have hp := (pointZoom_cover_counts hρ ha ha4 (by rw [hscale]; nlinarith)
      hd.le hd2 hC.1 hC.2.2.1 hC.2.2.2.1 hLP hQ₂P hQ₂
      (fun x hx => hcell x (hQ₂Q hx))).1
    rw [hδ] at hp
    exact hp.trans (mul_le_mul_of_nonneg_right hb.point_cover (by positivity))
  · intro r hδr hr1
    have hp := (pointZoom_cover_counts hρ ha ha4 (by rw [hscale]; nlinarith)
      hd.le hd2 hC.1 hC.2.2.1 hC.2.2.2.1 hLP hQ₂P hQ₂
      (fun x hx => hcell x (hQ₂Q hx))).2 r (by simpa only [hδ] using hδr) hr1
    exact hp.trans ((by gcongr; norm_num : 36 * ρ ^ (-2 * η) ≤
      100 * ρ ^ (-2 * η)).trans hb.point_cover)
  · intro y hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
    rw [hV x hx]
    have hxP := hQ₂P hx
    have hc := hC.2.2.2.2.2 x hxP
    have hT : (T x).Nonempty := Finset.card_pos.mp (by rw [hc.1]; exact hC.2.2.2.2.1)
    have hmem : (B x).image rep ⊆ (T x).image F := by
      intro l hl
      obtain ⟨c, hcB, rfl⟩ := Finset.mem_image.mp hl
      obtain ⟨l, hlT, htag⟩ := Finset.mem_image.mp ((hB x hx).1 hcB)
      exact Finset.mem_image.mpr ⟨l, hlT, by change rep (tag l) = rep c; rw [htag]⟩
    have hclose (l : Plane) (hl : l ∈ T x) : dist (F l) (lineZoom a i l) ≤ ρ / (4 * a) := by
      have ht := (zoomRep_close (a := a) (i := i) hw (hTL x hx hl)).le
      have he : 2 * w = ρ / (4 * a) := by dsimp [w]; field_simp; ring
      simpa only [he] using ht
    have hsep : ∀ l ∈ (B x).image rep, ∀ l' ∈ (B x).image rep,
        l ≠ l' → ρ / (2 * a) ≤ dist l l' := by
      intro l hl l' hl' hll'
      rw [hδ]
      exact hwδ.trans ((hB x hx).2.2.2 l hl l' hl' hll')
    have hcover := pencil_representative_cover F hρ ha (by linarith : a ≤ 1 / 2)
      (hcell x (hQ₂Q hx)) hT (hLT x hxP) hc.2.2.2.2 hclose hmem
    have hcard := pencil_representative_card F hρ ha (by linarith : a ≤ 1 / 2)
      (by simpa only [hδ] using (by linarith : h / 2 ≤ 1)) (hcell x (hQ₂Q hx)) hT
      (hLT x hxP) hc.2.2.2.2 hclose hmem hsep
    rw [hδ] at hcard
    have hcard' : (((B x).image rep).card : ℝ) ≤
        (608400 * ρ ^ (-η)) * (h / 2) ^ (-s) :=
      cancel_rpow_bound (p := s) (by positivity : 0 < h / 2)
        (cancel_rpow_bound (p := η) hρ (by nlinarith only [hcard]))
    refine ⟨Finset.card_pos.mp (Nat.cast_pos.mp
      ((Real.rpow_pos_of_pos hh _).trans_le (hrowmin x hx))), ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro l hl
      obtain ⟨c, hcB, rfl⟩ := Finset.mem_image.mp hl
      have hr := sourceRep_spec (hBsub x hx hcB)
      obtain ⟨x', hx'Q, hrT⟩ := Finset.mem_biUnion.mp hr.1
      exact lineZoom_support ha hρa (hcell x' hx'Q)
        ((hC.2.2.2.2.2 x' (hQP hx'Q)).2.1 _ hrT).1
        ((hC.2.2.2.2.2 x' (hQP hx'Q)).2.2.2.2 _ hrT)
    · intro l hl l' hl' hll'
      simpa only [hδ] using hsep l hl l' hl' hll'
    · intro z r hδr hr1
      have hr : 0 < r := (by positivity : 0 < h / 2).trans_le hδr
      have ht := pencil_rep_ball_count hρ hρ1 ha (by linarith : a ≤ 1 / 2)
        hs.le hs1 hη (by dsimp [M]; positivity) (hC.2.1 x hxP).1 hc.2.2.2.1
        hc.2.2.2.2 (hTL x hx) (hB x hx).1 (fun c hc => ((hB x hx).2.1 c hc).1)
        z r (by simpa only [hδ] using hδr) hr1
      change M * ((((B x).image rep).filter (fun l => dist l z ≤ r)).card : ℝ) ≤
        32 * ρ ^ (-η) * r ^ s * (T x).card at ht
      rw [hc.1] at ht
      have hcount : h ^ (s + 10 * ε) *
          (((B x).image rep).filter (fun l => dist l z ≤ r)).card ≤
            32 * ρ ^ (-η) * r ^ s := by
        apply (mul_le_mul_iff_right₀ hm).mp
        calc
          (m : ℝ) * (h ^ (s + 10 * ε) *
              (((B x).image rep).filter (fun l => dist l z ≤ r)).card) =
              M * (((B x).image rep).filter (fun l => dist l z ≤ r)).card := by dsimp [M]; ring
          _ ≤ 32 * ρ ^ (-η) * r ^ s * m := ht
          _ = (m : ℝ) * (32 * ρ ^ (-η) * r ^ s) := by ring
      have he : h ^ (s + 10 * ε) *
          (32 * ρ ^ (-η) * h ^ (-17 * ε) * r ^ s * h ^ (-s + 7 * ε)) =
            32 * ρ ^ (-η) * r ^ s := by
        have he' : h ^ (s + 10 * ε) * h ^ (-17 * ε) * h ^ (-s + 7 * ε) = 1 := by
          rw [← Real.rpow_add hh, ← Real.rpow_add hh]
          ring_nf
          rw [Real.rpow_zero]
        calc
          _ = 32 * ρ ^ (-η) * r ^ s *
              (h ^ (s + 10 * ε) * h ^ (-17 * ε) * h ^ (-s + 7 * ε)) := by ring
          _ = _ := by rw [he', mul_one]
      apply (mul_le_mul_iff_right₀ (Real.rpow_pos_of_pos hh (s + 10 * ε))).mp
      calc
        _ ≤ 32 * ρ ^ (-η) * r ^ s := hcount
        _ = h ^ (s + 10 * ε) *
            (32 * ρ ^ (-η) * h ^ (-17 * ε) * r ^ s * h ^ (-s + 7 * ε)) := he.symm
        _ ≤ _ := by
          have hu : 32 * ρ ^ (-η) * h ^ (-17 * ε) ≤ (h / 2) ^ (-(20 * ε)) := by
            simpa only [neg_mul] using hb.line_upper
          have hi := mul_le_mul
            (mul_le_mul_of_nonneg_right hu (Real.rpow_nonneg hr.le s))
            (hrowmin x hx) (Real.rpow_nonneg hh.le (-s + 7 * ε))
            (mul_nonneg (Real.rpow_nonneg (by positivity : 0 ≤ h / 2) _)
              (Real.rpow_nonneg hr.le s))
          exact mul_le_mul_of_nonneg_left hi (Real.rpow_nonneg hh.le (s + 10 * ε))
    · have hc' : (((B x).image rep).card : ℝ) ≤
          (608400 * ρ ^ (-η)) * (h / 2) ^ (-s) := by
        simpa only [mul_assoc] using hcard'
      exact hc'.trans (mul_le_mul_of_nonneg_right hb.line_cover (by positivity))
    · intro r hδr hr1
      have ht := hcover r (by simpa only [hδ] using hδr) hr1
      have ht' : (((((B x).image rep).image (cells r)).card : ℝ) * r ^ s) ≤
          1521 * ρ ^ (-η) := cancel_rpow_bound (p := η) hρ (by nlinarith only [ht])
      exact ht'.trans ((mul_le_mul_of_nonneg_right (by norm_num : (1521 : ℝ) ≤ 608400)
        (Real.rpow_nonneg hρ.le (-η))).trans hb.line_cover)
    · intro l hl
      obtain ⟨c, hcB, rfl⟩ := Finset.mem_image.mp hl
      obtain ⟨l, hlU, hlc⟩ := ((hB x hx).2.1 c hcB).2
      have hlT := (hU x (hQ₂Q₁ hx)).1 hlU
      have hi := zoomRep_incident hρ ha (hcell x (hQ₂Q hx)) (hTL x hx hlT)
        (hc.2.2.2.2 l hlT)
      change |pointZoom a i x 1 - rep (tag l) 0 * pointZoom a i x 0 - rep (tag l) 1| ≤ _ at hi
      rw [hδ, hlc] at hi
      exact hi
  · intro y hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
    rw [hV x hx]
    exact hrowmin x hx
  · let C := Q₂.biUnion B
    have hCL : C ⊆ L.image tag := by
      intro c hc
      obtain ⟨x, hx, hc⟩ := Finset.mem_biUnion.mp hc
      exact hBsub x hx hc
    have hfloor : ∀ c ∈ C, M ≤ ((L.filter (fun l => tag l = c)).card : ℝ) := by
      intro c hc
      obtain ⟨x, hx, hc⟩ := Finset.mem_biUnion.mp hc
      exact (((hB x hx).2.1 c hc).1).trans
        (Nat.cast_le.mpr (Finset.card_le_card (Finset.filter_subset_filter _ (hTL x hx))))
    have htarget : P₀.biUnion V ⊆ C.image rep := by
      intro l hl
      obtain ⟨y, hy, hl⟩ := Finset.mem_biUnion.mp hl
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
      rw [hV x hx] at hl
      obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hl
      exact Finset.mem_image_of_mem _ (Finset.mem_biUnion.mpr ⟨x, hx, hc⟩)
    have hcard : ((P₀.biUnion V).card : ℝ) ≤ C.card := by
      calc
        _ ≤ ((C.image rep).card : ℝ) := Nat.cast_le.mpr (Finset.card_le_card htarget)
        _ = _ := by rw [Finset.card_image_of_injOn (zoomRep_injective.mono hCL)]
    have ht := label_mass_budget L tag C hfloor
    have hbudget : M * ((P₀.biUnion V).card : ℝ) ≤ Γ * m :=
      (mul_le_mul_of_nonneg_left hcard (by dsimp [M]; positivity)).trans (ht.trans hunion)
    apply (mul_le_mul_iff_right₀ hm).mp
    calc
      (m : ℝ) * (h ^ (s + 10 * ε) * (P₀.biUnion V).card) =
          M * (P₀.biUnion V).card := by dsimp [M]; ring
      _ ≤ Γ * m := hbudget
      _ = (m : ℝ) * Γ := by ring
  · have htags : (P₀.biUnion V).image (slopeTag (h / 2)) ⊆ enlargedTags J := by
      intro k hk
      obtain ⟨l, hl, rfl⟩ := Finset.mem_image.mp hk
      obtain ⟨y, hy, hl⟩ := Finset.mem_biUnion.mp hl
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
      rw [hV x hx] at hl
      obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hl
      obtain ⟨l, hlU, hlc⟩ := ((hB x hx).2.1 c hc).2
      have hlT := (hU x (hQ₂Q₁ hx)).1 hlU
      have hJ : slopeTag h l ∈ J := hJtags (Finset.mem_image_of_mem _
        (Finset.mem_biUnion.mpr ⟨x, hQ₂Q₁ hx, hlU⟩))
      have ht := zoomRep_slope_near (i := i) hρ ha (hTL x hx hlT)
      rw [hδ, hquot] at ht
      change slopeTag h l - 1 ≤ slopeTag (h / 2) (rep (tag l)) ∧
        slopeTag (h / 2) (rep (tag l)) ≤ slopeTag h l + 1 at ht
      rw [hlc] at ht
      exact mem_enlargedTags hJ ht.1 ht.2
    have hc := (Nat.cast_le.mpr (Finset.card_le_card htags) :
      (((P₀.biUnion V).image (slopeTag (h / 2))).card : ℝ) ≤ (enlargedTags J).card)
    calc
      _ ≤ (h / 2) ^ (s + 100 * ε) * (3 * J.card) :=
        mul_le_mul_of_nonneg_left (hc.trans (enlargedTags_card J)) (by positivity)
      _ = (3 * (h / 2) ^ (s + 100 * ε)) * J.card := by ring
      _ ≤ h ^ (s + 2 * ε) * J.card := mul_le_mul_of_nonneg_right hb.support (Nat.cast_nonneg _)
      _ ≤ 1 := hJcard

/-- Selected-cell localization with explicit scalar power reserves. -/
theorem cell_witness_of_bounds {s d ε : ℝ}
    (hs : 0 < s) (hs1 : s ≤ 1) (hd : 0 < d) (hd2 : d ≤ 2) (hε : 0 < ε) :
    ∃ D : ℝ, 0 < D ∧ ∀ (ρ a h η Γ : ℝ),
      0 < ρ → 0 < a → a ≤ h → 0 < h → h < D → h ≤ 1 / 4 →
      ρ = a * h → 0 ≤ η → ZoomBounds ρ η h s ε →
      ∀ (P : Finset Plane) (m : ℕ) (T : Plane → Finset Plane) (i : Fin 2 → ℤ),
      ExactConfiguration ρ η s d P m T → LowerPopulation ρ η d P →
      (∀ x ∈ P, LowerPopulation ρ η s (T x)) →
      h ^ ε * a ^ d * P.card ≤ ((P.filter (fun x => pointTag a x = i)).card : ℝ) →
      h ^ (s + ε) ≤ incidenceCollision (P.filter (fun x => pointTag a x = i)) m T (slopeTag h) →
      (((P.filter (fun x => pointTag a x = i)).biUnion T).card : ℝ) ≤ Γ * m →
      ∃ Q m' T', ExactConfiguration (h / 2) (100 * ε) s d Q m' T' ∧
        LowerPopulation (h / 2) (100 * ε) d Q ∧
        (∀ x ∈ Q, LowerPopulation (h / 2) (100 * ε) s (T' x)) ∧
        ((Q.biUnion T').card : ℝ) ≤ h ^ (-100 * ε) * Γ * m' ∧
        (h / 2) ^ (s + 100 * ε) ≤ incidenceCollision Q m' T' (slopeTag (h / 2)) := by
  obtain ⟨D, hD, hfinish⟩ := finish_zoom_system hs.le (by linarith) hd.le hd2 hε
  refine ⟨D, hD, ?_⟩
  intro ρ a h η Γ hρ ha hah hh hhD hh4 hscale hη hb P m T i hC hLP hLT hpop hcoll hunion
  obtain ⟨P₀, V, hS⟩ := prepare_cell hs hs1 hd hd2 hε hρ ha hah hh hh4
    hscale hη hb hC hLP hLT hpop hcoll hunion
  exact hfinish h Γ hh hhD (by linarith) hb.retention P₀ V hS

end Submission.Obl.br3_rw_degree_controlled_collision_localization
