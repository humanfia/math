import Submission.Lib.BR3CellCollision.Coarse
import Submission.Lib.BR3CellCollision.LabelCover
import Submission.Lib.BR3TwoSided.Cells

namespace Submission.Lib.BR3GlobalSlopes

open Submission.Lib.BR3TwoSided

/-!
# Global slope cover counts from original pencil populations

Adapted from: here:o161

The original pencil lower bounds and the fine slope atom cap turn small TOTAL
fine slope support into cover counts at EVERY intermediate slope precision.
The proof charges each coarse-bin witness to fine bins from its original
pencil ball, with overlap at most five. No lower bound for an arbitrary
occupied original bin or a shared pencil support is assumed.
-/

open scoped BigOperators

private theorem fine_slope_close {ρ : ℝ} (hρ : 0 < ρ) {l : Plane} {j : ℤ}
    (hj : slopeTag ρ l = j) : |l 0 - ρ * (j : ℝ)| ≤ ρ := by
  have hlo := Int.floor_le (l 0 / ρ)
  have hhi := Int.lt_floor_add_one (l 0 / ρ)
  change ⌊l 0 / ρ⌋ = j at hj
  rw [hj] at hlo hhi
  have hlo' := (le_div_iff₀ hρ).mp hlo
  have hhi' := (div_lt_iff₀ hρ).mp hhi
  apply abs_le.mpr
  constructor <;> nlinarith

/-- The total fine slope support controls occupied slope bins at every coarser
scale. Each coarse bin is paid for by an original centered pencil ball, and a
fine bin pays at most five such witnesses. -/
theorem Configuration.global_slope_cover {ρ η s d h : ℝ} {P : Finset Plane}
    {m : ℕ} {T : Plane → Finset Plane} (hC : Configuration ρ η s d P m T)
    (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (hη : 0 ≤ η) (hs : 0 ≤ s) (hs2 : s ≤ 2)
    (hL : ∀ x ∈ P, Lower ρ η s (T x)) (hρh : ρ ≤ h) (hh1 : h ≤ 1) :
    (((P.biUnion T).image (slopeTag h)).card : ℝ) * h ^ s ≤
      80 * ρ ^ (s - 2 * η) * ((P.biUnion T).image (slopeTag ρ)).card := by
  classical
  let K := (P.biUnion T).image (slopeTag h)
  let J := (P.biUnion T).image (slopeTag ρ)
  have hh : 0 < h := hρ.trans_le hρh
  have hm : 0 < (m : ℝ) := Nat.cast_pos.mpr hC.2.2.2.2.1
  have hw : ∀ k : {k // k ∈ K},
      ∃ x ∈ P, ∃ l ∈ T x, slopeTag h l = k.val := by
    intro k
    obtain ⟨l, hl, hk⟩ := Finset.mem_image.mp k.property
    obtain ⟨x, hx, hlx⟩ := Finset.mem_biUnion.mp hl
    exact ⟨x, hx, l, hlx, hk⟩
  choose x hx l hl hk using hw
  let B (k : {k // k ∈ K}) :=
    ((T (x k)).filter (fun l' => dist l' (l k) ≤ h)).image (slopeTag ρ)
  have hBJ (k : {k // k ∈ K}) : B k ⊆ J := by
    intro j hj
    obtain ⟨l', hl', rfl⟩ := Finset.mem_image.mp hj
    exact Finset.mem_image.mpr ⟨l',
      Finset.mem_biUnion.mpr ⟨x k, hx k, (Finset.mem_filter.mp hl').1⟩, rfl⟩
  let A : ℝ := 16 * ρ ^ (s - η) * m
  let M : ℝ := ρ ^ η * h ^ s * m
  have hA : 0 < A := by dsimp [A]; positivity
  have hBcount (k : {k // k ∈ K}) : M ≤ A * (B k).card := by
    have hlow := hL (x k) (hx k) (l k) (hl k) h hρh hh1
    rw [(hC.2.2.2.2.2 (x k) (hx k)).1] at hlow
    apply hlow.trans
    have hc := Submission.Lib.BR3CellCollision.Cover.image_card_le_of_fibers
      ((T (x k)).filter (fun l' => dist l' (l k) ≤ h)) id (slopeTag ρ)
      (K := A) (by
        intro j
        apply (show (((((T (x k)).filter (fun l' => dist l' (l k) ≤ h)).filter
              (fun l' => slopeTag ρ l' = j)).image id).card : ℝ) ≤
            (((T (x k)).filter (fun l' => slopeTag ρ l' = j)).card : ℝ) from ?_).trans
          (Submission.Lib.BR3TwoSided.Configuration.slope_row_atom
            hC hρ hρ1 hη hs hs2 (hx k) j)
        simp only [Finset.image_id]
        exact_mod_cast Finset.card_le_card (by
          intro l' hl'
          obtain ⟨hl'T, hj⟩ := Finset.mem_filter.mp hl'
          exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hl'T).1, hj⟩))
    simpa only [Finset.image_id, B] using hc
  have hoverlap (j : ℤ) :
      ((K.attach.filter (fun k => j ∈ B k)).card : ℝ) ≤ 5 := by
    let F := K.attach.filter (fun k => j ∈ B k)
    let q : ℤ := ⌊(ρ * (j : ℝ)) / h⌋
    have hsub : F.image Subtype.val ⊆ Finset.Icc (q - 2) (q + 2) := by
      intro k hkin
      obtain ⟨k', hk', rfl⟩ := Finset.mem_image.mp hkin
      obtain ⟨l', hl', hj⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hk').2
      have hdist := (Finset.mem_filter.mp hl').2
      have hnear := Submission.Lib.BR3TwoSided.Cells.floor_div_close hh
        ((Submission.Lib.BR3TwoSided.Cells.abs_coord0_le_dist (l k') l').trans
          (by simpa only [dist_comm] using hdist))
      have hfine := Submission.Lib.BR3TwoSided.Cells.floor_div_close hh
        ((fine_slope_close hρ hj).trans hρh)
      have htag := hk k'
      change ⌊(l k') 0 / h⌋ = k'.val at htag
      simp only [Finset.mem_Icc]
      dsimp [q] at *
      omega
    have hc := Finset.card_le_card hsub
    have hinj : Set.InjOn (fun k : {k // k ∈ K} => k.val) F := by
      intro k _ k' _ heq
      exact Subtype.ext heq
    rw [Finset.card_image_of_injOn hinj, Int.card_Icc] at hc
    have hi : (q + 2 + 1 - (q - 2)).toNat = 5 := by omega
    rw [hi] at hc
    exact_mod_cast hc
  have hdouble := Finset.card_nsmul_le_card_nsmul
    (r := fun (k : {k // k ∈ K}) (j : ℤ) => j ∈ B k)
    (s := K.attach) (t := J) (m := M / A) (n := (5 : ℝ)) (by
      intro k _
      have heq : J.filter (fun j => j ∈ B k) = B k := by
        ext j
        simp only [Finset.mem_filter]
        exact ⟨fun hj => hj.2, fun hj => ⟨hBJ k hj, hj⟩⟩
      change M / A ≤ ((J.filter (fun j => j ∈ B k)).card : ℝ)
      rw [heq]
      apply (div_le_iff₀ hA).mpr
      simpa only [mul_comm] using hBcount k) (by
      intro j _
      exact hoverlap j)
  have hdouble' : (K.card : ℝ) * (M / A) ≤ J.card * 5 := by
    simpa only [nsmul_eq_mul, Finset.card_attach] using hdouble
  have hmul := mul_le_mul_of_nonneg_right hdouble' hA.le
  have heq : (K.card : ℝ) * (M / A) * A = K.card * M := by
    field_simp
  rw [heq] at hmul
  have hpow : ρ ^ (s - 2 * η) * ρ ^ η = ρ ^ (s - η) := by
    rw [← Real.rpow_add hρ]
    congr 1
    ring
  apply (mul_le_mul_iff_right₀ (mul_pos (Real.rpow_pos_of_pos hρ η) hm)).mp
  calc
    _ = (K.card : ℝ) * M := by dsimp [M]; ring
    _ ≤ (J.card * 5) * A := hmul
    _ = (80 * ρ ^ (s - 2 * η) * J.card) * (ρ ^ η * m) := by
      dsimp [A]
      calc
        _ = 80 * J.card * ρ ^ (s - η) * m := by ring
        _ = 80 * J.card * (ρ ^ (s - 2 * η) * ρ ^ η) * m := by rw [hpow]
        _ = _ := by ring
    _ = _ := by dsimp [J]; ring

/-- Small total support at the fine precision supplies the global cover counts
at all intermediate precisions required in a dimension-thinning argument. -/
theorem Configuration.global_slope_cover_of_fine_support
    {ρ η s d h ξ : ℝ} {P : Finset Plane} {m : ℕ} {T : Plane → Finset Plane}
    (hC : Configuration ρ η s d P m T)
    (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (hη : 0 ≤ η) (hs : 0 ≤ s) (hs2 : s ≤ 2)
    (hL : ∀ x ∈ P, Lower ρ η s (T x)) (hρh : ρ ≤ h) (hh1 : h ≤ 1)
    (hN : (((P.biUnion T).image (slopeTag ρ)).card : ℝ) ≤ ρ ^ (-s - ξ)) :
    (((P.biUnion T).image (slopeTag h)).card : ℝ) * h ^ s ≤
      80 * ρ ^ (-2 * η - ξ) := by
  calc
    _ ≤ 80 * ρ ^ (s - 2 * η) *
        ((P.biUnion T).image (slopeTag ρ)).card :=
      Configuration.global_slope_cover hC hρ hρ1 hη hs hs2 hL hρh hh1
    _ ≤ 80 * ρ ^ (s - 2 * η) * ρ ^ (-s - ξ) := by gcongr
    _ = _ := by
      rw [mul_assoc, ← Real.rpow_add hρ]
      congr 2
      ring

end Submission.Lib.BR3GlobalSlopes
