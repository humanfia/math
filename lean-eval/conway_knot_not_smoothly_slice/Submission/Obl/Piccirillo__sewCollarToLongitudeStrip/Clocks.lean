import Submission.Obl.Piccirillo__sewCollarToLongitudeStrip.Walks

/-! A common clock for both distant rims. Its first unit interval traverses
the shared arc. The remaining three units traverse the returning arc. -/
namespace Submission.Obl.Piccirillo__sewCollarToLongitudeStrip
open Set AffineMap Submission.Lib.KirbyBands Submission.Lib.KirbySplice
noncomputable section

def rimClock (x y : Point) (a b : Loop) (t : ℚ) : Point :=
  if t ≤ 1 then walk x y a (duration a * t) else walk y x b.reverse (duration b * ((t-1)/3))

theorem rimClock_left (x y : Point) (a b : Loop) {t : ℚ} (h : t ≤ 1) :
    rimClock x y a b t = walk x y a (duration a * t) := ite_eq_left h

theorem rimClock_right (x y : Point) (a b : Loop) {t : ℚ} (h : 1 ≤ t) :
    rimClock x y a b t = walk y x b.reverse (duration b * ((t-1)/3)) := by
  rcases h.eq_or_lt with rfl | ht
  · simp [rimClock,walk_end,walk_zero]
  · simp [rimClock,not_le.mpr ht]

theorem rimClock_zero (x y : Point) (a b : Loop) : rimClock x y a b 0 = x := by
  simp [rimClock,walk_zero]

theorem rimClock_four (x y : Point) (a b : Loop) : rimClock x y a b 4 = x := by
  rw [rimClock_right _ _ _ _ (by norm_num)]
  convert walk_end y x b.reverse using 2; norm_num [duration]

theorem rimClock_shared (x y : Point) (a b : Loop) : rimClock x y a b '' Icc 0 1 = arc x y a := by
  rw [← walk_image x y a]
  have hd := duration_pos a
  ext p
  constructor
  · rintro ⟨t,ht,rfl⟩
    exact ⟨_,⟨mul_nonneg hd.le ht.1, mul_le_of_le_one_right hd.le ht.2⟩,
      (rimClock_left x y a b ht.2).symm⟩
  · rintro ⟨t,ht,rfl⟩
    have hu : t / duration a ∈ Icc 0 1 := ⟨div_nonneg ht.1 hd.le,(div_le_one hd).mpr ht.2⟩
    exact ⟨_,hu,by rw [rimClock_left _ _ _ _ hu.2, mul_div_cancel₀ _ hd.ne']⟩

theorem rimClock_return (x y : Point) (a b : Loop) : rimClock x y a b '' Icc 1 4 = arc x y b := by
  rw [← arc_reverse x y b, ← walk_image y x b.reverse, show duration b.reverse = duration b by simp [duration]]
  have hd := duration_pos b
  ext p
  constructor
  · rintro ⟨t,ht,rfl⟩
    exact ⟨_,⟨mul_nonneg hd.le (by linarith [ht.1]),
      mul_le_of_le_one_right hd.le (by linarith [ht.2])⟩,(rimClock_right x y a b ht.1).symm⟩
  · rintro ⟨t,ht,rfl⟩
    have hu : t / duration b ∈ Icc 0 1 := ⟨div_nonneg ht.1 hd.le,(div_le_one hd).mpr ht.2⟩
    have hv : 1+3*(t/duration b) ∈ Icc 1 4 := ⟨by linarith [hu.1],by linarith [hu.2]⟩
    exact ⟨_,hv,by rw [rimClock_right _ _ _ _ hv.1]; congr 1; field_simp; ring⟩

theorem rimClock_image (x y : Point) (a b : Loop) :
    rimClock x y a b '' Icc 0 4 = locus (circuit x y a b) := by
  rw [← Icc_union_Icc_eq_Icc (zero_le_one' ℚ) (show (1:ℚ) ≤ 4 by norm_num),
    image_union,rimClock_shared,rimClock_return,locus_circuit]

def wrap (t : ℚ) := if t = 4 then 0 else t

theorem wrap_mem {t : ℚ} (ht : t ∈ Icc 0 4) : wrap t ∈ Ico 0 4 := by
  by_cases he : t = 4 <;> simp [wrap,he, ht.1,lt_of_le_of_ne ht.2] 

theorem rimClock_wrap (x y : Point) (a b : Loop) (t : ℚ) :
    rimClock x y a b (wrap t) = rimClock x y a b t := by
  by_cases h : t = 4 <;> simp [wrap,h,rimClock_four,rimClock_zero]

private def speed (a b : Loop) (t : ℚ) := if t ≤ 1 then duration a * t
  else duration a + duration b * ((t-1)/3)

private theorem speed_mono (a b : Loop) : StrictMono (speed a b) := by
  intro s t h
  have ha := duration_pos a
  have hb := duration_pos b
  unfold speed
  split <;> split
  · exact mul_lt_mul_of_pos_left h ha
  · rename_i hs ht
    exact lt_of_le_of_lt (mul_le_of_le_one_right ha.le hs) (by
      have := mul_pos hb (by linarith : 0 < (t-1)/3)
      linarith)
  · linarith
  · exact add_lt_add_right (mul_lt_mul_of_pos_left (show (s-1)/3 < (t-1)/3 by linarith) hb) _

private theorem clock_as_walk (x y : Point) (a b : Loop) (t : ℚ) :
    rimClock x y a b t = walk x x (a ++ y :: b.reverse) (speed a b t) := by
  unfold rimClock speed
  split
  · rename_i h
    exact (walk_append_left _ _ _ _ _ (mul_le_of_le_one_right (duration_pos a).le h)).symm
  · rename_i h
    rw [walk_append_right _ _ _ _ _ (by
      have := mul_nonneg (duration_pos b).le (show 0 ≤ (t-1)/3 by linarith); linarith)]
    simp

theorem rimClock_eq_wrap {x y : Point} {a b : Loop} (hs : Simple (circuit x y a b))
    {t u : ℚ} (ht : t ∈ Icc 0 4) (hu : u ∈ Icc 0 4)
    (he : rimClock x y a b t = rimClock x y a b u) : wrap t = wrap u := by
  have h₀ : speed a b 0 = 0 := by simp [speed]
  have h₄ : speed a b 4 = duration (a ++ y :: b.reverse) := by norm_num [speed,duration]; ring
  have hm {v : ℚ} (hv : v ∈ Icc 0 4) :
      speed a b (wrap v) ∈ Ico 0 (duration (a ++ y :: b.reverse)) := by
    rw [← h₀, ← h₄]
    exact ⟨(speed_mono a b).monotone (wrap_mem hv).1, (speed_mono a b) (wrap_mem hv).2⟩
  rw [← rimClock_wrap _ _ _ _ t, ← rimClock_wrap _ _ _ _ u, clock_as_walk,clock_as_walk] at he
  exact (speed_mono a b).injective (walk_loop_inj hs (hm ht) (hm hu) he)

theorem rimClock_pl {E : Type*} [AddCommGroup E] [Module ℚ E] {S : Set E} (hS : Poly S)
    (x y : Point) (a b : Loop) (T : E →ᵃ[ℚ] ℚ) : PL S (fun z => rimClock x y a b (T z)) := by
  let one := AffineMap.const ℚ E (1:ℚ)
  let L : E →ᵃ[ℚ] ℚ := duration a • T
  let R : E →ᵃ[ℚ] ℚ := (duration b / 3) • (T - one)
  apply (PL.branch T one (walk_pl hS x y a L) (walk_pl hS y x b.reverse R) ?_).congr
  · intro p _
    change (if T p ≤ 1 then _ else _) = rimClock x y a b (T p)
    split
    · exact (rimClock_left _ _ _ _ ‹_›).symm
    · rw [rimClock_right _ _ _ _ (le_of_not_ge ‹_›)]
      change walk _ _ _ (duration b / 3 * (T p - 1)) = _
      congr 1; ring
  · intro p _ he
    change T p = 1 at he
    change walk x y a (duration a * T p) = walk y x b.reverse (duration b / 3 * (T p - 1))
    simp [he,walk_zero,walk_end]

theorem locus_affine_image (p : Loop) (A : Point →ᵃ[ℚ] Point) :
    locus (p.map A) = A '' locus p := by
  have he : edges (p.map A) = (edges p).map (Prod.map A A) := by
    simp only [edges, ← List.map_rotate, List.zip_map]
  ext z
  constructor
  · rintro ⟨e,he',hz⟩
    rw [he] at he'
    obtain ⟨d,hd,rfl⟩ := List.mem_map.mp he'
    change z ∈ segment ℚ (A d.1) (A d.2) at hz
    rw [← image_segment ℚ A d.1 d.2] at hz
    obtain ⟨u,hu,rfl⟩ := hz
    exact ⟨u,⟨d,hd,hu⟩,rfl⟩
  · rintro ⟨u,⟨d,hd,hu⟩,rfl⟩
    refine ⟨_,he ▸ List.mem_map_of_mem (f := Prod.map A A) hd,?_⟩
    exact image_segment ℚ A d.1 d.2 ▸ mem_image_of_mem A hu

end
end Submission.Obl.Piccirillo__sewCollarToLongitudeStrip
