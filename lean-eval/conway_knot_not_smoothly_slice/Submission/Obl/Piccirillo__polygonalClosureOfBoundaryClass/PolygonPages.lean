import Submission.Lib.ClosedBraidTrace
import Submission.Obl.Piccirillo__polygonalClosureOfBoundaryClass.AngularWord
import Submission.Obl.Piccirillo__polygonalClosureOfBoundaryClass.ConfWarp

namespace Submission.Obl.Piccirillo__polygonalClosureOfBoundaryClass
open Set Function Lib.DiskMeridians Lib.BraidBands Lib.ClosedBraidTrace
open scoped unitInterval
noncomputable section

attribute [local irreducible] warp rawConfig pageRadius

private def pageSquare {n : ℕ} (w : List ℤ) (c : ℝ) (hc : 0 < c) : C(I × I,Conf n) := by
  let b : C(I × I,Conf n) := ⟨fun p => rawConfig n w p.2,
    (rawConfig_continuous n w).comp (continuous_subtype_val.comp continuous_snd)⟩
  let f (p : I × I) (z : ℂ) := warp c (pageRadius p.2) p.1 z
  have hr : Continuous (fun v : (I × I) × ℂ => pageRadius v.1.2) :=
    pageRadius_continuous.comp (continuous_subtype_val.comp (continuous_snd.comp continuous_fst))
  have hs : Continuous (fun v : (I × I) × ℂ => v.1.1.val) :=
    continuous_subtype_val.comp (continuous_fst.comp continuous_fst)
  let par (v : (I × I) × ℂ) : (ℝ × ℝ) × ℂ := ((pageRadius v.1.2,v.1.1.val),v.2)
  have cp : Continuous par := (hr.prodMk hs).prodMk continuous_snd
  have hf : Continuous f.uncurry := (warp_continuous c).comp cp
  exact mapConfigurations b f hf fun p => warp_injective hc
    (lt_of_lt_of_le (by norm_num : 0 < (7:ℝ)/5) (pageRadius_bounds p.2).1) p.1

private theorem pageSquare_points {n : ℕ} (w : List ℤ) {c : ℝ} (hc : 0 < c) (s t : I) :
    (((pageSquare (n := n) w c hc (s,t)).val) : Set ℂ) =
    warp c (pageRadius t) s '' ((rawConfig n w t).val : Set ℂ) := rfl

private theorem pageSquare_zero {n : ℕ} (w : List ℤ) {c : ℝ} (hc : 0 < c) (t : I) :
    pageSquare (n := n) w c hc (0,t) = rawLoop n w t := by
  apply Piccirillo__wordOfGeometricBraid.conf_ext
  rw [pageSquare_points]
  change warp c (pageRadius t) 0 '' ((rawConfig n w t).val : Set ℂ) = (rawConfig n w t).val
  rw [show warp c (pageRadius t) 0 = id from funext (warp_zero c _),image_id]

private theorem pageSquare_seam {n : ℕ} (w : List ℤ) {c : ℝ} (hc : 0 < c) (s : I) :
    pageSquare (n := n) w c hc (s,1) = pageSquare w c hc (s,0) := by
  apply Piccirillo__wordOfGeometricBraid.conf_ext
  rw [pageSquare_points,pageSquare_points]
  change warp c (pageRadius 1) s '' ((rawConfig n w 1).val : Set ℂ) =
    warp c (pageRadius 0) s '' ((rawConfig n w 0).val : Set ℂ)
  rw [pageRadius_one,pageRadius_zero,rawConfig_return n w (by norm_num : (1:ℝ)/4 ≤ 1),rawConfig_zero]

/-- A based representative of the word with the prescribed angles and the
actual polygonal coordinates at every point of every slab and return side. -/
theorem exists_polygon_pages {n : ℕ} (A : PositiveLoops n) (w : List ℤ) (hw : WordValid n w) :
    ∃ (c : ℝ) (K : Conf n) (tail : Path (standardConf n) K) (p : Path K K),
      0 < c ∧ InDisk p ∧ HasPolygonPages w c p ∧ A.wordClass w = loopValue ((tail.trans p).trans tail.symm) := by
  let c := 1/(4*((n:ℝ)+1))
  have hc : 0 < c := by dsimp [c]; positivity
  let F := pageSquare (n := n) w c hc
  let K := F (1,0)
  let tail : Path (standardConf n) K := ⟨⟨fun s => F (s,0), F.continuous.comp
    (continuous_id.prodMk continuous_const)⟩, (pageSquare_zero w hc 0).trans (rawLoop n w).source, rfl⟩
  let p : Path K K := ⟨⟨fun t => F (1,t),F.continuous.comp (continuous_const.prodMk continuous_id)⟩,
    rfl,pageSquare_seam w hc 1⟩
  have points (t : I) : ((p t).val : Set ℂ) = warp c (pageRadius t) 1 '' ((rawConfig n w t).val : Set ℂ) :=
    pageSquare_points w hc 1 t
  refine ⟨c,K,tail,p,hc,?_,⟨?_,?_⟩,?_⟩
  · intro t z hz
    rw [points] at hz
    obtain ⟨v,hv,rfl⟩ := hz
    obtain ⟨hx,hy⟩ := rawConfig_bounds hw _ _ hv
    obtain ⟨hr₁,hr₂⟩ := pageRadius_bounds t
    rw [warp_one]
    apply radial_disk_bound hr₁ hr₂ hy
    rw [abs_of_nonneg (mul_nonneg hc.le hx.1)]
    dsimp [c]
    have hd : 0 < 4*((n:ℝ)+1) := by positivity
    rw [one_div,inv_mul_eq_div,div_le_iff₀ hd]
    linarith [hx.2]
  · intro j u t
    dsimp only
    intro h
    let s := ((j.val:ℝ)+u.val)/w.length
    change t.val = cornerClock s at h
    have m : 0 < (w.length:ℝ) := by exact_mod_cast (Nat.zero_le _).trans_lt j.isLt
    have hi : (j.val:ℝ)+1 ≤ w.length := by exact_mod_cast j.isLt
    have hs : s ∈ Icc (0:ℝ) 1 := ⟨div_nonneg (add_nonneg (Nat.cast_nonneg _) u.2.1) m.le,
      (div_le_one m).mpr (by linarith [u.2.2])⟩
    rw [points,h,pageRadius_corner hs,rawConfig_slab hw j u,← range_comp]
    exact congrArg range (funext fun i => warp_one ..)
  · intro j hj u t h
    change t.val = (j.val:ℝ)/4 + cornerClock u at h
    have row : rawConfig n w t = standardConf n := by
      rcases hj with hj|rfl
      · apply rawConfig_return
        have a : 1 ≤ (j.val:ℝ) := by exact_mod_cast (Nat.one_le_iff_ne_zero.mpr hj)
        have b := cornerClock_strictMono.monotone u.2.1
        rw [cornerClock_zero] at b
        linarith
      · unfold rawConfig; rfl
    rw [points,row,h,pageRadius_side j u.2]
    change warp c (cornerRadius u) 1 '' range (@standardPoint n) = _
    rw [← range_comp]
    exact congrArg range (funext fun i => warp_one ..)
  · symm
    exact (loopValue_of_square (rawLoop n w) p tail F (pageSquare_zero w hc)
      (fun _ => rfl) (fun _ => rfl) (pageSquare_seam w hc)).trans (rawLoop_class A hw)

end
end Submission.Obl.Piccirillo__polygonalClosureOfBoundaryClass
