import Submission.Obl.Piccirillo__polygonalClosureOfBoundaryClass.PolygonLetter
import Submission.Obl.Piccirillo__polygonalClosureOfBoundaryClass.PageSampling
import Submission.Obl.Piccirillo__polygonalClosureOfBoundaryClass.LoopRun

namespace Submission.Obl.Piccirillo__polygonalClosureOfBoundaryClass
open Set Function Lib.DiskMeridians Lib.BraidBands RectanglePages
open scoped unitInterval
noncomputable section

private def letter (n : ℕ) (g : ℤ) : Path (standardConf n) (standardConf n) :=
  if h : 0 < g.natAbs ∧ g.natAbs < n then polygonLetter h else Path.refl _

private def loops (n : ℕ) (w : List ℤ) := w.map (letter n)

private theorem loops_length (n : ℕ) (w : List ℤ) : (loops n w).length = w.length := List.length_map _

def rawConfig (n : ℕ) (w : List ℤ) (t : ℝ) : Conf n :=
  runLoops (standardConf n) (loops n w) (w.length * frontParameter t)

theorem rawConfig_continuous (n : ℕ) (w : List ℤ) : Continuous (rawConfig n w) :=
  (runLoops_continuous _).comp (continuous_const.mul frontParameter_continuous)

theorem rawConfig_zero (n : ℕ) (w : List ℤ) : rawConfig n w 0 = standardConf n := by
  rw [rawConfig,frontParameter_zero,mul_zero,runLoops_before _ le_rfl]

theorem rawConfig_return (n : ℕ) (w : List ℤ) {t : ℝ} (ht : 1/4 ≤ t) :
    rawConfig n w t = standardConf n := by
  rw [rawConfig,frontParameter_return ht,mul_one,← loops_length n w]
  exact runLoops_after _ le_rfl

theorem rawConfig_slab {n : ℕ} {w : List ℤ} (hw : WordValid n w) (j : Fin w.length) (u : I) :
    ((rawConfig n w (cornerClock ((j.val+u.val)/w.length))).val : Set ℂ) =
      range (fun i : Fin n => boxPoint w[j] u (i.val+1)) := by
  have m : 0 < (w.length : ℝ) := by exact_mod_cast (Nat.zero_le _).trans_lt j.isLt
  have hub : (j.val : ℝ)+u.val ≤ w.length := by
    have a : (j.val : ℝ)+1 ≤ w.length := by exact_mod_cast j.isLt
    linarith [u.2.2]
  have hs : (j.val+u.val)/(w.length:ℝ) ∈ Icc (0:ℝ) 1 :=
    ⟨div_nonneg (add_nonneg (Nat.cast_nonneg _) u.2.1) m.le,(div_le_one m).mpr hub⟩
  rw [rawConfig,frontParameter_corner hs]
  let k : Fin (loops n w).length := ⟨j.val,by simpa only [loops_length] using j.isLt⟩
  rw [show (w.length:ℝ)*((j.val+u.val)/w.length) = k.val+u.val by dsimp [k]; field_simp,
    runLoops_interval]
  have hg := hw w[j] (List.getElem_mem ..)
  simp only [k,loops,List.getElem_map]
  change ((letter n w[j] u).val : Set ℂ) = _
  rw [letter,dite_eq_left hg,polygonLetter_points]

def rawLoop (n : ℕ) (w : List ℤ) : Path (standardConf n) (standardConf n) where
  toFun t := rawConfig n w t
  continuous_toFun := (rawConfig_continuous n w).comp continuous_subtype_val
  source' := rawConfig_zero n w
  target' := rawConfig_return n w (by norm_num)

theorem rawLoop_class {n : ℕ} (A : PositiveLoops n) {w : List ℤ} (hw : WordValid n w) :
    loopValue (rawLoop n w) = A.wordClass w := by
  let ps := loops n w
  let f := runLoops (standardConf n) ps
  have hf : Continuous f := runLoops_continuous _
  let a : Path (0:ℝ) (ps.length:ℝ) :=
    ⟨⟨fun t => w.length * frontParameter t,continuous_const.mul (frontParameter_continuous.comp continuous_subtype_val)⟩,
      by simp [frontParameter_zero],by simp [frontParameter_one,ps,loops_length]⟩
  have h := (SimplyConnectedSpace.paths_homotopic a (Path.segment 0 (ps.length:ℝ))).map (⟨f,hf⟩ : C(ℝ,Conf n))
  have hc := h.pathCast (runLoops_before ps le_rfl).symm (runLoops_after ps le_rfl).symm
  change (rawLoop n w).Homotopic (segmentLoop f hf 0 ps.length (runLoops_before ps le_rfl) (runLoops_after ps le_rfl)) at hc
  rw [loopValue_homotopic hc,runLoops_word]
  unfold PositiveLoops.wordClass
  dsimp only [ps,loops]
  rw [List.map_map]
  congr 1
  apply List.map_congr_left
  intro g hg
  change loopValue (letter n g) = _
  rw [letter,dite_eq_left (hw g hg),loopValue,polygonLetter_class]

private def inRectangle (n : ℕ) (z : ℂ) : Prop :=
  z.re ∈ Icc (0:ℝ) n ∧ z.im ∈ Icc (0:ℝ) 1

private theorem standard_in (n : ℕ) (z : ℂ) (hz : z ∈ ((standardConf n).val : Set ℂ)) : inRectangle n z := by
  obtain ⟨i,rfl⟩ := hz
  have hi : i.val + 1 ≤ n := i.isLt
  simp only [inRectangle,standardPoint,Complex.natCast_re,Complex.natCast_im,Set.mem_Icc]
  exact ⟨⟨Nat.cast_nonneg _,by exact_mod_cast hi⟩,by norm_num⟩

theorem boxPoint_bounds {n : ℕ} {g : ℤ} (hg : 0 < g.natAbs ∧ g.natAbs < n) (u : I) (i : Fin n) :
    (boxPoint g u (i.val+1)).re ∈ Icc (0:ℝ) n ∧ (boxPoint g u (i.val+1)).im ∈ Icc (0:ℝ) 1 := by
  let hn := hg.1.trans hg.2
  let a := if i.val+1 = Piccirillo__orientedPolygonsOfValidBraid.overSlot g then across u else u.val
  have ha : a ∈ Icc (0:ℝ) 1 := by
    dsimp [a]; split
    · exact ⟨le_max_left ..,max_le zero_le_one (min_le_left ..)⟩
    · exact u.2
  have bounds (i : Fin n) : ((i.val+1 : ℕ) : ℝ) ∈ Icc (0:ℝ) n :=
    ⟨Nat.cast_nonneg _,by exact_mod_cast i.isLt⟩
  constructor
  · change (1-a)*(i.val+1:ℕ)+a*(Lib.BraidLee.endPos [g] (i.val+1)) ∈ _
    rw [endPos_single hn hg]
    exact (convex_Icc (𝕜 := ℝ) 0 (n:ℝ)) (bounds i) (bounds _)
      (sub_nonneg.mpr ha.2) ha.1 (by ring)
  · change (if _ then height u else 0) ∈ _
    split
    · exact ⟨le_min zero_le_one (mul_nonneg (by norm_num) (le_min u.2.1 (sub_nonneg.mpr u.2.2))),min_le_left ..⟩
    · exact ⟨le_rfl,zero_le_one⟩

theorem rawConfig_bounds {n : ℕ} {w : List ℤ} (hw : WordValid n w) (t : ℝ) (z : ℂ)
    (hz : z ∈ ((rawConfig n w t).val : Set ℂ)) :
    z.re ∈ Icc (0:ℝ) n ∧ z.im ∈ Icc (0:ℝ) 1 := by
  suffices h : ∀ (w : List ℤ), WordValid n w → ∀ r : ℝ, ∀ z ∈ ((runLoops (standardConf n) (loops n w) r).val : Set ℂ), inRectangle n z by
    exact h w hw _ z hz
  intro v hv
  induction v with
  | nil => intro r z hz; exact standard_in n z hz
  | cons g v ih =>
    intro r z hz
    obtain ⟨hg,hv⟩ := wordValid_cons.mp hv
    change z ∈ ((if r ≤ 1 then (letter n g).extend r else runLoops _ (loops n v) (r-1)).val : Set ℂ) at hz
    split at hz
    · rw [letter,dite_eq_left hg] at hz
      change z ∈ (((polygonLetter hg) (Set.projIcc 0 1 zero_le_one r)).val : Set ℂ) at hz
      rw [polygonLetter_points] at hz
      obtain ⟨i,rfl⟩ := hz
      exact boxPoint_bounds hg _ _
    · exact ih hv _ z hz

end
end Submission.Obl.Piccirillo__polygonalClosureOfBoundaryClass
