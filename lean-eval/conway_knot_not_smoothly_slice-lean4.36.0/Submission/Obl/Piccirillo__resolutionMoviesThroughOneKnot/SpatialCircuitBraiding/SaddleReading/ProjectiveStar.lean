-- Adapted from this LOT tree, o108/x0322 at 44842c1, Submission/Obl/Piccirillo__bandWordMotionOfSpatialBands/SpatialCircuitBraiding/SaddleReading/ProjectiveStar.lean.
-- Adapted from o004/x0003 ce9c957, Submission/Obl/Piccirillo__rankOneOfSliceBraid/SaddleReading/ProjectiveStar.lean.
-- From this LOT tree, o011/x0019, ProjectiveStar.lean at ae59e0d (x0085).
import Submission.Obl.Piccirillo__resolutionMoviesThroughOneKnot.SpatialCircuitBraiding.SaddleReading.SaddleGerm

namespace Submission.Obl.Piccirillo__resolutionMoviesThroughOneKnot.SpatialCircuitBraiding.SaddleReading.SaddleGerm

open Function Set LeanEval.KnotTheory LeanEval.KnotTheory.BraidClosure
open Submission.Lib.BraidSaddleMoves.SaddleBox (mk_cont mk_ext)
noncomputable section

private def clip (z : ℝ) := max (-1) (min 1 z)
private def rate (s : ℝ) := max 0 (min 1 s) / 4
private def divBy (a z : ℝ) := 1-a*clip z
private def low (a : ℝ) := 1/(1+a)
private def high (a : ℝ) := 1/(1-a)
private def undoBy (a w : ℝ) := max (low a) (min (high a) (1+a*w))

private theorem rate_mem (s : ℝ) : rate s ∈ Icc 0 (1/4:ℝ) := by
  have le : max 0 (min (1:ℝ) s) ≤ 1 := max_le zero_le_one (min_le_left ..)
  have ge : (0:ℝ) ≤ max 0 (min 1 s) := le_max_left ..
  constructor <;> dsimp [rate] <;> linarith

private theorem hm {a : ℝ} (ha : a ∈ Icc 0 (1/4:ℝ)) : 0 < 1-a := by linarith [ha.2]
private theorem hp {a : ℝ} (ha : a ∈ Icc 0 (1/4:ℝ)) : 0 < 1+a := by linarith [ha.1]
private theorem bounds {a : ℝ} (ha : a ∈ Icc 0 (1/4:ℝ)) : low a ≤ high a :=
  one_div_le_one_div_of_le (hm ha) (by linarith [ha.1])

private theorem divBy_pos {a : ℝ} (ha : a ∈ Icc 0 (1/4:ℝ)) (z : ℝ) : 0 < divBy a z := by
  have le : clip z ≤ 1 := max_le (by norm_num) (min_le_left ..)
  have prod := mul_le_of_le_one_right ha.1 le
  unfold divBy; linarith [hm ha]

private theorem undoBy_pos {a : ℝ} (ha : a ∈ Icc 0 (1/4:ℝ)) (w : ℝ) : 0 < undoBy a w :=
  (one_div_pos.mpr (hp ha)).trans_le (le_max_left _ _)

private theorem forward_low {a w : ℝ} (ha : a ∈ Icc 0 (1/4:ℝ)) (hw : w ≤ -low a) :
    undoBy a w = low a := by
  apply max_eq_left
  apply (min_le_right ..).trans
  have eq : 1+a*(-low a) = low a := by dsimp [low]; field_simp [(hp ha).ne']; ring
  rw [← eq]
  exact add_le_add_right (mul_le_mul_of_nonneg_left hw ha.1) 1

private theorem forward_high {a w : ℝ} (ha : a ∈ Icc 0 (1/4:ℝ)) (hw : high a ≤ w) :
    undoBy a w = high a := by
  have eq : 1+a*high a = high a := by dsimp [high]; field_simp [(hm ha).ne']; ring
  have le : high a ≤ 1+a*w := eq ▸ add_le_add_right (mul_le_mul_of_nonneg_left hw ha.1) 1
  simp [undoBy,min_eq_left le,max_eq_right (bounds ha)]

private theorem forward_mid {a w : ℝ} (ha : a ∈ Icc 0 (1/4:ℝ)) (hw : w ∈ Icc (-low a) (high a)) :
    undoBy a w = 1+a*w := by
  have lo : 1+a*(-low a) = low a := by dsimp [low]; field_simp [(hp ha).ne']; ring
  have hi : 1+a*high a = high a := by dsimp [high]; field_simp [(hm ha).ne']; ring
  have h₀ : low a ≤ 1+a*w := lo ▸ add_le_add_right (mul_le_mul_of_nonneg_left hw.1 ha.1) 1
  have h₁ : 1+a*w ≤ high a := hi ▸ add_le_add_right (mul_le_mul_of_nonneg_left hw.2 ha.1) 1
  simp [undoBy,min_eq_right h₁,max_eq_right h₀]

private theorem low_clip {z : ℝ} (h : z ≤ -1) : clip z = -1 := by
  rw [clip,min_eq_right (h.trans (by norm_num : (-1:ℝ) ≤ 1)),max_eq_left h]
private theorem high_clip {z : ℝ} (h : 1 ≤ z) : clip z = 1 := by simp [clip,min_eq_left h]
private theorem mid_clip {z : ℝ} (h : z ∈ Icc (-1) 1) : clip z = z := by
  simp [clip,min_eq_right h.2,max_eq_right h.1]

private theorem scale_forward {a : ℝ} (ha : a ∈ Icc 0 (1/4:ℝ)) (z : ℝ) :
    undoBy a (z/divBy a z) = (divBy a z)⁻¹ := by
  obtain h|h := le_total z (-1)
  · have d : divBy a z = 1+a := by simp [divBy,low_clip h]
    rw [forward_low ha (by rw [d]; dsimp [low]; rw [← neg_div]; exact div_le_div_of_nonneg_right h (hp ha).le),d]
    simp [low]
  obtain k|k := le_total 1 z
  · have d : divBy a z = 1-a := by simp [divBy,high_clip k]
    rw [forward_high ha (by rw [d]; exact div_le_div_of_nonneg_right k (hm ha).le),d]
    simp [high]
  have d : divBy a z = 1-a*z := by simp [divBy,mid_clip ⟨h,k⟩]
  have hd := divBy_pos ha z
  have lo : -low a ≤ z/divBy a z := by
    rw [le_div_iff₀ hd,d]
    dsimp [low]
    field_simp [(hp ha).ne',hp ha]
    nlinarith
  have hi : z/divBy a z ≤ high a := by
    rw [div_le_iff₀ hd,d]
    dsimp [high]
    field_simp [(hm ha).ne',hm ha]
    nlinarith
  rw [forward_mid ha ⟨lo,hi⟩,d]
  field_simp [d ▸ hd.ne']; ring

private theorem scale_backward {a : ℝ} (ha : a ∈ Icc 0 (1/4:ℝ)) (w : ℝ) :
    divBy a (w / undoBy a w) = (undoBy a w)⁻¹ := by
  have lp : 0 < low a := one_div_pos.mpr (hp ha)
  have up : 0 < high a := one_div_pos.mpr (hm ha)
  obtain h|h := le_total w (-low a)
  · rw [forward_low ha h]
    have hz : w / low a ≤ -1 := (div_le_iff₀ lp).mpr (by simpa using h)
    rw [divBy,low_clip hz]; simp [low]
  obtain k|k := le_total (high a) w
  · rw [forward_high ha k]
    have hz : 1 ≤ w / high a := (le_div_iff₀ up).mpr (by simpa using k)
    rw [divBy,high_clip hz]; simp [high]
  have d := forward_mid ha (show w ∈ Icc _ _ from ⟨h,k⟩)
  have dp := d ▸ undoBy_pos ha w
  have lo : -1 ≤ w / (1+a*w) := by
    rw [le_div_iff₀ dp]
    dsimp [low] at h
    rw [← neg_div,div_le_iff₀ (hp ha)] at h
    linarith
  have hi : w / (1+a*w) ≤ 1 := by
    rw [div_le_iff₀ dp]
    dsimp [high] at k
    rw [le_div_iff₀ (hm ha)] at k
    linarith
  rw [d,divBy,mid_clip ⟨lo,hi⟩]
  field_simp [dp.ne']; ring

/-- A page-preserving projectivity on the central horizontal slab. It extends
over all of space by constant dilations above and below the slab. -/
def projectiveTurn : TopAmbientIsotopy where
  H s p := (divBy (rate s) (p 2))⁻¹ • p
  Hinv s p := (undoBy (rate s) (p 2))⁻¹ • p
  continuous := by
    change Continuous (fun x : ℝ × R3 => (divBy (rate x.1) (x.2 2))⁻¹ • x.2)
    have d : Continuous (fun p : ℝ × R3 => divBy (rate p.1) (p.2 2)) := by
      unfold divBy rate clip; fun_prop
    exact (d.inv₀ (fun p => (divBy_pos (rate_mem p.1) (p.2 2)).ne')).smul continuous_snd
  continuous_inv := by
    change Continuous (fun x : ℝ × R3 => (undoBy (rate x.1) (x.2 2))⁻¹ • x.2)
    have rc : Continuous rate := by unfold rate; fun_prop
    have d : Continuous (fun p : ℝ × R3 => undoBy (rate p.1) (p.2 2)) := by
      unfold undoBy low high
      fun_prop (disch := first | exact fun p => (hm (rate_mem p.1)).ne' | exact fun p => (hp (rate_mem p.1)).ne')
    exact (d.inv₀ (fun p => (undoBy_pos (rate_mem p.1) (p.2 2)).ne')).smul continuous_snd
  inv_left s p := by
    simp only [PiLp.smul_apply,smul_eq_mul,smul_smul]
    rw [show (divBy (rate s) (p 2))⁻¹ * p 2 = p 2 / divBy (rate s) (p 2) by ring,
      scale_forward (rate_mem s),inv_inv,mul_inv_cancel₀ (divBy_pos (rate_mem s) _).ne',one_smul]
  inv_right s p := by
    simp only [PiLp.smul_apply,smul_eq_mul,smul_smul]
    rw [show (undoBy (rate s) (p 2))⁻¹ * p 2 = p 2 / undoBy (rate s) (p 2) by ring,
      scale_backward (rate_mem s),inv_inv,mul_inv_cancel₀ (undoBy_pos (rate_mem s) _).ne',one_smul]
  start := by funext x; norm_num [rate,divBy]

private theorem div_affine (p q : R3) (t : ℝ) (hpz : p 2 ∈ Icc (-1) 1)
    (hqz : q 2 ∈ Icc (-1) 1) (ht : t ∈ Icc 0 1) :
    divBy (rate 1) (AffineMap.lineMap p q t 2) =
      (1-t)*divBy (rate 1) (p 2) + t*divBy (rate 1) (q 2) := by
  have z : (AffineMap.lineMap p q t) 2 = (1-t)*p 2+t*q 2 := by
    rw [AffineMap.lineMap_apply_module]; rfl
  have inside := (convex_Icc (-1:ℝ) 1) hpz hqz (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)
  change (1-t)*p 2+t*q 2 ∈ Icc (-1:ℝ) 1 at inside
  rw [z]
  simp only [divBy,mid_clip hpz,mid_clip hqz,mid_clip inside]
  ring

theorem projective_dilation (s : ℝ) (p : R3) :
    ∃ w : ℝ, 0 < w ∧ projectiveTurn.H s p = w • p :=
  ⟨_,inv_pos.mpr (divBy_pos (rate_mem s) (p 2)),rfl⟩

theorem projective_at_one (p : R3) (h : p 2 ∈ Icc (-1) 1) :
    projectiveTurn.H 1 p = (1-p 2/4)⁻¹ • p := by
  change (1-rate 1*clip (p 2))⁻¹ • p = _
  rw [mid_clip h]; norm_num [rate]; ring_nf

/-- On the central slab lines stay straight, with a strictly increasing
change of parameter along each edge. -/
theorem projected_chord (p q : R3) (hpz : p 2 ∈ Icc (-1) 1) (hqz : q 2 ∈ Icc (-1) 1) :
    ∃ k : ℝ → ℝ, StrictMonoOn k (Icc 0 1) ∧ k '' Icc 0 1 = Icc 0 1 ∧
      ∀ t ∈ Icc 0 1, projectiveTurn.H 1 (AffineMap.lineMap p q t) =
        AffineMap.lineMap (projectiveTurn.H 1 p) (projectiveTurn.H 1 q) (k t) := by
  let a := divBy (rate 1) (p 2)
  let b := divBy (rate 1) (q 2)
  let D (t : ℝ) := (1-t)*a+t*b
  let k (t : ℝ) := t*b/D t
  have ha : 0 < a := divBy_pos (rate_mem _) _
  have hb : 0 < b := divBy_pos (rate_mem _) _
  have dp {t : ℝ} (ht : t ∈ Icc 0 1) : 0 < D t := by
    dsimp [D,a,b]; rw [← div_affine p q t hpz hqz ht]; exact divBy_pos (rate_mem _) _
  have zero : k 0 = 0 := by simp [k]
  have one : k 1 = 1 := by simp [k,D,hb.ne']
  have mono : StrictMonoOn k (Icc 0 1) := by
    intro u hu v hv huv
    apply (div_lt_div_iff₀ (dp hu) (dp hv)).mpr
    dsimp [D]
    nlinarith only [mul_pos (mul_pos ha hb) (sub_pos.mpr huv)]
  refine ⟨k,mono,?_,?_⟩
  · apply Subset.antisymm
    · rintro _ ⟨t,ht,rfl⟩
      exact ⟨zero ▸ mono.monotoneOn (by simp) ht ht.1,one ▸ mono.monotoneOn ht (by simp) ht.2⟩
    · have dc : Continuous D := by dsimp [D]; fun_prop
      have cont : ContinuousOn k (Icc 0 1) := (continuous_id.mul continuous_const).continuousOn.div
        dc.continuousOn (fun t ht => (dp ht).ne')
      simpa only [zero,one] using intermediate_value_Icc (a := (0:ℝ)) (b := 1) (by norm_num) cont
  · intro t ht
    have left : (D t)⁻¹ * (1-t) = (1-k t) * a⁻¹ := by
      dsimp only [k]; field_simp [(dp ht).ne',ha.ne']; dsimp [D]; ring
    have right : (D t)⁻¹ * t = k t * b⁻¹ := by dsimp only [k]; field_simp [(dp ht).ne',hb.ne']
    change (divBy (rate 1) _)⁻¹ • _ = AffineMap.lineMap (a⁻¹ • p) (b⁻¹ • q) _
    rw [div_affine p q t hpz hqz ht,AffineMap.lineMap_apply_module,AffineMap.lineMap_apply_module,
      smul_add,smul_smul,smul_smul,smul_smul,smul_smul]
    rw [left,right]

/-- The map on a whole slice plane. Its real and imaginary coordinates are
the horizontal x and vertical z of that page. -/
def unproject (s : ℝ) (z : ℂ) : ℂ :=
  ⟨(undoBy (rate s) z.im)⁻¹*z.re,(undoBy (rate s) z.im)⁻¹*z.im⟩

theorem unproject_cont : Continuous (uncurry unproject) := by
  let lift (z : ℂ) := mkR3 z.re 0 z.im
  have lc : Continuous lift := mk_cont Complex.continuous_re continuous_const Complex.continuous_im
  have cartc : Continuous (fun x : R3 => (⟨x 0,x 2⟩ : ℂ)) :=
    Complex.equivRealProdCLM.symm.continuous.comp (by fun_prop : Continuous (fun x : R3 => (x 0,x 2)))
  exact cartc.comp (projectiveTurn.continuous_inv.comp (continuous_fst.prodMk (lc.comp continuous_snd)))

theorem unproject_zero (z : ℂ) : unproject 0 z = z := by apply Complex.ext <;> norm_num [unproject,rate,undoBy,low,high]

theorem unproject_projective (s : ℝ) (p : R3) :
    unproject s (⟨(projectiveTurn.H s p) 0,(projectiveTurn.H s p) 2⟩ : ℂ) = (⟨p 0,p 2⟩ : ℂ) := by
  have eq := projectiveTurn.inv_left s p
  exact Complex.ext (congrArg (fun x : R3 => x 0) eq) (congrArg (fun x : R3 => x 2) eq)

theorem unproject_injective (s : ℝ) : Injective (unproject s) := by
  intro z w h
  let p := mkR3 z.re 0 z.im
  let q := mkR3 w.re 0 w.im
  have eq : projectiveTurn.Hinv s p = projectiveTurn.Hinv s q := by
    apply mk_ext
    · exact congrArg Complex.re h
    · simp [projectiveTurn,p,q,mkR3]
    · exact congrArg Complex.im h
  have inj : Injective (projectiveTurn.Hinv s) := (show LeftInverse _ _ from projectiveTurn.inv_right s).injective
  exact Complex.ext (congrArg (fun x : R3 => x 0) (inj eq)) (congrArg (fun x : R3 => x 2) (inj eq))

theorem projective_center : projectiveTurn.H 1 center = center := by simp [projectiveTurn,center,divBy,clip,mkR3]

end
end Submission.Obl.Piccirillo__resolutionMoviesThroughOneKnot.SpatialCircuitBraiding.SaddleReading.SaddleGerm
