import Submission.Obl.Piccirillo__traceOfKirbyReductions.Level

namespace Submission.Obl.Piccirillo__traceOfKirbyReductions

open Set LeanEval.KnotTheory

noncomputable section

def horizontalPoint (x y : ℝ) : ℂ × ℝ := (⟨x,y⟩,0)

def triangleRim (s t : ℝ) : Set (ℂ × ℝ) :=
  let a := horizontalPoint (-s) (-t)
  let b := horizontalPoint (1-s) (-t)
  let c := horizontalPoint (-s) (1-t)
  segment ℝ a b ∪ segment ℝ b c ∪ segment ℝ c a

def triangleGauge (s t : ℝ) (p : ℂ × ℝ) : ℝ :=
  max |p.2| (max (-p.1.re/s) (max (-p.1.im/t) ((p.1.re+p.1.im)/(1-s-t))))

theorem triangleGauge_continuous (s t : ℝ) : Continuous (triangleGauge s t) := by
  unfold triangleGauge
  fun_prop

theorem triangleGauge_hom (s t a : ℝ) (ha : 0 < a) (p : ℂ × ℝ) :
    triangleGauge s t (a • p) = a * triangleGauge s t p := by
  simp only [triangleGauge,Prod.smul_fst,Prod.smul_snd,Complex.smul_re,Complex.smul_im,
    smul_eq_mul,abs_mul,abs_of_pos ha,mul_max_of_nonneg _ _ ha.le]
  congr 2
  · ring
  · congr 1 <;> ring

theorem triangleGauge_pos {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (hst : s+t < 1)
    (p : ℂ × ℝ) (hp : p ≠ 0) : 0 < triangleGauge s t p := by
  by_contra! hn
  rw [triangleGauge,max_le_iff,max_le_iff,max_le_iff] at hn
  obtain ⟨hz,hx,hy,hxy⟩ := hn
  rw [div_le_iff₀ hs,zero_mul] at hx
  rw [div_le_iff₀ ht,zero_mul] at hy
  rw [div_le_iff₀ (show 0 < 1-s-t by linarith),zero_mul] at hxy
  exact hp (Prod.ext (Complex.ext (by simp; linarith) (by simp; linarith)) (by simpa using hz))

theorem triangleGauge_axis (s t z : ℝ) :
    triangleGauge s t (0,z) = ‖((0 : ℂ),z)‖ := by
  simp [triangleGauge,Prod.norm_def,Real.norm_eq_abs]

private theorem horizontal_segment (p : ℂ × ℝ) (a b c d : ℝ) :
    p ∈ segment ℝ (horizontalPoint a b) (horizontalPoint c d) ↔
      p.2 = 0 ∧ ∃ w ∈ Icc (0 : ℝ) 1,
        p.1.re = w*(c-a)+a ∧ p.1.im = w*(d-b)+b := by
  have formula (w : ℝ) : AffineMap.lineMap (horizontalPoint a b) (horizontalPoint c d) w =
      horizontalPoint (w*(c-a)+a) (w*(d-b)+b) := by
    rw [AffineMap.lineMap_apply_module']
    apply Prod.ext
    · apply Complex.ext <;> simp [horizontalPoint]
    · simp [horizontalPoint]
  rw [segment_eq_image_lineMap]
  constructor
  · rintro ⟨w,hw,rfl⟩
    rw [formula]
    exact ⟨rfl,w,hw,rfl,rfl⟩
  · rintro ⟨hz,w,hw,hx,hy⟩
    exact ⟨w,hw,(formula w).trans (Prod.ext (Complex.ext hx.symm hy.symm) hz.symm)⟩

private theorem planar_level {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (hst : s+t < 1)
    (x y : ℝ) :
    triangleGauge s t (horizontalPoint x y) = 1 ↔
      -s ≤ x ∧ -t ≤ y ∧ x+y ≤ 1-s-t ∧ (x ≤ -s ∨ y ≤ -t ∨ 1-s-t ≤ x+y) := by
  have hd : 0 < 1-s-t := by linarith
  change max |(0 : ℝ)| (max (-x/s) (max (-y/t) ((x+y)/(1-s-t)))) = 1 ↔ _
  rw [le_antisymm_iff]
  simp only [abs_zero,max_le_iff,le_max_iff,zero_le_one,true_and,not_le.mpr zero_lt_one,
    false_or,div_le_iff₀ hs,div_le_iff₀ ht,div_le_iff₀ hd,le_div_iff₀ hs,le_div_iff₀ ht,
    le_div_iff₀ hd,one_mul]
  grind

/-- In the horizontal plane the unit level is the boundary of the actual translated
triangle, with every side including its endpoints. -/
theorem triangleRim_eq_level {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (hst : s+t < 1) :
    triangleRim s t = {p | p.2 = 0 ∧ triangleGauge s t p = 1} := by
  ext p
  simp only [triangleRim,mem_union,horizontal_segment,mem_ofPred_eq]
  constructor
  · rintro ((⟨hz,w,⟨hw,hw'⟩,hx,hy⟩ | ⟨hz,w,⟨hw,hw'⟩,hx,hy⟩) | ⟨hz,w,⟨hw,hw'⟩,hx,hy⟩)
    all_goals
      refine ⟨hz,?_⟩
      have eq : p = horizontalPoint p.1.re p.1.im := Prod.ext (Complex.ext rfl rfl) hz
      conv_lhs => rw [eq]
      apply (planar_level hs ht hst ..).2
      refine ⟨by linarith,by linarith,by linarith,?_⟩
      first | left; linarith | right; left; linarith | right; right; linarith
  · rintro ⟨hz,hp⟩
    have eq : p = horizontalPoint p.1.re p.1.im := Prod.ext (Complex.ext rfl rfl) hz
    rw [eq] at hp
    obtain ⟨hx,hy,hxy,(ha|hb|hc)⟩ := (planar_level hs ht hst ..).1 hp
    · right
      refine ⟨hz,1-t-p.1.im,⟨by linarith,by linarith⟩,?_,?_⟩ <;> linarith
    · left; left
      refine ⟨hz,p.1.re+s,⟨by linarith,by linarith⟩,?_,?_⟩ <;> linarith
    · left; right
      refine ⟨hz,p.1.im+t,⟨by linarith,by linarith⟩,?_,?_⟩ <;> linarith

/-- A circle of Euclidean radius k in the horizontal coordinate plane. -/
def horizontalCircle (k : ℝ) : Set (ℂ × ℝ) := {p | p.2 = 0 ∧ ‖p‖ = k}

/-- Simultaneously preserve the transverse axis and straighten the entire triangle
rim at any positive scale. The motion is supported within a uniform multiple of
that scale in these coordinates. -/
theorem round_triangle (e : R3 ≃ₜ ℂ × ℝ) {s t : ℝ}
    (hs : 0 < s) (ht : 0 < t) (hst : s+t < 1) :
    ∃ M : ℝ, 1 < M ∧ ∀ k : ℝ, 0 < k → ∃ Φ : TopAmbientIsotopy,
      Φ.H 1 '' (e.symm '' ((fun x : ℂ × ℝ => k • x) '' triangleRim s t)) =
        e.symm '' horizontalCircle k ∧
      ∀ τ (x : ℂ × ℝ), M*k ≤ ‖x‖ ∨ x.1 = 0 → Φ.H τ (e.symm x) = e.symm x := by
  let G := triangleGauge s t
  have hom (a : ℝ) (ha : 0 < a) (x : ℂ × ℝ) : G (a • x) = a * G x :=
    triangleGauge_hom s t a ha x
  obtain ⟨M,hM,h⟩ := straighten_level e G (triangleGauge_continuous s t)
    (triangleGauge_pos hs ht hst) hom
  refine ⟨M,hM,?_⟩
  intro k hk
  obtain ⟨Φ,move,fixed⟩ := h k hk
  refine ⟨Φ,Set.Subset.antisymm ?_ ?_,?_⟩
  · rintro _ ⟨_,⟨_,⟨x,hx,rfl⟩,rfl⟩,rfl⟩
    rw [triangleRim_eq_level hs ht hst] at hx
    have lev : G (k • x) = k := by rw [hom k hk,show G x = 1 from hx.2,mul_one]
    have hn : k • x ≠ 0 := by
      intro he
      apply hk.ne
      simpa [he,G,triangleGauge] using lev
    rw [move _ lev]
    refine ⟨_,⟨?_,?_⟩,rfl⟩
    · simp [hx.1]
    · rw [norm_smul,Real.norm_of_nonneg (div_nonneg hk.le (norm_nonneg _)),
        div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hn)]
  · rintro _ ⟨p,⟨hz,hr⟩,rfl⟩
    have hp : p ≠ 0 := by rintro rfl; simp at hr; linarith
    have hg : 0 < G p := triangleGauge_pos hs ht hst p hp
    let x := (G p)⁻¹ • p
    have gx : G x = 1 := by
      rw [show G x = (G p)⁻¹ * G p from hom _ (inv_pos.mpr hg) p,inv_mul_cancel₀ hg.ne']
    have rim : x ∈ triangleRim s t := by
      rw [triangleRim_eq_level hs ht hst]
      exact ⟨by simp [x,hz], gx⟩
    refine ⟨e.symm (k • x),⟨_,⟨x,rim,rfl⟩,rfl⟩,?_⟩
    have lev : G (k • x) = k := by rw [hom k hk,gx,mul_one]
    rw [move _ lev]
    apply congrArg e.symm
    have nh : ‖k • x‖ = k * ((G p)⁻¹ * k) := by
      rw [norm_smul,Real.norm_of_nonneg hk.le,show x = (G p)⁻¹ • p from rfl,
        norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hg.le),hr]
    rw [nh,show x = (G p)⁻¹ • p from rfl,smul_smul,smul_smul]
    have sc : k / (k * ((G p)⁻¹ * k)) * k * (G p)⁻¹ = 1 := by
      field_simp [hk.ne',hg.ne']
    rw [sc,one_smul]
  · intro τ x hx
    apply fixed
    rcases hx with h | h
    · exact Or.inl h
    · exact Or.inr (by rcases x with ⟨a,z⟩; change a = 0 at h; subst a; exact triangleGauge_axis s t z)

end
end Submission.Obl.Piccirillo__traceOfKirbyReductions
