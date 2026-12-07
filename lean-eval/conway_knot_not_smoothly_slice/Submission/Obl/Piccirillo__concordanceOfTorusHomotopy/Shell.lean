import Mathlib

/-! Compactify the exteriors of a circle family of fixed disks. The logarithm of the
radius shifts the longitude as the exterior approaches the boundary torus. -/

noncomputable section

namespace Submission.Obl.Piccirillo__concordanceOfTorusHomotopy

open Function Set

abbrev CircleTorus := Circle × Circle
abbrev Cylinder := unitInterval × CircleTorus

/-- Angular and radial coordinates of the rescaled transverse vector. -/
def direction (s : ℂ) (hs : s ≠ 0) : Circle :=
  ⟨‖s‖⁻¹ • s, mem_sphere_zero_iff_norm.mpr (by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hs)])⟩

def spiral (r : ℝ) : Circle := Circle.exp (Real.log r)

private theorem spiral_mul {r s : ℝ} (hr : 0 < r) (hs : 0 < s) :
    spiral (r*s) = spiral r * spiral s := by
  simp [spiral, Real.log_mul hr.ne' hs.ne']

private theorem spiral_inv (r : ℝ) : spiral r⁻¹ = (spiral r)⁻¹ := by
  simp [spiral]

private theorem direction_smul {q : ℝ} (hq : 0 < q) {w : ℂ} (hw : w ≠ 0) :
    direction (q • w) (smul_ne_zero hq.ne' hw) = direction w hw := by
  apply Circle.ext
  change ‖q • w‖⁻¹ • (q • w) = ‖w‖⁻¹ • w
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos hq, smul_smul]
  congr 1
  field_simp

private theorem direction_unit (u : Circle) : direction (u : ℂ) u.coe_ne_zero = u := by
  apply Circle.ext
  simp [direction]

private def readPoint (r : ℝ) (l : Circle) (w : ℂ) (hw : w ≠ 0) : ℝ × CircleTorus :=
  (r / ‖w‖, l * spiral ‖w‖, direction w hw)

private theorem readPoint_smul (r : ℝ) (l : Circle) {q : ℝ} (hq : 0 < q)
    (w : ℂ) (hw : w ≠ 0) :
    readPoint r l (q • w) (smul_ne_zero hq.ne' hw) = readPoint (r/q) (l * spiral q) w hw := by
  simp only [readPoint, direction_smul hq hw, norm_smul, Real.norm_eq_abs, abs_of_pos hq,
    spiral_mul hq (norm_pos_iff.mpr hw), mul_assoc, div_div]

private theorem readPoint_unit (r : ℝ) (p : CircleTorus) :
    readPoint r p.1 (p.2 : ℂ) p.2.coe_ne_zero = (r, p) := by
  simp [readPoint, direction_unit, spiral]

private def encode (δ r : ℝ) (p : CircleTorus) : Circle × ℂ :=
  (p.1 * spiral (r/δ), (r/δ)⁻¹ • (p.2 : ℂ))

private theorem encode_readPoint {δ : ℝ} (hδ : 0 < δ) (j : Circle) (w : ℂ) (hw : w ≠ 0) :
    let p := readPoint δ j w hw
    encode δ p.1 p.2 = (j,w) := by
  have hn := norm_pos_iff.mpr hw
  have h : (δ / ‖w‖) / δ = ‖w‖⁻¹ := by field_simp
  dsimp only [encode,readPoint]
  rw [h, spiral_inv, mul_inv_cancel_right, inv_inv]
  refine Prod.ext rfl ?_
  change ‖w‖ • (‖w‖⁻¹ • w) = w
  exact smul_inv_smul₀ hn.ne' w

private theorem readPoint_encode {δ r : ℝ} (hδ : 0 < δ) (hr : 0 < r) (p : CircleTorus) :
    let e := encode δ r p
    ∀ h : e.2 ≠ 0, readPoint δ e.1 e.2 h = (r,p) := by
  dsimp only
  intro h
  have hq := div_pos hr hδ
  rw [show readPoint δ (encode δ r p).1 (encode δ r p).2 h =
    readPoint (δ / (r/δ)⁻¹) ((p.1 * spiral (r/δ)) * spiral ((r/δ)⁻¹))
      (p.2 : ℂ) p.2.coe_ne_zero from readPoint_smul _ _ (inv_pos.mpr hq) _ _]
  rw [spiral_inv, mul_inv_cancel_right, show δ / (r/δ)⁻¹ = r by field_simp]
  exact readPoint_unit r p

private abbrev Exterior (δ : ℝ) := {w : ℂ // δ ≤ ‖w‖}

private def PositiveCylinder := {p : Cylinder // 0 < (p.1 : ℝ)}

private def exteriorCoord (δ : ℝ) (hδ : 0 < δ) :
    PositiveCylinder ≃ Circle × Exterior δ where
  toFun p :=
    let e := encode δ p.val.1 p.val.2
    (e.1, ⟨e.2, by
      have hr := p.property
      have hq := inv_pos.mpr (div_pos hr hδ)
      change δ ≤ ‖((p.val.1 : ℝ)/δ)⁻¹ • (p.val.2.2 : ℂ)‖
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hq, Circle.norm_coe, mul_one, inv_div]
      exact (le_div_iff₀ hr).mpr (mul_le_of_le_one_right hδ.le p.val.1.2.2)⟩)
  invFun e :=
    let hn := hδ.trans_le e.2.property
    let p := readPoint δ e.1 e.2 (norm_pos_iff.mp hn)
    let hr := div_pos hδ hn
    ⟨(⟨p.1, hr.le, (div_le_one hn).mpr e.2.property⟩, p.2), hr⟩
  left_inv p := by
    apply Subtype.ext
    have h := readPoint_encode hδ p.property p.val.2
      (smul_ne_zero (inv_pos.mpr (div_pos p.property hδ)).ne' p.val.2.2.coe_ne_zero)
    exact Prod.ext (Subtype.ext (congrArg Prod.fst h)) (congrArg (Prod.snd (α := ℝ)) h)
  right_inv e := by
    have h := encode_readPoint hδ e.1 e.2 (norm_pos_iff.mp (hδ.trans_le e.2.property))
    exact Prod.ext (congrArg (Prod.fst (β := ℂ)) h) (Subtype.ext (congrArg Prod.snd h))

private def outsideEquiv (δ : ℝ) (W : Circle → ℂ ≃ₜ ℂ)
    (hfix : ∀ l w, ‖w‖ ≤ δ → W l w = w) :
    (Circle × Exterior δ) ≃ (Circle × Exterior δ) :=
  let keep (e : ℂ ≃ₜ ℂ) (he : ∀ w, ‖w‖ ≤ δ → e w = w) (w : Exterior δ) :
      δ ≤ ‖e w‖ := by
    by_contra! h
    have hf := he (e w) h.le
    exact h.not_ge ((e.injective hf).symm ▸ w.property)
  let hi (l : Circle) (w : ℂ) (h : ‖w‖ ≤ δ) : (W l).symm w = w :=
    (W l).symm_apply_eq.mpr (hfix l w h).symm
  { toFun := fun ⟨l,w⟩ => (l, ⟨W l w, keep (W l) (hfix l) w⟩)
    invFun := fun ⟨l,w⟩ => (l, ⟨(W l).symm w, keep (W l).symm (hi l) w⟩)
    left_inv := fun ⟨l,w⟩ => Prod.ext rfl (Subtype.ext ((W l).symm_apply_apply _))
    right_inv := fun ⟨l,w⟩ => Prod.ext rfl (Subtype.ext ((W l).apply_symm_apply _)) }

private def splitCylinder : Cylinder ≃ CircleTorus ⊕ PositiveCylinder where
  toFun p := if hr : 0 < (p.1 : ℝ) then .inr ⟨p,hr⟩ else .inl p.2
  invFun := Sum.elim (0, ·) Subtype.val
  left_inv p := by
    dsimp only
    split_ifs with hr
    · rfl
    · exact Prod.ext (Subtype.ext (le_antisymm p.1.2.1 (le_of_not_gt hr))) rfl
  right_inv a := by
    cases a with
    | inl p => simp [Sum.elim]
    | inr p => simp [Sum.elim, p.property]; rfl

private def shellEquiv (b : CircleTorus ≃ₜ CircleTorus) {δ : ℝ} (hδ : 0 < δ)
    (W : Circle → ℂ ≃ₜ ℂ) (hfix : ∀ l w, ‖w‖ ≤ δ → W l w = w) : Cylinder ≃ Cylinder :=
  let e := exteriorCoord δ hδ
  let g := (e.trans (outsideEquiv δ W hfix)).trans e.symm
  (splitCylinder.trans (b.toEquiv.sumCongr g)).trans splitCylinder.symm

private theorem shellEquiv_zero (b : CircleTorus ≃ₜ CircleTorus) {δ : ℝ} (hδ : 0 < δ)
    (W : Circle → ℂ ≃ₜ ℂ) (hfix : ∀ l w, ‖w‖ ≤ δ → W l w = w) (p : CircleTorus) :
    shellEquiv b hδ W hfix (0,p) = (0,b p) := by
  simp only [shellEquiv, Equiv.trans_apply, splitCylinder, Equiv.coe_fn_mk,
    dite_eq_right (show ¬ 0 < ((0 : unitInterval) : ℝ) by norm_num), Equiv.sumCongr_apply]
  rfl

private def forgetDepth (p : Cylinder) : ℝ × CircleTorus := (p.1,p.2)

private theorem forgetDepth_injective : Injective forgetDepth := fun _ _ h =>
  Prod.ext (Subtype.ext (congrArg Prod.fst h)) (congrArg (Prod.snd (α := ℝ)) h)

private theorem shellEquiv_positive (b : CircleTorus ≃ₜ CircleTorus) {δ : ℝ} (hδ : 0 < δ)
    (W : Circle → ℂ ≃ₜ ℂ) (hfix : ∀ l w, ‖w‖ ≤ δ → W l w = w)
    (r : unitInterval) (p : CircleTorus) (hr : 0 < (r : ℝ))
    (hne : W (encode δ r p).1 (encode δ r p).2 ≠ 0) :
    forgetDepth (shellEquiv b hδ W hfix (r,p)) =
      readPoint δ (encode δ r p).1 (W (encode δ r p).1 (encode δ r p).2) hne := by
  simp only [shellEquiv, Equiv.trans_apply, splitCylinder, Equiv.coe_fn_mk, dite_eq_left hr,
    Equiv.sumCongr_apply]
  rfl

/-- A rescaled plane family that extends continuously and without zeros at the outer
end defines a homeomorphism of the closed cylinder. The coordinate `r` measures depth
from this outer end. -/
theorem shell_of_rescaling (b : CircleTorus ≃ₜ CircleTorus) {δ : ℝ} (hδ : 0 < δ)
    (W : Circle → ℂ ≃ₜ ℂ) (hfix : ∀ l w, ‖w‖ ≤ δ → W l w = w)
    (S : Cylinder → ℂ) (hS : Continuous S) (hne : ∀ p, S p ≠ 0)
    (hout : ∀ p : CircleTorus,
      (p.1 * spiral ‖S (0,p)‖, direction (S (0,p)) (hne _)) = b p)
    (hpos : ∀ (r : unitInterval) (p : CircleTorus), 0 < (r : ℝ) →
      S (r,p) = ((r : ℝ)/δ) • W (p.1 * spiral ((r : ℝ)/δ)) (((r : ℝ)/δ)⁻¹ • (p.2 : ℂ))) :
    ∃ e : Cylinder ≃ₜ Cylinder, (∀ p, e (0,p) = (0,b p)) ∧ ∀ p, e (1,p) = (1,p) := by
  let e := shellEquiv b hδ W hfix
  have formula (x : Cylinder) : forgetDepth (e x) = readPoint x.1 x.2.1 (S x) (hne x) := by
    obtain ⟨r,p⟩ := x
    rcases r.2.1.eq_or_lt with hz | hr
    · have he : r = 0 := Subtype.ext hz.symm
      subst r
      rw [show e (0,p) = (0,b p) from shellEquiv_zero ..]
      simp [forgetDepth,readPoint,hout]
    · let q := (r : ℝ)/δ
      have hq : 0 < q := div_pos hr hδ
      have hW : W (encode δ r p).1 (encode δ r p).2 ≠ 0 := by
        intro he
        apply hne (r,p)
        rw [hpos r p hr]
        change q • W (encode δ r p).1 (encode δ r p).2 = 0
        rw [he, smul_zero]
      have hs := hpos r p hr
      have h := readPoint_smul (r : ℝ) p.1 hq _ hW
      rw [show (r : ℝ)/q = δ by dsimp [q]; field_simp] at h
      exact (shellEquiv_positive b hδ W hfix r p hr hW).trans (by
        simpa only [hs, encode, q] using h.symm)
  have hraw : Continuous (forgetDepth ∘ e) := by
    apply Continuous.congr _ (fun x => (formula x).symm)
    have hd : Continuous (fun x => direction (S x) (hne x)) :=
      ((hS.norm.inv₀ (fun x => norm_ne_zero_iff.mpr (hne x))).smul hS).subtype_mk _
    have hturn := Circle.exp.continuous.comp (hS.norm.log (fun x => norm_ne_zero_iff.mpr (hne x)))
    exact ((continuous_subtype_val.comp continuous_fst).div hS.norm
      (fun x => norm_ne_zero_iff.mpr (hne x))).prodMk
      (((continuous_fst.comp continuous_snd).mul hturn).prodMk hd)
  have hc : Continuous e :=
    (hraw.fst.subtype_mk (fun x => (e x).1.2)).prodMk hraw.snd
  refine ⟨hc.homeoOfEquivCompactToT2, shellEquiv_zero b hδ W hfix, fun p => ?_⟩
  have hball : ‖(((1 : unitInterval) : ℝ)/δ)⁻¹ • (p.2 : ℂ)‖ ≤ δ := by
    simp [abs_of_pos hδ]
  have hs : S (1,p) = (p.2 : ℂ) := by
    rw [hpos 1 p (by norm_num), hfix _ _ hball]
    exact smul_inv_smul₀ (by positivity : (1:ℝ)/δ ≠ 0) _
  apply forgetDepth_injective
  calc
    forgetDepth (e (1,p)) = readPoint 1 p.1 (S (1,p)) (hne _) := formula _
    _ = forgetDepth (1,p) := by simp [hs, readPoint_unit, forgetDepth]

end Submission.Obl.Piccirillo__concordanceOfTorusHomotopy
