import Submission.Lib.KirbyIsotopy.Stretch
import Submission.Lib.MarkedHandles

namespace Submission.Obl.Piccirillo__axialMarkingOfPiercedTriangle

open Set Function Filter LeanEval.KnotTheory
open Submission.Lib.KirbyIsotopy
open scoped Topology

noncomputable section

private def unitDir (x : R3) : R3 := ‖x‖⁻¹ • x

private def changeRadius (l u : ℝ) (c d : ℝ → R3 → ℝ) (t : ℝ) (x : R3) : R3 :=
  (stretch l u (c t (unitDir x)) (d t (unitDir x)) ‖x‖ / ‖x‖) • x

private theorem radial_fixed {l u : ℝ} {c d : ℝ → R3 → ℝ} {t : ℝ} {x : R3}
    (hc : c t (unitDir x) ∈ Ioo l u) (h : ‖x‖ ≤ l ∨ u ≤ ‖x‖) :
    changeRadius l u c d t x = x := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp [changeRadius]
  have eq : stretch l u (c t (unitDir x)) (d t (unitDir x)) ‖x‖ = ‖x‖ :=
    h.elim (stretch_below hc.1) (stretch_above hc.2)
  rw [changeRadius,eq,div_self (norm_ne_zero_iff.mpr hx),one_smul]

private theorem radial_cont {l u : ℝ} (hl : 0 < l) {c d : ℝ → R3 → ℝ}
    (hc : Continuous (uncurry c)) (hd : Continuous (uncurry d))
    (c_bounds : ∀ t x, c t x ∈ Ioo l u) :
    Continuous (uncurry (changeRadius l u c d)) := by
  apply continuous_iff_continuousAt.mpr
  rintro ⟨t,x⟩
  by_cases eq : x = 0
  · subst x
    apply continuous_snd.continuousAt.congr
    have hnear : ∀ᶠ p : ℝ × R3 in 𝓝 (t,0), ‖p.2‖ < l :=
      (isOpen_lt continuous_snd.norm continuous_const).mem_nhds (by simpa using hl)
    filter_upwards [hnear] with p hp using (radial_fixed (d := d) (c_bounds p.1 (unitDir p.2)) (.inl hp.le)).symm
  · have hn : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr eq
    have hdir : ContinuousAt (fun p : ℝ × R3 => unitDir p.2) (t,x) :=
      ((continuous_snd.norm.continuousAt).inv₀ hn).smul continuous_snd.continuousAt
    have hcd : Continuous (fun p : (ℝ × R3) × ℝ =>
        stretch l u (c p.1.1 p.1.2) (d p.1.1 p.1.2) p.2) :=
      continuous_stretch continuous_const continuous_const (hc.comp continuous_fst)
        (hd.comp continuous_fst) continuous_snd (fun p _ => c_bounds _ _)
    have h1 := hcd.continuousAt.comp (x := (t,x))
      ((continuous_fst.continuousAt.prodMk hdir).prodMk continuous_snd.norm.continuousAt)
    exact (h1.div continuous_snd.norm.continuousAt hn).smul continuous_snd.continuousAt

private theorem radial_inverse {l u : ℝ} (hl : 0 < l) {c d : ℝ → R3 → ℝ}
    (hc : ∀ t x, c t x ∈ Ioo l u) (hd : ∀ t x, d t x ∈ Ioo l u) (t : ℝ) (x : R3) :
    changeRadius l u d c t (changeRadius l u c d t x) = x := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp [changeRadius]
  let v := unitDir x
  let y := changeRadius l u c d t x
  let r := stretch l u (c t v) (d t v) ‖x‖
  have hr : stretch l u (d t v) (c t v) r = ‖x‖ := stretch_inverse (hc ..) (hd ..) _
  have hn := norm_pos_iff.mpr hx
  have pos : 0 < r := by
    by_contra! h
    rw [stretch_below (hd t v).1 (h.trans hl.le)] at hr
    linarith
  have yn : ‖y‖ = r := by
    change ‖(r / ‖x‖) • x‖ = r
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (div_pos pos hn),div_mul_cancel₀ _ hn.ne']
  have yd : unitDir y = v := by
    change ‖y‖⁻¹ • (r / ‖x‖) • x = ‖x‖⁻¹ • x
    rw [yn,smul_smul,div_eq_mul_inv,← mul_assoc,inv_mul_cancel₀ pos.ne',one_mul]
  change (stretch l u (d t (unitDir y)) (c t (unitDir y)) ‖y‖ / ‖y‖) • (r / ‖x‖) • x = x
  rw [yd,yn,hr,smul_smul,div_mul_div_cancel₀ pos.ne',div_self hn.ne',one_smul]

/-- Change radius one to the continuous prescribed radius on every ray. Both
the inner ball and the exterior of the outer ball stay fixed. -/
theorem radial_isotopy {l u : ℝ} (hl : 0 < l) (hc : (1 : ℝ) ∈ Ioo l u)
    (d : R3 → ℝ) (hd : Continuous d) (bounds : ∀ x, d x ∈ Ioo l u) :
    ∃ H : TopAmbientIsotopy, (∀ x : R3, ‖x‖ = 1 → H.H 1 x = d x • x) ∧
      (∀ t x, u ≤ ‖x‖ → H.H t x = x) ∧
      ∀ t x, ∃ a : ℝ, H.H t x = a • x := by
  let α (t : ℝ) := max 0 (min t 1)
  let hi (t : ℝ) (x : R3) := (1-α t) + α t * d x
  let lo (_ : ℝ) (_ : R3) := (1 : ℝ)
  have hlo : ∀ t x, lo t x ∈ Ioo l u := fun _ _ => hc
  have hhi (t : ℝ) (x : R3) : hi t x ∈ Ioo l u := by
    have hne : 0 ≤ α t := le_max_left ..
    have hle : α t ≤ 1 := max_le zero_le_one (min_le_right ..)
    have h := (convex_Ioo l u) hc (bounds x) (sub_nonneg.mpr hle) hne (sub_add_cancel 1 (α t))
    simpa [hi, smul_eq_mul] using h
  have cont : Continuous (uncurry hi) := by dsimp [hi,α,uncurry]; fun_prop
  let H : TopAmbientIsotopy := {
    H := changeRadius l u lo hi
    Hinv := changeRadius l u hi lo
    continuous := radial_cont hl continuous_const cont hlo
    continuous_inv := radial_cont hl cont continuous_const hhi
    inv_left := radial_inverse hl hlo hhi
    inv_right := radial_inverse hl hhi hlo
    start := by
      funext x
      rcases eq_or_ne x 0 with rfl | hx
      · simp [changeRadius]
      · simp [changeRadius, hi,lo,α,stretch_same,norm_ne_zero_iff.mpr hx] }
  refine ⟨H,?_,fun t x hx => radial_fixed (d := hi) (c := lo) (hlo t (unitDir x)) (.inr hx),fun _ _ => ⟨_,rfl⟩⟩
  intro x hx
  change (stretch l u 1 (hi 1 (unitDir x)) ‖x‖ / ‖x‖) • x = _
  simp [hx,stretch_center hc.1 hc.2,hi,α,unitDir]

end
end Submission.Obl.Piccirillo__axialMarkingOfPiercedTriangle
