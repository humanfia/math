-- Adapted from o011 x0019, 572c0e8, RectanglePages.lean.
import Submission.Obl.Piccirillo__roundUnusedRectangles.Rectangle

namespace Submission.Obl.Piccirillo__polygonalClosureOfBoundaryClass.RectanglePages

open Set Function Filter LeanEval.KnotTheory LeanEval.KnotTheory.BraidClosure
open Submission.Obl.Piccirillo__roundUnusedRectangles (place planeCoords place_coords coords_place)
open scoped Topology

private noncomputable def clip (s : ℝ) := max 0 (min s 1)

private theorem clip_mem (s : ℝ) : clip s ∈ Icc (0:ℝ) 1 :=
  ⟨le_max_left ..,max_le zero_le_one (min_le_right ..)⟩

/-- A displacement on the front face of a polygonal braid box, tapering to
zero on its top, bottom, and back. The second coordinate is normalized to [-1,1]. -/
private noncomputable def amount (m y t : ℝ) :=
  min (max 0 (min y (2-y))) (max 0 (2*m*(1-|t|)))

private theorem amount_mem (m y t : ℝ) : amount m y t ∈ Icc (0:ℝ) 1 := by
  have ht : min y (2-y) ≤ 1 := by rcases le_total y 1 with h|h <;> grind
  exact ⟨le_min (le_max_left ..) (le_max_left ..),(min_le_left ..).trans (max_le zero_le_one ht)⟩

private theorem amount_anti {m : ℝ} (hm : 0 ≤ m) (y : ℝ) {t u : ℝ} (h : |t| ≤ |u|) :
    amount m y u ≤ amount m y t :=
  min_le_min_left _ (max_le_max_left _ (mul_le_mul_of_nonneg_left (sub_le_sub_left h _) (by positivity)))

private noncomputable def factor (m s y t : ℝ) := 1 - clip s * amount m y t / 50
private noncomputable def warp (m s y t : ℝ) := factor m s y t * t

private theorem factor_pos (m s y t : ℝ) : 0 < factor m s y t := by
  have h := mul_le_mul_of_nonneg_left (amount_mem m y t).2 (clip_mem s).1
  unfold factor; linarith [(clip_mem s).2]

private theorem factor_mono {m : ℝ} (hm : 0 ≤ m) (s y : ℝ) {t u : ℝ} (h : |t| ≤ |u|) :
    factor m s y t ≤ factor m s y u := by
  have e := mul_le_mul_of_nonneg_left (amount_anti hm y h) (clip_mem s).1
  unfold factor; linarith

private theorem warp_mono {m : ℝ} (hm : 0 ≤ m) (s y : ℝ) : StrictMono (warp m s y) := by
  intro a b hab
  have pos := factor_pos m s y
  unfold warp
  rcases le_or_gt 0 a with ha|ha
  · have hb := ha.trans hab.le
    have fac := factor_mono hm s y (show |a| ≤ |b| by simpa [abs_of_nonneg ha,abs_of_nonneg hb] using hab.le)
    exact (mul_le_mul_of_nonneg_right fac ha).trans_lt (mul_lt_mul_of_pos_left hab (pos b))
  rcases le_or_gt b 0 with hb|hb
  · have fac := factor_mono hm s y (show |b| ≤ |a| by simpa [abs_of_nonpos hb,abs_of_neg ha] using hab.le)
    exact (mul_le_mul_of_nonpos_right fac ha.le).trans_lt (mul_lt_mul_of_pos_left hab (pos b))
  exact (mul_neg_of_pos_of_neg (pos a) ha).trans (mul_pos (pos b) hb)

private theorem warp_cont {Y : Type*} [TopologicalSpace Y] (m : ℝ) {s y t : Y → ℝ}
    (hs : Continuous s) (hy : Continuous y) (ht : Continuous t) :
    Continuous (fun x => warp m (s x) (y x) (t x)) := by
  unfold warp factor clip amount
  fun_prop

private theorem warp_outer {m : ℝ} (hm : 0 ≤ m) (s y : ℝ) {t : ℝ} (ht : 1 ≤ |t|) :
    warp m s y t = t := by
  have h : 2*m*(1-|t|) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr ht)
  simp [warp,factor,amount,max_eq_left h]

private noncomputable def axis (m : ℝ) (hm : 0 ≤ m) (s y : ℝ) : ℝ ≃o ℝ :=
  (warp_mono hm s y).orderIsoOfSurjective _ ((warp_cont m continuous_const continuous_const continuous_id).surjective
    (tendsto_id.congr' (by filter_upwards [eventually_ge_atTop (1:ℝ)] with t ht using
      (warp_outer hm s y (ht.trans (le_abs_self t))).symm))
    (tendsto_id.congr' (by filter_upwards [eventually_le_atBot (-1:ℝ)] with t ht using
      (warp_outer hm s y (t := t) (by rw [abs_of_neg (by linarith)]; linarith)).symm)))

private theorem inverse_cont {Y : Type*} [TopologicalSpace Y] {m : ℝ} (hm : 0 ≤ m) {s y t : Y → ℝ}
    (hs : Continuous s) (hy : Continuous y) (ht : Continuous t) :
    Continuous (fun x => (axis m hm (s x) (y x)).symm (t x)) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  apply tendsto_order.mpr
  constructor
  · intro a ha
    have h : warp m (s x) (y x) a < t x := (axis m hm (s x) (y x)).lt_symm_apply.mp ha
    filter_upwards [(warp_cont m hs hy (continuous_const (y := a))).continuousAt.eventually_lt ht.continuousAt h]
      with z hz using (axis m hm (s z) (y z)).lt_symm_apply.mpr hz
  · intro a ha
    have h : t x < warp m (s x) (y x) a := (axis m hm (s x) (y x)).symm_apply_lt.mp ha
    filter_upwards [ht.continuousAt.eventually_lt (warp_cont m hs hy (continuous_const (y := a))).continuousAt h]
      with z hz using (axis m hm (s z) (y z)).symm_apply_lt.mpr hz

/-- In the normalized cross-section of the rectangular braid box, the map
fixes the three return sides. Each crossing is moved onto the same radial
page as the point at its original depth on the front edge. -/
theorem align_front (m : ℝ) (hm : 0 < m) :
    ∃ H : TopAmbientIsotopy,
      (∀ v, (H.H 1 v) 0 = v 0) ∧
      (∀ v, v 1 = 100 ∨ v 2 = 0 ∨ v 2 = -m → H.H 1 v = v) ∧
      ∀ x y z : ℝ, y ∈ Icc (0:ℝ) 1 → y ≤ 4*(-z) → y ≤ 4*(m+z) →
        planeCoords m (H.H 1 (mkR3 x y z)) = (1-y/50) • (-1,1+2*z/m) := by
  let F (s : ℝ) (v : R3) := place (v 0) m ((planeCoords m v).1,axis m hm.le s (v 1) (planeCoords m v).2)
  let G (s : ℝ) (v : R3) := place (v 0) m ((planeCoords m v).1,(axis m hm.le s (v 1)).symm (planeCoords m v).2)
  have coord (i : Fin 3) : Continuous (fun z : ℝ × R3 => z.2 i) :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp continuous_snd
  have cp := (Submission.Obl.Piccirillo__roundUnusedRectangles.coords_contDiff m).continuous.comp
    (continuous_snd (X := ℝ) (Y := R3))
  have pl : Continuous (fun z : ℝ × (ℝ × ℝ) => place z.1 m z.2) :=
    (Submission.Obl.Piccirillo__roundUnusedRectangles.place_contDiff m contDiff_fst contDiff_snd).continuous
  have cf : Continuous (uncurry F) := pl.comp ((coord 0).prodMk (cp.fst.prodMk
    (warp_cont m continuous_fst (coord 1) cp.snd)))
  have cg : Continuous (uncurry G) := pl.comp ((coord 0).prodMk (cp.fst.prodMk
    (inverse_cont hm.le continuous_fst (coord 1) cp.snd)))
  have placeY (v : R3) (t : ℝ) : place (v 0) m ((planeCoords m v).1,t) 1 = v 1 := by
    change 50*(1+(v 1/50-1)) = v 1
    ring
  let H : TopAmbientIsotopy :=
    { H := F, Hinv := G, continuous := cf, continuous_inv := cg
      inv_left := fun s v => by
        change place (v 0) m ((planeCoords m (F s v)).1,(axis m hm.le s ((F s v) 1)).symm (planeCoords m (F s v)).2) = v
        rw [show (F s v) 1 = v 1 from placeY ..]
        simp only [F,coords_place _ hm.ne',OrderIso.symm_apply_apply,place_coords hm.ne']
      inv_right := fun s v => by
        change place (v 0) m ((planeCoords m (G s v)).1,axis m hm.le s ((G s v) 1) (planeCoords m (G s v)).2) = v
        rw [show (G s v) 1 = v 1 from placeY ..]
        simp only [G,coords_place _ hm.ne',OrderIso.apply_symm_apply,place_coords hm.ne']
      start := funext fun v => by
        change place (v 0) m ((planeCoords m v).1,warp m 0 (v 1) (planeCoords m v).2) = v
        simpa [warp,factor,clip] using place_coords hm.ne' v }
  refine ⟨H,fun _ => rfl,?_,?_⟩
  · intro v hv
    have same : warp m 1 (v 1) (planeCoords m v).2 = (planeCoords m v).2 := by
      rcases hv with hy|hz|hz
      · have h : 0 ≤ max 0 (2*m*(1-|(planeCoords m v).2|)) := le_max_left ..
        norm_num [hy,warp,factor,amount,min_eq_left h]
      · apply warp_outer hm.le
        simp [planeCoords,hz]
      · apply warp_outer hm.le
        have hh : 1+2*(-m)/m = -1 := by field_simp; ring
        change 1 ≤ |1+2*(v 2)/m|
        rw [hz,hh]; norm_num
    change place (v 0) m ((planeCoords m v).1,warp m 1 (v 1) (planeCoords m v).2) = v
    rw [same]; exact place_coords hm.ne' v
  · intro x y z hy top bot
    let t := 1+2*z/m
    have hbox : y ≤ 2*m*(1-|t|) := by
      rcases le_total 0 t with ht|ht
      · rw [abs_of_nonneg ht]
        have eq : 2*m*(1-t) = 4*(-z) := by dsimp [t]; field_simp; ring
        rwa [eq]
      · rw [abs_of_nonpos ht]
        have eq : 2*m*(1-(-t)) = 4*(m+z) := by dsimp [t]; field_simp; ring
        rwa [eq]
    have ha : amount m y t = y := by
      simp only [amount,min_eq_left (by linarith [hy.2] : y ≤ 2-y),max_eq_right hy.1,
        min_eq_left (hbox.trans (le_max_right ..))]
    change planeCoords m (place x m (y/50-1,warp m 1 y t)) = _
    rw [coords_place _ hm.ne']
    ext
    · change y/50-1 = (1-y/50)*(-1); ring
    · change warp m 1 y t = (1-y/50)*t; simp [warp,factor,clip,ha]

end Submission.Obl.Piccirillo__polygonalClosureOfBoundaryClass.RectanglePages
