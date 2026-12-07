-- Adapted from this LOT tree, o093/x0334-offer-o063 at 94d8b5d, Submission/Obl/Piccirillo__matchCollaredSolidTori/CylinderModel/RadialPacking.lean.
-- Adapted from this LOT tree, o014/x0025 at 8c24416, Submission/Obl/Piccirillo__vertexMovesOfTopEquivalence/RadialPacking.lean.
import Submission.Obl.Piccirillo__matchProductTubesLocally.CylinderModel.RadialControl

noncomputable section

namespace Submission.Obl.Piccirillo__matchProductTubesLocally.CylinderModel

/-! The radial packing construction is adapted from
`Submission.Lib.TorusMotion.Bounded` (o039/x0074). Measuring the radius with
a linear projection permits unbounded slabs. The explicit conjugacy also
keeps every invariant linear mark. -/
namespace RadialPacking

open Metric Set Filter Topology

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] (P : E →L[ℝ] F)

/-- The height in the inverse image of the ball of radius `r + 1`.
It equals one on the ball of radius `r` and vanishes on the exterior. -/
private def height (r : ℝ) (y : E) : ℝ := min 1 (max 0 (r + 1 - ‖P y‖))

private def gauge (r s : ℝ) (y : E) : ℝ := max ((r + 1) * s) (s + ‖P y‖)

private def pack (r : ℝ) (x : E) : E := ((r + 1) / gauge P r 1 x) • x

private theorem height_nonneg (r : ℝ) (y : E) : 0 ≤ height P r y :=
  le_min zero_le_one (le_max_left _ _)

private theorem gauge_pos {r : ℝ} (hr : 0 ≤ r) (s : ℝ) (hs : 0 < s) (y : E) :
    0 < gauge P r s y := lt_of_lt_of_le (by positivity) (le_max_left _ _)

private theorem height_pack {r : ℝ} (hr : 0 ≤ r) (x : E) :
    height P r (pack P r x) = (r + 1) / gauge P r 1 x := by
  have ha : 0 < r + 1 := by linarith
  have hb : 0 < 1 + ‖P x‖ := by positivity
  by_cases h : ‖P x‖ ≤ r
  · simp only [height, pack, gauge, mul_one, max_eq_left (show 1 + ‖P x‖ ≤ r + 1 by linarith),
      div_self ha.ne', one_smul]
    rw [max_eq_right (by linarith), min_eq_left (by linarith)]
  · have h' : r < ‖P x‖ := lt_of_not_ge h
    simp only [height, pack, gauge, mul_one, max_eq_right (show r + 1 ≤ 1 + ‖P x‖ by linarith),
      map_smul, norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos ha hb)]
    have heq : r + 1 - (r + 1) / (1 + ‖P x‖) * ‖P x‖ = (r + 1) / (1 + ‖P x‖) := by
      field_simp
      ring
    rw [heq, max_eq_right (div_pos ha hb).le, min_eq_right ((div_le_one hb).mpr (by linarith))]

private theorem pack_core {r : ℝ} (hr : 0 ≤ r) {x : E} (hx : ‖P x‖ ≤ r) :
    pack P r x = x := by
  have ha : 0 < r + 1 := by linarith
  simp [pack, gauge, max_eq_left (show 1 + ‖P x‖ ≤ r + 1 by linarith), ha.ne']

private theorem gauge_height {r : ℝ} (hr : 0 ≤ r) {y : E} (hy : 0 < height P r y) :
    gauge P r (height P r y) y = r + 1 := by
  unfold height at *
  unfold gauge
  by_cases h : ‖P y‖ ≤ r
  · rw [max_eq_right (by linarith : 0 ≤ r + 1 - ‖P y‖), min_eq_left (by linarith), mul_one,
      max_eq_left (by linarith)]
  · have hpos : 0 < r + 1 - ‖P y‖ := by
      by_contra! h'
      simp [max_eq_left h'] at hy
    rw [max_eq_right hpos.le, min_eq_right (by linarith)]
    have hsum : r + 1 - ‖P y‖ + ‖P y‖ = r + 1 := by ring
    rw [hsum, max_eq_right]
    nlinarith [mul_nonneg (show 0 ≤ r + 1 by linarith) (show 0 ≤ ‖P y‖ - r by linarith)]

private theorem gauge_smul (r : ℝ) {s : ℝ} (hs : 0 ≤ s) (x : E) :
    gauge P r s (s • x) = s * gauge P r 1 x := by
  simp only [gauge, map_smul, norm_smul, Real.norm_eq_abs, abs_of_nonneg hs, mul_one,
    mul_max_of_nonneg _ _ hs, mul_add]
  ring_nf

/-- The homogeneous action of `f` on a ray of height `s`. Expressing it by the
displacement makes its value and continuity at height zero explicit. -/
private def scaled (f : E → E) (s : ℝ) (y : E) : E :=
  y + s • (f (s⁻¹ • y) - s⁻¹ • y)

private theorem scaled_at {f : E → E} {s : ℝ} (hs : s ≠ 0) (y : E) :
    scaled f s y = s • f (s⁻¹ • y) := by simp [scaled, smul_sub, smul_smul, hs]

private def localized (f : E → E) (r : ℝ) (y : E) : E :=
  let s := height P r y
  let z := scaled f s y
  (gauge P r s y / gauge P r s z) • z

private theorem localized_outside (f : E → E) {r : ℝ} (hr : 0 ≤ r) {y : E}
    (hy : height P r y = 0) : localized P f r y = y := by
  have hnorm : 0 < ‖P y‖ := by
    by_contra! h'
    have : 1 ≤ r + 1 - ‖P y‖ := by linarith
    simp [height, max_eq_right (le_trans zero_le_one this), min_eq_left this] at hy
  simp [localized, hy, scaled, gauge, hnorm.ne']

private theorem localized_inside (f : E → E) {r : ℝ} (hr : 0 ≤ r) {y : E}
    (hy : 0 < height P r y) : localized P f r y = pack P r (f ((height P r y)⁻¹ • y)) := by
  rw [localized, scaled_at hy.ne', gauge_smul P r hy.le, gauge_height P hr hy, smul_smul, pack]
  congr 1
  field_simp [hy.ne', (gauge_pos P hr 1 one_pos _).ne']

private theorem localized_pack (f : E → E) {r : ℝ} (hr : 0 ≤ r) (x : E) :
    localized P f r (pack P r x) = pack P r (f x) := by
  have hp : 0 < (r + 1) / gauge P r 1 x := div_pos (by linarith) (gauge_pos P hr 1 one_pos x)
  rw [localized_inside P f hr (by rwa [height_pack P hr]), height_pack P hr]
  congr 2
  rw [pack, smul_smul, inv_mul_cancel₀ hp.ne', one_smul]

private theorem localized_leftInverse (f : E ≃ₜ E) {r : ℝ} (hr : 0 ≤ r) :
    Function.LeftInverse (localized P f.symm r) (localized P f r) := by
  intro y
  by_cases h : height P r y = 0
  · rw [localized_outside P f hr h, localized_outside P f.symm hr h]
  · have hs := lt_of_le_of_ne (height_nonneg P r y) (Ne.symm h)
    rw [localized_inside P f hr hs, localized_pack P f.symm hr, f.symm_apply_apply]
    let s := height P r y
    have he : s • (s⁻¹ • y) = y := by simp [s, smul_smul, h]
    have hnorm := gauge_smul P r hs.le (s⁻¹ • y)
    rw [he, gauge_height P hr hs] at hnorm
    change ((r + 1) / gauge P r 1 (s⁻¹ • y)) • (s⁻¹ • y) = y
    have hg := (gauge_pos P hr 1 one_pos (s⁻¹ • y)).ne'
    rw [hnorm, mul_div_cancel_right₀ _ hg, he]

private theorem gauge_scale (r s : ℝ) {a : ℝ} (ha : 0 < a) (z : E) :
    gauge P r s (a • z) = a * gauge P r (s/a) z := by
  simp only [gauge,map_smul,norm_smul,Real.norm_eq_abs,abs_of_pos ha,mul_max_of_nonneg _ _ ha.le]
  congr 1 <;> field_simp

/-- Continuity of the packed map only needs control up to a bounded
positive radial factor. The factor can be chosen independently at each
point since it cancels from homogeneous coordinates at the boundary. -/
private theorem continuous_controlled (f : E ≃ₜ E) {r : ℝ} (hr : 0 ≤ r) (hf : RadialControl f) :
    Continuous (localized P f r) := by
  classical
  obtain ⟨m,_,D,hm,hb⟩ := hf
  choose a ma _ da using hb
  have ap (x : E) := hm.trans_le (ma x)
  let b (x : E) := (a x)⁻¹ • f x
  have bd (x : E) : ‖b x-x‖ ≤ m⁻¹*D := by
    have eq : b x-x = (a x)⁻¹ • (f x-a x•x) := by simp [b,smul_sub,smul_smul,(ap x).ne']
    rw [eq,norm_smul,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr (ap x).le)]
    exact mul_le_mul (inv_anti₀ hm (ma x)) (da x) (norm_nonneg _) (inv_nonneg.mpr hm.le)
  let s := height P r
  let A (y : E) := a ((s y)⁻¹ • y)
  let u (y : E) := scaled b (s y) y
  have sc : Continuous s := by unfold s height; fun_prop
  have hn (y : E) (hz : s y = 0) : 0 < ‖P y‖ := by
    by_contra! h
    have hh : 1 ≤ r+1-‖P y‖ := by linarith
    simp [s,height,max_eq_right (zero_le_one.trans hh),min_eq_left hh] at hz
  have formula (y : E) : localized P f r y =
      (gauge P r (s y) y / gauge P r (s y / A y) (u y)) • u y := by
    by_cases hz : s y = 0
    · change height P r y = 0 at hz
      simp [localized_outside P f hr hz,s,u,scaled,hz,gauge,(hn y hz).ne']
    have eq : scaled f (s y) y = A y • u y := by
      simp only [u,scaled_at hz,A,b,smul_smul]
      congr 1
      field_simp [(ap _).ne']
    change (gauge P r (s y) y / gauge P r (s y) (scaled f (s y) y)) • scaled f (s y) y = _
    rw [eq,gauge_scale P (a := A y) _ _ (ap _) (u y),smul_smul]
    congr 1
    field_simp [show A y ≠ 0 from (ap _).ne']
  apply continuous_iff_continuousAt.mpr
  intro y
  by_cases hz : s y = 0
  · have h0 : Tendsto s (𝓝 y) (𝓝 0) := hz ▸ sc.continuousAt
    have hb' : IsBoundedUnder (· ≤ ·) (𝓝 y) (fun z => ‖b ((s z)⁻¹ • z)-(s z)⁻¹ • z‖) :=
      ⟨_,eventually_map.mpr (Eventually.of_forall fun _ => bd _)⟩
    have uc : ContinuousAt u y := by
      simpa [ContinuousAt,u,scaled,hz] using tendsto_id.add (h0.zero_smul_isBoundedUnder_le hb')
    have hi : IsBoundedUnder (· ≤ ·) (𝓝 y) (fun z => ‖(A z)⁻¹‖) := by
      refine ⟨m⁻¹,eventually_map.mpr (Eventually.of_forall fun z => ?_)⟩
      rw [Real.norm_eq_abs,abs_of_pos (inv_pos.mpr (ap _))]
      exact inv_anti₀ hm (ma _)
    have ac : ContinuousAt (fun z => s z / A z) y := by
      simpa only [ContinuousAt,hz,zero_div,div_eq_mul_inv,smul_eq_mul,zero_mul] using h0.zero_smul_isBoundedUnder_le hi
    have gc {v : E → E} {t : E → ℝ} (hc : ContinuousAt v y) (ht : ContinuousAt t y) :
        ContinuousAt (fun z => gauge P r (t z) (v z)) y := by
      unfold gauge
      exact (continuousAt_const.mul ht).max (ht.add ((P.continuous.continuousAt.comp hc).norm))
    rw [funext formula]
    apply ((gc continuousAt_id sc.continuousAt).div (gc uc ac) ?_).smul uc
    simp [u,scaled,hz,gauge,(hn y hz).ne']
  · have hnz : 0 < s y := lt_of_le_of_ne (height_nonneg P r y) (Ne.symm hz)
    have eq : localized P f r =ᶠ[𝓝 y] (fun z => pack P r (f ((s z)⁻¹ • z))) :=
      (continuousAt_const.eventually_lt sc.continuousAt hnz).mono fun z hz => localized_inside P f hr hz
    have pc : Continuous (pack P r) := by
      have gc : Continuous (fun x : E => gauge P r 1 x) := by unfold gauge; fun_prop
      exact (continuous_const.div gc (fun x => (gauge_pos P hr _ one_pos x).ne')).smul continuous_id
    exact (pc.continuousAt.comp (f.continuous.continuousAt.comp
      ((sc.continuousAt.inv₀ hz).smul continuousAt_id))).congr eq.symm

/-- Packing by a linear projection preserves homeomorphisms with bounded
error up to positive radial rescaling. -/
def localizeControlled (f : E ≃ₜ E) {r : ℝ} (hr : 0 ≤ r) (hf : RadialControl f) : E ≃ₜ E where
  toFun := localized P f r
  invFun := localized P f.symm r
  left_inv := localized_leftInverse P f hr
  right_inv := localized_leftInverse P f.symm hr
  continuous_toFun := continuous_controlled P f hr hf
  continuous_invFun := continuous_controlled P f.symm hr hf.symm

theorem controlled_outside (f : E ≃ₜ E) {r : ℝ} (hr : 0 ≤ r) (hf : RadialControl f)
    {x : E} (hx : r+1 ≤ ‖P x‖) : localizeControlled P f hr hf x = x :=
  localized_outside P f hr (by simp [height,max_eq_left (by linarith : r+1-‖P x‖ ≤ 0)])

theorem controlled_agrees (f : E ≃ₜ E) {r : ℝ} (hr : 0 ≤ r) (hf : RadialControl f)
    {x : E} (hx : ‖P x‖ ≤ r) (hy : ‖P (f x)‖ ≤ r) : localizeControlled P f hr hf x = f x := by
  change localized P f r x = f x
  simpa only [pack_core P hr hx,pack_core P hr hy] using localized_pack P f hr x


/-- Compress the action into a prescribed slab. Its core, where both input
and output have projected norm at most `r`, still has its exact action. -/
def localize (f : E ≃ₜ E) {C r : ℝ} (hr : 0 ≤ r) (hC : ∀ x, ‖f x - x‖ ≤ C) : E ≃ₜ E :=
  localizeControlled P f hr (RadialControl.of_bounded hC)

theorem localize_outside (f : E ≃ₜ E) {C r : ℝ} (hr : 0 ≤ r) (hC : ∀ x, ‖f x - x‖ ≤ C)
    {x : E} (hx : r+1 ≤ ‖P x‖) : localize P f hr hC x = x :=
  localized_outside P f hr (by simp [height,max_eq_left (by linarith : r+1-‖P x‖ ≤ 0)])

theorem localize_agrees (f : E ≃ₜ E) {C r : ℝ} (hr : 0 ≤ r) (hC : ∀ x, ‖f x - x‖ ≤ C)
    {x : E} (hx : ‖P x‖ ≤ r) (hy : ‖P (f x)‖ ≤ r) : localize P f hr hC x = f x := by
  change localized P f r x = f x
  simpa only [pack_core P hr hx,pack_core P hr hy] using localized_pack P f hr x

theorem localize_mapsTo (f : E ≃ₜ E) {C r : ℝ} (hr : 0 ≤ r) (hC : ∀ x, ‖f x - x‖ ≤ C)
    (M : Submodule ℝ E) (hf : MapsTo f M M) : MapsTo (localize P f hr hC) M M := by
  intro x hx
  by_cases hz : height P r x = 0
  · change localized P f r x ∈ M
    rwa [localized_outside P f hr hz]
  · have hs := lt_of_le_of_ne (height_nonneg P r x) (Ne.symm hz)
    change localized P f r x ∈ M
    rw [localized_inside P f hr hs]
    exact M.smul_mem _ (hf (M.smul_mem _ hx))

theorem localize_fixed (f : E ≃ₜ E) {C r : ℝ} (hr : 0 ≤ r) (hC : ∀ x, ‖f x - x‖ ≤ C)
    (M : Submodule ℝ E) (hf : EqOn f id M) : EqOn (localize P f hr hC) id M := by
  intro x hx
  by_cases hz : height P r x = 0
  · exact localized_outside P f hr hz
  · have hs := lt_of_le_of_ne (height_nonneg P r x) (Ne.symm hz)
    change localized P f r x = x
    rw [localized_inside P f hr hs, hf (M.smul_mem _ hx)]
    simpa [id_eq] using (localized_inside P (id : E → E) hr hs).symm.trans (by
      simp [localized,scaled,(gauge_pos P hr _ hs x).ne'])


private theorem pack_unpack {r : ℝ} (hr : 0 ≤ r) {x : E} (hs : 0 < height P r x) :
    pack P r ((height P r x)⁻¹ • x) = x := by
  change pack P r (id ((height P r x)⁻¹ • x)) = x
  rw [← localized_inside P (id : E → E) hr hs]
  simp [localized,scaled,(gauge_pos P hr _ hs x).ne']

/-- Packing keeps the support inside every star-convex set about the
packing center that originally contained it. -/
theorem controlled_support (f : E ≃ₜ E) {r : ℝ} (hr : 0 ≤ r) (hf : RadialControl f)
    {S : Set E} (contract : ∀ t ∈ Icc (0:ℝ) 1, ∀ x ∈ S, t • x ∈ S)
    (fix : EqOn f id Sᶜ) : EqOn (localizeControlled P f hr hf) id Sᶜ := by
  intro x hx
  by_cases hz : height P r x = 0
  · exact localized_outside P f hr hz
  · have hs := lt_of_le_of_ne (height_nonneg P r x) (Ne.symm hz)
    have hi : (height P r x)⁻¹ • x ∉ S := fun h => hx (by
      simpa only [smul_smul,mul_inv_cancel₀ hs.ne',one_smul] using
        contract _ ⟨hs.le,min_le_left ..⟩ _ h)
    change localized P f r x = x
    rw [localized_inside P f hr hs,fix hi,id_eq,pack_unpack P hr hs]

private theorem gauge_bound (f : E ≃ₜ E) {r : ℝ} (hr : 0 ≤ r) (hf : RadialControl f) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ z, gauge P r 1 (f z) ≤ B * gauge P r 1 z := by
  obtain ⟨m,M,D,hm,hb⟩ := hf
  have hD : 0 ≤ D := by obtain ⟨a,_,_,h⟩ := hb 0; exact (norm_nonneg _).trans h
  let B := max 1 M + ‖P‖*D
  have hB : 1 ≤ B := (le_max_left ..).trans (le_add_of_nonneg_right (mul_nonneg (norm_nonneg _) hD))
  refine ⟨B,hB,fun z => ?_⟩
  obtain ⟨a,ma,aM,ha⟩ := hb z
  have herr : ‖P (f z-a•z)‖ ≤ ‖P‖*D :=
    (P.le_opNorm _).trans (mul_le_mul_of_nonneg_left ha (norm_nonneg P))
  have hnorm : ‖P (f z)‖ ≤ M*‖P z‖ + ‖P‖*D := by
    calc
      ‖P (f z)‖ = ‖a•P z + P (f z-a•z)‖ := by rw [map_sub,map_smul,add_sub_cancel]
      _ ≤ ‖a•P z‖ + ‖P (f z-a•z)‖ := norm_add_le .. 
      _ ≤ _ := add_le_add (by rw [norm_smul,Real.norm_eq_abs,abs_of_pos (hm.trans_le ma)]
                              exact mul_le_mul_of_nonneg_right aM (norm_nonneg _)) herr
  let G := gauge P r 1 z
  have gr : r+1 ≤ G := by simp [G,gauge]
  have gz : 1+‖P z‖ ≤ G := le_max_right _ _
  have g1 : 1 ≤ G := by linarith [norm_nonneg (P z)]
  change max ((r+1)*1) (1+‖P (f z)‖) ≤ B*G
  rw [mul_one]
  apply max_le (gr.trans (le_mul_of_one_le_left (zero_le_one.trans g1) hB))
  calc
    1+‖P (f z)‖ ≤ 1+(M*‖P z‖ + ‖P‖*D) := add_le_add_right hnorm 1
    _ ≤ max 1 M * (1+‖P z‖) + ‖P‖*D := by
      nlinarith [le_max_left (1:ℝ) M,mul_le_mul_of_nonneg_right (le_max_right (1:ℝ) M) (norm_nonneg (P z))]
    _ ≤ max 1 M*G+(‖P‖*D)*G := add_le_add
      (mul_le_mul_of_nonneg_left gz (zero_le_one.trans (le_max_left ..)))
      (le_mul_of_one_le_right (mul_nonneg (norm_nonneg _) hD) g1)
    _ = B*G := (add_mul ..).symm

/-- A projected packing still has radial control in the whole ambient
space. In particular it can be confined a second time in another set of
directions. -/
theorem controlled_radial (f : E ≃ₜ E) {r : ℝ} (hr : 0 ≤ r) (hf : RadialControl f) :
    RadialControl (localizeControlled P f hr hf) := by
  obtain ⟨B,hB,forward⟩ := gauge_bound P f hr hf
  obtain ⟨C,hC,back⟩ := gauge_bound P f.symm hr hf.symm
  obtain ⟨m,M,D,hm,hf⟩ := hf
  have bp := zero_lt_one.trans_le hB
  have hD : 0 ≤ D := by obtain ⟨a,_,_,h⟩ := hf 0; exact (norm_nonneg _).trans h
  refine ⟨min 1 (m/B),max 1 (M*C),D,lt_min one_pos (div_pos hm bp),fun x => ?_⟩
  by_cases hz : height P r x = 0
  · refine ⟨1,min_le_left ..,le_max_left ..,?_⟩
    change ‖localized P f r x-1•x‖ ≤ D
    simpa [localized_outside P f hr hz] using hD
  · have hs := lt_of_le_of_ne (height_nonneg P r x) (Ne.symm hz)
    let z := (height P r x)⁻¹ • x
    let G (v : E) := gauge P r 1 v
    have gp (v : E) := gauge_pos P hr 1 one_pos v
    let k := G z / G (f z)
    have kl : B⁻¹ ≤ k := by
      apply (le_div_iff₀ (gp _)).mpr
      exact (inv_mul_le_iff₀ bp).mpr (forward z)
    have ku : k ≤ C := (div_le_iff₀ (gp _)).mpr (by simpa only [f.symm_apply_apply] using back (f z))
    obtain ⟨a,ma,aM,ha⟩ := hf z
    have kap := (inv_pos.mpr bp).trans_le kl
    have low : m/B ≤ a*k := by
      rw [div_eq_mul_inv]
      exact mul_le_mul ma kl (inv_pos.mpr bp).le (hm.trans_le ma).le
    refine ⟨a*k,(min_le_right ..).trans low,
      (mul_le_mul aM ku kap.le ((hm.trans_le ma).trans_le aM).le).trans (le_max_right ..),?_⟩
    have zpack : pack P r z = x := pack_unpack P hr hs
    change ‖localized P f r x-(a*k)•x‖ ≤ D
    rw [localized_inside P f hr hs]
    change ‖pack P r (f z)-(a*k)•x‖ ≤ D
    rw [← zpack]
    let t := (r+1)/G (f z)
    have tp : 0 < t := div_pos (by linarith) (gp _)
    have t1 : t ≤ 1 := (div_le_one (gp _)).mpr (by change r+1 ≤ max ((r+1)*1) _; simp)
    have eq : pack P r (f z)-(a*k)•pack P r z = t • (f z-a•z) := by
      change t•f z - (a*k)•(((r+1)/G z)•z) = _
      have scalar : (a*k)*((r+1)/G z) = t*a := by
        dsimp only [t,k]
        field_simp [show G z ≠ 0 from (gp z).ne', show G (f z) ≠ 0 from (gp _).ne']
      rw [smul_sub,smul_smul (a*k) ((r+1)/G z) z,smul_smul t a z,scalar]
    rw [eq,norm_smul,Real.norm_eq_abs,abs_of_pos tp]
    exact (mul_le_mul_of_nonneg_left ha tp.le).trans (mul_le_of_le_one_left hD t1)


end RadialPacking

end Submission.Obl.Piccirillo__matchProductTubesLocally.CylinderModel
