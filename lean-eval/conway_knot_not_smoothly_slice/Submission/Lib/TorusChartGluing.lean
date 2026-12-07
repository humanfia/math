-- Adapted from: here:o053
import Submission.Lib.PolyhedralTorus
import Submission.Lib.PolyhedralPairs

/-! Pasting a solid-torus filling and choosing concentric tubes in a prescribed neighborhood. -/

namespace Submission.Lib.TorusChartGluing

open LeanEval.KnotTheory Set
open Submission.Lib.PolyhedralTorus Submission.Lib.PolyhedralPairs

theorem model_tube_compact : IsCompact tube := by
  let p := PiLp.homeomorph 2 (fun _ : Fin 3 => ℝ)
  have hbox : IsCompact (Icc (fun _ : Fin 3 => (-3 : ℝ)) (fun _ => (3 : ℝ))) := isCompact_Icc
  have hd : Continuous depth := by delta depth; fun_prop
  apply (p.isCompact_preimage.mpr hbox).of_isClosed_subset (isClosed_le hd continuous_const)
  intro x hx
  obtain ⟨hr, hz⟩ := max_le_iff.mp (show max |max |x 0| |x 1| - 2| |x 2| ≤ 1 from hx)
  have hxy : max |x 0| |x 1| ≤ 3 := by linarith [(abs_le.mp hr).2]
  obtain ⟨h₀, h₁⟩ := max_le_iff.mp hxy
  have h₂ : |x 2| ≤ 3 := hz.trans (by norm_num)
  constructor <;> intro i <;> fin_cases i
  all_goals first | exact (abs_le.mp h₀).1 | exact (abs_le.mp h₁).1 | exact (abs_le.mp h₂).1
                  | exact (abs_le.mp h₀).2 | exact (abs_le.mp h₁).2 | exact (abs_le.mp h₂).2

/-- The charted tube is compact, including its boundary. -/
theorem chart_carrier_compact {D : Set R3} (e : Chart D) : IsCompact e.carrier :=
  model_tube_compact.image_of_continuousOn (e.coord.continuousOn.mono e.definedOn)

/-- The core lies strictly inside the tube in ambient three-space. -/
theorem chart_mark_interior {D : Set R3} (e : Chart D) : e.mark ⊆ interior e.carrier := by
  let V := {x : R3 | depth x < 1}
  have hV : IsOpen V := isOpen_lt (by delta depth; fun_prop) continuous_const
  have hT : V ⊆ tube := fun x hx => (show depth x < 1 from hx).le
  have hcore : core ⊆ V := fun x hx => (show depth x = 0 from hx).trans_lt zero_lt_one
  apply (image_mono hcore).trans
  exact interior_maximal (image_mono hT) (e.coord.isOpen_image_of_subset_source hV (hT.trans e.definedOn))

/-- A homeomorphism of a closed set fixing its frontier extends by the identity. -/
theorem extend_fixed_region {X : Type*} [TopologicalSpace X] {S : Set X}
    (hS : IsClosed S) (a : S ≃ₜ S) (ha : ∀ x : S, x.val ∈ frontier S → a x = x) :
    ∃ g : X ≃ₜ X, (∀ x : S, g x = (a x).val) ∧ EqOn g id Sᶜ := by
  classical
  let ext (u : S ≃ₜ S) : Equiv.Perm X :=
    u.toEquiv.subtypeCongr (Equiv.refl {x : X // x ∉ S})
  have onS (u : S ≃ₜ S) (x : S) : ext u x = (u x).val :=
    Equiv.Perm.subtypeCongr.left_apply_subtype _ _ x
  have offS (u : S ≃ₜ S) : EqOn (ext u) id Sᶜ := fun _ hx =>
    Equiv.Perm.subtypeCongr.right_apply _ _ hx
  have cont (u : S ≃ₜ S) (hu : ∀ x : S, x.val ∈ frontier S → u x = x) : Continuous (ext u) := by
    have hin : ContinuousOn (ext u) S := continuousOn_iff_continuous_domRestrict.mpr
      ((continuous_subtype_val.comp u.continuous).congr (fun x => (onS u x).symm))
    have hout : ContinuousOn (ext u) (closure Sᶜ) := by
      refine continuous_id.continuousOn.congr (fun x hx => ?_)
      by_cases hs : x ∈ S
      · have hfr : x ∈ frontier S := by
          rw [frontier_eq_closure_inter_closure]
          exact ⟨subset_closure hs, hx⟩
        exact (onS u ⟨x, hs⟩).trans (congrArg Subtype.val (hu ⟨x, hs⟩ hfr))
      · exact offS u hs
    have hall : S ∪ closure Sᶜ = univ := eq_univ_of_forall fun x =>
      (em (x ∈ S)).imp_right (fun hx => subset_closure hx)
    exact continuousOn_univ.mp (hall ▸ hin.union_of_isClosed hout hS isClosed_closure)
  refine ⟨⟨ext a, cont a ha, cont a.symm (fun x hx => a.symm_apply_eq.mpr (ha x hx).symm)⟩,
    onS a, offS a⟩

private def ambientChart {D : Set R3} (e : Chart D) :
    tube ≃ₜ (Subtype.val ⁻¹' e.carrier : Set D) :=
  e.param.trans {
    toFun := fun x => ⟨⟨x.val, interior_subset (e.inside x.property)⟩, x.property⟩
    invFun := fun x => ⟨x.val.val, x.property⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl
    continuous_toFun := (continuous_subtype_val.subtype_mk _).subtype_mk _
    continuous_invFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _ }

private theorem core_in_tube : core ⊆ tube := fun x hx =>
  (show depth x = 0 from hx).le.trans (by norm_num)

private theorem core_in_chart {D : Set R3} (e : Chart D) (x : tube) :
    ((ambientChart e x).val : R3) ∈ e.mark ↔ x.val ∈ core := by
  constructor
  · rintro ⟨y, hy, he⟩
    exact (e.coord.injOn (e.definedOn (core_in_tube hy)) (e.definedOn x.property) he) ▸ hy
  · intro hx
    exact ⟨x.val, hx, rfl⟩

/-- Replace the map inside a matched tube using a model filling with the same
boundary values. The complement sees the original map, and affine formulas
in the model chart give affine formulas near the source core. -/
theorem paste_model_filling {D : Set R3} (e f : Chart D)
    (he : e.HasAffineFormulas) (hf : f.HasAffineFormulas)
    (H : D ≃ₜ D) (hH : Carries H e.carrier f.carrier)
    (fill : ∀ u : tube ≃ₜ tube, ∃ v : tube ≃ₜ tube,
      (∀ x : tube, x.val ∈ frontier tube → v x = u x) ∧ Carries v core core ∧
      ∃ W : Set R3, IsOpen W ∧ core ⊆ W ∧ W ⊆ tube ∧ HasAffineFormulas v W) :
    ∃ k : D ≃ₜ D, (∀ x : D, x.val ∉ e.carrier → k x = H x) ∧ Carries k e.mark f.mark ∧
      ∃ W : Set R3, IsOpen W ∧ e.mark ⊆ W ∧ W ⊆ e.carrier ∧ HasAffineFormulas k W := by
  classical
  let S : Set D := Subtype.val ⁻¹' e.carrier
  let E := ambientChart e
  let F := ambientChart f
  let H' := H.subtype (p := fun x : D => x.val ∈ e.carrier)
    (q := fun x : D => x.val ∈ f.carrier) (fun x => hH x)
  let u := (E.trans H').trans F.symm
  obtain ⟨v, hb, hc, V, hV, hCV, hVT, hv⟩ := fill u
  let a : S ≃ₜ S := ((E.symm.trans v).trans u.symm).trans E
  have hclosed : IsClosed S :=
    (chart_carrier_compact e).isClosed.preimage continuous_subtype_val
  have abound (x : S) (hx : x.val ∈ frontier S) : a x = x := by
    let y := E.symm x
    have hfront : y.val ∈ frontier tube := by
      refine ⟨subset_closure y.property, fun hy => hx.2 ?_⟩
      have ho := e.coord.isOpen_image_of_subset_source isOpen_interior
        (interior_subset.trans e.definedOn : interior tube ⊆ _)
      have hi : (E y).val.val ∈ interior e.carrier :=
        interior_maximal (image_mono interior_subset) ho ⟨y.val, hy, rfl⟩
      rw [show E y = x from E.apply_symm_apply x] at hi
      exact preimage_interior_subset_interior_preimage continuous_subtype_val hi
    change E (u.symm (v y)) = x
    rw [hb y hfront, u.symm_apply_apply, E.apply_symm_apply]
  obtain ⟨g, gon, goff⟩ := extend_fixed_region hclosed a abound
  let k := g.trans H
  have eqIn (y : tube) : k (E y).val = (F (v y)).val := by
    change H (g (E y).val) = _
    rw [gon]
    change H (E (u.symm (v (E.symm (E y))))).val = _
    rw [E.symm_apply_apply]
    change H (E (E.symm (H'.symm (F (v y))))).val = _
    rw [E.apply_symm_apply]
    exact congrArg Subtype.val (H'.apply_symm_apply (F (v y)))
  have eqOut (x : D) (hx : x.val ∉ e.carrier) : k x = H x := congrArg H (goff hx)
  refine ⟨k, eqOut, ?_, e.coord '' V, e.coord.isOpen_image_of_subset_source hV (hVT.trans e.definedOn),
    image_mono hCV, image_mono hVT, ?_⟩
  · intro x
    by_cases hx : x.val ∈ e.carrier
    · obtain ⟨y, hy⟩ := E.surjective (⟨x, hx⟩ : S)
      have hxy : (E y).val = x := congrArg Subtype.val hy
      rw [← hxy, eqIn]
      exact (core_in_chart e y).trans ((hc y).trans (core_in_chart f (v y)).symm)
    · rw [eqOut x hx]
      exact iff_of_false (fun h => hx (image_mono core_in_tube h))
        (fun h => hx ((hH x).mpr (image_mono core_in_tube h)))
  · obtain ⟨A, hA⟩ := he.2
    obtain ⟨B, hB⟩ := hv
    obtain ⟨C, hC⟩ := hf.1
    let compose (t : ((R3 →ᵃ[ℝ] R3) × (R3 →ᵃ[ℝ] R3)) × (R3 →ᵃ[ℝ] R3)) :=
      t.2.comp (t.1.2.comp t.1.1)
    refine ⟨((A ×ˢ B) ×ˢ C).image compose, ?_⟩
    intro x hx
    obtain ⟨z, hz, hzx⟩ := hx
    let y : tube := ⟨z, hVT hz⟩
    have hx' : (E y).val = x := Subtype.ext hzx
    obtain ⟨p, hp, ep⟩ := hA (e.param y) (e.param y).property
    rw [e.param.symm_apply_apply] at ep
    obtain ⟨q, hq, ev⟩ := hB y hz
    obtain ⟨r, hr, ef⟩ := hC (v y) (v y).property
    refine ⟨compose ((p,q),r), Finset.mem_image_of_mem _ (Finset.mem_product.mpr
      ⟨Finset.mem_product.mpr ⟨hp, hq⟩, hr⟩), ?_⟩
    rw [← hx', eqIn]
    change (f.param (v y)).val = r (q (p (e.param y).val))
    rw [ef, ev, ← ep]

/-- Compression in either horizontal coordinate. Outside the middle interval the
slope is r, so that the radii 1 and 3 move toward the fixed radius 2. -/
private noncomputable def compress (r x : ℝ) : ℝ :=
  r * x + (2 - 2*r) * max (-1) (min 1 x)

private theorem compress_low {r x : ℝ} (hx : x ≤ -1) :
    compress r x = r*x - (2-2*r) := by
  rw [compress, min_eq_right (by linarith), max_eq_left hx]
  ring

private theorem compress_mid {r x : ℝ} (hl : -1 ≤ x) (hh : x ≤ 1) :
    compress r x = (2-r)*x := by
  rw [compress, min_eq_right hh, max_eq_right hl]
  ring

private theorem compress_high {r x : ℝ} (hx : 1 ≤ x) :
    compress r x = r*x + (2-2*r) := by
  rw [compress, min_eq_left hx, max_eq_right (by norm_num), mul_one]

private noncomputable def compressLine (r : ℝ) (hpos : 0 < r) (hr : r ≤ 1) : ℝ ≃o ℝ := by
  have hk : 0 ≤ 2 - 2*r := by linarith
  have hm : StrictMono (compress r) := by
    intro x y h
    exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left h hpos)
      (mul_le_mul_of_nonneg_left (max_le_max le_rfl (min_le_min le_rfl h.le)) hk)
  apply StrictMono.orderIsoOfSurjective _ hm
  intro y
  by_cases hy : y ≤ -(2-r)
  · refine ⟨(y+(2-2*r))/r, ?_⟩
    rw [compress_low ((div_le_iff₀ hpos).mpr (by linarith))]
    field_simp
    ring
  by_cases hy' : 2-r ≤ y
  · refine ⟨(y-(2-2*r))/r, ?_⟩
    rw [compress_high ((le_div_iff₀ hpos).mpr (by linarith))]
    field_simp
    ring
  have hmid : 0 < 2-r := by linarith
  refine ⟨y/(2-r), ?_⟩
  rw [compress_mid ((le_div_iff₀ hmid).mpr (by linarith)) ((div_le_iff₀ hmid).mpr (by linarith))]
  field_simp

private theorem compress_abs (r x : ℝ) (h0 : 0 < r) (hr : r ≤ 1) :
    |compress r x| = compress r |x| := by
  let H := compressLine r h0 hr
  have mono : Monotone (compress r) := H.monotone
  have hz : compress r 0 = 0 := by rw [compress_mid (by norm_num) (by norm_num), mul_zero]
  by_cases hp : 0 ≤ x
  · rw [abs_of_nonneg hp, abs_of_nonneg (hz ▸ mono hp)]
  rw [abs_of_neg (lt_of_not_ge hp), abs_of_nonpos (hz ▸ mono (le_of_not_ge hp))]
  by_cases hx : x ≤ -1
  · rw [compress_low hx, compress_high (by linarith : 1 ≤ -x)]
    ring
  · rw [compress_mid (le_of_not_ge hx) (by linarith), compress_mid (by linarith) (by linarith)]
    ring

private noncomputable def shrinkModel (r : ℝ) (h0 : 0 < r) (hr : r ≤ 1) : R3 ≃ₜ R3 :=
  let p := PiLp.homeomorph 2 (fun _ : Fin 3 => ℝ)
  let z := (LinearEquiv.smulOfNeZero ℝ ℝ r h0.ne').toContinuousLinearEquiv.toHomeomorph
  (p.trans (Homeomorph.piCongrRight (fun i : Fin 3 => if i = 2 then z
    else (compressLine r h0 hr).toHomeomorph))).trans p.symm

private theorem shrink_coord {r : ℝ} (h0 : 0 < r) (hr : r ≤ 1) (x : R3) (i : Fin 3) :
    shrinkModel r h0 hr x i = if i = 2 then r * x i else compress r (x i) := by
  change ((if i = 2 then (LinearEquiv.smulOfNeZero ℝ ℝ r h0.ne').toContinuousLinearEquiv.toHomeomorph
    else (compressLine r h0 hr).toHomeomorph) (x i)) = _
  by_cases hi : i = 2
  · rw [ite_eq_left hi, ite_eq_left hi]
    rfl
  · rw [ite_eq_right hi, ite_eq_right hi]
    rfl

private theorem shrink_radius {r : ℝ} (h0 : 0 < r) (hr : r ≤ 1) (x : R3) :
    max |shrinkModel r h0 hr x 0| |shrinkModel r h0 hr x 1| =
      compress r (max |x 0| |x 1|) := by
  simp only [shrink_coord, show (0:Fin 3) ≠ 2 by decide, show (1:Fin 3) ≠ 2 by decide, ite_false,
    compress_abs r _ h0 hr]
  have hm : Monotone (compress r) := (compressLine r h0 hr).monotone
  exact hm.map_max.symm

private theorem shrink_depth {r : ℝ} (h0 : 0 < r) (hr : r ≤ 1) {x : R3} (hx : x ∈ tube) :
    depth (shrinkModel r h0 hr x) = r * depth x := by
  have h : |max |x 0| |x 1| - 2| ≤ 1 := (max_le_iff.mp (show depth x ≤ 1 from hx)).1
  have hrad : 1 ≤ max |x 0| |x 1| := by linarith [(abs_le.mp h).1]
  delta depth
  rw [shrink_radius, compress_high hrad, shrink_coord, ite_eq_left rfl,
    show r * max |x 0| |x 1| + (2 - 2*r) - 2 = r * (max |x 0| |x 1| - 2) by ring,
    abs_mul, abs_mul, abs_of_pos h0]
  exact (mul_max_of_nonneg _ _ h0.le).symm

private theorem shrink_tube {r : ℝ} (h0 : 0 < r) (hr : r ≤ 1) :
    shrinkModel r h0 hr '' tube = {y | depth y ≤ r} := by
  let g := shrinkModel r h0 hr
  have hiff (x : R3) : depth (g x) ≤ r ↔ x ∈ tube := by
    constructor
    · intro h
      change max _ _ ≤ r at h
      obtain ⟨ha, hb⟩ := max_le_iff.mp h
      rw [show max |g x 0| |g x 1| = _ from shrink_radius h0 hr x] at ha
      have h1 : compress r 1 = 2-r := by rw [compress_high le_rfl]; ring
      have hge : 1 ≤ max |x 0| |x 1| := by
        apply (compressLine r h0 hr).le_iff_le.mp
        change compress r 1 ≤ compress r (max |x 0| |x 1|)
        rw [h1]
        linarith [(abs_le.mp ha).1]
      rw [compress_high hge,
        show r * max |x 0| |x 1| + (2 - 2*r) - 2 = r * (max |x 0| |x 1| - 2) by ring,
        abs_mul, abs_of_pos h0] at ha
      rw [show g x 2 = r * x 2 by simp [g, shrink_coord], abs_mul, abs_of_pos h0] at hb
      change max |max |x 0| |x 1| - 2| |x 2| ≤ (1 : ℝ)
      apply max_le
      · exact (mul_le_mul_iff_right₀ h0).mp (ha.trans_eq (mul_one r).symm)
      · exact (mul_le_mul_iff_right₀ h0).mp (hb.trans_eq (mul_one r).symm)
    · intro hx
      rw [show depth (g x) = _ from shrink_depth h0 hr hx]
      simpa using mul_le_mul_of_nonneg_left (show depth x ≤ 1 from hx) h0.le
  ext y
  rw [g.image_eq_preimage_symm]
  exact (hiff (g.symm y)).symm.trans (by rw [g.apply_symm_apply]; rfl)

private theorem shrink_core {r : ℝ} (h0 : 0 < r) (hr : r ≤ 1) :
    shrinkModel r h0 hr '' core = core := by
  have hc (x : R3) : x ∈ core ↔ max |x 0| |x 1| = 2 ∧ x 2 = 0 := by
    change max _ _ = 0 ↔ _
    constructor
    · intro hz
      obtain ⟨h₁, h₂⟩ := max_le_iff.mp hz.le
      exact ⟨sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm h₁ (abs_nonneg _))),
        abs_eq_zero.mp (le_antisymm h₂ (abs_nonneg _))⟩
    · rintro ⟨h₁, h₂⟩
      simp [h₁, h₂]
  have htwo : compress r 2 = 2 := by rw [compress_high (by norm_num)]; ring
  have hinj : Function.Injective (compress r) := (compressLine r h0 hr).injective
  have keep (x : R3) : shrinkModel r h0 hr x ∈ core ↔ x ∈ core := by
    have hxy (t : ℝ) : compress r t = 2 ↔ t = 2 := by
      calc
        compress r t = 2 ↔ compress r t = compress r 2 := by rw [htwo]
        _ ↔ t = 2 := hinj.eq_iff
    rw [hc, hc, shrink_radius, hxy, shrink_coord, ite_eq_left rfl, mul_eq_zero]
    simp [h0.ne']
  ext x
  rw [(shrinkModel r h0 hr).image_eq_preimage_symm]
  exact (keep ((shrinkModel r h0 hr).symm x)).symm.trans (by rw [Homeomorph.apply_symm_apply])

private noncomputable def diagonal (a b : Fin 3 → ℝ) (ha : ∀ i, a i ≠ 0) : R3 ≃ᵃ[ℝ] R3 :=
  let p := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).toLinearEquiv
  let L := (p.trans (LinearEquiv.piCongrRight (fun i => LinearEquiv.smulOfNeZero ℝ ℝ (a i) (ha i)))).trans p.symm
  L.toAffineEquiv.trans (AffineEquiv.constVAdd ℝ R3 (WithLp.toLp 2 b))

private theorem diagonal_apply {a b : Fin 3 → ℝ} (ha : ∀ i, a i ≠ 0) (x : R3) (i : Fin 3) :
    diagonal a b ha x i = b i + a i * x i := rfl

/-- Every affine formula for the compression has an invertible diagonal part,
so the same finite collection supplies formulas for the inverse. -/
private theorem shrink_equivs {r : ℝ} (h0 : 0 < r) (hr : r ≤ 1) :
    ∃ F : Finset (R3 ≃ᵃ[ℝ] R3), ∀ x : R3, ∃ A ∈ F, shrinkModel r h0 hr x = A x := by
  classical
  let slope (i k : Fin 3) := if i = 2 then r else if k = 1 then 2-r else r
  let shift (i k : Fin 3) := if i = 2 then 0 else if k = 0 then -(2-2*r)
    else if k = 1 then 0 else 2-2*r
  have pos (i k : Fin 3) : 0 < slope i k := by dsimp [slope]; split_ifs <;> linarith
  let formula (k : Fin 3 → Fin 3) := diagonal (fun i => slope i (k i)) (fun i => shift i (k i))
    (fun i => (pos i (k i)).ne')
  refine ⟨Finset.univ.image formula, ?_⟩
  intro x
  let k (i : Fin 3) : Fin 3 := if x i ≤ -1 then 0 else if x i ≤ 1 then 1 else 2
  refine ⟨formula k, Finset.mem_image_of_mem _ (Finset.mem_univ _), ?_⟩
  ext i
  rw [shrink_coord]
  change (if i = 2 then r * x i else compress r (x i)) = shift i (k i) + slope i (k i) * x i
  by_cases hi : i = 2
  · simp [hi, shift, slope]
  · simp only [hi, ite_false, shift, slope]
    by_cases hl : x i ≤ -1
    · simp [k, hl, compress_low hl]
      ring
    · by_cases hh : x i ≤ 1
      · simp [k, hl, hh, compress_mid (le_of_not_ge hl) hh]
      · simp [k, hl, hh, compress_high (le_of_not_ge hh), add_comm]

private theorem depth_range {D : Set R3} (e : Chart D) {U : Set R3}
    (ho : IsOpen U) (hu : e.mark ⊆ U) :
    ∃ r : ℝ, 0 < r ∧ r < 1 ∧ ∀ x : tube, depth x.val ≤ r → e.coord x.val ∈ U := by
  let : CompactSpace tube := isCompact_iff_compactSpace.mp model_tube_compact
  let K : Set tube := (fun x : tube => (e.param x).val) ⁻¹' Uᶜ
  have hK : IsCompact K := (ho.isClosed_compl.preimage (continuous_subtype_val.comp e.param.continuous)).isCompact
  by_cases h : K.Nonempty
  · have hd : Continuous (fun x : tube => depth x.val) := by delta depth; fun_prop
    obtain ⟨z, hz, hm⟩ := hK.exists_isMinOn h hd.continuousOn
    have hz0 : 0 < depth z.val := by
      have hn : 0 ≤ depth z.val := le_max_of_le_right (abs_nonneg _)
      apply lt_of_le_of_ne hn
      intro he
      exact hz (hu ⟨z.val, he.symm, rfl⟩)
    refine ⟨min (depth z.val / 2) (1/2), lt_min (half_pos hz0) (by norm_num),
      lt_of_le_of_lt (min_le_right ..) (by norm_num), ?_⟩
    intro x hx
    by_contra hnot
    have hm' : depth z.val ≤ depth x.val := hm (show x ∈ K from hnot)
    linarith [hx.trans (min_le_left ..)]
  · exact ⟨1/2, by norm_num, by norm_num, fun x _ => not_not.mp (fun hx => h ⟨x, hx⟩)⟩

/-- Narrow a PL tube inside any neighborhood of its core while preserving its
mark as a set. The new closed tube lies strictly inside the previous one. -/
theorem concentric_chart {D : Set R3} (e : Chart D)
    {U : Set R3} (ho : IsOpen U) (hu : e.mark ⊆ U) :
    ∃ f : Chart D, f.mark = e.mark ∧ (e.HasAffineFormulas → f.HasAffineFormulas) ∧ f.carrier ⊆ U ∧
      f.carrier ⊆ interior e.carrier ∧ ∃ r : ℝ, 0 < r ∧ r < 1 ∧
        f.carrier = e.coord '' {x | depth x ≤ r} := by
  classical
  obtain ⟨r, h₀, hr, hU⟩ := depth_range e ho hu
  let g := shrinkModel r h₀ hr.le
  have less {x : R3} (hx : x ∈ tube) : depth (g x) ≤ r := by
    rw [show depth (g x) = _ from shrink_depth h₀ hr.le hx]
    simpa using mul_le_mul_of_nonneg_left (show depth x ≤ 1 from hx) h₀.le
  have inTube : MapsTo g tube tube := fun _ hx => (less hx).trans hr.le
  let f : Chart D := {
    coord := g.toOpenPartialHomeomorph.trans e.coord
    definedOn := fun x hx => ⟨mem_univ x, e.definedOn (inTube hx)⟩
    inside := fun _ ⟨x,hx,he⟩ => he ▸ e.inside ⟨g x, inTube hx, rfl⟩ }
  have core_eq : f.mark = e.mark := by
    change (e.coord ∘ g) '' core = e.coord '' core
    rw [image_comp, show g '' core = core from shrink_core h₀ hr.le]
  refine ⟨f, core_eq, ?_, ?_, ?_, r, h₀, hr, ?_⟩
  · intro he
    obtain ⟨S, hS⟩ := shrink_equivs h₀ hr.le
    obtain ⟨B, hB⟩ := he.1
    obtain ⟨C, hC⟩ := he.2
    constructor
    · refine ⟨(S ×ˢ B).image (fun z => z.2.comp z.1.toAffineMap), ?_⟩
      intro x _
      obtain ⟨a, ha, hax⟩ := hS x.val
      let y : tube := ⟨g x.val, inTube x.property⟩
      obtain ⟨b, hb, hby⟩ := hB y y.property
      refine ⟨b.comp a.toAffineMap, Finset.mem_image.mpr
        ⟨(a,b), Finset.mem_product.mpr ⟨ha,hb⟩, rfl⟩, ?_⟩
      change (e.param y).val = b (a x.val)
      exact hby.trans (congrArg b hax)
    · refine ⟨(S ×ˢ C).image (fun z => z.1.symm.toAffineMap.comp z.2), ?_⟩
      intro z _
      obtain ⟨x, rfl⟩ := f.param.surjective z
      rw [f.param.symm_apply_apply]
      obtain ⟨a, ha, hax⟩ := hS x.val
      let y : tube := ⟨g x.val, inTube x.property⟩
      obtain ⟨c, hc, hcy⟩ := hC (e.param y) (e.param y).property
      rw [e.param.symm_apply_apply] at hcy
      refine ⟨a.symm.toAffineMap.comp c, Finset.mem_image.mpr
        ⟨(a,c), Finset.mem_product.mpr ⟨ha,hc⟩, rfl⟩, ?_⟩
      change x.val = a.symm (c (e.param y).val)
      exact (a.symm_apply_eq.mpr (hcy.symm.trans hax)).symm
  · rintro _ ⟨x, hx, rfl⟩
    exact hU ⟨g x, inTube hx⟩ (less hx)
  · rintro _ ⟨x, hx, rfl⟩
    let V := {w : R3 | depth w < 1}
    have hd : Continuous depth := by delta depth; fun_prop
    have openV : IsOpen V := isOpen_lt hd continuous_const
    have hVT : V ⊆ tube := fun w h => (show depth w < 1 from h).le
    apply interior_maximal (image_mono hVT) (e.coord.isOpen_image_of_subset_source openV (hVT.trans e.definedOn))
    exact ⟨g x, (less hx).trans_lt hr, rfl⟩

  · change (e.coord ∘ g) '' tube = _
    rw [image_comp, show g '' tube = _ from shrink_tube h₀ hr.le]

theorem narrow_chart {D : Set R3} (e : Chart D)
    {U : Set R3} (ho : IsOpen U) (hu : e.mark ⊆ U) :
    ∃ f : Chart D, f.mark = e.mark ∧ (e.HasAffineFormulas → f.HasAffineFormulas) ∧
      f.carrier ⊆ U ∧ f.carrier ⊆ interior e.carrier := by
  obtain ⟨f, hm, hf, hU, hi, _⟩ := concentric_chart e ho hu
  exact ⟨f, hm, hf, hU, hi⟩

/-- A chart with affine formulas in both directions remains so after narrowing. -/
theorem shrink_chart {D : Set R3} (e : Chart D) (he : e.HasAffineFormulas)
    {U : Set R3} (ho : IsOpen U) (hu : e.mark ⊆ U) :
    ∃ f : Chart D, f.mark = e.mark ∧ f.HasAffineFormulas ∧ f.carrier ⊆ U ∧
      f.carrier ⊆ interior e.carrier := by
  obtain ⟨f, hm, hf, hU, hi⟩ := narrow_chart e ho hu
  exact ⟨f, hm, hf he, hU, hi⟩

/-- Interleave concentric source and target tubes about a common transported mark.
The entire configuration lies inside the prescribed neighborhood. -/
theorem interleave_charts {D : Set R3} (e f : Chart D) (h : R3 ≃ₜ R3)
    (hm : h '' e.mark = f.mark) {U : Set R3} (ho : IsOpen U) (hu : e.mark ⊆ U) :
    ∃ s t outer : Chart D, s.mark = e.mark ∧ t.mark = f.mark ∧ outer.mark = f.mark ∧
      (e.HasAffineFormulas → s.HasAffineFormulas) ∧
      (f.HasAffineFormulas → t.HasAffineFormulas ∧ outer.HasAffineFormulas) ∧
      outer.carrier ⊆ h '' U ∧ s.carrier ⊆ U ∧
      h '' s.carrier ⊆ interior outer.carrier ∧ t.carrier ⊆ h '' interior s.carrier ∧
      ∃ r : ℝ, 0 < r ∧ r < 1 ∧ t.carrier = outer.coord '' {x | depth x ≤ r} := by
  have ht : f.mark ⊆ h '' U := hm ▸ image_mono hu
  obtain ⟨outer, hO, haO, hOU, _⟩ := narrow_chart f (h.isOpenMap _ ho) ht
  have heO : e.mark ⊆ h ⁻¹' interior outer.carrier := by
    intro x hx
    apply chart_mark_interior outer
    rw [hO, ← hm]
    exact mem_image_of_mem _ hx
  obtain ⟨s, hs, has, hsU, _⟩ := narrow_chart e (ho.inter (isOpen_interior.preimage h.continuous))
    (subset_inter hu heO)
  have hfst : h '' s.carrier ⊆ interior outer.carrier := image_subset_iff.mpr (hsU.trans inter_subset_right)
  have hinner : outer.mark ⊆ h '' interior s.carrier := by
    rw [hO, ← hm, ← hs]
    exact image_mono (chart_mark_interior s)
  obtain ⟨t, htm, hat, hthin, _, r, hr, hr1, hrt⟩ := concentric_chart outer
    (h.isOpenMap _ isOpen_interior) hinner
  exact ⟨s, t, outer, hs, htm.trans hO, hO, has, fun hf => ⟨hat (haO hf), haO hf⟩, hOU,
    hsU.trans inter_subset_left, hfst, hthin, r, hr, hr1, hrt⟩

end Submission.Lib.TorusChartGluing
