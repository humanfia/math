import Mathlib
import ChallengeDeps
import Submission.Lib.KnotTrace
import Submission.Lib.Bidisk
import Submission.Obl.Piccirillo__existsCollaredSliceDisk.Polar

namespace Submission.Obl.Piccirillo__bidiskFillingOfZeroFraming

open LeanEval.KnotTheory Submission.Lib.KnotTrace Set Function Filter Topology
open Submission.Lib.Bidisk Submission.Obl.Piccirillo__existsCollaredSliceDisk
open scoped ContinuousMap
noncomputable section
set_option maxHeartbeats 600000

-- Adapted from the proof of o007 by x0014, Bidisk.lean and Filling.lean
-- (commits 1bc9ee1 and 8d16396).
private abbrev Punct (E : Type) [Zero E] := {x : E // x ≠ 0}

private theorem circle_disk : circle1 ⊆ disk2 := fun _ h => h.le

/-- A nullhomotopy in the complement of the origin, with its initial map specified
in ambient coordinates. -/
def NullOffZero {X E : Type} [TopologicalSpace X] [TopologicalSpace E] [Zero E] (f : X → E) :=
  ∃ F : C(X, Punct E), (∀ x, (F x).val = f x) ∧ F.Nullhomotopic

theorem nullOffZero_const {X E : Type} [TopologicalSpace X] [TopologicalSpace E] [Zero E]
    {e : E} (he : e ≠ 0) : NullOffZero (fun _ : X => e) :=
  ⟨.const X ⟨e, he⟩, fun _ => rfl, ContinuousMap.nullhomotopic_of_constant _⟩

theorem NullOffZero.deform {X E : Type} [TopologicalSpace X] [TopologicalSpace E] [Zero E]
    {f g : X → E} (hg : NullOffZero g) (H : unitInterval × X → E) (hc : Continuous H)
    (hn : ∀ z, H z ≠ 0) (h0 : ∀ x, H (0,x) = f x) (h1 : ∀ x, H (1,x) = g x) : NullOffZero f := by
  obtain ⟨G, hG, y, hy⟩ := hg
  let K : C(unitInterval × X, Punct E) := ⟨fun z => ⟨H z, hn z⟩, hc.subtype_mk _⟩
  let F : C(X, Punct E) := K.comp ⟨fun x => (0,x), continuous_const.prodMk continuous_id⟩
  refine ⟨F, h0, y, ContinuousMap.Homotopic.trans ?_ hy⟩
  exact ⟨⟨K, fun _ => rfl, fun x => Subtype.ext ((h1 x).trans (hG x).symm)⟩⟩

def boundary : Set (Plane × Plane) :=
  {z | z.1 ∈ disk2 ∧ z.2 ∈ disk2 ∧ (z.1 ∈ circle1 ∨ z.2 ∈ circle1)}

theorem mem_faces {z : Plane × Plane} :
    z ∈ (circle1 ×ˢ disk2) ∪ (disk2 ×ˢ circle1) ↔ z ∈ boundary := by
  constructor
  · rintro (h|h)
    · exact ⟨circle_disk h.1, h.2, Or.inl h.1⟩
    · exact ⟨h.1, circle_disk h.2, Or.inr h.2⟩
  · rintro ⟨hp,hq,h|h⟩
    · exact Or.inl ⟨h,hq⟩
    · exact Or.inr ⟨hp,h⟩

private def size (z : Plane × Plane) := max (radius z.1) (radius z.2)

private theorem size_boundary (z : Plane × Plane) : z ∈ boundary ↔ size z = 1 := by
  change z.1 ∈ disk2 ∧ z.2 ∈ disk2 ∧ (z.1 ∈ circle1 ∨ z.2 ∈ circle1) ↔ _
  simp only [mem_disk, mem_circle, size]
  constructor
  · rintro ⟨h,k,h'|h'⟩
    · simp [h',k]
    · simp [h',h]
  · intro h
    exact ⟨h ▸ le_max_left .., h ▸ le_max_right ..,
      (le_total (radius z.1) (radius z.2)).elim (fun e => Or.inr ((max_eq_right e).symm.trans h))
        (fun e => Or.inl ((max_eq_left e).symm.trans h))⟩

private theorem boundary_closed : IsClosed boundary := by
  have h : boundary = (size ⁻¹' {1}) := Set.ext size_boundary
  exact h ▸ isClosed_singleton.preimage ((radius_cont.comp continuous_fst).max
    (radius_cont.comp continuous_snd))

/-- Thicken the cone on the boundary nullhomotopy by a constant central bidisk. -/
theorem filling_of_null {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {f : Plane × Plane → E} (h : NullOffZero (fun z : boundary => f z.val)) :
    HasNonzeroFilling f := by
  obtain ⟨F, hF, y, ⟨H⟩⟩ := h
  let K : C(unitInterval × boundary, E) := ⟨fun z => (H z).val,
    continuous_subtype_val.comp H.continuous⟩
  have emb : IsClosedEmbedding (fun z : unitInterval × boundary => (z.1,z.2.val)) :=
    IsClosedEmbedding.id.prodMap boundary_closed.isClosedEmbedding_subtypeVal
  obtain ⟨L,hL⟩ := K.exists_extension' emb
  have side (t : unitInterval) (z) (hz : z ∈ boundary) : L (t,z) = (H (t,⟨z,hz⟩)).val :=
    congrFun hL (t,⟨z,hz⟩)
  let time (z : Plane × Plane) := projIcc (0 : ℝ) 1 zero_le_one (2-2*size z)
  let q (z : Plane × Plane) := (max (1/2 : ℝ) (size z))⁻¹ • z
  let g (z : Plane × Plane) := L (time z,q z) - L (1,q z) + y.val
  have cs : Continuous size := (radius_cont.comp continuous_fst).max (radius_cont.comp continuous_snd)
  have cq : Continuous q := (continuous_const.max cs).inv₀
    (fun z => ne_of_gt (lt_max_of_lt_left (by norm_num : (0 : ℝ) < 1/2))) |>.smul continuous_id
  have ct : Continuous time := continuous_projIcc.comp (continuous_const.sub (continuous_const.mul cs))
  refine ⟨g, ((L.continuous.comp (ct.prodMk cq)).sub
    (L.continuous.comp (continuous_const.prodMk cq))).add continuous_const |>.continuousOn, ?_, ?_⟩
  · intro z _
    by_cases hz : size z ≤ 1/2
    · have ht : time z = 1 := Subtype.ext (by
        change max 0 (min 1 (2 - 2*size z)) = 1
        rw [min_eq_left (by linarith), max_eq_right zero_le_one])
      simpa [g,ht] using y.property
    · have hs : 0 < size z := by linarith [lt_of_not_ge hz]
      have hq : q z ∈ boundary := (size_boundary _).mpr (by
        change max (radius (_ • z.1)) (radius (_ • z.2)) = 1
        rw [max_eq_right (le_of_not_ge hz), radius_smul, radius_smul, abs_of_pos (inv_pos.mpr hs),
          ← mul_max_of_nonneg _ _ (inv_pos.mpr hs).le]
        exact inv_mul_cancel₀ hs.ne')
      have h1 : L (1, q z) = y.val := (side 1 _ hq).trans (congrArg Subtype.val (H.map_one_left _))
      simpa [g, h1, side (time z) _ hq] using (H (time z, ⟨q z,hq⟩)).property
  · intro z hz
    have hb := mem_faces.mp hz
    have hs := (size_boundary _).mp hb
    have ht : time z = 0 := Subtype.ext (by norm_num [time,hs,projIcc])
    have hq : q z = z := by norm_num [q,hs]
    change L (time z,q z) - L (1,q z) + y.val = f z
    rw [ht,hq,(side 0 z hb).trans (congrArg Subtype.val (H.map_zero_left _)),(side 1 z hb).trans (congrArg Subtype.val (H.map_one_left _))]
    exact (sub_add_cancel _ _).trans (hF ⟨z,hb⟩)

private def strip := Icc (0 : ℝ) 1 ×ˢ circle1

private theorem fiber_mem_collar {u : Plane} (hu : u ∈ circle1) {a : ℝ} (ha : a ∈ Icc (0:ℝ) 1) :
    1/2 < radius u ∧ radius u < 2 ∧ radius (a,0) < 2 := by
  have h : radius (a,0) = a := by simp [radius, Real.sqrt_sq ha.1]
  rw [mem_circle.mp hu, h]
  exact ⟨by norm_num, by norm_num, lt_of_le_of_lt ha.2 (by norm_num)⟩

private theorem attach_smooth_fiber {J : Knot} {tube : Plane × Plane → R3}
    (hz : IsZeroFraming J tube) {u : Plane} (hu : u ∈ circle1) {a : ℝ} (ha : a ∈ Icc (0:ℝ) 1) :
    ContDiffAt ℝ (⊤ : ℕ∞) (attach tube) (u,(a,0)) := by
  have ho : IsOpen {z : Plane × Plane | 1/2 < radius z.1 ∧ radius z.1 < 2 ∧ radius z.2 < 2} :=
    (isOpen_lt (continuous_const (y := (1/2:ℝ))) (radius_cont.comp continuous_fst)).inter
      ((isOpen_lt (radius_cont.comp continuous_fst) (continuous_const (y := (2:ℝ)))).inter
        (isOpen_lt (radius_cont.comp continuous_snd) (continuous_const (y := (2:ℝ)))))
  exact hz.1.contDiffAt (ho.mem_nhds (fiber_mem_collar hu ha))

private theorem attach_on_circle (tube : Plane × Plane → R3) {u : Plane} (hu : u ∈ circle1)
    (v : Plane) : attach tube (u,v) = (tube (u,v),0) := by
  simp [attach, mem_circle.mp hu]

/-- Extend the first fiber velocity horizontally and integrate it along each segment.
The resulting field gives the exact displacement of every parallel at positive width
and the prescribed first column at width zero. -/
theorem parallel_field {J : Knot} {tube : Plane × Plane → R3} (hz : IsZeroFraming J tube) :
    ∃ W : C(ℝ × Plane, R3),
      (∀ u ∈ circle1, (W (0,u), (0:ℝ)) =
        (fderiv ℝ (fun w : Plane => attach tube (u,w)) 0) (1,0)) ∧
      ∀ u ∈ circle1, ∀ a ∈ Icc (0:ℝ) 1,
        a • W (a,u) = tube (u,(a,0)) - tube (u,0) := by
  let A (z : ℝ × Plane) := (fderiv ℝ (attach tube) (z.2,(z.1,0)) (0,(1,0))).1
  have smooth {u a} (hu : u ∈ circle1) (ha : a ∈ Icc (0:ℝ) 1) :=
    (attach_smooth_fiber hz hu ha).differentiableAt (by decide)
  have cont : ContinuousOn A strip := by
    intro z hz'
    have c := (attach_smooth_fiber hz hz'.2 hz'.1).continuousAt_fderiv (by decide)
    exact ((c.comp (f := fun z : ℝ × Plane => (z.2,(z.1,(0:ℝ)))) (by fun_prop)).clm_apply
      (continuousAt_const (y := (0,(1,0))))).fst.continuousWithinAt
  let v : C(strip,R3) := ⟨_, cont.domRestrict⟩
  obtain ⟨V,hV⟩ := v.exists_restrict_eq (isClosed_Icc.prod circle_compact.isClosed)
  have vel {u a} (hu : u ∈ circle1) (ha : a ∈ Icc (0:ℝ) 1) : V (a,u) = A (a,u) :=
    congrArg (fun k : C(strip,R3) => k ⟨(a,u), ha,hu⟩) hV
  let W (z : ℝ × Plane) := ∫ t in (0:ℝ)..1, V (t*z.1,z.2)
  have cw : Continuous W :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun (z : ℝ × Plane) (t : ℝ) => V (t*z.1,z.2))
      (V.continuous.comp (show Continuous (fun z : (ℝ × Plane) × ℝ => (z.2*z.1.1,z.1.2)) by fun_prop)) 0 1
  refine ⟨⟨W,cw⟩, ?_, ?_⟩
  · intro u hu
    have hW : W (0,u) = A (0,u) := by simp [W, vel hu (by norm_num : (0:ℝ) ∈ Icc 0 1)]
    have hf := (smooth hu (show (0:ℝ) ∈ Icc 0 1 by norm_num)).hasFDerivAt.comp (0 : Plane)
      (f := fun w => (u,w)) ((hasFDerivAt_const u (0:Plane)).prodMk (hasFDerivAt_id _))
    have heq : fderiv ℝ (fun w : Plane => attach tube (u,w)) 0 = _ := hf.fderiv
    have hd : fderiv ℝ (fun w : Plane => attach tube (u,w)) 0 (1,0) =
        fderiv ℝ (attach tube) (u,0) (0,(1,0)) := by rw [heq]; simp; rfl
    have ht := hf.snd.fderiv
    have hc : fderiv ℝ (fun w : Plane => (attach tube (u,w)).2) 0 = 0 :=
      fderiv_const_apply (1 - radius u)
    apply Prod.ext
    · exact hW.trans (congrArg Prod.fst hd).symm
    · change 0 = (fderiv ℝ (fun w : Plane => attach tube (u,w)) 0 (1,0)).2
      rw [heq]
      exact (congrArg (fun L : Plane →L[ℝ] ℝ => L (1,0)) (ht.symm.trans hc)).symm
  · intro u hu a ha
    change a • (∫ t in (0:ℝ)..1, V (t*a,u)) = _
    rw [← intervalIntegral.integral_smul]
    have der (t : ℝ) (ht : t ∈ uIcc (0:ℝ) 1) :
        HasDerivAt (fun t : ℝ => (attach tube (u,(t*a,0))).1) (a • V (t*a,u)) t := by
      rw [uIcc_of_le zero_le_one] at ht
      have hta : t*a ∈ Icc (0:ℝ) 1 :=
        ⟨mul_nonneg ht.1 ha.1, (mul_le_mul_of_nonneg_right ht.2 ha.1).trans (by simpa using ha.2)⟩
      rw [vel hu hta]
      have h := (smooth hu hta).hasFDerivAt.comp_hasDerivAt t
        (f := fun t : ℝ => (u,(t*a,0)))
        ((hasDerivAt_const t u).prodMk (((hasDerivAt_id t).mul_const a).prodMk
          (hasDerivAt_const _ (0:ℝ))))
      have he : (0, (1*a,0)) = a • ((0 : Plane),((1,0):Plane)) := by simp [Prod.smul_mk]
      have hfst := (ContinuousLinearMap.fst ℝ R3 ℝ).hasFDerivAt.comp_hasDerivAt t h
      simp only [he, map_smul, Function.comp_def] at hfst
      exact hfst
    have i := intervalIntegral.integral_eq_sub_of_hasDerivAt der
      ((show Continuous (fun t : ℝ => a • V (t*a,u)) by fun_prop).intervalIntegrable ..)
    simp only [zero_mul, one_mul, attach_on_circle tube hu] at i
    exact i

/-- On the two faces of the bidisk, opposite height signs let the
nonzero solid-torus extension replace the spatial difference. -/
private theorem null_of_solid_torus (B : C(boundary,FourSpace)) (g : Plane × Plane → R3)
    (cg : ContinuousOn g (disk2 ×ˢ circle1)) (ng : ∀ z ∈ disk2 ×ˢ circle1, g z ≠ 0)
    (crossing : ∀ z : boundary, z.val.1 ∈ circle1 → z.val.2 ∈ circle1 → (B z).1 = g z.val)
    (pos : ∀ z : boundary, z.val.1 ∉ circle1 → 0 < (B z).2)
    (neg : ∀ z : boundary, z.val.2 ∉ circle1 → (B z).2 < 0) : NullOffZero B := by
  let S := disk2 ×ˢ circle1
  let k : C(S,R3) := ⟨_, cg.domRestrict⟩
  obtain ⟨L,hL⟩ := k.exists_restrict_eq (Lib.SliceHandle.disk2_compact.isClosed.prod circle_compact.isClosed)
  let G (z : boundary) := L z.val
  have cG : Continuous G := L.continuous.comp continuous_subtype_val
  have onFace (z : boundary) (hq : z.val.2 ∈ circle1) : G z = g z.val :=
    congrArg (fun m : C(S,R3) => m ⟨z.val, z.2.1, hq⟩) hL
  have gne (z : boundary) (hq : z.val.2 ∈ circle1) : G z ≠ 0 := by
    rw [onFace z hq]
    exact ng _ ⟨z.2.1, hq⟩
  have ct : Continuous (fun z : unitInterval × boundary => z.1.val) := by fun_prop
  have ch := B.continuous.snd.comp (continuous_snd (X := unitInterval))
  have cspace := B.continuous.fst.comp (continuous_snd (X := unitInterval))
  let C (z : boundary) : FourSpace := (G z, (B z).2)
  have hnC : NullOffZero C := by
    let down (z : unitInterval × boundary) : FourSpace :=
      ((1-z.1.val) • G z.2, (1-z.1.val) * (B z.2).2 - z.1.val)
    apply (nullOffZero_const (e := ((0 : R3),(-1:ℝ))) (by simp)).deform down
    · exact (((continuous_const.sub ct).smul (cG.comp continuous_snd))).prodMk
        (((continuous_const.sub ct).mul ch).sub ct)
    · rintro ⟨t,z⟩ he
      have h₂ := congrArg Prod.snd he
      change (1-(t:ℝ)) * (B z).2 - t = 0 at h₂
      by_cases ht : (t:ℝ) = 1
      · simp [ht] at h₂
      have ht' := sub_pos.mpr (lt_of_le_of_ne t.2.2 ht)
      by_cases hq : z.val.2 ∈ circle1
      · exact smul_ne_zero ht'.ne' (gne z hq) (congrArg Prod.fst he)
      · linarith [mul_neg_of_pos_of_neg ht' (neg z hq), t.2.1]
    · intro z
      simp [down,C]
    · intro z
      simp [down]
  let mix (z : unitInterval × boundary) : FourSpace :=
    ((1-z.1.val) • (B z.2).1 + z.1.val • G z.2, (B z.2).2)
  apply hnC.deform mix
  · exact ((((continuous_const.sub ct).smul cspace).add (ct.smul (cG.comp continuous_snd)))).prodMk ch
  · rintro ⟨t,z⟩ he
    have h₂ : (B z).2 = 0 := congrArg Prod.snd he
    have hp : z.val.1 ∈ circle1 := by_contra fun h => (pos z h).ne' h₂
    have hq : z.val.2 ∈ circle1 := by_contra fun h => (neg z h).ne h₂
    have h₁ := congrArg Prod.fst he
    change (1-(t:ℝ)) • (B z).1 + (t:ℝ) • G z = 0 at h₁
    rw [(crossing z hp hq).trans (onFace z hq).symm, ← add_smul, sub_add_cancel, one_smul] at h₁
    exact gne z hq h₁
  · intro z
    simp [mix]
  · intro z
    simp [mix,C]

/-- A zero-framed parallel produces nonzero fillings of the disk-difference
maps throughout the positive-width interval. -/
theorem bidisk_filling_of_zero_framing (J : Knot) (tube : Plane × Plane → R3) (d : Plane → FourSpace)
    (hz : IsZeroFraming J tube) (cd : ContinuousOn d disk2)
    (db : ∀ u ∈ circle1, d u = attach tube (u,0))
    (dh : ∀ p ∈ disk2, p ∉ circle1 → 0 < (d p).2) :
    ∃ W : ℝ × Plane → FourSpace, ContinuousOn W (Icc (0:ℝ) (1/2) ×ˢ disk2) ∧
      (∀ u ∈ circle1, W (0,u) = fderiv ℝ (fun w : Plane => attach tube (u,w)) 0 (1,0)) ∧
      ∀ a ∈ Ioc (0:ℝ) (1/2), Lib.Bidisk.HasNonzeroFilling
        (fun z => d z.1 - d z.2 - a • W (a,z.2)) := by
  obtain ⟨W,W₀,disp⟩ := parallel_field hz
  let V (z : ℝ × Plane) : FourSpace := (W z,0)
  refine ⟨V,(W.continuous.prodMk continuous_const).continuousOn,W₀,?_⟩
  have floor (u : Plane) (hu : u ∈ circle1) : d u = (tube (u,0),0) :=
    (db u hu).trans (attach_on_circle tube hu 0)
  let B (a : ℝ) (z : boundary) := d z.val.1 - d z.val.2 - a • V (a,z.val.2)
  have c₁ : Continuous (fun z : boundary => d z.val.1) :=
    cd.comp_continuous (continuous_fst.comp continuous_subtype_val) (fun z => z.2.1)
  have c₂ : Continuous (fun z : boundary => d z.val.2) :=
    cd.comp_continuous (continuous_snd.comp continuous_subtype_val) (fun z => z.2.2.1)
  have cB : Continuous (fun z : ℝ × boundary => B z.1 z.2) :=
    ((c₁.comp continuous_snd).sub (c₂.comp continuous_snd)).sub (continuous_fst.smul
      ((W.continuous.prodMk continuous_const).comp (by fun_prop)))
  have height (a) (z : boundary) : (B a z).2 = (d z.val.1).2 - (d z.val.2).2 := by
    simp [B,V]
  have pos (a) (z : boundary) (hp : z.val.1 ∉ circle1) : 0 < (B a z).2 := by
    rw [height, floor _ (z.2.2.2.resolve_left hp)]
    simpa using dh _ z.2.1 hp
  have neg (a) (z : boundary) (hq : z.val.2 ∉ circle1) : (B a z).2 < 0 := by
    rw [height, floor _ (z.2.2.2.resolve_right hq)]
    simpa using dh _ z.2.2.1 hq
  have spatial (a : ℝ) (ha : a ∈ Icc (0:ℝ) 1) (z : boundary)
      (hp : z.val.1 ∈ circle1) (hq : z.val.2 ∈ circle1) :
      (B a z).1 = tube (z.val.1,0) - tube (z.val.2,(a,0)) := by
    change (d _).1 - (d _).1 - a • W (a,z.val.2) = _
    rw [floor _ hp, floor _ hq, disp _ hq _ ha]
    dsimp
    abel
  have nB (a : ℝ) (ha : a ∈ Ioc (0:ℝ) 1) (z : boundary) : B a z ≠ 0 := by
    intro he
    have h₂ : (B a z).2 = 0 := congrArg Prod.snd he
    have hp : z.val.1 ∈ circle1 := by_contra fun h => (pos a z h).ne' h₂
    have hq : z.val.2 ∈ circle1 := by_contra fun h => (neg a z h).ne h₂
    have h₁ := congrArg Prod.fst he
    rw [spatial a ⟨ha.1.le,ha.2⟩ z hp hq] at h₁
    have att : attach tube (z.val.1,((0,0):Plane)) = attach tube (z.val.2,(a,0)) := by
      rw [attach_on_circle tube hp, attach_on_circle tube hq]
      exact Prod.ext (sub_eq_zero.mp h₁) rfl
    have eq := hz.2.1 (fiber_mem_collar hp (show (0:ℝ) ∈ Icc 0 1 by norm_num))
      (fiber_mem_collar hq ⟨ha.1.le,ha.2⟩) att
    exact ha.1.ne (congrArg (fun v : Plane × Plane => v.2.1) eq)
  obtain ⟨g,cg,ng,gb⟩ := hz.2.2.2.2
  let half : C(boundary,FourSpace) := ⟨B (1/2),cB.comp (continuous_const.prodMk continuous_id)⟩
  have hhalf : NullOffZero (B (1/2)) := null_of_solid_torus half g cg ng
    (fun z hp hq => (spatial _ (by constructor <;> norm_num) z hp hq).trans (gb _ hp _ hq).symm)
    (pos _) (neg _)
  intro a ha
  let width (t : unitInterval) := a + (t : ℝ) * (1/2-a)
  have width_mem (t) : width t ∈ Ioc (0:ℝ) 1 := by
    dsimp [width]
    constructor
    · linarith [ha.1, mul_nonneg t.2.1 (sub_nonneg.mpr ha.2)]
    · linarith [mul_le_mul_of_nonneg_right t.2.2 (sub_nonneg.mpr ha.2)]
  apply filling_of_null
  apply hhalf.deform (fun z => B (width z.1) z.2)
  · exact cB.comp ((show Continuous (fun z : unitInterval × boundary => width z.1) by dsimp [width]; fun_prop).prodMk continuous_snd)
  · exact fun z => nB _ (width_mem _) _
  · intro x
    simp [width,B]
  · intro x
    simp [width]


end
end Submission.Obl.Piccirillo__bidiskFillingOfZeroFraming

theorem Submission.Piccirillo.bidiskFillingOfZeroFraming : ∀ (J : LeanEval.KnotTheory.Knot) (tube : Submission.Lib.KnotTrace.Plane × Submission.Lib.KnotTrace.Plane → LeanEval.KnotTheory.R3) (d : Submission.Lib.KnotTrace.Plane → Submission.Lib.KnotTrace.FourSpace), Submission.Lib.KnotTrace.IsZeroFraming J tube → ContinuousOn d LeanEval.KnotTheory.disk2 → (∀ u ∈ LeanEval.KnotTheory.circle1, d u = Submission.Lib.KnotTrace.attach tube (u, 0)) → (∀ p ∈ LeanEval.KnotTheory.disk2, p ∉ LeanEval.KnotTheory.circle1 → 0 < (d p).2) → ∃ W : ℝ × Submission.Lib.KnotTrace.Plane → Submission.Lib.KnotTrace.FourSpace, ContinuousOn W (Set.Icc (0 : ℝ) (1 / 2) ×ˢ LeanEval.KnotTheory.disk2) ∧ (∀ u ∈ LeanEval.KnotTheory.circle1, W (0, u) = (fderiv ℝ (fun w : Submission.Lib.KnotTrace.Plane => Submission.Lib.KnotTrace.attach tube (u, w)) 0) (1, 0)) ∧ ∀ h ∈ Set.Ioc (0 : ℝ) (1 / 2), Submission.Lib.Bidisk.HasNonzeroFilling (fun z => d z.1 - d z.2 - h • W (h, z.2)) :=
  Submission.Obl.Piccirillo__bidiskFillingOfZeroFraming.bidisk_filling_of_zero_framing
