import Submission.RankInduction
import Submission.ZeroDimensional
open LeanEval.ConvexGeometry
open scoped Classical NNReal Pointwise
namespace Submission
noncomputable def intervalBody (c : ℝ) (r : ℝ≥0) : ConvexBody (E 1) where
  carrier := Metric.closedBall (EuclideanSpace.single 0 c) r
  convex' := convex_closedBall _ _
  isCompact' := isCompact_closedBall _ _
  nonempty' := ⟨EuclideanSpace.single 0 c, Metric.mem_closedBall_self (NNReal.zero_le_coe)⟩

@[simp] theorem mem_intervalBody_iff (c : ℝ) (r : ℝ≥0) (x : E 1) :
    x ∈ intervalBody c r ↔ c - r ≤ x 0 ∧ x 0 ≤ c + r := by
  change dist x (EuclideanSpace.single 0 c) ≤ (r : ℝ) ↔ _
  rw [dist_eq_norm, EuclideanSpace.norm_eq]
  simp only [Fin.sum_univ_one, Real.sqrt_sq_eq_abs, Real.norm_eq_abs, abs_abs, PiLp.sub_apply, PiLp.single_apply, if_pos]
  change |x 0 - c| ≤ (r : ℝ) ↔ _
  rw [abs_le]
  constructor <;> rintro ⟨h₁, h₂⟩ <;> constructor <;> linarith
end Submission

namespace Submission

theorem intervalBody_add_union (a b : ℝ≥0) :
    (intervalBody 0 (a + b) : Set (E 1)) =
      (intervalBody (-(b : ℝ)) a : Set (E 1)) ∪
        (intervalBody (a : ℝ) b : Set (E 1)) := by
  ext x
  change (x ∈ intervalBody 0 (a + b) ↔ x ∈ intervalBody (-(b : ℝ)) a ∨ x ∈ intervalBody (a : ℝ) b)
  rw [mem_intervalBody_iff, mem_intervalBody_iff, mem_intervalBody_iff]
  simp only [NNReal.coe_add, zero_sub, zero_add]
  have ha : 0 ≤ (a : ℝ) := a.2
  have hb : 0 ≤ (b : ℝ) := b.2
  constructor
  · rintro ⟨hlower, hupper⟩
    by_cases hx : x 0 ≤ (a : ℝ) - b
    · left
      constructor <;> linarith [ha, hb]
    · right
      constructor <;> linarith [ha, hb]
  · rintro (h | h) <;> constructor <;>
      linarith [h.1, h.2, ha, hb]

theorem intervalBody_add_inter (a b : ℝ≥0) :
    (intervalBody ((a : ℝ) - b) 0 : Set (E 1)) =
      (intervalBody (-(b : ℝ)) a : Set (E 1)) ∩
        (intervalBody (a : ℝ) b : Set (E 1)) := by
  ext x
  change (x ∈ intervalBody ((a : ℝ) - b) 0 ↔ x ∈ intervalBody (-(b : ℝ)) a ∧ x ∈ intervalBody (a : ℝ) b)
  rw [mem_intervalBody_iff, mem_intervalBody_iff, mem_intervalBody_iff]
  simp only [NNReal.coe_zero, sub_zero, add_zero]
  have ha : 0 ≤ (a : ℝ) := a.2
  have hb : 0 ≤ (b : ℝ) := b.2
  constructor
  · rintro ⟨hlower, hupper⟩
    have hx : x 0 = (a : ℝ) - b := le_antisymm hupper hlower
    constructor <;> constructor <;>
      linarith [ha, hb]
  · rintro ⟨hleft, hright⟩
    constructor <;> linarith [hleft.1, hleft.2, hright.1, hright.2]

end Submission

namespace Submission

theorem intervalBody_translation (c : ℝ) (r : ℝ≥0) :
    (intervalBody c r : Set (E 1)) =
      (fun x ↦ x + EuclideanSpace.single 0 c) '' (intervalBody 0 r : Set (E 1)) := by
  ext x
  constructor
  · intro hx
    let y : E 1 := x - EuclideanSpace.single 0 c
    refine ⟨y, ?_, by simp [y]⟩
    change y ∈ intervalBody 0 r
    rw [mem_intervalBody_iff]
    change x ∈ intervalBody c r at hx
    rw [mem_intervalBody_iff] at hx
    dsimp [y]
    simp only [Pi.single_eq_same, zero_sub, zero_add]
    constructor <;> linarith [hx.1, hx.2]
  · rintro ⟨y, hy, rfl⟩
    change y + EuclideanSpace.single 0 c ∈ intervalBody c r
    rw [mem_intervalBody_iff]
    change y ∈ intervalBody 0 r at hy
    rw [mem_intervalBody_iff] at hy
    change c - (r : ℝ) ≤ y 0 + c ∧ y 0 + c ≤ c + (r : ℝ)
    constructor <;> linarith [hy.1, hy.2]

end Submission

namespace Submission

theorem intervalBody_zero_affineSpan_ne_top (c : ℝ) :
    affineSpan ℝ (intervalBody c 0 : Set (E 1)) ≠ ⊤ := by
  have hset : (intervalBody c 0 : Set (E 1)) = {EuclideanSpace.single 0 c} := by
    ext x
    simp [intervalBody]
  rw [hset]
  intro htop
  let q : E 1 := EuclideanSpace.single 0 (c + 1)
  have hq : q ∈ affineSpan ℝ ({EuclideanSpace.single 0 c} : Set (E 1)) := by
    rw [htop]
    exact AffineSubspace.mem_top ℝ _ q
  rw [AffineSubspace.mem_affineSpan_singleton] at hq
  have hcoord := congrArg (fun x : E 1 ↦ x 0) hq
  simp [q] at hcoord

end Submission

namespace Submission

theorem intervalValue_additive (f : valuations 1)
    (hsimple : IsSimpleValuation (f : ConvexBody (E 1) → ℝ)) (a b : ℝ≥0) :
    (f : ConvexBody (E 1) → ℝ) (intervalBody 0 (a + b)) =
      (f : ConvexBody (E 1) → ℝ) (intervalBody 0 a) +
        (f : ConvexBody (E 1) → ℝ) (intervalBody 0 b) := by
  rcases f.2 with ⟨_, hfadditive, _, hftranslation⟩
  have hadd := hfadditive (intervalBody 0 (a + b))
    (intervalBody ((a : ℝ) - b) 0) (intervalBody (-(b : ℝ)) a)
    (intervalBody (a : ℝ) b) (intervalBody_add_union a b) (intervalBody_add_inter a b)
  have hpoint : (f : ConvexBody (E 1) → ℝ) (intervalBody ((a : ℝ) - b) 0) = 0 :=
    hsimple _ (intervalBody_zero_affineSpan_ne_top _)
  have hleft : (f : ConvexBody (E 1) → ℝ) (intervalBody 0 a) =
      (f : ConvexBody (E 1) → ℝ) (intervalBody (-(b : ℝ)) a) :=
    hftranslation _ _ (EuclideanSpace.single 0 (-(b : ℝ)))
      (intervalBody_translation (-(b : ℝ)) a)
  have hright : (f : ConvexBody (E 1) → ℝ) (intervalBody 0 b) =
      (f : ConvexBody (E 1) → ℝ) (intervalBody (a : ℝ) b) :=
    hftranslation _ _ (EuclideanSpace.single 0 (a : ℝ))
      (intervalBody_translation (a : ℝ) b)
  linarith

end Submission

namespace Submission

theorem intervalBody_zero_eq_smul_unitBall (r : ℝ≥0) :
    intervalBody 0 r = r • Helpers.unitBall 1 := by
  apply ConvexBody.ext
  change Metric.closedBall (EuclideanSpace.single 0 0) (r : ℝ) =
    (r : ℝ) • Metric.closedBall (0 : E 1) 1
  have hz : EuclideanSpace.single (0 : Fin 1) (0 : ℝ) = 0 := by
    apply PiLp.ext
    intro i
    simp [PiLp.single_apply]
  rw [hz]
  simpa [Real.norm_of_nonneg r.2] using (smul_unitClosedBall (E := E 1) (r : ℝ)).symm

end Submission

namespace Submission

theorem dist_intervalBody_zero_le (r s : ℝ≥0) :
    dist (intervalBody 0 r) (intervalBody 0 s) ≤ dist r s := by
  rw [intervalBody_zero_eq_smul_unitBall, intervalBody_zero_eq_smul_unitBall]
  change Metric.hausdorffDist
    ((r : ℝ) • (Helpers.unitBall 1 : Set (E 1)))
    ((s : ℝ) • (Helpers.unitBall 1 : Set (E 1))) ≤ dist r s
  rw [NNReal.dist_eq]
  apply Metric.hausdorffDist_le_of_mem_dist (abs_nonneg _)
  · intro x hx
    obtain ⟨z, hz, rfl⟩ := Set.mem_smul_set.mp hx
    refine ⟨(s : ℝ) • z, Set.mem_smul_set.mpr ⟨z, hz, rfl⟩, ?_⟩
    rw [dist_eq_norm, ← sub_smul]
    calc
      ‖((r : ℝ) - s) • z‖ = |(r : ℝ) - s| * ‖z‖ := by rw [norm_smul, Real.norm_eq_abs]
      _ ≤ |(r : ℝ) - s| * 1 := by
        gcongr
        simpa [dist_eq_norm] using Metric.mem_closedBall.mp hz
      _ = |(r : ℝ) - s| := mul_one _
  · intro x hx
    obtain ⟨z, hz, rfl⟩ := Set.mem_smul_set.mp hx
    refine ⟨(r : ℝ) • z, Set.mem_smul_set.mpr ⟨z, hz, rfl⟩, ?_⟩
    rw [dist_eq_norm, ← sub_smul]
    calc
      ‖((s : ℝ) - r) • z‖ = |(s : ℝ) - r| * ‖z‖ := by rw [norm_smul, Real.norm_eq_abs]
      _ ≤ |(s : ℝ) - r| * 1 := by
        gcongr
        simpa [dist_eq_norm] using Metric.mem_closedBall.mp hz
      _ = |(r : ℝ) - s| := by rw [mul_one, abs_sub_comm]

theorem continuous_intervalBody_zero :
    Continuous (fun r : ℝ≥0 ↦ intervalBody 0 r) := by
  rw [Metric.continuous_iff]
  intro r ε hε
  exact ⟨ε, hε, fun s hsr ↦ (dist_intervalBody_zero_le s r).trans_lt hsr⟩

end Submission

namespace Submission

noncomputable def intervalValueAddHom (f : valuations 1)
    (hsimple : IsSimpleValuation (f : ConvexBody (E 1) → ℝ)) : ℝ≥0 →+ ℝ where
  toFun r := (f : ConvexBody (E 1) → ℝ) (intervalBody 0 r)
  map_zero' := by
    have h := intervalValue_additive f hsimple 0 0
    change (f : ConvexBody (E 1) → ℝ) (intervalBody 0 0) = 0
    have h' : (f : ConvexBody (E 1) → ℝ) (intervalBody 0 0) =
        (f : ConvexBody (E 1) → ℝ) (intervalBody 0 0) +
          (f : ConvexBody (E 1) → ℝ) (intervalBody 0 0) := by
      simpa only [zero_add] using h
    linarith
  map_add' := intervalValue_additive f hsimple

@[simp]
theorem intervalValueAddHom_apply (f : valuations 1)
    (hsimple : IsSimpleValuation (f : ConvexBody (E 1) → ℝ)) (r : ℝ≥0) :
    intervalValueAddHom f hsimple r =
      (f : ConvexBody (E 1) → ℝ) (intervalBody 0 r) :=
  rfl

theorem continuous_intervalValueAddHom (f : valuations 1)
    (hsimple : IsSimpleValuation (f : ConvexBody (E 1) → ℝ)) :
    Continuous (intervalValueAddHom f hsimple) :=
  f.2.1.comp continuous_intervalBody_zero

noncomputable def intervalValueRealAddHom (f : valuations 1)
    (hsimple : IsSimpleValuation (f : ConvexBody (E 1) → ℝ)) : ℝ →+ ℝ where
  toFun x := intervalValueAddHom f hsimple x.toNNReal -
    intervalValueAddHom f hsimple (-x).toNNReal
  map_zero' := by simp
  map_add' x y := by
    let g := intervalValueAddHom f hsimple
    by_cases hx : 0 ≤ x
    · by_cases hy : 0 ≤ y
      · simp only [Real.toNNReal_add hx hy, Real.toNNReal_of_nonpos (neg_nonpos.mpr hx),
          Real.toNNReal_of_nonpos (neg_nonpos.mpr hy),
          Real.toNNReal_of_nonpos (neg_nonpos.mpr (add_nonneg hx hy)), map_add, map_zero, sub_zero]
      · have hy' : y < 0 := lt_of_not_ge hy
        by_cases hxy : 0 ≤ x + y
        · have hdecomp : x = (x + y) + (-y) := by ring
          have hto : x.toNNReal = (x + y).toNNReal + (-y).toNNReal := by
            calc
              x.toNNReal = ((x + y) + (-y)).toNNReal := congrArg Real.toNNReal hdecomp
              _ = (x + y).toNNReal + (-y).toNNReal :=
                Real.toNNReal_add hxy (neg_nonneg.mpr hy'.le)
          simp only [Real.toNNReal_of_nonpos (neg_nonpos.mpr hx),
            Real.toNNReal_of_nonpos hy'.le, Real.toNNReal_of_nonpos (neg_nonpos.mpr hxy),
            map_zero, sub_zero, zero_sub]
          rw [hto, map_add]
          ring
        · have hxy' : x + y < 0 := lt_of_not_ge hxy
          have hdecomp : -y = x + (-(x + y)) := by ring
          have hto : (-y).toNNReal = x.toNNReal + (-(x + y)).toNNReal := by
            rw [← Real.toNNReal_add hx (neg_nonneg.mpr hxy'.le), hdecomp]
          simp only [Real.toNNReal_of_nonpos hxy'.le,
            Real.toNNReal_of_nonpos (neg_nonpos.mpr hx), Real.toNNReal_of_nonpos hy'.le,
            map_zero, sub_zero, zero_sub]
          rw [hto, map_add]
          ring
    · have hx' : x < 0 := lt_of_not_ge hx
      by_cases hy : 0 ≤ y
      · by_cases hxy : 0 ≤ x + y
        · have hdecomp : y = (x + y) + (-x) := by ring
          have hto : y.toNNReal = (x + y).toNNReal + (-x).toNNReal := by
            calc
              y.toNNReal = ((x + y) + (-x)).toNNReal := congrArg Real.toNNReal hdecomp
              _ = (x + y).toNNReal + (-x).toNNReal :=
                Real.toNNReal_add hxy (neg_nonneg.mpr hx'.le)
          simp only [Real.toNNReal_of_nonpos hx'.le,
            Real.toNNReal_of_nonpos (neg_nonpos.mpr hy),
            Real.toNNReal_of_nonpos (neg_nonpos.mpr hxy), map_zero, sub_zero, zero_sub]
          rw [hto, map_add]
          ring
        · have hxy' : x + y < 0 := lt_of_not_ge hxy
          have hdecomp : -x = y + (-(x + y)) := by ring
          have hto : (-x).toNNReal = y.toNNReal + (-(x + y)).toNNReal := by
            rw [← Real.toNNReal_add hy (neg_nonneg.mpr hxy'.le), hdecomp]
          simp only [Real.toNNReal_of_nonpos hxy'.le,
            Real.toNNReal_of_nonpos hx'.le, Real.toNNReal_of_nonpos (neg_nonpos.mpr hy),
            map_zero, sub_zero, zero_sub]
          rw [hto, map_add]
          ring
      · have hy' : y < 0 := lt_of_not_ge hy
        have hnegadd : 0 ≤ -x + -y := by linarith
        have hto : (-(x + y)).toNNReal = (-x).toNNReal + (-y).toNNReal := by
          rw [show -(x + y) = -x + -y by ring, Real.toNNReal_add
            (neg_nonneg.mpr hx'.le) (neg_nonneg.mpr hy'.le)]
        simp only [Real.toNNReal_of_nonpos (add_nonpos hx'.le hy'.le),
          Real.toNNReal_of_nonpos hx'.le, Real.toNNReal_of_nonpos hy'.le,
          map_zero, zero_sub]
        rw [hto, map_add]
        ring

@[simp]
theorem intervalValueRealAddHom_of_nonneg (f : valuations 1)
    (hsimple : IsSimpleValuation (f : ConvexBody (E 1) → ℝ)) {x : ℝ} (hx : 0 ≤ x) :
    intervalValueRealAddHom f hsimple x = intervalValueAddHom f hsimple x.toNNReal := by
  change intervalValueAddHom f hsimple x.toNNReal -
    intervalValueAddHom f hsimple (-x).toNNReal = intervalValueAddHom f hsimple x.toNNReal
  rw [Real.toNNReal_of_nonpos (neg_nonpos.mpr hx), map_zero, sub_zero]

theorem continuous_intervalValueRealAddHom (f : valuations 1)
    (hsimple : IsSimpleValuation (f : ConvexBody (E 1) → ℝ)) :
    Continuous (intervalValueRealAddHom f hsimple) := by
  exact ((continuous_intervalValueAddHom f hsimple).comp continuous_real_toNNReal).sub
    ((continuous_intervalValueAddHom f hsimple).comp
      (continuous_real_toNNReal.comp continuous_neg))

end Submission

namespace Submission

theorem intervalValue_linear (f : valuations 1)
    (hsimple : IsSimpleValuation (f : ConvexBody (E 1) → ℝ)) (r : ℝ≥0) :
    (f : ConvexBody (E 1) → ℝ) (intervalBody 0 r) =
      (r : ℝ) * (f : ConvexBody (E 1) → ℝ) (intervalBody 0 1) := by
  let h := intervalValueRealAddHom f hsimple
  have hlinear := map_real_smul h (continuous_intervalValueRealAddHom f hsimple) (r : ℝ) (1 : ℝ)
  have hr : ((r : ℝ).toNNReal) = r := by ext; simp
  change intervalValueAddHom f hsimple r = (r : ℝ) * intervalValueAddHom f hsimple 1
  change h ((r : ℝ) * 1) = (r : ℝ) * h 1 at hlinear
  dsimp only [h] at hlinear
  rw [mul_one] at hlinear
  have hrvalue := intervalValueRealAddHom_of_nonneg f hsimple (x := (r : ℝ)) r.2
  have honevalue := intervalValueRealAddHom_of_nonneg f hsimple (x := (1 : ℝ)) zero_le_one
  rw [hrvalue, honevalue] at hlinear
  simpa only [hr, Real.toNNReal_one, smul_eq_mul] using hlinear

end Submission

namespace Submission

theorem exists_eq_intervalBody (K : ConvexBody (E 1)) :
    ∃ (c : ℝ) (r : ℝ≥0), K = intervalBody c r := by
  obtain ⟨p, hpK, hpmin⟩ : ∃ p ∈ K, IsMinOn (fun x : E 1 ↦ x 0) K p :=
    K.isCompact.exists_isMinOn K.nonempty ((PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0).continuousOn)
  obtain ⟨q, hqK, hqmax⟩ : ∃ q ∈ K, IsMaxOn (fun x : E 1 ↦ x 0) K q :=
    K.isCompact.exists_isMaxOn K.nonempty ((PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0).continuousOn)
  have hpq : p 0 ≤ q 0 := hpmin hqK
  let c : ℝ := (p 0 + q 0) / 2
  let r : ℝ≥0 := ⟨(q 0 - p 0) / 2, by linarith⟩
  refine ⟨c, r, ConvexBody.ext ?_⟩
  ext x
  change (x ∈ K ↔ x ∈ intervalBody c r)
  rw [mem_intervalBody_iff]
  have hleft : c - (r : ℝ) = p 0 := by
    change (p 0 + q 0) / 2 - (q 0 - p 0) / 2 = p 0
    ring
  have hright : c + (r : ℝ) = q 0 := by
    change (p 0 + q 0) / 2 + (q 0 - p 0) / 2 = q 0
    ring
  rw [hleft, hright]
  constructor
  · intro hxK
    exact ⟨hpmin hxK, hqmax hxK⟩
  · rintro ⟨hpx, hxq⟩
    by_cases hpqeq : p 0 = q 0
    · have hxp : x = p := by
        apply PiLp.ext
        intro i
        have hi : i = 0 := Subsingleton.elim _ _
        subst i
        linarith
      simpa [hxp] using hpK
    · have hpqlt : p 0 < q 0 := lt_of_le_of_ne hpq hpqeq
      let t : ℝ := (x 0 - p 0) / (q 0 - p 0)
      have ht : t ∈ Set.Icc (0 : ℝ) 1 := by
        constructor
        · exact div_nonneg (sub_nonneg.mpr hpx) (sub_nonneg.mpr hpq)
        · rw [div_le_one (sub_pos.mpr hpqlt)]
          linarith
      have hline : AffineMap.lineMap p q t = x := by
        apply PiLp.ext
        intro i
        fin_cases i
        simp only [AffineMap.lineMap_apply_module]
        dsimp [t]
        field_simp
        ring
      rw [← hline]
      exact K.convex.segment_subset hpK hqK (lineMap_mem_segment (𝕜 := ℝ) p q ht)

end Submission

namespace Submission

theorem simpleValuation_eq_smul_volume_one (f : valuations 1)
    (hsimple : IsSimpleValuation (f : ConvexBody (E 1) → ℝ)) :
    ∃ c : ℝ, f = c • intrinsicValuation 1 (Fin.last 1) := by
  let unitVolume := Helpers.convexBodyVolume (Helpers.unitBall 1)
  let unitValue := (f : ConvexBody (E 1) → ℝ) (Helpers.unitBall 1)
  refine ⟨unitValue / unitVolume, ?_⟩
  apply Subtype.ext
  funext K
  obtain ⟨center, radius, rfl⟩ := exists_eq_intervalBody K
  rcases f.2 with ⟨_, _, _, hftranslation⟩
  have htranslate : (f : ConvexBody (E 1) → ℝ) (intervalBody 0 radius) =
      (f : ConvexBody (E 1) → ℝ) (intervalBody center radius) :=
    hftranslation _ _ (EuclideanSpace.single 0 center)
      (intervalBody_translation center radius)
  have hunit : intervalBody 0 1 = Helpers.unitBall 1 := by
    simpa using intervalBody_zero_eq_smul_unitBall (1 : ℝ≥0)
  have hvalue : (f : ConvexBody (E 1) → ℝ) (intervalBody center radius) =
      (radius : ℝ) * unitValue := by
    rw [← htranslate, intervalValue_linear f hsimple radius, hunit]
  have hvolumeTranslate : Helpers.convexBodyVolume (intervalBody center radius) =
      Helpers.convexBodyVolume (intervalBody 0 radius) := by
    exact (Helpers.convexBodyVolume_translation_invariant
      (intervalBody 0 radius) (intervalBody center radius)
      (EuclideanSpace.single 0 center) (intervalBody_translation center radius)).symm
  have hvolume : Helpers.convexBodyVolume (intervalBody center radius) =
      (radius : ℝ) * unitVolume := by
    rw [hvolumeTranslate, intervalBody_zero_eq_smul_unitBall,
      Helpers.convexBodyVolume_smul]
    simp only [pow_one, unitVolume]
  have hunitVolume : unitVolume ≠ 0 :=
    ne_of_gt (Helpers.convexBodyVolume_unitBall_pos 1)
  change (f : ConvexBody (E 1) → ℝ) (intervalBody center radius) =
    (unitValue / unitVolume) *
      intrinsicVolumeCandidate 1 (Fin.last 1) (intervalBody center radius)
  rw [intrinsicVolumeCandidate_top, hvalue, hvolume]
  field_simp

theorem hadwiger_one : Module.finrank ℝ (valuations 1) = 2 := by
  have hclass : ∀ f : valuations 1,
      IsSimpleValuation (f : ConvexBody (E 1) → ℝ) →
        ∃ c : ℝ, f = c • intrinsicValuation 1 (Fin.last 1) :=
    simpleValuation_eq_smul_volume_one
  simpa using hadwiger_succ_of_simple_classification 0 hclass hadwiger_zero

end Submission
