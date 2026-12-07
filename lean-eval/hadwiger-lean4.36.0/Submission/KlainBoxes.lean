import Submission.KlainNormalization

open LeanEval.ConvexGeometry
open scoped Classical NNReal Pointwise RealInnerProductSpace

namespace Submission

noncomputable def coordinateBox {n : ℕ} (a : Fin n → ℝ≥0) : ConvexBody (E n) where
  carrier := {x | ∀ i, 0 ≤ x i ∧ x i ≤ (a i : ℝ)}
  convex' := by
    intro x hx y hy u v hu hv huv i
    simp only [Set.mem_setOf_eq] at hx hy ⊢
    simp only [PiLp.add_apply, PiLp.smul_apply]
    constructor
    · exact add_nonneg (mul_nonneg hu (hx i).1) (mul_nonneg hv (hy i).1)
    · calc
        u * x i + v * y i ≤ u * (a i : ℝ) + v * (a i : ℝ) := by
          gcongr <;> simp_all
        _ = (a i : ℝ) := by rw [← add_mul, huv, one_mul]
  isCompact' := by
    let e := EuclideanSpace.equiv (Fin n) ℝ
    have htarget : IsCompact
        (Set.univ.pi fun i : Fin n => Set.Icc (0 : ℝ) (a i : ℝ)) :=
      isCompact_univ_pi fun _ => isCompact_Icc
    have hpre : IsCompact
        (e ⁻¹' (Set.univ.pi fun i : Fin n => Set.Icc (0 : ℝ) (a i : ℝ))) :=
      e.toHomeomorph.isCompact_preimage.mpr htarget
    have heq : e ⁻¹' (Set.univ.pi fun i : Fin n => Set.Icc (0 : ℝ) (a i : ℝ)) =
        {x : E n | ∀ i, 0 ≤ x i ∧ x i ≤ (a i : ℝ)} := by
      ext x
      simp [e, PiLp.coe_continuousLinearEquiv, Pi.le_def, forall_and]
    rw [← heq]
    exact hpre
  nonempty' := ⟨0, by simp⟩

@[simp] theorem mem_coordinateBox {n : ℕ} {a : Fin n → ℝ≥0} {x : E n} :
    x ∈ coordinateBox a ↔ ∀ i, 0 ≤ x i ∧ x i ≤ (a i : ℝ) := Iff.rfl

theorem mem_translateBody_iff {n : ℕ} (K : ConvexBody (E n)) (t x : E n) :
    x ∈ translateBody K t ↔ x - t ∈ K := by
  rw [show x ∈ translateBody K t ↔ x ∈ (translateBody K t : Set (E n)) by rfl,
    coe_translateBody]
  constructor
  · rintro ⟨y, hy, rfl⟩
    simpa using hy
  · intro hx
    exact ⟨x - t, hx, by simp⟩

noncomputable def boxShift {n : ℕ} (i : Fin n) (r : ℝ≥0) : E n :=
  EuclideanSpace.single i (r : ℝ)

@[simp] theorem boxShift_apply_same {n : ℕ} (i : Fin n) (r : ℝ≥0) :
    boxShift i r i = (r : ℝ) := by simp [boxShift]

@[simp] theorem boxShift_apply_of_ne {n : ℕ} (i k : Fin n) (r : ℝ≥0)
    (hki : k ≠ i) :
    boxShift i r k = 0 := by simp [boxShift, hki]

noncomputable def boxSplitParent {n : ℕ} (a : Fin n → ℝ≥0) (i : Fin n)
    (p q : ℝ≥0) : ConvexBody (E n) :=
  coordinateBox (Function.update a i (p + q))

noncomputable def boxSplitLeft {n : ℕ} (a : Fin n → ℝ≥0) (i : Fin n)
    (p : ℝ≥0) : ConvexBody (E n) :=
  coordinateBox (Function.update a i p)

noncomputable def boxSplitRight {n : ℕ} (a : Fin n → ℝ≥0) (i : Fin n)
    (p q : ℝ≥0) : ConvexBody (E n) :=
  translateBody (coordinateBox (Function.update a i q)) (boxShift i p)

noncomputable def boxSplitInterface {n : ℕ} (a : Fin n → ℝ≥0) (i : Fin n)
    (p : ℝ≥0) : ConvexBody (E n) :=
  translateBody (coordinateBox (Function.update a i 0)) (boxShift i p)

theorem boxSplit_union {n : ℕ} (a : Fin n → ℝ≥0) (i : Fin n) (p q : ℝ≥0) :
    (boxSplitParent a i p q : Set (E n)) =
      (boxSplitLeft a i p : Set (E n)) ∪ (boxSplitRight a i p q : Set (E n)) := by
  ext x
  rw [Set.mem_union]
  change x ∈ boxSplitParent a i p q ↔
    x ∈ boxSplitLeft a i p ∨ x ∈ boxSplitRight a i p q
  rw [show x ∈ boxSplitRight a i p q ↔
      x - boxShift i p ∈ coordinateBox (Function.update a i q) from
    mem_translateBody_iff _ _ _]
  change x ∈ coordinateBox (Function.update a i (p + q)) ↔
    x ∈ coordinateBox (Function.update a i p) ∨
      x - boxShift i p ∈ coordinateBox (Function.update a i q)
  rw [mem_coordinateBox, mem_coordinateBox, mem_coordinateBox]
  constructor
  · intro hx
    by_cases hxi : x i ≤ (p : ℝ)
    · left
      intro k
      by_cases hki : k = i
      · subst k
        rw [Function.update_self]
        exact ⟨(hx i).1, hxi⟩
      · have hk := hx k
        rw [Function.update_of_ne hki] at hk ⊢
        exact hk
    · right
      intro k
      by_cases hki : k = i
      · subst k
        have hi := hx i
        simp only [Function.update_self, NNReal.coe_add] at hi
        simp only [PiLp.sub_apply, boxShift_apply_same, Function.update_self]
        have hxi' : (p : ℝ) < x i := lt_of_not_ge hxi
        constructor <;> linarith [hi.1, hi.2]
      · have hk := hx k
        rw [Function.update_of_ne hki] at hk
        simpa only [PiLp.sub_apply, boxShift_apply_of_ne i k p hki, sub_zero,
          Function.update_of_ne hki] using hk
  · rintro (hx | hx)
    · intro k
      by_cases hki : k = i
      · subst k
        have hi := hx i
        rw [Function.update_self] at hi
        rw [Function.update_self, NNReal.coe_add]
        exact ⟨hi.1, hi.2.trans (by linarith [q.2])⟩
      · have hk := hx k
        rw [Function.update_of_ne hki] at hk ⊢
        exact hk
    · intro k
      by_cases hki : k = i
      · subst k
        have hi := hx i
        simp only [PiLp.sub_apply, boxShift_apply_same, Function.update_self] at hi
        rw [Function.update_self, NNReal.coe_add]
        constructor <;> linarith [hi.1, hi.2, p.2]
      · have hk := hx k
        simpa only [PiLp.sub_apply, boxShift_apply_of_ne i k p hki, sub_zero,
          Function.update_of_ne hki] using hk

theorem boxSplit_inter {n : ℕ} (a : Fin n → ℝ≥0) (i : Fin n) (p q : ℝ≥0) :
    (boxSplitInterface a i p : Set (E n)) =
      (boxSplitLeft a i p : Set (E n)) ∩ (boxSplitRight a i p q : Set (E n)) := by
  ext x
  rw [Set.mem_inter_iff]
  change x ∈ boxSplitInterface a i p ↔
    x ∈ boxSplitLeft a i p ∧ x ∈ boxSplitRight a i p q
  rw [show x ∈ boxSplitInterface a i p ↔
      x - boxShift i p ∈ coordinateBox (Function.update a i 0) from
    mem_translateBody_iff _ _ _,
    show x ∈ boxSplitRight a i p q ↔
      x - boxShift i p ∈ coordinateBox (Function.update a i q) from
    mem_translateBody_iff _ _ _]
  change x - boxShift i p ∈ coordinateBox (Function.update a i 0) ↔
    x ∈ coordinateBox (Function.update a i p) ∧
      x - boxShift i p ∈ coordinateBox (Function.update a i q)
  rw [mem_coordinateBox, mem_coordinateBox, mem_coordinateBox]
  constructor
  · intro hx
    constructor
    · intro k
      by_cases hki : k = i
      · subst k
        have hi := hx i
        simp only [PiLp.sub_apply, boxShift_apply_same, Function.update_self,
          NNReal.coe_zero] at hi
        rw [Function.update_self]
        constructor <;> linarith [hi.1, hi.2, p.2]
      · have hk := hx k
        simp only [PiLp.sub_apply, boxShift_apply_of_ne i k p hki, sub_zero,
          Function.update_of_ne hki] at hk ⊢
        exact hk
    · intro k
      by_cases hki : k = i
      · subst k
        have hi := hx i
        rw [Function.update_self] at hi ⊢
        exact ⟨hi.1, hi.2.trans q.2⟩
      · have hk := hx k
        simpa only [Function.update_of_ne hki] using hk
  · rintro ⟨hleft, hright⟩
    intro k
    by_cases hki : k = i
    · subst k
      have hl := hleft i
      have hr := hright i
      simp only [Function.update_self] at hl
      simp only [PiLp.sub_apply, boxShift_apply_same, Function.update_self] at hr ⊢
      constructor <;> linarith [hl.2, hr.1]
    · have hr := hright k
      simpa only [Function.update_of_ne hki] using hr

noncomputable def boxCoordinateHyperplane {n : ℕ} (i : Fin n) (r : ℝ≥0) :
    AffineSubspace ℝ (E n) :=
  AffineSubspace.mk' (boxShift i r) (LinearMap.ker (EuclideanSpace.projₗ i))

@[simp] theorem mem_boxCoordinateHyperplane_iff {n : ℕ}
    (i : Fin n) (r : ℝ≥0) (x : E n) :
    x ∈ boxCoordinateHyperplane i r ↔ x i = (r : ℝ) := by
  rw [boxCoordinateHyperplane, AffineSubspace.mem_mk', LinearMap.mem_ker]
  change (x - boxShift i r) i = 0 ↔ _
  simp [sub_eq_zero]

theorem boxCoordinateHyperplane_ne_top {n : ℕ} (i : Fin n) (r : ℝ≥0) :
    boxCoordinateHyperplane i r ≠ ⊤ := by
  let x : E n := EuclideanSpace.single i ((r : ℝ) + 1)
  have hnot : x ∉ boxCoordinateHyperplane i r := by
    rw [mem_boxCoordinateHyperplane_iff]
    simp [x]
  intro htop
  apply hnot
  rw [htop]
  exact AffineSubspace.mem_top ℝ _ x

theorem boxSplitInterface_affineSpan_ne_top {n : ℕ}
    (a : Fin n → ℝ≥0) (i : Fin n) (p : ℝ≥0) :
    affineSpan ℝ (boxSplitInterface a i p : Set (E n)) ≠ ⊤ := by
  have hsubset : (boxSplitInterface a i p : Set (E n)) ⊆
      boxCoordinateHyperplane i p := by
    intro x hx
    apply (mem_boxCoordinateHyperplane_iff i p x).2
    change x ∈ boxSplitInterface a i p at hx
    rw [show x ∈ boxSplitInterface a i p ↔
        x - boxShift i p ∈ coordinateBox (Function.update a i 0) from
      mem_translateBody_iff _ _ _] at hx
    have hi := (mem_coordinateBox.mp hx) i
    simp only [PiLp.sub_apply, boxShift_apply_same, Function.update_self,
      NNReal.coe_zero] at hi
    linarith
  have hle : affineSpan ℝ (boxSplitInterface a i p : Set (E n)) ≤
      boxCoordinateHyperplane i p := affineSpan_le.mpr hsubset
  intro htop
  apply boxCoordinateHyperplane_ne_top i p
  apply top_unique
  rw [← htop]
  exact hle

theorem simpleValuation_boxSplit {n : ℕ} (f : valuations n)
    (hsimple : IsSimpleValuation (f : ConvexBody (E n) → ℝ))
    (a : Fin n → ℝ≥0) (i : Fin n) (p q : ℝ≥0) :
    (f : ConvexBody (E n) → ℝ) (boxSplitParent a i p q) =
      (f : ConvexBody (E n) → ℝ) (boxSplitLeft a i p) +
        (f : ConvexBody (E n) → ℝ) (coordinateBox (Function.update a i q)) := by
  rcases f.2 with ⟨_, hfadditive, _, hftranslation⟩
  have hadd := hfadditive (boxSplitParent a i p q) (boxSplitInterface a i p)
    (boxSplitLeft a i p) (boxSplitRight a i p q)
    (boxSplit_union a i p q) (boxSplit_inter a i p q)
  have hinterface :
      (f : ConvexBody (E n) → ℝ) (boxSplitInterface a i p) = 0 :=
    hsimple _ (boxSplitInterface_affineSpan_ne_top a i p)
  have hright :
      (f : ConvexBody (E n) → ℝ) (coordinateBox (Function.update a i q)) =
        (f : ConvexBody (E n) → ℝ) (boxSplitRight a i p q) :=
    hftranslation _ _ (boxShift i p) rfl
  linarith

theorem coordinateUnitCube_eq_coordinateBox (n : ℕ) :
    coordinateUnitCube n = coordinateBox (fun _ => 1) := by
  apply ConvexBody.ext
  rw [coe_coordinateUnitCube]
  change parallelepiped ((EuclideanSpace.basisFun (Fin n) ℝ).toBasis) = _
  rw [parallelepiped_basis_eq]
  ext x
  simp [mem_coordinateBox, EuclideanSpace.basisFun_repr]

noncomputable def boxClamp {n : ℕ} (i : Fin n) (r : ℝ≥0) (x : E n) : E n :=
  x + EuclideanSpace.single i (min (x i) (r : ℝ) - x i)

@[simp] theorem boxClamp_apply_same {n : ℕ} (i : Fin n) (r : ℝ≥0) (x : E n) :
    boxClamp i r x i = min (x i) (r : ℝ) := by
  simp [boxClamp]

@[simp] theorem boxClamp_apply_of_ne {n : ℕ} (i j : Fin n) (r : ℝ≥0) (x : E n)
    (hji : j ≠ i) :
    boxClamp i r x j = x j := by
  simp [boxClamp, hji]

theorem boxClamp_mem {n : ℕ} (a : Fin n → ℝ≥0) (i : Fin n) (r s : ℝ≥0)
    {x : E n} (hx : x ∈ coordinateBox (Function.update a i s)) :
    boxClamp i r x ∈ coordinateBox (Function.update a i r) := by
  rw [mem_coordinateBox] at hx ⊢
  intro j
  by_cases hji : j = i
  · subst j
    rw [Function.update_self]
    simp only [boxClamp_apply_same]
    exact ⟨le_min (hx i).1 r.2, min_le_right _ _⟩
  · rw [Function.update_of_ne hji]
    have hj := hx j
    rw [Function.update_of_ne hji] at hj
    simpa only [boxClamp_apply_of_ne i j r x hji] using hj

theorem dist_boxClamp_le {n : ℕ} (i : Fin n) (r s : ℝ≥0) {x : E n}
    (hxupper : x i ≤ (s : ℝ)) (hrs : r ≤ s) :
    dist x (boxClamp i r x) ≤ |(r : ℝ) - (s : ℝ)| := by
  rw [dist_eq_norm]
  rw [show x - boxClamp i r x =
      -EuclideanSpace.single i (min (x i) (r : ℝ) - x i) by simp [boxClamp]]
  simp only [norm_neg, PiLp.norm_single, Real.norm_eq_abs]
  rw [abs_sub_comm]
  by_cases hxr : x i ≤ (r : ℝ)
  · rw [min_eq_left hxr, sub_self, abs_zero]
    exact abs_nonneg _
  · rw [min_eq_right (le_of_not_ge hxr),
      abs_of_nonneg (sub_nonneg.mpr (le_of_not_ge hxr)),
      abs_of_nonpos (sub_nonpos.mpr (mod_cast hrs : (r : ℝ) ≤ s))]
    linarith

theorem dist_coordinateBox_update_le {n : ℕ} (a : Fin n → ℝ≥0) (i : Fin n)
    (r s : ℝ≥0) :
    dist (coordinateBox (Function.update a i r))
      (coordinateBox (Function.update a i s)) ≤ dist r s := by
  rw [NNReal.dist_eq]
  apply Metric.hausdorffDist_le_of_mem_dist (abs_nonneg _)
  · intro x hx
    by_cases hrs : r ≤ s
    · refine ⟨x, ?_, by simp⟩
      change x ∈ coordinateBox (Function.update a i r) at hx
      rw [mem_coordinateBox] at hx
      apply mem_coordinateBox.mpr
      intro j
      by_cases hji : j = i
      · subst j
        have hi := hx i
        rw [Function.update_self] at hi ⊢
        exact ⟨hi.1, hi.2.trans (mod_cast hrs)⟩
      · simpa only [Function.update_of_ne hji] using hx j
    · have hsr : s ≤ r := le_of_not_ge hrs
      refine ⟨boxClamp i s x, boxClamp_mem a i s r hx, ?_⟩
      have hi := (mem_coordinateBox.mp hx) i
      rw [Function.update_self] at hi
      simpa only [abs_sub_comm] using dist_boxClamp_le i s r hi.2 hsr
  · intro x hx
    by_cases hrs : r ≤ s
    · refine ⟨boxClamp i r x, boxClamp_mem a i r s hx, ?_⟩
      have hi := (mem_coordinateBox.mp hx) i
      rw [Function.update_self] at hi
      exact dist_boxClamp_le i r s hi.2 hrs
    · have hsr : s ≤ r := le_of_not_ge hrs
      refine ⟨x, ?_, by simp⟩
      change x ∈ coordinateBox (Function.update a i s) at hx
      rw [mem_coordinateBox] at hx
      apply mem_coordinateBox.mpr
      intro j
      by_cases hji : j = i
      · subst j
        have hi := hx i
        rw [Function.update_self] at hi ⊢
        exact ⟨hi.1, hi.2.trans (mod_cast hsr)⟩
      · simpa only [Function.update_of_ne hji] using hx j

theorem continuous_coordinateBox_update {n : ℕ} (a : Fin n → ℝ≥0) (i : Fin n) :
    Continuous (fun r : ℝ≥0 => coordinateBox (Function.update a i r)) := by
  rw [Metric.continuous_iff]
  intro r ε hε
  refine ⟨ε, hε, fun s hsr => ?_⟩
  exact (dist_coordinateBox_update_le a i s r).trans_lt hsr

noncomputable def boxValueAddHom {n : ℕ} (f : valuations n)
    (hsimple : IsSimpleValuation (f : ConvexBody (E n) → ℝ))
    (a : Fin n → ℝ≥0) (i : Fin n) : ℝ≥0 →+ ℝ where
  toFun r := (f : ConvexBody (E n) → ℝ) (coordinateBox (Function.update a i r))
  map_zero' := by
    have h := simpleValuation_boxSplit f hsimple a i 0 0
    simp only [boxSplitParent, boxSplitLeft, zero_add] at h
    linarith
  map_add' p q := by
    simpa only [boxSplitParent, boxSplitLeft] using simpleValuation_boxSplit f hsimple a i p q

@[simp] theorem boxValueAddHom_apply {n : ℕ} (f : valuations n)
    (hsimple : IsSimpleValuation (f : ConvexBody (E n) → ℝ))
    (a : Fin n → ℝ≥0) (i : Fin n) (r : ℝ≥0) :
    boxValueAddHom f hsimple a i r =
      (f : ConvexBody (E n) → ℝ) (coordinateBox (Function.update a i r)) := rfl

theorem continuous_boxValueAddHom {n : ℕ} (f : valuations n)
    (hsimple : IsSimpleValuation (f : ConvexBody (E n) → ℝ))
    (a : Fin n → ℝ≥0) (i : Fin n) :
    Continuous (boxValueAddHom f hsimple a i) :=
  f.2.1.comp (continuous_coordinateBox_update a i)

noncomputable def nnrealAddHomToReal (g : ℝ≥0 →+ ℝ) : ℝ →+ ℝ where
  toFun x := g x.toNNReal - g (-x).toNNReal
  map_zero' := by simp
  map_add' x y := by
    by_cases hx : 0 ≤ x
    · by_cases hy : 0 ≤ y
      · simp only [Real.toNNReal_add hx hy, Real.toNNReal_of_nonpos (neg_nonpos.mpr hx),
          Real.toNNReal_of_nonpos (neg_nonpos.mpr hy),
          Real.toNNReal_of_nonpos (neg_nonpos.mpr (add_nonneg hx hy)), map_add, map_zero,
          sub_zero]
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
        have hto : (-(x + y)).toNNReal = (-x).toNNReal + (-y).toNNReal := by
          rw [show -(x + y) = -x + -y by ring, Real.toNNReal_add
            (neg_nonneg.mpr hx'.le) (neg_nonneg.mpr hy'.le)]
        simp only [Real.toNNReal_of_nonpos (add_nonpos hx'.le hy'.le),
          Real.toNNReal_of_nonpos hx'.le, Real.toNNReal_of_nonpos hy'.le,
          map_zero, zero_sub]
        rw [hto, map_add]
        ring

@[simp] theorem nnrealAddHomToReal_of_nonneg (g : ℝ≥0 →+ ℝ) {x : ℝ} (hx : 0 ≤ x) :
    nnrealAddHomToReal g x = g x.toNNReal := by
  change g x.toNNReal - g (-x).toNNReal = g x.toNNReal
  rw [Real.toNNReal_of_nonpos (neg_nonpos.mpr hx), map_zero, sub_zero]

theorem continuous_nnrealAddHomToReal (g : ℝ≥0 →+ ℝ) (hg : Continuous g) :
    Continuous (nnrealAddHomToReal g) := by
  exact (hg.comp continuous_real_toNNReal).sub
    (hg.comp (continuous_real_toNNReal.comp continuous_neg))

theorem continuous_nnrealAddHom_apply (g : ℝ≥0 →+ ℝ) (hg : Continuous g) (r : ℝ≥0) :
    g r = (r : ℝ) * g 1 := by
  let h := nnrealAddHomToReal g
  have hlinear := map_real_smul h (continuous_nnrealAddHomToReal g hg) (r : ℝ) (1 : ℝ)
  have hr : ((r : ℝ).toNNReal) = r := by ext; simp
  change h ((r : ℝ) * 1) = (r : ℝ) * h 1 at hlinear
  rw [mul_one] at hlinear
  dsimp only [h] at hlinear
  have hrvalue : nnrealAddHomToReal g (r : ℝ) = g r := by
    exact (nnrealAddHomToReal_of_nonneg g r.2).trans (congrArg g hr)
  have honevalue : nnrealAddHomToReal g (1 : ℝ) = g 1 := by
    exact (nnrealAddHomToReal_of_nonneg g zero_le_one).trans
      (congrArg g Real.toNNReal_one)
  rw [hrvalue, honevalue] at hlinear
  exact hlinear

theorem simpleValuation_coordinateBox_update {n : ℕ} (f : valuations n)
    (hsimple : IsSimpleValuation (f : ConvexBody (E n) → ℝ))
    (a : Fin n → ℝ≥0) (i : Fin n) (r : ℝ≥0) :
    (f : ConvexBody (E n) → ℝ) (coordinateBox (Function.update a i r)) =
      (r : ℝ) *
        (f : ConvexBody (E n) → ℝ) (coordinateBox (Function.update a i 1)) := by
  exact continuous_nnrealAddHom_apply (boxValueAddHom f hsimple a i)
    (continuous_boxValueAddHom f hsimple a i) r

def partialBoxSides {n : ℕ} (a : Fin n → ℝ≥0) (s : Finset (Fin n)) : Fin n → ℝ≥0 :=
  fun i => if i ∈ s then a i else 1

theorem update_partialBoxSides_insert {n : ℕ} (a : Fin n → ℝ≥0)
    (s : Finset (Fin n)) (i : Fin n) :
    Function.update (partialBoxSides a s) i (a i) = partialBoxSides a (insert i s) := by
  funext j
  by_cases hji : j = i
  · subst j
    simp [partialBoxSides]
  · simp [partialBoxSides, hji]

theorem update_partialBoxSides_one {n : ℕ} (a : Fin n → ℝ≥0)
    (s : Finset (Fin n)) (i : Fin n) (hi : i ∉ s) :
    Function.update (partialBoxSides a s) i 1 = partialBoxSides a s := by
  funext j
  by_cases hji : j = i
  · subst j
    simp [partialBoxSides, hi]
  · simp [Function.update_of_ne hji]

theorem simpleValuation_partialCoordinateBox {n : ℕ} (f : valuations n)
    (hsimple : IsSimpleValuation (f : ConvexBody (E n) → ℝ))
    (a : Fin n → ℝ≥0) (s : Finset (Fin n)) :
    (f : ConvexBody (E n) → ℝ) (coordinateBox (partialBoxSides a s)) =
      (∏ i ∈ s, (a i : ℝ)) *
        (f : ConvexBody (E n) → ℝ) (coordinateBox (fun _ => 1)) := by
  induction s using Finset.induction_on with
  | empty =>
      rw [show partialBoxSides a ∅ = fun _ => 1 by funext; simp [partialBoxSides]]
      simp
  | @insert i s hi ih =>
      rw [← update_partialBoxSides_insert a s i,
        simpleValuation_coordinateBox_update f hsimple (partialBoxSides a s) i (a i),
        update_partialBoxSides_one a s i hi, ih, Finset.prod_insert hi]
      ring

theorem simpleValuation_coordinateBox {n : ℕ} (f : valuations n)
    (hsimple : IsSimpleValuation (f : ConvexBody (E n) → ℝ))
    (a : Fin n → ℝ≥0) :
    (f : ConvexBody (E n) → ℝ) (coordinateBox a) =
      (∏ i, (a i : ℝ)) *
        (f : ConvexBody (E n) → ℝ) (coordinateUnitCube n) := by
  have h := simpleValuation_partialCoordinateBox f hsimple a Finset.univ
  rw [show partialBoxSides a Finset.univ = a by ext; simp [partialBoxSides]] at h
  simpa only [coordinateUnitCube_eq_coordinateBox] using h

theorem normalizeSimpleValuation_coordinateBox {n : ℕ} (f : valuations n)
    (hsimple : IsSimpleValuation (f : ConvexBody (E n) → ℝ))
    (a : Fin n → ℝ≥0) :
    (normalizeSimpleValuation f : ConvexBody (E n) → ℝ) (coordinateBox a) = 0 := by
  rw [simpleValuation_coordinateBox (normalizeSimpleValuation f)
    (normalizeSimpleValuation_isSimple f hsimple), normalizeSimpleValuation_cube, mul_zero]

noncomputable def orthogonalBox {n : ℕ} (e : E n ≃ₗᵢ[ℝ] E n)
    (a : Fin n → ℝ≥0) : ConvexBody (E n) :=
  linearIsometryBody e (coordinateBox a)

@[simp] theorem coe_orthogonalBox {n : ℕ} (e : E n ≃ₗᵢ[ℝ] E n)
    (a : Fin n → ℝ≥0) :
    (orthogonalBox e a : Set (E n)) = e '' (coordinateBox a : Set (E n)) := rfl

@[simp] theorem valuation_linearIsometryBody {n : ℕ} (f : valuations n)
    (e : E n ≃ₗᵢ[ℝ] E n) (K : ConvexBody (E n)) :
    (f : ConvexBody (E n) → ℝ) (linearIsometryBody e K) =
      (f : ConvexBody (E n) → ℝ) K := by
  exact f.2.2.2.1 K (linearIsometryBody e K) e rfl

@[simp] theorem valuation_translateBody {n : ℕ} (f : valuations n)
    (K : ConvexBody (E n)) (t : E n) :
    (f : ConvexBody (E n) → ℝ) (translateBody K t) =
      (f : ConvexBody (E n) → ℝ) K := by
  exact (f.2.2.2.2 K (translateBody K t) t rfl).symm

@[simp] theorem simpleValuation_orthogonalBox {n : ℕ} (f : valuations n)
    (hsimple : IsSimpleValuation (f : ConvexBody (E n) → ℝ))
    (e : E n ≃ₗᵢ[ℝ] E n) (a : Fin n → ℝ≥0) :
    (f : ConvexBody (E n) → ℝ) (orthogonalBox e a) =
      (∏ i, (a i : ℝ)) *
        (f : ConvexBody (E n) → ℝ) (coordinateUnitCube n) := by
  rw [orthogonalBox, valuation_linearIsometryBody,
    simpleValuation_coordinateBox f hsimple a]

theorem normalizeSimpleValuation_orthogonalBox {n : ℕ} (f : valuations n)
    (hsimple : IsSimpleValuation (f : ConvexBody (E n) → ℝ))
    (e : E n ≃ₗᵢ[ℝ] E n) (a : Fin n → ℝ≥0) :
    (normalizeSimpleValuation f : ConvexBody (E n) → ℝ) (orthogonalBox e a) = 0 := by
  rw [orthogonalBox, valuation_linearIsometryBody,
    normalizeSimpleValuation_coordinateBox f hsimple a]

theorem normalizeSimpleValuation_translatedOrthogonalBox {n : ℕ} (f : valuations n)
    (hsimple : IsSimpleValuation (f : ConvexBody (E n) → ℝ))
    (e : E n ≃ₗᵢ[ℝ] E n) (a : Fin n → ℝ≥0) (t : E n) :
    (normalizeSimpleValuation f : ConvexBody (E n) → ℝ)
      (translateBody (orthogonalBox e a) t) = 0 := by
  rw [valuation_translateBody, normalizeSimpleValuation_orthogonalBox f hsimple e a]

end Submission
