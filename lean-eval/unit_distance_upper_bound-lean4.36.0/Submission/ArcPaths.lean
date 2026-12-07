import Submission.CircleArcs

namespace Submission.ArcPaths

open scoped Classical
open Submission.CircleArcs

abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- A unit displacement from `c`, regarded as a point of the standard
circle. -/
noncomputable def unitDirection (c p : Plane) (hp : dist p c = 1) : Circle :=
  ⟨Submission.Transport.planeEquiv (p - c), by
    apply mem_sphere_zero_iff_norm.2
    rw [LinearIsometryEquiv.norm_map, ← dist_eq_norm]
    exact hp⟩

@[simp]
lemma unitDirection_val (c p : Plane) (hp : dist p c = 1) :
    ((unitDirection c p hp : Circle) : ℂ) =
      Submission.Transport.planeEquiv (p - c) :=
  rfl

@[simp]
lemma unitDirection_arg (c p : Plane) (hp : dist p c = 1) :
    Complex.arg (unitDirection c p hp : ℂ) = angleFrom c p :=
  rfl

/-- Translate the standard circle back to the unit circle centered at `c`. -/
noncomputable def recenter (c : Plane) (z : Circle) : Plane :=
  c + Submission.Transport.planeEquiv.symm (z : ℂ)

lemma continuous_recenter (c : Plane) : Continuous (recenter c) :=
  continuous_const.add
    (Submission.Transport.planeEquiv.symm.continuous.comp continuous_subtype_val)

lemma recenter_injective (c : Plane) : Function.Injective (recenter c) := by
  intro z w hzw
  apply Circle.ext
  apply Submission.Transport.planeEquiv.symm.injective
  change c + Submission.Transport.planeEquiv.symm (z : ℂ) =
    c + Submission.Transport.planeEquiv.symm (w : ℂ) at hzw
  exact add_left_cancel hzw

@[simp]
lemma recenter_unitDirection (c p : Plane) (hp : dist p c = 1) :
    recenter c (unitDirection c p hp) = p := by
  change c + Submission.Transport.planeEquiv.symm
      (Submission.Transport.planeEquiv (p - c)) = p
  rw [Submission.Transport.planeEquiv.symm_apply_apply]
  abel

/-- The positively oriented parametrized path of one selected circular arc. -/
noncomputable def arcPath
    (P : Finset Plane) (a : Σ _c : Plane, Plane × Plane)
    (ha : a ∈ arcWitnesses P) : Path a.2.1 a.2.2 := by
  have hleft : dist a.2.1 a.1 = 1 :=
    (Finset.mem_filter.1 (arcWitness_left_mem_neighbors P ha)).2.2
  have hright : dist a.2.2 a.1 = 1 :=
    (Finset.mem_filter.1 (arcWitness_right_mem_neighbors P ha)).2.2
  exact
    ((Circle.path (unitDirection a.1 a.2.1 hleft)
      (unitDirection a.1 a.2.2 hright)).map
        (continuous_recenter a.1)).cast
      (recenter_unitDirection a.1 a.2.1 hleft).symm
      (recenter_unitDirection a.1 a.2.2 hright).symm

@[simp]
lemma arcPath_apply
    (P : Finset Plane) (a : Σ _c : Plane, Plane × Plane)
    (ha : a ∈ arcWitnesses P) (t : unitInterval) :
    arcPath P a ha t =
      recenter a.1
        (Circle.path
          (unitDirection a.1 a.2.1
            (Finset.mem_filter.1
              (arcWitness_left_mem_neighbors P ha)).2.2)
          (unitDirection a.1 a.2.2
            (Finset.mem_filter.1
              (arcWitness_right_mem_neighbors P ha)).2.2) t) :=
  rfl

lemma arcPath_injective
    (P : Finset Plane) (a : Σ _c : Plane, Plane × Plane)
    (ha : a ∈ arcWitnesses P) :
    Function.Injective (arcPath P a ha) := by
  have hleft : dist a.2.1 a.1 = 1 :=
    (Finset.mem_filter.1 (arcWitness_left_mem_neighbors P ha)).2.2
  have hright : dist a.2.2 a.1 = 1 :=
    (Finset.mem_filter.1 (arcWitness_right_mem_neighbors P ha)).2.2
  have hdir :
      unitDirection a.1 a.2.1 hleft ≠
        unitDirection a.1 a.2.2 hright := by
    intro h
    apply arcWitness_endpoints_ne P ha
    calc
      a.2.1 = recenter a.1 (unitDirection a.1 a.2.1 hleft) := by simp
      _ = recenter a.1 (unitDirection a.1 a.2.2 hright) := by rw [h]
      _ = a.2.2 := by simp
  intro s t hst
  apply Circle.path_injective_of_ne hdir
  apply recenter_injective a.1
  exact hst

/-- The principal argument along a selected arc is its affine parameter
between the arguments of the two endpoints. -/
lemma angleFrom_arcPath
    (P : Finset Plane) (a : Σ _c : Plane, Plane × Plane)
    (ha : a ∈ arcWitnesses P) (t : unitInterval) :
    angleFrom a.1 (arcPath P a ha t) =
      AffineMap.lineMap
        (angleFrom a.1 a.2.1) (angleFrom a.1 a.2.2) (t : ℝ) := by
  have hleft : dist a.2.1 a.1 = 1 :=
    (Finset.mem_filter.1 (arcWitness_left_mem_neighbors P ha)).2.2
  have hright : dist a.2.2 a.1 = 1 :=
    (Finset.mem_filter.1 (arcWitness_right_mem_neighbors P ha)).2.2
  let zl := unitDirection a.1 a.2.1 hleft
  let zr := unitDirection a.1 a.2.2 hright
  have hargs :
      Complex.arg (zl : ℂ) < Complex.arg (zr : ℂ) := by
    simpa only [zl, zr, unitDirection_arg] using
      arcWitness_angle_lt P ha
  have hendpoint :
      Circle.angleDiff zl zr + Complex.arg (zl : ℂ) =
        Complex.arg (zr : ℂ) := by
    simp [Circle.angleDiff, hargs.le]
  let θ :=
    AffineMap.lineMap
      (Complex.arg (zl : ℂ)) (Complex.arg (zr : ℂ)) (t : ℝ)
  have hθlower : -Real.pi < θ := by
    have hzl : -Real.pi < Complex.arg (zl : ℂ) :=
      Complex.neg_pi_lt_arg _
    dsimp only [θ]
    rw [AffineMap.lineMap_apply_ring']
    nlinarith [t.2.1, t.2.2, hargs]
  have hθupper : θ ≤ Real.pi := by
    have hzr : Complex.arg (zr : ℂ) ≤ Real.pi :=
      Complex.arg_le_pi _
    dsimp only [θ]
    rw [AffineMap.lineMap_apply_ring']
    nlinarith [t.2.1, t.2.2, hargs]
  rw [arcPath_apply]
  have hsub :
      Submission.Transport.planeEquiv
          (recenter a.1 (Circle.path zl zr t) - a.1) =
        (Circle.path zl zr t : Circle) := by
    rw [show recenter a.1 (Circle.path zl zr t) - a.1 =
        Submission.Transport.planeEquiv.symm
          (Circle.path zl zr t : Circle) by
            simp [recenter],
      Submission.Transport.planeEquiv.apply_symm_apply]
  change Complex.arg
      (Submission.Transport.planeEquiv
        (recenter a.1 (Circle.path zl zr t) - a.1)) = _
  rw [hsub, Circle.path_apply, hendpoint]
  change Complex.arg (Circle.exp θ : ℂ) = _
  rw [Circle.arg_exp hθlower hθupper]
  simp only [θ, zl, zr, unitDirection_arg]

/-- The principal argument is strictly increasing with the path
parameter. -/
lemma angleFrom_arcPath_strictMono
    (P : Finset Plane) (a : Σ _c : Plane, Plane × Plane)
    (ha : a ∈ arcWitnesses P) :
    StrictMono fun t : unitInterval =>
      angleFrom a.1 (arcPath P a ha t) := by
  intro s t hst
  change
    angleFrom a.1 (arcPath P a ha s) <
      angleFrom a.1 (arcPath P a ha t)
  rw [angleFrom_arcPath P a ha s, angleFrom_arcPath P a ha t]
  have hangle := arcWitness_angle_lt P ha
  have hstReal : (s : ℝ) < (t : ℝ) := hst
  simp only [AffineMap.lineMap_apply_ring']
  nlinarith

/-- The parametrized path has exactly the closed carrier used by the
set-theoretic crossing construction. -/
lemma range_arcPath
    (P : Finset Plane) (a : Σ _c : Plane, Plane × Plane)
    (ha : a ∈ arcWitnesses P) :
    Set.range (arcPath P a ha) = arcCarrier a := by
  have hleft : dist a.2.1 a.1 = 1 :=
    (Finset.mem_filter.1 (arcWitness_left_mem_neighbors P ha)).2.2
  have hright : dist a.2.2 a.1 = 1 :=
    (Finset.mem_filter.1 (arcWitness_right_mem_neighbors P ha)).2.2
  let zl := unitDirection a.1 a.2.1 hleft
  let zr := unitDirection a.1 a.2.2 hright
  have hargs : Complex.arg (zl : ℂ) < Complex.arg (zr : ℂ) := by
    simpa only [zl, zr, unitDirection_arg] using
      arcWitness_angle_lt P ha
  have hendpoint :
      Circle.angleDiff zl zr + Complex.arg (zl : ℂ) =
        Complex.arg (zr : ℂ) := by
    simp [Circle.angleDiff, hargs.le]
  ext x
  constructor
  · rintro ⟨t, rfl⟩
    rw [arcPath_apply]
    let z : Circle := Circle.path zl zr t
    have hzrange : z ∈ Set.range (Circle.path zl zr) := ⟨t, rfl⟩
    rw [Circle.range_path, hendpoint] at hzrange
    obtain ⟨θ, hθ, hθz⟩ := hzrange
    have hθlower : -Real.pi < θ :=
      (Complex.neg_pi_lt_arg (zl : ℂ)).trans_le hθ.1
    have hθupper : θ ≤ Real.pi :=
      hθ.2.trans (Complex.arg_le_pi (zr : ℂ))
    have hzarg : Complex.arg (z : ℂ) = θ := by
      rw [← congrArg Subtype.val hθz]
      exact Circle.arg_exp hθlower hθupper
    refine ⟨?_, ?_⟩
    · change dist (recenter a.1 z) a.1 = 1
      rw [dist_eq_norm]
      have hsub :
          recenter a.1 z - a.1 =
            Submission.Transport.planeEquiv.symm (z : ℂ) := by
        simp [recenter]
      rw [hsub, Submission.Transport.planeEquiv.symm.norm_map,
        Circle.norm_coe]
    · change angleFrom a.1 (recenter a.1 z) ∈
        Set.Icc (angleFrom a.1 a.2.1) (angleFrom a.1 a.2.2)
      have hsub :
          Submission.Transport.planeEquiv (recenter a.1 z - a.1) =
            (z : ℂ) := by
        rw [show recenter a.1 z - a.1 =
            Submission.Transport.planeEquiv.symm (z : ℂ) by
              simp [recenter],
          Submission.Transport.planeEquiv.apply_symm_apply]
      change Complex.arg
          (Submission.Transport.planeEquiv (recenter a.1 z - a.1)) ∈
        Set.Icc _ _
      rw [hsub, hzarg]
      simpa only [zl, zr, unitDirection_arg] using hθ
  · intro hx
    let z := unitDirection a.1 x hx.1
    have hzexp : Circle.exp (angleFrom a.1 x) = z := by
      rw [← unitDirection_arg a.1 x hx.1]
      exact Circle.exp_arg z
    have hzrange : z ∈ Set.range (Circle.path zl zr) := by
      rw [Circle.range_path, hendpoint]
      refine ⟨angleFrom a.1 x, hx.2, hzexp⟩
    obtain ⟨t, ht⟩ := hzrange
    refine ⟨t, ?_⟩
    rw [arcPath_apply]
    change recenter a.1 (Circle.path zl zr t) = x
    rw [ht]
    exact recenter_unitDirection a.1 x hx.1

/-- Every strict interior parameter maps into the relative interior of the
selected circular arc. -/
lemma arcPath_mem_arcInterior
    (P : Finset Plane) (a : Σ _c : Plane, Plane × Plane)
    (ha : a ∈ arcWitnesses P) {t : unitInterval}
    (ht : (t : ℝ) ∈ Set.Ioo 0 1) :
    arcPath P a ha t ∈ arcInterior a := by
  have hrange : arcPath P a ha t ∈ arcCarrier a := by
    rw [← range_arcPath P a ha]
    exact ⟨t, rfl⟩
  have hleft : dist a.2.1 a.1 = 1 :=
    (Finset.mem_filter.1 (arcWitness_left_mem_neighbors P ha)).2.2
  have hright : dist a.2.2 a.1 = 1 :=
    (Finset.mem_filter.1 (arcWitness_right_mem_neighbors P ha)).2.2
  have htne0 : t ≠ 0 := by
    exact fun h => by simpa [h] using ht.1
  have htne1 : t ≠ 1 := by
    exact fun h => by simpa [h] using ht.2
  have hnotleft : arcPath P a ha t ≠ a.2.1 := by
    intro h
    exact htne0 ((arcPath_injective P a ha) (h.trans (arcPath P a ha).source.symm))
  have hnotright : arcPath P a ha t ≠ a.2.2 := by
    intro h
    exact htne1 ((arcPath_injective P a ha) (h.trans (arcPath P a ha).target.symm))
  refine ⟨hrange.1, ?_⟩
  constructor
  · exact lt_of_le_of_ne hrange.2.1 fun heq =>
      hnotleft (angleFrom_injectiveOn_unitCircle a.1
        hrange.1 hleft heq.symm)
  · exact lt_of_le_of_ne hrange.2.2
      (fun heq => hnotright
        (angleFrom_injectiveOn_unitCircle a.1
          hrange.1 hright heq))

/-- Consequently, the open part of an arc path avoids every point of `P`. -/
lemma arcPath_open_avoids_points
    (P : Finset Plane) (a : Σ _c : Plane, Plane × Plane)
    (ha : a ∈ arcWitnesses P) {t : unitInterval}
    (ht : (t : ℝ) ∈ Set.Ioo 0 1) :
    arcPath P a ha t ∉ P := by
  intro hpoint
  exact (Set.disjoint_left.1 (arcInterior_disjoint_points P ha))
    (arcPath_mem_arcInterior P a ha ht) hpoint

/-- A point of a closed selected arc which is not in its relative interior
is one of its two endpoints. -/
lemma eq_endpoint_of_mem_arcCarrier_of_not_mem_arcInterior
    (P : Finset Plane) (a : Σ _c : Plane, Plane × Plane)
    (ha : a ∈ arcWitnesses P) {x : Plane}
    (hx : x ∈ arcCarrier a) (hxnot : x ∉ arcInterior a) :
    x = a.2.1 ∨ x = a.2.2 := by
  have hleft :
      dist a.2.1 a.1 = 1 :=
    (Finset.mem_filter.1 (arcWitness_left_mem_neighbors P ha)).2.2
  have hright :
      dist a.2.2 a.1 = 1 :=
    (Finset.mem_filter.1 (arcWitness_right_mem_neighbors P ha)).2.2
  have hnot :
      ¬(angleFrom a.1 a.2.1 < angleFrom a.1 x ∧
        angleFrom a.1 x < angleFrom a.1 a.2.2) := by
    exact fun h => hxnot ⟨hx.1, h⟩
  rw [not_and_or] at hnot
  rcases hnot with hnot | hnot
  · have hangle :
        angleFrom a.1 x = angleFrom a.1 a.2.1 :=
      le_antisymm (not_lt.mp hnot) hx.2.1
    exact Or.inl
      (angleFrom_injectiveOn_unitCircle a.1 hx.1 hleft hangle)
  · have hangle :
        angleFrom a.1 x = angleFrom a.1 a.2.2 :=
      le_antisymm hx.2.2 (not_lt.mp hnot)
    exact Or.inr
      (angleFrom_injectiveOn_unitCircle a.1 hx.1 hright hangle)

/-- If the relative interiors of two selected arcs are disjoint, then every
point common to their closed carriers is an endpoint of both arcs.  The key
extra input is that every open selected arc avoids the whole point set `P`. -/
lemma common_mem_arcCarriers_eq_endpoints
    (P : Finset Plane)
    (a b : Σ _c : Plane, Plane × Plane)
    (ha : a ∈ arcWitnesses P) (hb : b ∈ arcWitnesses P)
    (hdisj : Disjoint (arcInterior a) (arcInterior b))
    {x : Plane} (hxa : x ∈ arcCarrier a) (hxb : x ∈ arcCarrier b) :
    (x = a.2.1 ∨ x = a.2.2) ∧
      (x = b.2.1 ∨ x = b.2.2) := by
  have hnotA : x ∉ arcInterior a := by
    intro hxiA
    have hnotB : x ∉ arcInterior b :=
      Set.disjoint_left.1 hdisj hxiA
    have hxEndB :=
      eq_endpoint_of_mem_arcCarrier_of_not_mem_arcInterior
        P b hb hxb hnotB
    have hxP : x ∈ P := by
      rcases hxEndB with rfl | rfl
      · exact
          (Finset.mem_filter.1
            (arcWitness_left_mem_neighbors P hb)).1
      · exact
          (Finset.mem_filter.1
            (arcWitness_right_mem_neighbors P hb)).1
    exact
      (Set.disjoint_left.1 (arcInterior_disjoint_points P ha))
        hxiA hxP
  have hxEndA :=
    eq_endpoint_of_mem_arcCarrier_of_not_mem_arcInterior
      P a ha hxa hnotA
  have hxP : x ∈ P := by
    rcases hxEndA with rfl | rfl
    · exact
        (Finset.mem_filter.1
          (arcWitness_left_mem_neighbors P ha)).1
    · exact
        (Finset.mem_filter.1
          (arcWitness_right_mem_neighbors P ha)).1
  have hnotB : x ∉ arcInterior b := by
    intro hxiB
    exact
      (Set.disjoint_left.1 (arcInterior_disjoint_points P hb))
        hxiB hxP
  exact
    ⟨hxEndA,
      eq_endpoint_of_mem_arcCarrier_of_not_mem_arcInterior
        P b hb hxb hnotB⟩

end Submission.ArcPaths
