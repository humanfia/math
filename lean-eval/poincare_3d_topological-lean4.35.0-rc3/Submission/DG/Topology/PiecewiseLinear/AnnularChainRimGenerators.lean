-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Topology/PiecewiseLinear/AnnularChainOpenCellCylinder.lean, DifferentialGeometry/Topology/PiecewiseLinear/AnnularChainRimCoordinates.lean, DifferentialGeometry/Topology/PiecewiseLinear/AnnularChainRimIncidence.lean, DifferentialGeometry/Topology/PiecewiseLinear/AnnularChainRimCylinder.lean, DifferentialGeometry/Topology/PiecewiseLinear/AnnularChainRimGenerators.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Mathlib.Topology.Order.AtTopBotIxx
import Submission.DG.Topology.PiecewiseLinear.AnnularChainOpenCellCoordinates
import Submission.DG.Topology.PiecewiseLinear.PseudoCell
import Mathlib.Analysis.Convex.Between
import Submission.DG.Topology.PiecewiseLinear.IsSpineRevolutionOfOfMemCellInterior
import Submission.DG.Topology.PiecewiseLinear.Moise308Nested
import Submission.DG.Topology.FundamentalGroup.Retraction
import Submission.DG.Topology.Homotopy.ConvexProduct

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/AnnularChainOpenCellCylinder.lean ======
section


open Set Topology Filter

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {R X : Type*} [TopologicalSpace R] [TopologicalSpace X]

private noncomputable def annulusChartValue {A : ℤ → Set X}
    (e : ∀ i, (R × unitInterval) ≃ₜ A i) (i : ℤ) (p : R × unitInterval) : X :=
  e i p

private noncomputable def annulusCylinderMap {A : ℤ → Set X}
    (e : ∀ i, (R × unitInterval) ≃ₜ A i) (p : R × ℝ) : X :=
  annulusChartValue e ⌊p.2⌋ (p.1, ⟨Int.fract p.2, Int.fract_nonneg _, (Int.fract_lt_one _).le⟩)

private theorem annulusCylinderMap_shift {A : ℤ → Set X}
    (e : ∀ i, (R × unitInterval) ≃ₜ A i)
    (hseam : ∀ i x, (e i (x, 1) : X) = e (i + 1) (x, 0))
    (i : ℤ) (x : R) (s : unitInterval) :
    annulusCylinderMap e (x, (i : ℝ) + s) = e i (x, s) := by
  by_cases hs : s = 1
  · subst s
    have hf : ⌊(i : ℝ) + 1⌋ = i + 1 := by
      rw [← Int.cast_one, ← Int.cast_add, Int.floor_intCast]
    have ht : Int.fract ((i : ℝ) + 1) = 0 := by
      rw [← Int.cast_one, ← Int.cast_add, Int.fract_intCast]
    dsimp only [annulusCylinderMap]
    simp only [Set.Icc.coe_one]
    rw [hf]
    simp only [ht]
    exact (hseam i x).symm
  · have hs' : (s : ℝ) < 1 := lt_of_le_of_ne s.property.2 (by
      intro heq
      exact hs (Subtype.ext heq))
    have hf : ⌊(i : ℝ) + s⌋ = i := Int.floor_eq_iff.mpr ⟨by
      linarith [s.property.1], by linarith⟩
    have ht : Int.fract ((i : ℝ) + s) = s := by rw [Int.fract, hf]; ring
    dsimp only [annulusCylinderMap]
    rw [hf]
    simp only [ht, Subtype.coe_eta, annulusChartValue]

private theorem annulusCylinderMap_continuous {A : ℤ → Set X}
    (e : ∀ i, (R × unitInterval) ≃ₜ A i)
    (hseam : ∀ i x, (e i (x, 1) : X) = e (i + 1) (x, 0)) :
    Continuous (annulusCylinderMap e) := by
  let T : ℤ → Set (R × ℝ) := fun i => Prod.snd ⁻¹' Icc (i : ℝ) ((i : ℝ) + 1)
  have hlocal₀ : LocallyFinite (fun i : ℤ => Icc (i : ℝ) ((i : ℝ) + 1)) :=
    locallyFinite_Icc_of_tendsto tendsto_intCast_atTop_atTop
      (tendsto_atBot_add_const_right _ 1 (tendsto_intCast_atBot_iff.mpr tendsto_id))
  have hlocal : LocallyFinite T := hlocal₀.preimage_continuous continuous_snd
  have hcover : ⋃ i, T i = univ := by
    apply eq_univ_of_forall
    intro p
    exact mem_iUnion.mpr ⟨⌊p.2⌋, Int.floor_le _, (Int.lt_floor_add_one _).le⟩
  refine hlocal.continuous hcover (fun _ => isClosed_Icc.preimage continuous_snd) ?_
  intro i
  rw [continuousOn_iff_continuous_domRestrict]
  let c : T i → R × unitInterval := fun p =>
    (p.1.1, ⟨p.1.2 - i, by constructor <;> linarith [p.property.1, p.property.2]⟩)
  have hc : Continuous c :=
    (continuous_fst.comp continuous_subtype_val).prodMk
      (((continuous_snd.comp continuous_subtype_val).sub continuous_const).subtype_mk _)
  have heq : (fun p : T i => annulusCylinderMap e p) = fun p => (e i (c p) : X) := by
    funext p
    have h := annulusCylinderMap_shift e hseam i p.1.1 (c p).2
    have ht : (i : ℝ) + ((c p).2 : ℝ) = p.1.2 := by dsimp [c]; ring
    simpa only [ht, annulusChartValue] using h
  change Continuous (fun p : T i => annulusCylinderMap e p)
  rw [heq]
  exact continuous_subtype_val.comp ((e i).continuous.comp hc)

private theorem annulus_chart_collision {A : ℤ → Set X}
    (e : ∀ i, (R × unitInterval) ≃ₜ A i)
    (hseam : ∀ i x, (e i (x, 1) : X) = e (i + 1) (x, 0))
    (hinter : ∀ i, A i ∩ A (i + 1) = range (fun x => (e i (x, 1) : X)))
    (hdisj : ∀ i j, 2 ≤ |i - j| → Disjoint (A i) (A j))
    {i j : ℤ} {p q : R × unitInterval} (heq : (e i p : X) = e j q) :
    p.1 = q.1 ∧ (i : ℝ) + p.2 = (j : ℝ) + q.2 := by
  have hnear : |i - j| < 2 := by
    by_contra hn
    exact Set.disjoint_left.mp (hdisj i j (not_lt.mp hn)) (e i p).property
      (heq ▸ (e j q).property)
  have hstep {i : ℤ} {p q : R × unitInterval}
      (h : (e i p : X) = e (i + 1) q) : p.1 = q.1 ∧ p.2 = 1 ∧ q.2 = 0 := by
    have hm : (e i p : X) ∈ A i ∩ A (i + 1) :=
      ⟨(e i p).property, h ▸ (e (i + 1) q).property⟩
    rw [hinter] at hm
    obtain ⟨r, hr⟩ := hm
    have hp : p = (r, 1) := (e i).injective (Subtype.ext hr.symm)
    have hq : q = (r, 0) := (e (i + 1)).injective
      (Subtype.ext ((h.symm.trans hr.symm).trans (hseam i r)))
    simp [hp, hq]
  have htrich : i = j ∨ j = i + 1 ∨ i = j + 1 := by
    rw [abs_lt] at hnear
    omega
  rcases htrich with rfl | rfl | rfl
  · have hpq := (e i).injective (Subtype.ext heq)
    exact ⟨congrArg Prod.fst hpq, congrArg (fun p : R × unitInterval => (i : ℝ) + p.2) hpq⟩
  · obtain ⟨hpq, hp, hq⟩ := hstep heq
    simp only [hp, hq, Int.cast_add, Int.cast_one, Set.Icc.coe_one,
      Set.Icc.coe_zero, add_zero]
    exact ⟨hpq, trivial⟩
  · obtain ⟨hqp, hq, hp⟩ := hstep heq.symm
    simp only [hp, hq, Int.cast_add, Int.cast_one, Set.Icc.coe_one,
      Set.Icc.coe_zero, add_zero]
    exact ⟨hqp.symm, trivial⟩

theorem exists_annulus_chain_cylinder_homeomorph [CompactSpace R] [T2Space X]
    {A : ℤ → Set X} (e : ∀ i, (R × unitInterval) ≃ₜ A i)
    (hseam : ∀ i x, (e i (x, 1) : X) = e (i + 1) (x, 0))
    (hinter : ∀ i, A i ∩ A (i + 1) = range (fun x => (e i (x, 1) : X)))
    (hdisj : ∀ i j, 2 ≤ |i - j| → Disjoint (A i) (A j))
    (hlocal : LocallyFinite (fun i =>
      (Subtype.val : (⋃ j, A j) → X) ⁻¹' A i)) :
    ∃ c : (R × ℝ) ≃ₜ (⋃ i, A i),
      ∀ (i : ℤ) (x : R) (s : unitInterval),
        (c (x, (i : ℝ) + s) : X) = e i (x, s) := by
  let f : R × ℝ → (⋃ i, A i) := fun p =>
    ⟨annulusCylinderMap e p, mem_iUnion.mpr ⟨⌊p.2⌋, (e _ _).property⟩⟩
  have hf : Continuous f := (annulusCylinderMap_continuous e hseam).subtype_mk _
  have hfshift (i : ℤ) (x : R) (s : unitInterval) :
      (f (x, (i : ℝ) + s) : X) = e i (x, s) :=
    annulusCylinderMap_shift e hseam i x s
  have hfinj : Function.Injective f := by
    intro p q hpq
    have hpq' : annulusCylinderMap e p = annulusCylinderMap e q :=
      congrArg Subtype.val hpq
    dsimp only [annulusCylinderMap, annulusChartValue] at hpq'
    have h := annulus_chart_collision e hseam hinter hdisj hpq'
    apply Prod.ext
    · exact h.1
    · have heqp : (⌊p.2⌋ : ℝ) + Int.fract p.2 = p.2 := by rw [Int.fract]; ring
      have heqq : (⌊q.2⌋ : ℝ) + Int.fract q.2 = q.2 := by rw [Int.fract]; ring
      exact heqp.symm.trans (h.2.trans heqq)
  have hfsurj : Function.Surjective f := by
    intro y
    obtain ⟨i, hi⟩ := mem_iUnion.mp y.property
    obtain ⟨⟨x, s⟩, hs⟩ := (e i).surjective ⟨y, hi⟩
    refine ⟨(x, (i : ℝ) + s), Subtype.ext ?_⟩
    exact (hfshift i x s).trans (congrArg Subtype.val hs)
  let T : ℤ → Set (R × ℝ) := fun i => Prod.snd ⁻¹' Icc (i : ℝ) ((i : ℝ) + 1)
  have hTcompact (i : ℤ) : IsCompact (T i) := by
    let shift : R × unitInterval → R × ℝ := fun p => (p.1, (i : ℝ) + p.2)
    have hcont : Continuous shift := continuous_fst.prodMk
      (continuous_const.add (continuous_subtype_val.comp continuous_snd))
    have hT : shift '' univ = T i := by
      ext p
      constructor
      · rintro ⟨⟨x, s⟩, _, rfl⟩
        constructor <;> dsimp [shift] <;> linarith [s.property.1, s.property.2]
      · intro hp
        refine ⟨(p.1, ⟨p.2 - i, by
          constructor <;> linarith [hp.1, hp.2]⟩), mem_univ _, ?_⟩
        apply Prod.ext
        · rfl
        · dsimp [shift]
          ring
    exact hT ▸ isCompact_univ.image hcont
  have hfT (i : ℤ) : f '' T i ⊆ (Subtype.val : (⋃ j, A j) → X) ⁻¹' A i := by
    rintro y ⟨p, hp, rfl⟩
    let s : unitInterval := ⟨p.2 - i, by
      constructor <;> linarith [hp.1, hp.2]⟩
    have hp' : p = (p.1, (i : ℝ) + s) := by
      apply Prod.ext
      · rfl
      · dsimp [s]
        ring
    change (f p : X) ∈ A i
    rw [hp', hfshift]
    exact (e i (p.1, s)).property
  have hfclosed : IsClosedMap f := by
    intro D hD
    have hl : LocallyFinite (fun i => f '' (D ∩ T i)) := hlocal.subset fun i =>
      (image_mono inter_subset_right).trans (hfT i)
    have hcl : IsClosed (⋃ i, f '' (D ∩ T i)) := hl.isClosed_iUnion fun i =>
      ((hTcompact i).inter_left hD).image hf |>.isClosed
    have heq : (⋃ i, f '' (D ∩ T i)) = f '' D := by
      apply Subset.antisymm
      · exact iUnion_subset fun i => image_mono inter_subset_left
      · rintro y ⟨p, hp, rfl⟩
        exact mem_iUnion.mpr ⟨⌊p.2⌋, p, ⟨hp, Int.floor_le _,
          (Int.lt_floor_add_one _).le⟩, rfl⟩
    exact heq ▸ hcl
  let c := (Equiv.ofBijective f ⟨hfinj, hfsurj⟩).toHomeomorphOfContinuousClosed hf hfclosed
  exact ⟨c, hfshift⟩

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/AnnularChainOpenCellCylinder.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/AnnularChainRimCoordinates.lean ======
section


open Set Topology Metric

namespace DifferentialGeometry.Topology.PiecewiseLinear

noncomputable section

private def rotatePoint (q : EuclideanSpace ℝ (Fin 3)) (c : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 3) :=
  EuclideanSpace.single 0 (q 0 * c 0) +
    EuclideanSpace.single 1 (q 1) +
      EuclideanSpace.single 2 (q 0 * c 1)

private theorem rotatePoint_apply_zero (q : EuclideanSpace ℝ (Fin 3))
    (c : EuclideanSpace ℝ (Fin 2)) : rotatePoint q c 0 = q 0 * c 0 := by
  simp [rotatePoint, PiLp.add_apply]

private theorem rotatePoint_apply_one (q : EuclideanSpace ℝ (Fin 3))
    (c : EuclideanSpace ℝ (Fin 2)) : rotatePoint q c 1 = q 1 := by
  simp [rotatePoint, PiLp.add_apply]

private theorem rotatePoint_apply_two (q : EuclideanSpace ℝ (Fin 3))
    (c : EuclideanSpace ℝ (Fin 2)) : rotatePoint q c 2 = q 0 * c 1 := by
  simp [rotatePoint, PiLp.add_apply]

private theorem continuous_rotatePoint :
    Continuous fun z : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 2) =>
      rotatePoint z.1 z.2 := by
  have h : (fun z : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 2) =>
      rotatePoint z.1 z.2) =
      fun z => WithLp.toLp 2 (fun i : Fin 3 =>
        if i = 0 then z.1 0 * z.2 0 else if i = 1 then z.1 1 else z.1 0 * z.2 1) := by
    funext z
    apply PiLp.ext
    intro i
    fin_cases i <;> simp [rotatePoint_apply_zero, rotatePoint_apply_one, rotatePoint_apply_two]
  rw [h]
  apply (PiLp.continuous_toLp (p := 2) (β := fun _ : Fin 3 => ℝ)).comp
  apply continuous_pi
  intro i
  fin_cases i
  · simp only [Fin.zero_eta, Fin.isValue, ↓reduceIte]
    fun_prop
  · simp only [Fin.mk_one, Fin.isValue, one_ne_zero, ↓reduceIte]
    fun_prop
  · simp only [Fin.reduceFinMk, Fin.isValue, Fin.reduceEq, ↓reduceIte]
    fun_prop

private theorem circle_coord_sq_eq_one (c : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :
    (c : EuclideanSpace ℝ (Fin 2)) 0 ^ 2 + (c : EuclideanSpace ℝ (Fin 2)) 1 ^ 2 = 1 := by
  have hc : ‖(c : EuclideanSpace ℝ (Fin 2))‖ = 1 := by
    simpa only [mem_sphere, dist_zero_right] using c.property
  have hsq : ‖(c : EuclideanSpace ℝ (Fin 2))‖ ^ 2 = 1 := by
    rw [hc]
    norm_num
  rw [EuclideanSpace.real_norm_sq_eq] at hsq
  simpa only [Fin.sum_univ_succ, Fin.sum_univ_zero, Finset.sum_empty, add_zero,
    Fin.succ_zero_eq_one] using hsq

private theorem rotatePoint_sq (q : EuclideanSpace ℝ (Fin 3))
    (c : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :
    rotatePoint q c 0 ^ 2 + rotatePoint q c 2 ^ 2 = q 0 ^ 2 := by
  rw [rotatePoint_apply_zero, rotatePoint_apply_two]
  have hc := circle_coord_sq_eq_one c
  calc
    (q 0 * (c : EuclideanSpace ℝ (Fin 2)) 0) ^ 2 +
        (q 0 * (c : EuclideanSpace ℝ (Fin 2)) 1) ^ 2 =
        q 0 ^ 2 * ((c : EuclideanSpace ℝ (Fin 2)) 0 ^ 2 +
          (c : EuclideanSpace ℝ (Fin 2)) 1 ^ 2) := by ring
    _ = q 0 ^ 2 := by rw [hc, mul_one]

private theorem mem_revolutionOf_rotatePoint {D : Set (EuclideanSpace ℝ (Fin 3))}
    (hhalf : ∀ q ∈ D, q 2 = 0 ∧ 0 < q 0) (q : D)
    (c : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :
    rotatePoint q c ∈ revolutionOf D := by
  refine ⟨q, q.property, (hhalf q q.property).1, (hhalf q q.property).2.le, ?_, ?_⟩
  · rw [rotatePoint_apply_one]
  · rw [← rotatePoint_sq]

private def rotationMap (D : Set (EuclideanSpace ℝ (Fin 3)))
    (hhalf : ∀ q ∈ D, q 2 = 0 ∧ 0 < q 0) :
    D × Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 → revolutionOf D :=
  fun z => ⟨rotatePoint z.1 z.2, mem_revolutionOf_rotatePoint hhalf z.1 z.2⟩

private theorem continuous_rotationMap {D : Set (EuclideanSpace ℝ (Fin 3))}
    (hhalf : ∀ q ∈ D, q 2 = 0 ∧ 0 < q 0) :
    Continuous (rotationMap D hhalf) := by
  unfold rotationMap
  apply Continuous.subtype_mk
  have hf : Continuous (fun x : D × Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 =>
      ((x.1 : EuclideanSpace ℝ (Fin 3)), (x.2 : EuclideanSpace ℝ (Fin 2)))) :=
    (continuous_subtype_val.comp continuous_fst).prodMk
      (continuous_subtype_val.comp continuous_snd)
  refine (continuous_rotatePoint.comp hf).congr ?_
  intro x
  rfl

private theorem rotationMap_injective {D : Set (EuclideanSpace ℝ (Fin 3))}
    (hhalf : ∀ q ∈ D, q 2 = 0 ∧ 0 < q 0) :
    Function.Injective (rotationMap D hhalf) := by
  rintro ⟨q, c⟩ ⟨q', c'⟩ h
  have hval : rotatePoint q c = rotatePoint q' c' := congrArg Subtype.val h
  have hzero : (q : EuclideanSpace ℝ (Fin 3)) 0 * (c : EuclideanSpace ℝ (Fin 2)) 0 =
      (q' : EuclideanSpace ℝ (Fin 3)) 0 * (c' : EuclideanSpace ℝ (Fin 2)) 0 := by
    simpa only [rotatePoint_apply_zero] using
      congrArg (fun x : EuclideanSpace ℝ (Fin 3) => x 0) hval
  have htwo : (q : EuclideanSpace ℝ (Fin 3)) 0 * (c : EuclideanSpace ℝ (Fin 2)) 1 =
      (q' : EuclideanSpace ℝ (Fin 3)) 0 * (c' : EuclideanSpace ℝ (Fin 2)) 1 := by
    simpa only [rotatePoint_apply_two] using
      congrArg (fun x : EuclideanSpace ℝ (Fin 3) => x 2) hval
  have hone : (q : EuclideanSpace ℝ (Fin 3)) 1 = (q' : EuclideanSpace ℝ (Fin 3)) 1 := by
    simpa only [rotatePoint_apply_one] using
      congrArg (fun x : EuclideanSpace ℝ (Fin 3) => x 1) hval
  have hqzero : (q : EuclideanSpace ℝ (Fin 3)) 2 =
      (q' : EuclideanSpace ℝ (Fin 3)) 2 := by
    rw [(hhalf q q.property).1, (hhalf q' q'.property).1]
  have hq0sq : (q : EuclideanSpace ℝ (Fin 3)) 0 ^ 2 =
      (q' : EuclideanSpace ℝ (Fin 3)) 0 ^ 2 := by
    calc
      (q : EuclideanSpace ℝ (Fin 3)) 0 ^ 2 =
          rotatePoint q c 0 ^ 2 + rotatePoint q c 2 ^ 2 := (rotatePoint_sq q c).symm
      _ = rotatePoint q' c' 0 ^ 2 + rotatePoint q' c' 2 ^ 2 := by rw [hval]
      _ = (q' : EuclideanSpace ℝ (Fin 3)) 0 ^ 2 := rotatePoint_sq q' c'
  have hq0pos : 0 < (q : EuclideanSpace ℝ (Fin 3)) 0 := (hhalf q q.property).2
  have hq'0pos : 0 < (q' : EuclideanSpace ℝ (Fin 3)) 0 := (hhalf q' q'.property).2
  have hqzero' : (q : EuclideanSpace ℝ (Fin 3)) 0 =
      (q' : EuclideanSpace ℝ (Fin 3)) 0 := by
    nlinarith [hq0sq]
  have hq : q = q' := by
    apply Subtype.ext
    apply PiLp.ext
    intro i
    fin_cases i
    · exact hqzero'
    · exact hone
    · exact hqzero
  subst q'
  have hc : c = c' := by
    apply Subtype.ext
    apply PiLp.ext
    intro i
    fin_cases i
    · exact mul_left_cancel₀ (ne_of_gt hq0pos) hzero
    · exact mul_left_cancel₀ (ne_of_gt hq0pos) htwo
  subst c'
  rfl

private def normalizedCirclePoint (z q : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 2) :=
  EuclideanSpace.single 0 (z 0 / q 0) + EuclideanSpace.single 1 (z 2 / q 0)

private theorem normalizedCirclePoint_apply_zero (z q : EuclideanSpace ℝ (Fin 3)) :
    normalizedCirclePoint z q 0 = z 0 / q 0 := by
  simp [normalizedCirclePoint, PiLp.add_apply]

private theorem normalizedCirclePoint_apply_one (z q : EuclideanSpace ℝ (Fin 3)) :
    normalizedCirclePoint z q 1 = z 2 / q 0 := by
  simp [normalizedCirclePoint, PiLp.add_apply]

private theorem normalizedCirclePoint_mem_sphere (z q : EuclideanSpace ℝ (Fin 3))
    (hq : 0 < q 0) (hsq : q 0 ^ 2 = z 0 ^ 2 + z 2 ^ 2) :
    normalizedCirclePoint z q ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
  have hnormsq : ‖normalizedCirclePoint z q‖ ^ 2 = 1 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    rw [normalizedCirclePoint_apply_zero, normalizedCirclePoint_apply_one]
    field_simp [ne_of_gt hq]
    nlinarith [hsq]
  have hnorm : ‖normalizedCirclePoint z q‖ = 1 := by
    nlinarith [norm_nonneg (normalizedCirclePoint z q)]
  simpa only [mem_sphere, dist_zero_right] using hnorm

private theorem rotationMap_surjective {D : Set (EuclideanSpace ℝ (Fin 3))}
    (hhalf : ∀ q ∈ D, q 2 = 0 ∧ 0 < q 0) :
    Function.Surjective (rotationMap D hhalf) := by
  rintro ⟨z, hz⟩
  rcases hz with ⟨q, hq, -, -, hqone, hsq⟩
  have hqpos : 0 < q 0 := (hhalf q hq).2
  let c : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
    ⟨normalizedCirclePoint z q, normalizedCirclePoint_mem_sphere z q hqpos hsq⟩
  have hzero : rotatePoint q c 0 = z 0 := by
    rw [rotatePoint_apply_zero]
    change q 0 * normalizedCirclePoint z q 0 = z 0
    rw [normalizedCirclePoint_apply_zero]
    field_simp [ne_of_gt hqpos]
  have hone : rotatePoint q c 1 = z 1 := by
    rw [rotatePoint_apply_one]
    exact hqone
  have htwo : rotatePoint q c 2 = z 2 := by
    rw [rotatePoint_apply_two]
    change q 0 * normalizedCirclePoint z q 1 = z 2
    rw [normalizedCirclePoint_apply_one]
    field_simp [ne_of_gt hqpos]
  refine ⟨(⟨q, hq⟩, c), ?_⟩
  apply Subtype.ext
  change rotatePoint q c = z
  apply PiLp.ext
  intro i
  fin_cases i
  · exact hzero
  · exact hone
  · exact htwo

private theorem rotationMap_bijective {D : Set (EuclideanSpace ℝ (Fin 3))}
    (hhalf : ∀ q ∈ D, q 2 = 0 ∧ 0 < q 0) :
    Function.Bijective (rotationMap D hhalf) :=
  ⟨rotationMap_injective hhalf, rotationMap_surjective hhalf⟩
private theorem revolutionOf_singleton_eq_range_rotatePoint (q : EuclideanSpace ℝ (Fin 3))
    (hqtwo : q 2 = 0) (hqpos : 0 < q 0) :
    revolutionOf {q} = Set.range fun c : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 =>
      rotatePoint q c := by
  let hhalf : ∀ r ∈ ({q} : Set (EuclideanSpace ℝ (Fin 3))), r 2 = 0 ∧ 0 < r 0 := by
    intro r hr
    rw [mem_singleton_iff] at hr
    subst r
    exact ⟨hqtwo, hqpos⟩
  ext z
  constructor
  · intro hz
    obtain ⟨x, hx⟩ := rotationMap_surjective hhalf ⟨z, hz⟩
    have hxq : (x.1 : EuclideanSpace ℝ (Fin 3)) = q := by
      simpa only [mem_singleton_iff] using x.1.property
    refine ⟨x.2, ?_⟩
    calc
      rotatePoint q x.2 = rotatePoint (x.1 : EuclideanSpace ℝ (Fin 3)) x.2 :=
        congrArg (fun r : EuclideanSpace ℝ (Fin 3) => rotatePoint r x.2) hxq.symm
      _ = z := congrArg Subtype.val hx
  · rintro ⟨c, rfl⟩
    exact mem_revolutionOf_rotatePoint hhalf ⟨q, by simp⟩ c

private theorem exists_revolution_segment_homeomorph
    {p q : EuclideanSpace ℝ (Fin 3)} (hpq : p ≠ q)
    (hhalf : ∀ r ∈ segment ℝ p q, r 2 = 0 ∧ 0 < r 0) :
    ∃ e : (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 × unitInterval) ≃ₜ
      revolutionOf (segment ℝ p q),
      range (fun c => (e (c, 0) : EuclideanSpace ℝ (Fin 3))) = revolutionOf {p} ∧
      range (fun c => (e (c, 1) : EuclideanSpace ℝ (Fin 3))) = revolutionOf {q} := by
  let es : unitInterval ≃ₜ segment ℝ p q :=
    ((Path.segment p q).continuous.isClosedEmbedding
      (Path.segment_injective_of_ne hpq)).isEmbedding.toHomeomorph.trans
      (Homeomorph.setCongr (Path.range_segment p q))
  have : CompactSpace (segment ℝ p q) := es.compactSpace
  let er : ((segment ℝ p q) × Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) ≃ₜ
      revolutionOf (segment ℝ p q) :=
    Continuous.homeoOfEquivCompactToT2
      (f := Equiv.ofBijective (rotationMap _ hhalf) (rotationMap_bijective hhalf))
      (continuous_rotationMap hhalf)
  let e := (Homeomorph.prodComm _ _).trans ((es.prodCongr (Homeomorph.refl _)).trans er)
  have he (c : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) (t : unitInterval) :
      (e (c, t) : EuclideanSpace ℝ (Fin 3)) = rotatePoint (Path.segment p q t) c := rfl
  have hp := hhalf p (left_mem_segment ℝ p q)
  have hq := hhalf q (right_mem_segment ℝ p q)
  refine ⟨e, ?_, ?_⟩
  · rw [revolutionOf_singleton_eq_range_rotatePoint p hp.1 hp.2]
    apply congrArg range
    funext c
    rw [he, Path.source]
  · rw [revolutionOf_singleton_eq_range_rotatePoint q hq.1 hq.2]
    apply congrArg range
    funext c
    rw [he, Path.target]

theorem IsCanonicalConfiguration.exists_annulus_homeomorph
    {P : Fin 4 → EuclideanSpace ℝ (Fin 3)}
    {D Dint : Fin 3 → Set (EuclideanSpace ℝ (Fin 3))}
    {J : Fin 4 → Set (EuclideanSpace ℝ (Fin 3))}
    {A S T : Fin 3 → Set (EuclideanSpace ℝ (Fin 3))}
    {N : Set (EuclideanSpace ℝ (Fin 3))}
    {φ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {S'' T'' : Fin 3 → Set (EuclideanSpace ℝ (Fin 3))}
    (hc : IsCanonicalConfiguration P D Dint J A S T N φ S'' T'') (j : Fin 3) :
    ∃ e : (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 × unitInterval) ≃ₜ (φ '' A j),
      range (fun c => (e (c, 0) : EuclideanSpace ℝ (Fin 3))) = φ '' J j.castSucc ∧
      range (fun c => (e (c, 1) : EuclideanSpace ℝ (Fin 3))) = φ '' J j.succ := by
  obtain ⟨e₀, h₀, h₁⟩ := exists_revolution_segment_homeomorph (hc.base.chain.consecutiveNe j)
    (fun p hp => hc.base.chain.halfPlane j p
      (hc.base.chain.interiorSubset j (hc.base.chain.segmentSubset j hp)))
  let e₁ := e₀.trans (Homeomorph.setCongr (hc.base.annulusEq j).symm)
  have hAN : A j ⊆ N := by
    rw [hc.unionEq]
    exact (hc.base.annulusSubset j).trans (interior_subset.trans (subset_iUnion S j))
  have hemb : IsEmbedding ((A j).domRestrict φ) :=
    hc.isEmbedding.comp (IsEmbedding.inclusion hAN)
  let e₂ := hemb.toHomeomorph.trans
    (Homeomorph.setCongr (Set.range_domRestrict φ (A j)))
  let e := e₁.trans e₂
  have he (c : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) (t : unitInterval) :
      (e (c, t) : EuclideanSpace ℝ (Fin 3)) = φ (e₀ (c, t)) := rfl
  refine ⟨e, ?_, ?_⟩
  · simp_rw [he]
    change range (φ ∘ fun c => (e₀ (c, 0) : EuclideanSpace ℝ (Fin 3))) = _
    rw [range_comp, h₀, hc.base.circleEq]
  · simp_rw [he]
    change range (φ ∘ fun c => (e₀ (c, 1) : EuclideanSpace ℝ (Fin 3))) = _
    rw [range_comp, h₁, hc.base.circleEq]

theorem IsCanonicalTower.exists_annulus_homeomorph
    {φ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {Pt : ℤ → EuclideanSpace ℝ (Fin 3)}
    {Dp Dpint J A S T S'' T'' : ℤ → Set (EuclideanSpace ℝ (Fin 3))}
    {Dimg Dbdimg W I : Set (EuclideanSpace ℝ (Fin 3))}
    {P' : EuclideanSpace ℝ (Fin 3)}
    (htw : IsCanonicalTower φ Pt Dp Dpint J A S T S'' T'' Dimg Dbdimg W I P') (i : ℤ) :
    ∃ e : (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 × unitInterval) ≃ₜ (φ '' A i),
      range (fun c => (e (c, 0) : EuclideanSpace ℝ (Fin 3))) = φ '' J i ∧
      range (fun c => (e (c, 1) : EuclideanSpace ℝ (Fin 3))) = φ '' J (i + 1) := by
  have hh := (htw.config i).exists_annulus_homeomorph (0 : Fin 3)
  change ∃ e : (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 × unitInterval) ≃ₜ
      (φ '' A (i + 0)),
      range (fun c => (e (c, 0) : EuclideanSpace ℝ (Fin 3))) = φ '' J (i + 0) ∧
      range (fun c => (e (c, 1) : EuclideanSpace ℝ (Fin 3))) = φ '' J (i + 1) at hh
  rw [add_zero] at hh
  exact hh

end

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/AnnularChainRimCoordinates.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/AnnularChainRimIncidence.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

local notation "E3" => EuclideanSpace ℝ (Fin 3)

private theorem endpoint_mem_of_mem_segments {a b c z : E3}
    (hzab : z ∈ segment ℝ a b) (hzbc : z ∈ segment ℝ b c) (hzb : z ≠ b) :
    a ∈ segment ℝ b c ∨ c ∈ segment ℝ a b := by
  have h₁ : Wbtw ℝ b z a := mem_segment_iff_wbtw.mp (segment_symm ℝ a b ▸ hzab)
  have h₂ : Wbtw ℝ b z c := mem_segment_iff_wbtw.mp hzbc
  have hr := h₁.sameRay_vsub_left.symm.trans h₂.sameRay_vsub_left
    (fun h => False.elim (hzb (vsub_eq_zero_iff_eq.mp h)))
  rcases wbtw_total_of_sameRay_vsub_left hr with h | h
  · exact Or.inl (mem_segment_iff_wbtw.mpr h)
  · exact Or.inr (segment_symm ℝ b a ▸ mem_segment_iff_wbtw.mpr h)

private theorem revolutionOf_inter (X Y : Set E3) :
    revolutionOf X ∩ revolutionOf Y = revolutionOf (X ∩ Y) := by
  ext p
  constructor
  · rintro ⟨⟨q, hqX, hq2, hq0, hq1, hqsq⟩, ⟨q', hq'Y, hq'2, hq'0, hq'1, hq'sq⟩⟩
    have h0 : q 0 = q' 0 := (sq_eq_sq₀ hq0 hq'0).mp (hqsq.trans hq'sq.symm)
    have hqq' : q = q' := by
      refine PiLp.ext fun i => ?_
      fin_cases i
      · exact h0
      · exact hq1.trans hq'1.symm
      · exact hq2.trans hq'2.symm
    exact ⟨q, ⟨hqX, hqq' ▸ hq'Y⟩, hq2, hq0, hq1, hqsq⟩
  · rintro ⟨q, ⟨hqX, hqY⟩, hrest⟩
    exact ⟨⟨q, hqX, hrest⟩, ⟨q, hqY, hrest⟩⟩

variable {φ : E3 → E3} {Pt : ℤ → E3}
  {Dp Dpint J A S T S'' T'' : ℤ → Set E3}
  {Dimg Dbdimg W I : Set E3} {P' : E3}

private theorem tower_segment_subset
    (htw : IsCanonicalTower φ Pt Dp Dpint J A S T S'' T'' Dimg Dbdimg W I P') (i : ℤ) :
    segment ℝ (Pt i) (Pt (i + 1)) ⊆ Dp i := by
  simpa using ((htw.config i).base.chain.segmentSubset (0 : Fin 3)).trans
    ((htw.config i).base.chain.interiorSubset (0 : Fin 3))

private theorem tower_segments_inter
    (htw : IsCanonicalTower φ Pt Dp Dpint J A S T S'' T'' Dimg Dbdimg W I P') (i : ℤ) :
    segment ℝ (Pt i) (Pt (i + 1)) ∩ segment ℝ (Pt (i + 1)) (Pt (i + 2)) =
      {Pt (i + 1)} := by
  have hprev : Pt i ∈ Dp (i - 1) := by
    have hh := tower_segment_subset htw (i - 1) (right_mem_segment ℝ _ _)
    simpa using hh
  have hnext : Pt (i + 2) ∈ Dp (i + 2) :=
    tower_segment_subset htw (i + 2) (left_mem_segment ℝ _ _)
  have haprev : Dp (i - 1) ∩ Dp (i + 1) = ∅ := by
    simpa [show i - 1 + 2 = i + 1 by omega] using (htw.config (i - 1)).base.chain.apart
  have hanext : Dp i ∩ Dp (i + 2) = ∅ := by
    simpa using (htw.config i).base.chain.apart
  ext z
  constructor
  · rintro ⟨hz₀, hz₁⟩
    by_contra hz
    have hzne : z ≠ Pt (i + 1) := hz
    rcases endpoint_mem_of_mem_segments hz₀ hz₁ hzne with hp | hp
    · have hh : Pt i ∈ Dp (i - 1) ∩ Dp (i + 1) :=
        ⟨hprev, tower_segment_subset htw (i + 1) (by simpa [add_assoc] using hp)⟩
      rw [haprev] at hh
      exact hh
    · have hh : Pt (i + 2) ∈ Dp i ∩ Dp (i + 2) :=
        ⟨tower_segment_subset htw i hp, hnext⟩
      rw [hanext] at hh
      exact hh
  · rintro rfl
    exact ⟨right_mem_segment ℝ _ _, left_mem_segment ℝ _ _⟩

private theorem tower_annulus_eq
    (htw : IsCanonicalTower φ Pt Dp Dpint J A S T S'' T'' Dimg Dbdimg W I P') (i : ℤ) :
    A i = revolutionOf (segment ℝ (Pt i) (Pt (i + 1))) := by
  simpa using (htw.config i).base.annulusEq (0 : Fin 3)

private theorem tower_annulus_inter
    (htw : IsCanonicalTower φ Pt Dp Dpint J A S T S'' T'' Dimg Dbdimg W I P') (i : ℤ) :
    A i ∩ A (i + 1) = J (i + 1) := by
  rw [tower_annulus_eq htw i, tower_annulus_eq htw (i + 1)]
  rw [show i + 1 + 1 = i + 2 by omega, revolutionOf_inter, tower_segments_inter htw i]
  simpa using ((htw.config i).base.circleEq (1 : Fin 4)).symm

theorem IsCanonicalTower.annulus_image_subset
    (htw : IsCanonicalTower φ Pt Dp Dpint J A S T S'' T'' Dimg Dbdimg W I P') (i : ℤ) :
    φ '' A i ⊆ φ '' S i := by
  apply image_mono
  simpa using ((htw.config i).base.annulusSubset (0 : Fin 3)).trans interior_subset

theorem IsCanonicalTower.annulus_image_disjoint
    (htw : IsCanonicalTower φ Pt Dp Dpint J A S T S'' T'' Dimg Dbdimg W I P')
    {i j : ℤ} (hij : 2 ≤ |i - j|) : Disjoint (φ '' A i) (φ '' A j) :=
  (htw.apart i j hij).mono (htw.annulus_image_subset i) (htw.annulus_image_subset j)

theorem IsCanonicalTower.annulus_image_inter_next
    (htw : IsCanonicalTower φ Pt Dp Dpint J A S T S'' T'' Dimg Dbdimg W I P') (i : ℤ) :
    (φ '' A i) ∩ (φ '' A (i + 1)) = φ '' J (i + 1) := by
  rw [← tower_annulus_inter htw i]
  symm
  apply Set.InjOn.image_inter (u := A i ∪ A (i + 1)) ?_ subset_union_left subset_union_right
  have hA₀ : A i ⊆ S i := by
    simpa using ((htw.config i).base.annulusSubset (0 : Fin 3)).trans interior_subset
  have hA₁ : A (i + 1) ⊆ S (i + 1) := by
    simpa using ((htw.config (i + 1)).base.annulusSubset (0 : Fin 3)).trans interior_subset
  have hsub : A i ∪ A (i + 1) ⊆ ⋃ j : Fin 3, S (i + ((j : ℕ) : ℤ)) := by
    rintro x (hx | hx)
    · exact mem_iUnion.mpr ⟨0, by simpa using hA₀ hx⟩
    · exact mem_iUnion.mpr ⟨1, by simpa using hA₁ hx⟩
  intro x hx y hy hxy
  exact congrArg Subtype.val ((htw.config i).isEmbedding.injective
    (a₁ := ⟨x, hsub hx⟩) (a₂ := ⟨y, hsub hy⟩) hxy)

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/AnnularChainRimIncidence.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/AnnularChainRimCylinder.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "Circle" => Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1

variable {φ : E3 → E3} {Pt : ℤ → E3}
  {Dp Dpint J A S T S'' T'' : ℤ → Set E3}
  {Dimg Dbdimg W I : Set E3} {P' : E3}

private theorem tower_annuli_locallyFinite
    (htw : IsCanonicalTower φ Pt Dp Dpint J A S T S'' T'' Dimg Dbdimg W I P') :
    LocallyFinite (fun i => (Subtype.val : (⋃ j, φ '' A j) → E3) ⁻¹' (φ '' A i)) := by
  intro x
  obtain ⟨i, hi⟩ := mem_iUnion.mp x.property
  have hxI := htw.subsetInterior i (htw.annulus_image_subset i hi)
  have hxD : (x : E3) ∈ Dimg \ (Dbdimg ∪ {P'}) := by
    rw [← htw.annuliEq, image_iUnion]
    exact x.property
  have hxP : (x : E3) ≠ P' := fun h => hxD.2 (Or.inr h)
  obtain ⟨U, hU, hfinite⟩ := htw.locallyFinite x hxI hxP
  refine ⟨Subtype.val ⁻¹' U, continuous_subtype_val.continuousAt.preimage_mem_nhds hU,
    hfinite.subset ?_⟩
  rintro j ⟨y, hyA, hyU⟩
  exact ⟨y, htw.annulus_image_subset j hyA, hyU⟩

theorem IsCanonicalTower.exists_annuli_cylinder_homeomorph
    (htw : IsCanonicalTower φ Pt Dp Dpint J A S T S'' T'' Dimg Dbdimg W I P') :
    ∃ c : (Circle × ℝ) ≃ₜ ↥(Dimg \ (Dbdimg ∪ {P'})),
      ∀ i : ℤ, range (fun x => (c (x, (i : ℝ)) : E3)) = φ '' J i := by
  classical
  choose e he₀ he₁ using htw.exists_annulus_homeomorph
  obtain ⟨e', hseam, hlevels⟩ := exists_compatible_annulus_homeomorphs e
    (fun i => (he₁ i).trans (he₀ (i + 1)).symm)
  have hinter (i : ℤ) : (φ '' A i) ∩ (φ '' A (i + 1)) =
      range (fun x => (e' i (x, 1) : E3)) := by
    rw [hlevels, he₁, htw.annulus_image_inter_next]
  obtain ⟨c, hc⟩ := exists_annulus_chain_cylinder_homeomorph e' hseam hinter
    (fun _ _ hij => htw.annulus_image_disjoint hij) (tower_annuli_locallyFinite htw)
  have hcover : (⋃ i, φ '' A i) = Dimg \ (Dbdimg ∪ {P'}) := by
    rw [← image_iUnion, htw.annuliEq]
  refine ⟨c.trans (Homeomorph.setCongr hcover), fun i => ?_⟩
  have hval (x : Circle) :
      ((c.trans (Homeomorph.setCongr hcover)) (x, (i : ℝ)) : E3) = e' i (x, 0) := by
    change (c (x, (i : ℝ)) : E3) = e' i (x, 0)
    simpa using hc i x 0
  simp_rw [hval]
  rw [hlevels, he₀]

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/AnnularChainRimCylinder.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/AnnularChainRimGenerators.lean ======
section


open Set Topology
open scoped ContinuousMap

namespace DifferentialGeometry.Topology.PiecewiseLinear

local notation "E3" => EuclideanSpace ℝ (Fin 3)

private theorem fundamentalGroup_map_real_level_bijective
    {M X : Type*} [TopologicalSpace M] [TopologicalSpace X]
    {Y Z : Set X} (c : (M × ℝ) ≃ₜ Y) (t : ℝ)
    (hZ : range (fun x => (c (x, t) : X)) = Z) (hZY : Z ⊆ Y) (x : Z) :
    Function.Bijective (FundamentalGroup.map
      (⟨Set.inclusion hZY, continuous_inclusion hZY⟩ : C(Z, Y)) x) := by
  let f : M → X := fun p => (c (p, t) : X)
  have hf : IsEmbedding f := IsEmbedding.subtypeVal.comp
    (c.isEmbedding.comp (isEmbedding_prodMkLeft t))
  let eZ := hf.toHomeomorph.trans (Homeomorph.setCongr hZ)
  let ep := (Homeomorph.refl M).prodCongr (Homeomorph.Set.univ ℝ).symm
  let e := (c.symm.toHomotopyEquiv.trans (ep.toHomotopyEquiv.trans
    (DifferentialGeometry.HomotopyEquiv.productConvex M convex_univ ⟨t, mem_univ t⟩))).trans
      eZ.toHomotopyEquiv
  apply bijective_fundamentalGroup_map_of_homotopyEquiv_leftInverse e
  intro z
  have hz : (z : X) ∈ range (fun p => (c (p, t) : X)) := by
    rw [hZ]
    exact z.property
  obtain ⟨p, hp⟩ := hz
  have hiz : Set.inclusion hZY z = c (p, t) := Subtype.ext hp.symm
  apply Subtype.ext
  change (c ((c.symm (Set.inclusion hZY z)).1, t) : X) = z
  rw [hiz, c.symm_apply_apply]
  exact hp

variable {φ : E3 → E3} {Pt : ℤ → E3}
  {Dp Dpint J A S T S'' T'' : ℤ → Set E3}
  {Dimg Dbdimg W I : Set E3} {P' : E3}

theorem IsCanonicalTower.circle_image_subset_punctured_disk
    (htw : IsCanonicalTower φ Pt Dp Dpint J A S T S'' T'' Dimg Dbdimg W I P') (i : ℤ) :
    φ '' J i ⊆ Dimg \ (Dbdimg ∪ {P'}) := by
  obtain ⟨c, hc⟩ := htw.exists_annuli_cylinder_homeomorph
  rw [← hc i]
  rintro _ ⟨x, rfl⟩
  exact (c (x, (i : ℝ))).property

theorem IsCanonicalTower.circle_fundamentalGroup_bijective
    (htw : IsCanonicalTower φ Pt Dp Dpint J A S T S'' T'' Dimg Dbdimg W I P') (i : ℤ)
    (hsub : φ '' J i ⊆ Dimg \ (Dbdimg ∪ {P'})) (x : φ '' J i) :
    Function.Bijective (FundamentalGroup.map
      (⟨Set.inclusion hsub, continuous_inclusion hsub⟩ :
        C(φ '' J i, ↥(Dimg \ (Dbdimg ∪ {P'})))) x) := by
  obtain ⟨c, hc⟩ := htw.exists_annuli_cylinder_homeomorph
  exact fundamentalGroup_map_real_level_bijective c (i : ℝ) (hc i) hsub x

private theorem spine_image_of_embedding {f : E3 → E3} {V Z : Set E3}
    (hf : IsEmbedding (V.domRestrict f)) (hZ : IsSpine V Z) : IsSpine (f '' V) (f '' Z) := by
  obtain ⟨e, p, hp, hZ⟩ := hZ
  let ef := hf.toHomeomorph.trans (Homeomorph.setCongr (Set.range_domRestrict f V))
  refine ⟨e.trans ef, p, hp, ?_⟩
  rw [hZ]
  simp only [image_image]
  rfl

theorem IsCanonicalTower.outer_spine
    (htw : IsCanonicalTower φ Pt Dp Dpint J A S T S'' T'' Dimg Dbdimg W I P') (i : ℤ) :
    IsSpine (φ '' S i) (φ '' J i) := by
  have hc := htw.config i
  have hSN : S i ⊆ ⋃ j : Fin 3, S (i + ((j : ℕ) : ℤ)) := by
    intro x hx
    exact mem_iUnion.mpr ⟨0, by simpa using hx⟩
  have hemb : IsEmbedding ((S i).domRestrict φ) :=
    hc.isEmbedding.comp (IsEmbedding.inclusion hSN)
  apply spine_image_of_embedding hemb
  have hsolid : S i = revolutionOf (Dp i) := by simpa using hc.base.solidEq (0 : Fin 3)
  have hcircle : J i = revolutionOf {Pt i} := by simpa using hc.base.circleEq (0 : Fin 4)
  rw [hsolid, hcircle]
  have hcell : IsTopologicalCellWithInterior 2 (Dp i) (Dpint i) := by
    simpa using hc.base.chain.cell (0 : Fin 3)
  have hhalf : ∀ p ∈ Dp i, p 2 = 0 ∧ 0 < p 0 := by
    simpa using hc.base.chain.halfPlane (0 : Fin 3)
  have hp : Pt i ∈ Dpint i := by
    simpa using hc.base.chain.segmentSubset (0 : Fin 3) (left_mem_segment ℝ _ _)
  exact isSpine_revolutionOf_of_mem_cellInterior hcell hhalf hp

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/AnnularChainRimGenerators.lean ======
