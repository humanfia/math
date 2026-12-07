-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Topology/PiecewiseLinear/Section34MarkedCellReflection.lean, DifferentialGeometry/Topology/PiecewiseLinear/Section34MarkedCellPageImages.lean, DifferentialGeometry/Topology/PiecewiseLinear/Section34MarkedCellSideAlignment.lean, DifferentialGeometry/Topology/PiecewiseLinear/Section34MarkedCellPageAlignment.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Topology.PiecewiseLinear.Section34MarkedCellSides

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/Section34MarkedCellReflection.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

def section34SquareSign (a b : Bool) : (ℝ × ℝ) ≃ₗ[ℝ] (ℝ × ℝ) :=
  (if a then LinearEquiv.neg ℝ else LinearEquiv.refl ℝ ℝ).prodCongr
    (if b then LinearEquiv.neg ℝ else LinearEquiv.refl ℝ ℝ)

def section34CellSign (a b : Bool) : ((ℝ × ℝ) × ℝ) ≃ₗ[ℝ] ((ℝ × ℝ) × ℝ) :=
  (section34SquareSign a b).prodCongr (LinearEquiv.refl ℝ ℝ)

def section34SpokeSignPerm (a b : Bool) : Equiv.Perm (Fin 4) :=
  (if a then Equiv.swap 0 2 else Equiv.refl _).trans
    (if b then Equiv.swap 1 3 else Equiv.refl _)

private theorem square_sign_involutive (a b : Bool) :
    Function.Involutive (section34SquareSign a b) := by
  intro p
  cases a <;> cases b <;> simp [section34SquareSign]

private theorem square_sign_mapsTo (a b : Bool) :
    MapsTo (section34SquareSign a b) spliceSquare spliceSquare := by
  rintro ⟨x, y⟩ ⟨⟨hx₀, hx₁⟩, ⟨hy₀, hy₁⟩⟩
  cases a <;> cases b <;>
    simp only [section34SquareSign, Bool.false_eq_true, ↓reduceIte, LinearEquiv.prodCongr_apply,
      LinearEquiv.refl_apply, LinearEquiv.neg_apply, spliceSquare,
      mem_prod, mem_Icc] <;>
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

private theorem square_sign_image (a b : Bool) :
    section34SquareSign a b '' spliceSquare = spliceSquare := by
  apply Subset.antisymm (image_subset_iff.mpr (square_sign_mapsTo a b))
  intro p hp
  exact ⟨section34SquareSign a b p, square_sign_mapsTo a b hp,
    square_sign_involutive a b p⟩

private theorem square_sign_leaf (a b : Bool) (i : Fin 4) :
    section34SquareSign a b (fourSpokeModelLeaf i) =
      fourSpokeModelLeaf (section34SpokeSignPerm a b i) := by
  cases a <;> cases b <;> fin_cases i <;>
    norm_num [section34SquareSign, section34SpokeSignPerm, fourSpokeModelLeaf,
      Equiv.swap_apply_def, Fin.ext_iff]

theorem section34_cell_sign_axis (a b : Bool) (t : ℝ) :
    section34CellSign a b (0, t) = (0, t) := by
  simp [section34CellSign]

theorem section34_cell_sign_face_image (a b : Bool) (T : Set ℝ) :
    section34CellSign a b '' (spliceSquare ×ˢ T) = spliceSquare ×ˢ T := by
  change Prod.map (section34SquareSign a b) id '' _ = _
  rw [prodMap_image_prod, square_sign_image, image_id]

theorem section34_cell_sign_ribbon_image (a b : Bool) (i : Fin 4) :
    section34CellSign a b '' section34MarkedRibbon i =
      section34MarkedRibbon (section34SpokeSignPerm a b i) := by
  change Prod.map (section34SquareSign a b) id '' _ = _
  rw [section34MarkedRibbon, prodMap_image_prod, image_id]
  have h := image_segment ℝ (section34SquareSign a b).toLinearMap.toAffineMap
    (0 : ℝ × ℝ) (fourSpokeModelLeaf i)
  change section34SquareSign a b '' _ =
    segment ℝ (section34SquareSign a b 0)
      (section34SquareSign a b (fourSpokeModelLeaf i)) at h
  rw [map_zero, square_sign_leaf] at h
  rw [h]
  rfl

theorem isPLHomeomorphOn_section34_cell_sign (a b : Bool) :
    IsPLHomeomorphOn (section34CellSign a b) spliceCylinder spliceCylinder := by
  have hpoly := isHPolytope_spliceCylinder.isPolyhedron
  have h := isPLHomeomorphOn_of_isPiecewiseAffineOn_of_bijOn hpoly
    ((isPiecewiseAffineOn_of_affine
      (section34CellSign a b).toLinearMap.toAffineMap isOpen_univ).mono_of_isPolyhedron
        hpoly (subset_univ _)) (section34CellSign a b).injective.injOn.bijOn_image
  change IsPLHomeomorphOn (section34CellSign a b) spliceCylinder
    (section34CellSign a b '' (spliceSquare ×ˢ Icc (0 : ℝ) 1)) at h
  rwa [section34_cell_sign_face_image] at h

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/Section34MarkedCellReflection.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/Section34MarkedCellPageImages.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

private theorem ribbon_images_of_core_sides
    {E : Type*} [TopologicalSpace E] {G : (ℝ × ℝ) × ℝ → E} {C S X : Set E}
    {i j : Fin 4} (hS : G '' (section34MarkedRibbon i ∪ section34MarkedRibbon j) = C ∩ S)
    (haxis : MapsTo G section34MarkedAxis (frontier X)) (hX : IsClosed X)
    (hpos : G '' section34MarkedRibbonCore i ⊆ interior X)
    (hneg : G '' section34MarkedRibbonCore j ⊆ Xᶜ) :
    G '' section34MarkedRibbon i = (C ∩ S) ∩ X ∧
      G '' section34MarkedRibbon j = (C ∩ S) \ interior X := by
  constructor
  · apply Subset.antisymm
    · rintro x ⟨p, hp, rfl⟩
      refine ⟨hS.subset ⟨p, Or.inl hp, rfl⟩, ?_⟩
      by_cases hp0 : p.1 = 0
      · exact hX.frontier_subset (haxis ⟨hp0, hp.2⟩)
      · exact interior_subset (hpos ⟨p, ⟨⟨hp.1, hp0⟩, hp.2⟩, rfl⟩)
    · rintro x ⟨hx, hxX⟩
      obtain ⟨p, hp, rfl⟩ := hS.symm.subset hx
      rcases hp with hp | hp
      · exact ⟨p, hp, rfl⟩
      · by_cases hp0 : p.1 = 0
        · exact ⟨p, section34_marked_axis_subset_ribbon i ⟨hp0, hp.2⟩, rfl⟩
        · exact (hneg ⟨p, ⟨⟨hp.1, hp0⟩, hp.2⟩, rfl⟩ hxX).elim
  · apply Subset.antisymm
    · rintro x ⟨p, hp, rfl⟩
      refine ⟨hS.subset ⟨p, Or.inr hp, rfl⟩, ?_⟩
      by_cases hp0 : p.1 = 0
      · exact fun h => disjoint_left.mp disjoint_interior_frontier h (haxis ⟨hp0, hp.2⟩)
      · exact fun h => hneg ⟨p, ⟨⟨hp.1, hp0⟩, hp.2⟩, rfl⟩ (interior_subset h)
    · rintro x ⟨hx, hxX⟩
      obtain ⟨p, hp, rfl⟩ := hS.symm.subset hx
      rcases hp with hp | hp
      · by_cases hp0 : p.1 = 0
        · exact ⟨p, section34_marked_axis_subset_ribbon j ⟨hp0, hp.2⟩, rfl⟩
        · exact (hxX (hpos ⟨p, ⟨⟨hp.1, hp0⟩, hp.2⟩, rfl⟩)).elim
      · exact ⟨p, hp, rfl⟩

theorem HasPLCrossingAt.opposite_marked_cell_ribbon_images
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {S X C : Set E}
    {G : (ℝ × ℝ) × ℝ → E} (hG : IsPLHomeomorphOn G spliceCylinder C) (i : Fin 4)
    (hS : G '' (section34MarkedRibbon i ∪ section34MarkedRibbon (i + 2)) = C ∩ S)
    (hF : G '' (section34MarkedRibbon (i + 1) ∪ section34MarkedRibbon (i + 3)) =
      C ∩ frontier X)
    (hc : G (0, 1 / 2) ∈ interior C)
    (hcross : HasPLCrossingAt S (frontier X) (G (0, 1 / 2)))
    (hball : ∀ N ∈ 𝓝 (G (0, 1 / 2)),
      ∃ (c : EuclideanSpace ℝ (Fin 2)) (r : ℝ) (g : EuclideanSpace ℝ (Fin 2) → E),
        0 < r ∧ ContinuousOn g (Metric.ball c r) ∧ InjOn g (Metric.ball c r) ∧
          MapsTo g (Metric.ball c r) (S ∩ N) ∧ g c = G (0, 1 / 2))
    (hX : IsClosed X) (hreg : closure (interior X) = X) :
    (G '' section34MarkedRibbon i = (C ∩ S) ∩ X ∧
      G '' section34MarkedRibbon (i + 2) = (C ∩ S) \ interior X) ∨
    (G '' section34MarkedRibbon i = (C ∩ S) \ interior X ∧
      G '' section34MarkedRibbon (i + 2) = (C ∩ S) ∩ X) := by
  have haxis : MapsTo G section34MarkedAxis (frontier X) := fun p hp =>
    (hF.subset ⟨p, Or.inl (section34_marked_axis_subset_ribbon (i + 1) hp), rfl⟩).2
  rcases hcross.opposite_marked_cell_ribbon_sides hG i hS hF hc hball hX hreg with h | h
  · exact Or.inl (ribbon_images_of_core_sides hS haxis hX h.1 h.2)
  · have hS' := (congrArg (fun Z => G '' Z) (union_comm _ _)).trans hS
    exact Or.inr (ribbon_images_of_core_sides hS' haxis hX h.2 h.1).symm

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/Section34MarkedCellPageImages.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/Section34MarkedCellSideAlignment.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

private theorem exists_cell_sign_for_opposite_pairs
    {E : Type*} {G : (ℝ × ℝ) × ℝ → E} {P : Fin 4 → Set E}
    (heven : (G '' section34MarkedRibbon 0 = P 0 ∧
        G '' section34MarkedRibbon 2 = P 2) ∨
      (G '' section34MarkedRibbon 0 = P 2 ∧ G '' section34MarkedRibbon 2 = P 0))
    (hodd : (G '' section34MarkedRibbon 1 = P 1 ∧
        G '' section34MarkedRibbon 3 = P 3) ∨
      (G '' section34MarkedRibbon 1 = P 3 ∧ G '' section34MarkedRibbon 3 = P 1)) :
    ∃ a b : Bool, ∀ i, G '' section34MarkedRibbon (section34SpokeSignPerm a b i) = P i := by
  rcases heven with he | he <;> rcases hodd with ho | ho
  · refine ⟨false, false, ?_⟩
    intro i
    fin_cases i <;> simp only [section34SpokeSignPerm, Bool.false_eq_true,
      ↓reduceIte, Equiv.trans_apply, Equiv.refl_apply] <;>
      first | exact he.1 | exact he.2 | exact ho.1 | exact ho.2
  · refine ⟨false, true, ?_⟩
    intro i
    fin_cases i <;> simp only [section34SpokeSignPerm, Bool.false_eq_true,
      ↓reduceIte, Equiv.trans_apply, Equiv.refl_apply, Equiv.swap_apply_def] <;>
      norm_num [Fin.ext_iff] <;> first | exact he.1 | exact he.2 | exact ho.1 | exact ho.2
  · refine ⟨true, false, ?_⟩
    intro i
    fin_cases i <;> simp only [section34SpokeSignPerm, Bool.false_eq_true,
      ↓reduceIte, Equiv.trans_apply, Equiv.refl_apply, Equiv.swap_apply_def] <;>
      norm_num [Fin.ext_iff] <;> first | exact he.1 | exact he.2 | exact ho.1 | exact ho.2
  · refine ⟨true, true, ?_⟩
    intro i
    fin_cases i <;> simp only [section34SpokeSignPerm, ↓reduceIte,
      Equiv.trans_apply, Equiv.swap_apply_def] <;>
      norm_num [Fin.ext_iff] <;> first | exact he.1 | exact he.2 | exact ho.1 | exact ho.2

theorem exists_marked_cell_side_alignment
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {S₀ S₁ X Y C : Set E} {G : (ℝ × ℝ) × ℝ → E}
    (hG : IsPLHomeomorphOn G spliceCylinder C)
    (hS₀ : G '' (section34MarkedRibbon 0 ∪ section34MarkedRibbon 2) = C ∩ S₀)
    (hS₁ : G '' (section34MarkedRibbon 1 ∪ section34MarkedRibbon 3) = C ∩ S₁)
    (hFX : C ∩ S₀ = C ∩ frontier X) (hFY : C ∩ S₁ = C ∩ frontier Y)
    (hc : G (0, 1 / 2) ∈ interior C)
    (hcross : HasPLCrossingAt S₀ S₁ (G (0, 1 / 2)))
    (hball₀ : ∀ N ∈ 𝓝 (G (0, 1 / 2)),
      ∃ (c : EuclideanSpace ℝ (Fin 2)) (r : ℝ) (g : EuclideanSpace ℝ (Fin 2) → E),
        0 < r ∧ ContinuousOn g (Metric.ball c r) ∧ InjOn g (Metric.ball c r) ∧
          MapsTo g (Metric.ball c r) (S₀ ∩ N) ∧ g c = G (0, 1 / 2))
    (hball₁ : ∀ N ∈ 𝓝 (G (0, 1 / 2)),
      ∃ (c : EuclideanSpace ℝ (Fin 2)) (r : ℝ) (g : EuclideanSpace ℝ (Fin 2) → E),
        0 < r ∧ ContinuousOn g (Metric.ball c r) ∧ InjOn g (Metric.ball c r) ∧
          MapsTo g (Metric.ball c r) (S₁ ∩ N) ∧ g c = G (0, 1 / 2))
    (hX : IsClosed X) (hY : IsClosed Y)
    (hregX : closure (interior X) = X) (hregY : closure (interior Y) = Y) :
    ∃ H : (ℝ × ℝ) × ℝ → E, IsPLHomeomorphOn H spliceCylinder C ∧
      (∀ t, H (0, t) = G (0, t)) ∧
      (∀ T : Set ℝ, H '' (spliceSquare ×ˢ T) = G '' (spliceSquare ×ˢ T)) ∧
      H '' section34MarkedRibbon 0 = (C ∩ S₀) ∩ Y ∧
      H '' section34MarkedRibbon 2 = (C ∩ S₀) \ interior Y ∧
      H '' section34MarkedRibbon 1 = (C ∩ S₁) ∩ X ∧
      H '' section34MarkedRibbon 3 = (C ∩ S₁) \ interior X := by
  have hcross₀ : HasPLCrossingAt S₀ (frontier Y) (G (0, 1 / 2)) := by
    apply hcross.congr (Filter.Eventually.of_forall fun _ => Iff.rfl)
    filter_upwards [isOpen_interior.mem_nhds hc] with x hx
    exact ⟨fun h => (hFY.subset ⟨interior_subset hx, h⟩).2,
      fun h => (hFY.symm.subset ⟨interior_subset hx, h⟩).2⟩
  have hcross₁ : HasPLCrossingAt S₁ (frontier X) (G (0, 1 / 2)) := by
    apply hcross.symm.congr (Filter.Eventually.of_forall fun _ => Iff.rfl)
    filter_upwards [isOpen_interior.mem_nhds hc] with x hx
    exact ⟨fun h => (hFX.subset ⟨interior_subset hx, h⟩).2,
      fun h => (hFX.symm.subset ⟨interior_subset hx, h⟩).2⟩
  have heven := hcross₀.opposite_marked_cell_ribbon_images hG 0 hS₀
    (hS₁.trans hFY) hc hball₀ hY hregY
  have hodd := hcross₁.opposite_marked_cell_ribbon_images hG 1 hS₁
    ((congrArg (fun Z => G '' Z) (union_comm _ _)).trans (hS₀.trans hFX))
      hc hball₁ hX hregX
  let P : Fin 4 → Set E := ![(C ∩ S₀) ∩ Y, (C ∩ S₁) ∩ X,
    (C ∩ S₀) \ interior Y, (C ∩ S₁) \ interior X]
  obtain ⟨a, b, hab⟩ := exists_cell_sign_for_opposite_pairs (P := P) heven hodd
  let H := G ∘ section34CellSign a b
  have himage (i : Fin 4) : H '' section34MarkedRibbon i = P i := by
    rw [show H = G ∘ section34CellSign a b from rfl, image_comp,
      section34_cell_sign_ribbon_image, hab]
  refine ⟨H, (isPLHomeomorphOn_section34_cell_sign a b).trans hG, ?_, ?_,
    himage 0, himage 2, himage 1, himage 3⟩
  · intro t
    exact congrArg G (section34_cell_sign_axis a b t)
  · intro T
    rw [show H = G ∘ section34CellSign a b from rfl, image_comp,
      section34_cell_sign_face_image]

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/Section34MarkedCellSideAlignment.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/Section34MarkedCellPageAlignment.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

theorem exists_marked_cell_page_alignment
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {S₀ S₁ X Y C N W₀ W₁ : Set E} {P : Fin 4 → Set E}
    {G : (ℝ × ℝ) × ℝ → E} (hG : IsPLHomeomorphOn G spliceCylinder C)
    (hS₀ : G '' (section34MarkedRibbon 0 ∪ section34MarkedRibbon 2) = C ∩ S₀)
    (hS₁ : G '' (section34MarkedRibbon 1 ∪ section34MarkedRibbon 3) = C ∩ S₁)
    (hFX : C ∩ S₀ = C ∩ frontier X) (hFY : C ∩ S₁ = C ∩ frontier Y)
    (hc : G (0, 1 / 2) ∈ interior C)
    (hcross : HasPLCrossingAt S₀ S₁ (G (0, 1 / 2)))
    (hball₀ : ∀ O ∈ 𝓝 (G (0, 1 / 2)),
      ∃ (c : EuclideanSpace ℝ (Fin 2)) (r : ℝ) (g : EuclideanSpace ℝ (Fin 2) → E),
        0 < r ∧ ContinuousOn g (Metric.ball c r) ∧ InjOn g (Metric.ball c r) ∧
          MapsTo g (Metric.ball c r) (S₀ ∩ O) ∧ g c = G (0, 1 / 2))
    (hball₁ : ∀ O ∈ 𝓝 (G (0, 1 / 2)),
      ∃ (c : EuclideanSpace ℝ (Fin 2)) (r : ℝ) (g : EuclideanSpace ℝ (Fin 2) → E),
        0 < r ∧ ContinuousOn g (Metric.ball c r) ∧ InjOn g (Metric.ball c r) ∧
          MapsTo g (Metric.ball c r) (S₁ ∩ O) ∧ g c = G (0, 1 / 2))
    (hX : IsClosed X) (hY : IsClosed Y)
    (hregX : closure (interior X) = X) (hregY : closure (interior Y) = Y)
    (hCN : C ⊆ N) (hNW₀ : N ∩ S₀ = N ∩ W₀) (hNW₁ : N ∩ S₁ = N ∩ W₁)
    (hP₀ : P 0 = W₀ ∩ Y) (hP₂ : P 2 = W₀ \ interior Y)
    (hP₁ : P 1 = W₁ ∩ X) (hP₃ : P 3 = W₁ \ interior X) :
    ∃ H : (ℝ × ℝ) × ℝ → E, IsPLHomeomorphOn H spliceCylinder C ∧
      (∀ t, H (0, t) = G (0, t)) ∧
      (∀ T : Set ℝ, H '' (spliceSquare ×ˢ T) = G '' (spliceSquare ×ˢ T)) ∧
      ∀ i, H '' section34MarkedRibbon i = C ∩ P i := by
  have hCW₀ : C ∩ S₀ = C ∩ W₀ := by
    have h := congrArg (fun A => C ∩ A) hNW₀
    rwa [← inter_assoc, inter_eq_left.mpr hCN, ← inter_assoc, inter_eq_left.mpr hCN] at h
  have hCW₁ : C ∩ S₁ = C ∩ W₁ := by
    have h := congrArg (fun A => C ∩ A) hNW₁
    rwa [← inter_assoc, inter_eq_left.mpr hCN, ← inter_assoc, inter_eq_left.mpr hCN] at h
  obtain ⟨H, hH, haxis, hfaces, h₀, h₂, h₁, h₃⟩ := exists_marked_cell_side_alignment hG
    hS₀ hS₁ hFX hFY hc hcross hball₀ hball₁ hX hY hregX hregY
  refine ⟨H, hH, haxis, hfaces, ?_⟩
  intro i
  fin_cases i
  · change H '' section34MarkedRibbon 0 = C ∩ P 0
    simpa only [hP₀, hCW₀, inter_assoc] using h₀
  · change H '' section34MarkedRibbon 1 = C ∩ P 1
    simpa only [hP₁, hCW₁, inter_assoc] using h₁
  · change H '' section34MarkedRibbon 2 = C ∩ P 2
    simpa only [hP₂, hCW₀, inter_sdiff_assoc] using h₂
  · change H '' section34MarkedRibbon 3 = C ∩ P 3
    simpa only [hP₃, hCW₁, inter_sdiff_assoc] using h₃

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/Section34MarkedCellPageAlignment.lean ======
