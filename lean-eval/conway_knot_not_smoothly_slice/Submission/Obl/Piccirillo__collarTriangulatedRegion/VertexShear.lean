-- Adapted from this LOT tree, o061/x0251, Submission/Obl/Piccirillo__fillPolyhedralExterior/VertexShear.lean at 3f134c4.
import Submission.Lib.PolyhedralPairs

/-! A change of coordinates giving strictly positive height on finitely many
planes through the origin, away from the origin itself. -/

open Set Metric LeanEval.KnotTheory
namespace Submission.Obl.Piccirillo__collarTriangulatedRegion

namespace VertexShear

abbrev Coordinates := Fin 3 → ℝ

private def vertical : Coordinates := ![0, 0, 1]

private theorem vertical_ne : vertical ≠ 0 := by
  intro h
  have := congrFun h 2
  norm_num [vertical] at this

/-- A linear coordinate system with its third axis transverse to all the given planes. -/
theorem transverse_coordinates {ι : Type*} [Finite ι] [Nonempty ι]
    (V : ι → Submodule ℝ R3) (hV : ∀ i, V i ≠ ⊤) :
    ∃ q : R3 ≃ₗ[ℝ] Coordinates, ∀ i, ![0, 0, 1] ∉ (V i).map q.toLinearMap := by
  classical
  obtain ⟨v, hv⟩ := Submodule.exists_forall_notMem_of_forall_ne_top V hV
  let i : ι := Classical.arbitrary ι
  have hv0 : v ≠ 0 := fun h => hv i (h ▸ (V i).zero_mem)
  let e := (EuclideanSpace.equiv (Fin 3) ℝ).toLinearEquiv
  have hu : e.symm vertical ≠ 0 := by simpa using vertical_ne
  let a := LinearEquiv.toSpanNonzeroSingleton ℝ R3 v hv0
  let b := LinearEquiv.toSpanNonzeroSingleton ℝ R3 (e.symm vertical) hu
  obtain ⟨g, hg⟩ := Submodule.exists_linearEquiv_restrict_eq (a.symm.trans b)
  have hv' := hg (a 1)
  change (b (a.symm (a 1))).val = g (a 1).val at hv'
  rw [a.symm_apply_apply] at hv'
  simp only [a, b, LinearEquiv.toSpanNonzeroSingleton_one] at hv'
  let q := g.trans e
  have hq : q v = vertical := by
    change e (g v) = _
    rw [← hv', e.apply_symm_apply]
  refine ⟨q, fun j h => ?_⟩
  obtain ⟨w, hw, he⟩ := h
  exact hv j (q.injective (he.trans hq.symm) ▸ hw)

private def horizontal (y : Coordinates) : ℝ := |y 0| + |y 1|

/-- On the union of the transverse planes, the ratio of height to horizontal
length is bounded. Normalize to a compact set of directions. -/
theorem exists_raise {ι : Type*} [Finite ι] (V : ι → Submodule ℝ Coordinates)
    (hV : ∀ i, ![0,0,1] ∉ V i) :
    ∃ k : ℝ, ∀ i (y : Coordinates), y ∈ V i → y ≠ 0 →
      0 < y 2 + k * (|y 0| + |y 1|) := by
  let S := sphere (0 : Coordinates) 1 ∩ ⋃ i, (V i : Set Coordinates)
  have hS : IsCompact S := (isCompact_sphere _ _).inter_right
    (isClosed_iUnion_of_finite fun i => (V i).isClosed_of_finiteDimensional)
  have hpos (i) (y : Coordinates) (hy : y ∈ V i) (h : y ≠ 0) : 0 < horizontal y := by
    have hp : 0 ≤ horizontal y := add_nonneg (abs_nonneg _) (abs_nonneg _)
    apply hp.lt_of_ne'
    intro he
    have ha : y 0 = 0 := abs_eq_zero.mp (by dsimp [horizontal] at he; linarith [abs_nonneg (y 0), abs_nonneg (y 1)])
    have hb : y 1 = 0 := abs_eq_zero.mp (by dsimp [horizontal] at he; linarith [abs_nonneg (y 0), abs_nonneg (y 1)])
    have hrepr : y = y 2 • vertical := by
      ext j; fin_cases j <;> simp [vertical, ha, hb]
    have hc : y 2 ≠ 0 := by
      intro hc
      exact h (hrepr.trans (by simp [hc]))
    exact hV i (((V i).smul_mem_iff hc).mp (hrepr ▸ hy : y 2 • vertical ∈ V i))
  have hc : Continuous horizontal := (continuous_apply 0).abs.add (continuous_apply 1).abs
  have hr : ContinuousOn (fun y : Coordinates => (-y 2) / horizontal y) S := by
    refine (continuous_apply 2).neg.continuousOn.div hc.continuousOn ?_
    rintro y ⟨hy, hm⟩
    obtain ⟨i, hi⟩ := mem_iUnion.mp hm
    have hnorm := mem_sphere_zero_iff_norm.mp hy
    exact (hpos i y hi (fun h => by simp [h] at hnorm)).ne'
  obtain ⟨c, hbound⟩ := hS.bddAbove_image hr
  refine ⟨c + 1, fun i y hy hn => ?_⟩
  let a : ℝ := ‖y‖⁻¹
  have ha : 0 < a := inv_pos.mpr (norm_pos_iff.mpr hn)
  have hunit : a • y ∈ S := ⟨mem_sphere_zero_iff_norm.mpr (norm_smul_inv_norm (𝕜 := ℝ) hn),
    mem_iUnion.mpr ⟨i, (V i).smul_mem a hy⟩⟩
  have hfrac : -((a • y) 2) / horizontal (a • y) ≤ c := hbound (mem_image_of_mem _ hunit)
  have hhor : horizontal (a • y) = a * horizontal y := by
    simp [horizontal, Pi.smul_apply, abs_mul, abs_of_pos ha, mul_add]
  rw [hhor, Pi.smul_apply, smul_eq_mul] at hfrac
  have hprod := (div_le_iff₀ (mul_pos ha (hpos i y hy hn))).mp hfrac
  have hle : -(y 2) ≤ c * horizontal y := by
    apply le_of_mul_le_mul_left (a := a) _ ha
    linarith only [hprod, mul_assoc c a (horizontal y), mul_left_comm c a (horizontal y)]
  change 0 < y 2 + (c + 1) * horizontal y
  linarith [hpos i y hy hn]

/-- Vertical shear by a multiple of the horizontal one-norm. -/
noncomputable def raise (k : ℝ) : Coordinates ≃ₜ Coordinates where
  toFun y := ![y 0, y 1, y 2 + k * horizontal y]
  invFun y := ![y 0, y 1, y 2 - k * horizontal y]
  left_inv y := by ext i; fin_cases i <;> simp [horizontal]
  right_inv y := by ext i; fin_cases i <;> simp [horizontal]
  continuous_toFun := by
    apply continuous_pi; intro i; fin_cases i <;> dsimp [horizontal] <;> fun_prop
  continuous_invFun := by
    apply continuous_pi; intro i; fin_cases i <;> dsimp [horizontal] <;> fun_prop

theorem raise_zero (k : ℝ) : raise k 0 = 0 := by ext i; fin_cases i <;> simp [raise,horizontal]

theorem raise_height (k : ℝ) (y : Coordinates) :
    raise k y 2 = y 2 + k * (|y 0| + |y 1|) := rfl

theorem raise_symm (k : ℝ) : (raise k).symm = raise (-k) := by
  ext y i; fin_cases i <;> simp [raise,sub_eq_add_neg]

/-- Formula on one of the four closed horizontal quadrants. -/
noncomputable def formula (k a b : ℝ) : Coordinates →ₗ[ℝ] Coordinates :=
  let p (i : Fin 3) := LinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) i
  LinearMap.pi ![p 0, p 1, p 2 + k • (a • p 0 + b • p 1)]

theorem formula_eq {k a b : ℝ} {y : Coordinates}
    (ha : |y 0| = a * y 0) (hb : |y 1| = b * y 1) : raise k y = formula k a b y := by
  ext i
  fin_cases i <;> simp [formula, raise, horizontal, ha, hb, mul_add]

private theorem abs_sign (a : ℝ) : ∃ b ∈ ({-1, 1} : Finset ℝ), |a| = b * a := by
  rcases le_total 0 a with h | h
  · exact ⟨1, by simp, by simp [abs_of_nonneg h]⟩
  · exact ⟨-1, by simp, by simp [abs_of_nonpos h]⟩

theorem raise_formulas (k : ℝ) : ∃ F : Finset (Coordinates →ₗ[ℝ] Coordinates),
    ∀ y, ∃ L ∈ F, raise k y = L y := by
  classical
  let s : Finset ℝ := {-1,1}
  refine ⟨(s ×ˢ s).image (fun z => formula k z.1 z.2), fun y => ?_⟩
  obtain ⟨a,ha,he⟩ := abs_sign (y 0)
  obtain ⟨b,hb,hf⟩ := abs_sign (y 1)
  exact ⟨formula k a b, Finset.mem_image.mpr ⟨(a,b), Finset.mem_product.mpr ⟨ha,hb⟩, rfl⟩,
    formula_eq he hf⟩

end VertexShear
end Submission.Obl.Piccirillo__collarTriangulatedRegion
