module

public import Poincare.Geometrization.Chapter04.ChartCovering
public import Poincare.Geometrization.Chapter04.LocalRoughDimension

@[expose] public section

/-!
# GC blueprint, Chapter 4: packing inside a finite-dimensional chart

This is the Euclidean grid estimate used in AC33.  It is stated directly for
the non-strict finite packing number and needs only a bounded, quantitatively
distance-expanding map; continuity and surjectivity are irrelevant.
-/

open Set
open scoped ENNReal NNReal

namespace Poincare.Geometrization.Chapter04

noncomputable section

open Chapter03

/-- A bounded map into `ℝ^m` with inverse Lipschitz constant `L` gives the
explicit ceiling-form polynomial bound on non-strict packing numbers. -/
theorem roughPackingNumber_le_of_bounded_euclidean_chart
    {X : Type*} [PseudoMetricSpace X] {A : Set X}
    {m : ℕ} (hm : 0 < m) {B L ε : ℝ}
    (hB : 0 ≤ B) (hL : 0 < L) (hε : 0 < ε)
    (F : ↥A → EuclideanSpace ℝ (Fin m))
    (hFbound : ∀ x, ‖F x‖ ≤ B)
    (hFlower : ∀ (x y : ↥A),
      L⁻¹ * dist (x : X) (y : X) ≤ dist (F x) (F y)) :
    roughPackingNumber A ε ≤
      ((1 + Nat.ceil (4 * B * L * Real.sqrt m / ε)) ^ m : ℝ≥0∞) := by
  classical
  have hsqrt : 0 < Real.sqrt m :=
    Real.sqrt_pos.2 (by exact_mod_cast hm)
  let s : ℝ := ε / L
  let w : ℝ := s / (2 * Real.sqrt m)
  let C : ℝ := 4 * B * L * Real.sqrt m / ε
  have hs : 0 < s := by
    dsimp only [s]
    exact div_pos hε hL
  have hw : 0 < w := by
    dsimp only [w]
    positivity
  have hwidth : (m : ℝ) * w ^ 2 < s ^ 2 := by
    have hsqrtSq : (Real.sqrt (m : ℝ)) ^ 2 = m :=
      Real.sq_sqrt (by positivity)
    dsimp only [w]
    field_simp [ne_of_gt hsqrt]
    nlinarith [sq_pos_of_pos hs]
  have hbins : 2 * B / w ≤ C := by
    have hεne : ε ≠ 0 := ne_of_gt hε
    have hLne : L ≠ 0 := ne_of_gt hL
    have hsqrtne : Real.sqrt (m : ℝ) ≠ 0 := ne_of_gt hsqrt
    dsimp only [w, s, C]
    field_simp [hεne, hLne, hsqrtne]
    linarith
  unfold roughPackingNumber
  refine iSup_le fun T ↦ iSup_le fun hTA ↦ iSup_le fun hTsep ↦ ?_
  let f : ↥T → EuclideanSpace ℝ (Fin m) := fun x ↦ F ⟨x, hTA x.2⟩
  have hfSeparated (x y : ↥T) (hxy : x ≠ y) :
      s ≤ dist (f x) (f y) := by
    have hxyX : (x : X) ≠ (y : X) := fun h ↦ hxy (Subtype.ext h)
    have hsep : ε ≤ dist (x : X) (y : X) := hTsep x.2 y.2 hxyX
    calc
      s = L⁻¹ * ε := by
        dsimp only [s]
        field_simp [ne_of_gt hL]
      _ ≤ L⁻¹ * dist (x : X) (y : X) :=
        mul_le_mul_of_nonneg_left hsep (inv_nonneg.mpr hL.le)
      _ ≤ dist (f x) (f y) := by
        change L⁻¹ * dist (x : X) (y : X) ≤
          dist (F ⟨x, hTA x.2⟩) (F ⟨y, hTA y.2⟩)
        simpa only using hFlower
          (⟨x, hTA x.2⟩ : ↥A) (⟨y, hTA y.2⟩ : ↥A)
  have hfInjective : Function.Injective f := by
    intro x y hxy
    by_contra hne
    have hpos : 0 < dist (f x) (f y) := hs.trans_le (hfSeparated x y hne)
    rw [hxy, dist_self] at hpos
    exact (lt_irrefl 0 hpos)
  let V : Set (EuclideanSpace ℝ (Fin m)) := Set.range f
  have hVfinite : V.Finite := Set.finite_range f
  have hVbound : ∀ z ∈ V, ‖z‖ ≤ B := by
    intro z hz
    obtain ⟨x, rfl⟩ := hz
    exact hFbound ⟨x, hTA x.2⟩
  have hVsep : IsSeparatedAtLeast s V := by
    intro z hz z' hz' hzz'
    obtain ⟨x, rfl⟩ := hz
    obtain ⟨y, rfl⟩ := hz'
    exact hfSeparated x y (fun hxy ↦ hzz' (congrArg f hxy))
  have hVcard := finite_euclideanCube_ncard_le hm hB hw hs hwidth hbins
    V hVfinite hVbound hVsep
  have hcard : T.card ≤ (1 + Nat.ceil C) ^ m := by
    calc
      T.card = Nat.card ↥T := by simp
      _ ≤ (1 + Nat.ceil C) ^ m := by
        simpa only [V, Set.ncard_range_of_injective hfInjective] using hVcard
  exact_mod_cast hcard

end

end Poincare.Geometrization.Chapter04
