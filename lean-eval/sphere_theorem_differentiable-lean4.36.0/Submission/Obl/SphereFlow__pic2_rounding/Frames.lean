import Mathlib
import ChallengeDeps
import Submission.Seed.SphereBridge

/-!
A strict PIC2 inequality detects every sectional curvature in dimension at least four.
The four-frame need only be orthonormal at the point under consideration, so smooth
extension of the two additional vectors suffices.
-/

open Bundle
open scoped Manifold ContDiff

namespace Submission.Obl.SphereFlow__pic2_rounding

/-- Extend a prescribed orthonormal pair to a four-frame, placing the pair in slots 0 and 2. -/
theorem exists_orthonormal_four_frame
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] (hdim : 4 ≤ Module.finrank ℝ V)
    (u v : V) (hu : inner ℝ u u = 1) (hv : inner ℝ v v = 1)
    (huv : inner ℝ u v = 0) :
    ∃ W : Fin 4 → V, Orthonormal ℝ W ∧ W 0 = u ∧ W 2 = v := by
  classical
  let n := Module.finrank ℝ V
  let i₀ : Fin n := ⟨0, by omega⟩
  let i₂ : Fin n := ⟨2, by omega⟩
  have hne : i₀ ≠ i₂ := by simp [i₀, i₂]
  let w : Fin n → V := fun i ↦ if i = i₀ then u else v
  let s : Set (Fin n) := {i₀, i₂}
  have hs : Orthonormal ℝ (s.domRestrict w) := by
    rw [orthonormal_iff_ite]
    intro i j
    have hi : i.val = i₀ ∨ i.val = i₂ := i.property
    have hj : j.val = i₀ ∨ j.val = i₂ := j.property
    change inner ℝ (w i.val) (w j.val) = if i = j then 1 else 0
    rcases hi with hi | hi <;> rcases hj with hj | hj
    · have hij : i = j := Subtype.ext (hi.trans hj.symm)
      simp only [hi, hj, w, ite_eq_left rfl, ite_eq_left hij, hu]
    · have hij : i ≠ j := fun h ↦ hne (hi.symm.trans ((congrArg Subtype.val h).trans hj))
      simp only [hi, hj, w, ite_eq_left rfl, ite_eq_right hne.symm, ite_eq_right hij, huv]
    · have hij : i ≠ j := fun h ↦ hne (hj.symm.trans ((congrArg Subtype.val h.symm).trans hi))
      simpa only [hi, hj, w, ite_eq_left rfl, ite_eq_right hne.symm, ite_eq_right hij] using
        (real_inner_comm u v).trans huv
    · have hij : i = j := Subtype.ext (hi.trans hj.symm)
      simp only [hi, hj, w, ite_eq_right hne.symm, ite_eq_left hij, hv]
  obtain ⟨b, hb⟩ := hs.exists_orthonormalBasis_extension_of_card_eq (by simp [n])
  refine ⟨fun i ↦ b (Fin.castLE hdim i), b.orthonormal.comp _ (Fin.castLE_injective _), ?_, ?_⟩
  · exact (hb i₀ (by simp [s])).trans (by simp [w])
  · exact (hb i₂ (by simp [s])).trans (by simp [w, hne.symm])

section Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

/-- Extend two smooth fields orthonormal at one point to four smooth fields
orthonormal at that point, retaining the prescribed fields in slots 0 and 2. -/
theorem exists_smooth_four_frame
    (g : RiemannianMetric (TangentSpace I : M → Type _))
    (hdim : 4 ≤ Module.finrank ℝ E)
    (X Y : (x : M) → TangentSpace I x)
    (hX : CMDiff ∞ (T% X)) (hY : CMDiff ∞ (T% Y)) (x : M)
    (hXX : g.inner x (X x) (X x) = 1) (hYY : g.inner x (Y x) (Y x) = 1)
    (hXY : g.inner x (X x) (Y x) = 0) :
    ∃ W : Fin 4 → (x : M) → TangentSpace I x,
      (∀ i, CMDiff ∞ (T% (W i))) ∧
      (∀ i j, g.inner x (W i x) (W j x) = if i = j then 1 else 0) ∧
      W 0 = X ∧ W 2 = Y := by
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g⟩
  obtain ⟨w, hw, hw₀, hw₂⟩ :=
    exists_orthonormal_four_frame (V := TangentSpace I x) hdim (X x) (Y x) hXX hYY hXY
  obtain ⟨Z, hZ, hZx⟩ :=
    Submission.Seed.SphereBridge.exists_smooth_vectorField_eq (I := I) (w 1)
  obtain ⟨T, hT, hTx⟩ :=
    Submission.Seed.SphereBridge.exists_smooth_vectorField_eq (I := I) (w 3)
  let W : Fin 4 → (x : M) → TangentSpace I x := ![X, Z, Y, T]
  have hWx : ∀ i, W i x = w i := by
    intro i
    fin_cases i
    · exact hw₀.symm
    · exact hZx
    · exact hw₂.symm
    · exact hTx
  refine ⟨W, ?_, ?_, rfl, rfl⟩
  · intro i
    fin_cases i
    · exact hX
    · exact hZ
    · exact hY
    · exact hT
  · intro i j
    rw [hWx i, hWx j]
    exact orthonormal_iff_ite.mp hw i j

/-- The explicit strict PIC2 hypothesis, in the sign convention of the challenge. -/
def StrictPIC2 (g : RiemannianMetric (TangentSpace I : M → Type _))
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _)) : Prop :=
  ∀ (X : Fin 4 → (x : M) → TangentSpace I x),
    (∀ i, CMDiff ∞ (T% (X i))) → ∀ x,
    (∀ i j, g.inner x (X i x) (X j x) = if i = j then 1 else 0) →
    ∀ a b : ℝ, a ∈ Set.Icc (-1 : ℝ) 1 → b ∈ Set.Icc (-1 : ℝ) 1 →
    0 < g.inner x (LeanEval.Geometry.SphereTheorem.curv cov (X 0) (X 2) (X 2) x) (X 0 x) +
      a ^ 2 * g.inner x (LeanEval.Geometry.SphereTheorem.curv cov (X 0) (X 3) (X 3) x) (X 0 x) +
      b ^ 2 * g.inner x (LeanEval.Geometry.SphereTheorem.curv cov (X 1) (X 2) (X 2) x) (X 1 x) +
      a ^ 2 * b ^ 2 * g.inner x
        (LeanEval.Geometry.SphereTheorem.curv cov (X 1) (X 3) (X 3) x) (X 1 x) -
      2 * a * b * g.inner x
        (LeanEval.Geometry.SphereTheorem.curv cov (X 0) (X 1) (X 3) x) (X 2 x)

/-- Strict PIC2 implies positivity of every sectional curvature in dimension at least four.
No regularity, torsion, or compatibility assumption on the connection is needed for this reduction. -/
theorem StrictPIC2.sectional_pos
    {g : RiemannianMetric (TangentSpace I : M → Type _)}
    {cov : CovariantDerivative I E (TangentSpace I : M → Type _)}
    (hpic : StrictPIC2 g cov) (hdim : 4 ≤ Module.finrank ℝ E)
    (X Y : (x : M) → TangentSpace I x)
    (hX : CMDiff ∞ (T% X)) (hY : CMDiff ∞ (T% Y)) (x : M)
    (hXX : g.inner x (X x) (X x) = 1) (hYY : g.inner x (Y x) (Y x) = 1)
    (hXY : g.inner x (X x) (Y x) = 0) :
    0 < g.inner x (LeanEval.Geometry.SphereTheorem.curv cov X Y Y x) (X x) := by
  obtain ⟨W, hW, hWx, hW₀, hW₂⟩ :=
    exists_smooth_four_frame g hdim X Y hX hY x hXX hYY hXY
  simpa only [hW₀, hW₂, zero_pow (by decide : 2 ≠ 0), zero_mul, mul_zero, add_zero, sub_zero]
    using hpic W hW x hWx 0 0 (by norm_num) (by norm_num)

end Manifold

end Submission.Obl.SphereFlow__pic2_rounding
