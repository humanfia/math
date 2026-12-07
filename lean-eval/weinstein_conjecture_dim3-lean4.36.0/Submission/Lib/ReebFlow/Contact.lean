import ChallengeDeps

namespace Submission.Lib.ReebFlow

open LeanEval.Geometry.WeinsteinConjecture3DProblem
open Set Filter Bundle
open scoped Manifold ContDiff Topology

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M] [T2Space M]

/-- Every tangent vector occurs as the value of a global smooth vector field. -/
theorem exists_smoothVectorField_apply_eq {x : M} (v : TangentSpace I x) :
    ∃ X : SmoothVectorField I (M := M), X x = v := by
  obtain ⟨s, hs, hext⟩ := FiberBundle.exists_contMDiffOn_extend (k := ∞) I E v
  obtain ⟨b, -, hb⟩ := (SmoothBumpFunction.nhds_basis_tsupport (I := I) x).mem_iff.mp
    (interior_mem_nhds.mpr hs)
  refine ⟨⟨(b : M → ℝ) • FiberBundle.extend E v, ?_⟩, ?_⟩
  · exact b.contMDiff.contMDiffOn.smul_section_of_tsupport isOpen_interior hb
      (hext.mono interior_subset)
  · change b x • FiberBundle.extend E v x = v
    simp

variable {α : OneForm I (M := M)} {dα : TwoForm I (M := M)}

/-- The coordinate-free exterior derivative identity forces the bilinear form to alternate. -/
theorem exteriorDerivative_apply_self (hd : IsExteriorDerivative I α dα)
    (x : M) (v : TangentSpace I x) : dα x v v = 0 := by
  obtain ⟨X, rfl⟩ := exists_smoothVectorField_apply_eq v
  rw [hd X X x]
  set_option backward.isDefEq.respectTransparency false in
  rw [sub_self, VectorField.mlieBracket_self]
  simp

theorem exteriorDerivative_skew (hd : IsExteriorDerivative I α dα)
    (x : M) (u v : TangentSpace I x) : dα x u v = -dα x v u := by
  have h := exteriorDerivative_apply_self hd x (v + u)
  simpa [map_add, exteriorDerivative_apply_self hd, add_eq_zero_iff_eq_neg] using h

section
omit [FiniteDimensional ℝ E] [T2Space M]

/-- Evaluating a smooth covector field on a smooth vector field gives a smooth function. -/
theorem contMDiff_oneForm_apply (α : OneForm I (M := M)) (X : SmoothVectorField I (M := M)) :
    ContMDiff I 𝓘(ℝ) ∞ (fun x ↦ α x (X x)) := by
  intro x
  exact (Bundle.contMDiffAt_section_iff (E := Bundle.Trivial M ℝ) x).mp
    ((α.contMDiff.clm_bundle_apply (E₂ := Bundle.Trivial M ℝ) X.contMDiff) x)

theorem contMDiff_twoForm_apply (dα : TwoForm I (M := M))
    (X Y : SmoothVectorField I (M := M)) :
    ContMDiff I 𝓘(ℝ) ∞ (fun x ↦ dα x (X x) (Y x)) := by
  intro x
  exact (Bundle.contMDiffAt_section_iff (E := Bundle.Trivial M ℝ) x).mp
    ((dα.contMDiff.clm_bundle_apply₂ (E₃ := Bundle.Trivial M ℝ) X.contMDiff Y.contMDiff) x)

end

variable [Fact (Module.finrank ℝ E = 3)] {R : (x : M) → TangentSpace I x}

/-- When `dα(u,v) ≠ 0`, the three covectors `α`, `dα(u,·)` and `dα(v,·)` separate
tangent vectors. The pointwise Reeb equations give a right inverse to their joint map. -/
theorem contact_covectors_ext (hd : IsExteriorDerivative I α dα)
    (hR : IsReebVectorField I α dα R) {x : M} {u v : TangentSpace I x}
    (huv : dα x u v ≠ 0) {p q : TangentSpace I x}
    (h₁ : α x p = α x q) (h₂ : dα x u p = dα x u q) (h₃ : dα x v p = dα x v q) :
    p = q := by
  let L := (α x).toLinearMap.prod ((dα x u).toLinearMap.prod (dα x v).toLinearMap)
  have hdim : Module.finrank ℝ (TangentSpace I x) = Module.finrank ℝ (ℝ × ℝ × ℝ) := by
    change Module.finrank ℝ E = _
    simp [Module.finrank_prod, Fact.out (p := Module.finrank ℝ E = 3)]
  have : FiniteDimensional ℝ (TangentSpace I x) := ‹FiniteDimensional ℝ E›
  have hsurj : Function.Surjective L := by
    rintro ⟨a, b, c⟩
    let w := (-c / dα x u v) • u + (b / dα x u v) • v
    refine ⟨(a - α x w) • R x + w, ?_⟩
    have hright (z : TangentSpace I x) : dα x z (R x) = 0 := by
      rw [exteriorDerivative_skew hd, (hR x).2, neg_zero]
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · change α x (_ • R x + w) = a
      simp [map_add, (hR x).1]
    · change dα x u (_ • R x + w) = b
      simp [map_add, hright, w, exteriorDerivative_apply_self hd, huv]
    · change dα x v (_ • R x + w) = c
      simp [map_add, hright, w, exteriorDerivative_apply_self hd, exteriorDerivative_skew hd x v u,
        huv]
  exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mpr hsurj
    (Prod.ext h₁ (Prod.ext h₂ h₃) : L p = L q)

/-- A contact form in dimension three has at most one Reeb field. -/
theorem reeb_unique (hα : IsContactForm3 I α dα)
    (hR : IsReebVectorField I α dα R) {S : (x : M) → TangentSpace I x}
    (hS : IsReebVectorField I α dα S) : R = S := by
  funext x
  obtain ⟨u, v, _, _, huv⟩ := (hα.2 x).2
  apply contact_covectors_ext hα.1 hR huv
  · rw [(hR x).1, (hS x).1]
  all_goals rw [exteriorDerivative_skew hα.1 _ _ (R x), (hR x).2,
    exteriorDerivative_skew hα.1 _ _ (S x), (hS x).2]

/-- The Reeb equations determine a smooth field even when regularity of the field is
not explicitly assumed. Locally, contract the two-form into three smooth frame vectors
and normalize the resulting vector by its value under the contact form. -/
theorem contMDiff_reeb (hα : IsContactForm3 I α dα)
    (hR : IsReebVectorField I α dα R) :
    ContMDiff I (I.prod 𝓘(ℝ, E)) ∞ (fun x ↦ (⟨x, R x⟩ : TangentBundle I M)) := by
  intro x
  obtain ⟨u, v, hu, hv, huv⟩ := (hα.2 x).2
  obtain ⟨X, hX⟩ := exists_smoothVectorField_apply_eq (R x)
  obtain ⟨Y, hY⟩ := exists_smoothVectorField_apply_eq u
  obtain ⟨Z, hZ⟩ := exists_smoothVectorField_apply_eq v
  let P : SmoothVectorField I (M := M) :=
    ⟨fun y ↦ dα y (Y y) (Z y) • X y + dα y (Z y) (X y) • Y y + dα y (X y) (Y y) • Z y,
      (((contMDiff_twoForm_apply dα Y Z).smul_section X.contMDiff).add_section
        ((contMDiff_twoForm_apply dα Z X).smul_section Y.contMDiff)).add_section
        ((contMDiff_twoForm_apply dα X Y).smul_section Z.contMDiff)⟩
  have hP (y : M) : P y = dα y (Y y) (Z y) • X y + dα y (Z y) (X y) • Y y +
      dα y (X y) (Y y) • Z y := rfl
  have hnormal : α x (P x) ≠ 0 := by
    simpa [hP, hX, hY, hZ, hu, hv, (hR x).1] using huv
  have hαP := contMDiff_oneForm_apply α P
  have hlocal := ((hαP x).inv₀ hnormal).smul_section (P.contMDiff x)
  apply hlocal.congr_of_eventuallyEq
  filter_upwards [hαP.continuous.continuousAt.eventually_ne hnormal,
    (contMDiff_twoForm_apply dα Y Z).continuous.continuousAt.eventually_ne
      (show dα x (Y x) (Z x) ≠ 0 by rwa [hY, hZ])] with y hαy hy
  suffices R y = (α y (P y))⁻¹ • P y by simpa using this
  apply contact_covectors_ext hα.1 hR hy
  · simp [hαy, (hR y).1]
  · rw [exteriorDerivative_skew hα.1 _ _ (R y), (hR y).2]
    simp [hP, exteriorDerivative_apply_self hα.1, exteriorDerivative_skew hα.1 y (X y) (Y y)]
    ring
  · rw [exteriorDerivative_skew hα.1 _ _ (R y), (hR y).2]
    simp [hP, exteriorDerivative_apply_self hα.1, exteriorDerivative_skew hα.1 y (Y y) (Z y)]
    ring

end Submission.Lib.ReebFlow
