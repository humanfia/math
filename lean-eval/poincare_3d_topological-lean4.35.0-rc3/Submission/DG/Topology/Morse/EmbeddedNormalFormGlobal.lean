-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Topology/Manifold/Projection.lean, DifferentialGeometry/Topology/Morse/EmbeddedNormalForm.lean, DifferentialGeometry/Topology/Morse/EmbeddedNormalFormGlobal.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
import Submission.DG.Topology.Manifold.InverseFunction
import Submission.DG.Topology.Morse.SmoothNormalForm
import Submission.DG.Topology.Manifold.PartialDiffeomorph
import Submission.DG.Topology.Manifold.BallDiffeomorphExtension

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Topology/Manifold/Projection.lean ======
section


open Function
open scoped Manifold ContDiff

namespace DifferentialGeometry.Topology.Manifold

variable {E F V H M : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless] [IsManifold I ∞ M]

theorem isLocalDiffeomorphAt_fst_of_mfderiv_snd_eq_zero
    {f : M → F × V} (hf : ContMDiff I 𝓘(ℝ, F × V) ∞ f) {x : M}
    (hinj : Injective (mfderiv I 𝓘(ℝ, F × V) f x))
    (hzero : mfderiv I 𝓘(ℝ, V) (fun y => (f y).2) x = 0)
    (hdim : Module.finrank ℝ E = Module.finrank ℝ F) :
    IsLocalDiffeomorphAt I 𝓘(ℝ, F) ∞ (fun y => (f y).1) x := by
  let p : M → F := fun y => (f y).1
  have hp : ContMDiff I 𝓘(ℝ, F) ∞ p := contDiff_fst.contMDiff.comp hf
  let D : E →L[ℝ] F × V := mfderiv I 𝓘(ℝ, F × V) f x
  have hfst : mfderiv I 𝓘(ℝ, F) p x = (ContinuousLinearMap.fst ℝ F V).comp D := by
    change mfderiv I 𝓘(ℝ, F) ((ContinuousLinearMap.fst ℝ F V) ∘ f) x = _
    rw [mfderiv_comp x (ContinuousLinearMap.fst ℝ F V).mdifferentiableAt
      (hf.mdifferentiableAt (by simp))]
    have hproj : mfderiv 𝓘(ℝ, F × V) 𝓘(ℝ, F) (ContinuousLinearMap.fst ℝ F V) (f x) =
        ContinuousLinearMap.fst ℝ F V :=
      (ContinuousLinearMap.fst ℝ F V).hasMFDerivAt.mfderiv
    rw [hproj]
    rfl
  have hsnd : (ContinuousLinearMap.snd ℝ F V).comp D = 0 := by
    have hh : mfderiv I 𝓘(ℝ, V) (fun y => (f y).2) x =
        (ContinuousLinearMap.snd ℝ F V).comp D := by
      change mfderiv I 𝓘(ℝ, V) ((ContinuousLinearMap.snd ℝ F V) ∘ f) x = _
      rw [mfderiv_comp x (ContinuousLinearMap.snd ℝ F V).mdifferentiableAt
        (hf.mdifferentiableAt (by simp))]
      have hproj : mfderiv 𝓘(ℝ, F × V) 𝓘(ℝ, V) (ContinuousLinearMap.snd ℝ F V) (f x) =
          ContinuousLinearMap.snd ℝ F V :=
        (ContinuousLinearMap.snd ℝ F V).hasMFDerivAt.mfderiv
      rw [hproj]
      rfl
    exact hh.symm.trans hzero
  have hp_inj : Injective (mfderiv I 𝓘(ℝ, F) p x) := by
    intro u v huv
    apply hinj
    apply Prod.ext
    · have hh := huv
      rw [hfst] at hh
      exact hh
    · have h := congrArg (fun A : E →L[ℝ] V => A u) hsnd
      have h' := congrArg (fun A : E →L[ℝ] V => A v) hsnd
      exact h.trans h'.symm
  let P : E →L[ℝ] F := mfderiv I 𝓘(ℝ, F) p x
  let A : E ≃L[ℝ] F :=
    (P.toLinearMap.linearEquivOfInjective hp_inj hdim).toContinuousLinearEquiv
  exact isLocalDiffeomorphAt_of_hasMFDerivAt_equiv p hp x A
    ((hp.mdifferentiableAt (by simp)).hasMFDerivAt)

end DifferentialGeometry.Topology.Manifold
end
-- ====== end DifferentialGeometry/Topology/Manifold/Projection.lean ======

-- ====== begin DifferentialGeometry/Topology/Morse/EmbeddedNormalForm.lean ======
section


open Set Manifold
open scoped Manifold ContDiff
open DifferentialGeometry.Topology.Morse.CellAttachment

namespace DifferentialGeometry.Topology.Morse

variable {n : ℕ} {H M : Type} [TopologicalSpace H] [TopologicalSpace M]
  [ChartedSpace H M] {I : ModelWithCorners ℝ (MorseModel n) H}
  [I.Boundaryless] [IsManifold I ∞ M]

theorem exists_projected_morse_normal_form
    {e : M → MorseModel n × ℝ} (he : ContMDiff I 𝓘(ℝ, MorseModel n × ℝ) ∞ e)
    {p : M} (hinj : Function.Injective (mfderiv I 𝓘(ℝ, MorseModel n × ℝ) e p))
    (k : ℕ) (hk : k ≤ n)
    (hnd : IsNondegenerateCriticalPointAt I (fun x => (e x).2) p)
    (hindex : sigNeg (chartHessianAt (fun y => (e ((extChartAt I p).symm y)).2)
      (extChartAt I p p)) = k) :
    ∃ χ : PartialDiffeomorph 𝓘(ℝ, MorseModel n) I (MorseModel n) M ∞,
      ∃ A : PartialDiffeomorph 𝓘(ℝ, MorseModel n) 𝓘(ℝ, MorseModel n)
          (MorseModel n) (MorseModel n) ∞,
        0 ∈ χ.source ∧ χ 0 = p ∧ A.source = χ.source ∧
        ∀ x ∈ χ.source, e (χ x) = (A x, morseNormalForm hk (e p).2 x) := by
  have hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ (fun x => (e x).2) :=
    contDiff_snd.contMDiff.comp he
  obtain ⟨χ, hχ0, hχp, hnormal, _⟩ :=
    DifferentialGeometry.Morse.exists_interior_morse_normal_form I (fun x => (e x).2) hf p
      BoundarylessManifold.isInteriorPoint k hk hnd hindex
  have hproj :=
    DifferentialGeometry.Topology.Manifold.isLocalDiffeomorphAt_fst_of_mfderiv_snd_eq_zero
      he hinj hnd.1 rfl
  obtain ⟨ψ, hpψ, hψ⟩ := hproj
  let A := χ.trans ψ
  have h0A : (0 : MorseModel n) ∈ A.source := by
    refine ⟨hχ0, ?_⟩
    change χ 0 ∈ ψ.source
    rw [hχp]
    exact hpψ
  let χ' := DifferentialGeometry.Topology.PartialDiffeomorph.restrict χ A.source A.open_source
  have hsource : χ'.source = A.source := inter_eq_right.mpr inter_subset_left
  refine ⟨χ', A, hsource ▸ h0A, hχp, hsource.symm, ?_⟩
  intro x hx
  have hxA : x ∈ A.source := hsource ▸ hx
  exact Prod.ext (hψ hxA.2) (hnormal x hxA.1)

theorem exists_height_preserving_morse_normal_form
    {e : M → MorseModel n × ℝ} (he : ContMDiff I 𝓘(ℝ, MorseModel n × ℝ) ∞ e)
    {p : M} (hinj : Function.Injective (mfderiv I 𝓘(ℝ, MorseModel n × ℝ) e p))
    (k : ℕ) (hk : k ≤ n)
    (hnd : IsNondegenerateCriticalPointAt I (fun x => (e x).2) p)
    (hindex : sigNeg (chartHessianAt (fun y => (e ((extChartAt I p).symm y)).2)
      (extChartAt I p p)) = k) :
    ∃ χ : PartialDiffeomorph 𝓘(ℝ, MorseModel n) I (MorseModel n) M ∞,
      ∃ Φ : PartialDiffeomorph 𝓘(ℝ, MorseModel n × ℝ) 𝓘(ℝ, MorseModel n × ℝ)
          (MorseModel n × ℝ) (MorseModel n × ℝ) ∞,
        0 ∈ χ.source ∧ χ 0 = p ∧ Φ.source = χ.source ×ˢ univ ∧
        (∀ z, (Φ z).2 = z.2) ∧
        ∀ x ∈ χ.source,
          (e (χ x)).2 = morseNormalForm hk (e p).2 x ∧
          Φ (x, morseNormalForm hk (e p).2 x) = e (χ x) := by
  obtain ⟨χ, A, hχ0, hχp, hsource, hnormal⟩ :=
    exists_projected_morse_normal_form he hinj k hk hnd hindex
  let Φ : PartialDiffeomorph 𝓘(ℝ, MorseModel n × ℝ) 𝓘(ℝ, MorseModel n × ℝ)
      (MorseModel n × ℝ) (MorseModel n × ℝ) ∞ :=
    { toPartialEquiv := A.toPartialEquiv.prod (PartialEquiv.refl ℝ)
      open_source := A.open_source.prod isOpen_univ
      open_target := A.open_target.prod isOpen_univ
      contMDiffOn_toFun := (A.contMDiffOn.contDiffOn.prodMap contDiffOn_id).contMDiffOn
      contMDiffOn_invFun := (A.symm.contMDiffOn.contDiffOn.prodMap contDiffOn_id).contMDiffOn }
  refine ⟨χ, Φ, hχ0, hχp, ?_, fun _ => rfl, ?_⟩
  · change A.source ×ˢ univ = χ.source ×ˢ univ
    rw [hsource]
  · intro x hx
    exact ⟨congrArg Prod.snd (hnormal x hx), (hnormal x hx).symm⟩

end DifferentialGeometry.Topology.Morse
end
-- ====== end DifferentialGeometry/Topology/Morse/EmbeddedNormalForm.lean ======

-- ====== begin DifferentialGeometry/Topology/Morse/EmbeddedNormalFormGlobal.lean ======
section


open Set Manifold Metric
open scoped Manifold ContDiff
open DifferentialGeometry.Topology.Morse.CellAttachment

namespace DifferentialGeometry.Topology.Morse

variable {n : ℕ} {H M : Type} [TopologicalSpace H] [TopologicalSpace M]
  [ChartedSpace H M] {I : ModelWithCorners ℝ (MorseModel n) H}
  [I.Boundaryless] [IsManifold I ∞ M]

theorem exists_global_height_preserving_morse_normal_form
    {e : M → EuclideanSpace ℝ (Fin n) × ℝ}
    (he : ContMDiff I 𝓘(ℝ, EuclideanSpace ℝ (Fin n) × ℝ) ∞ e)
    {p : M}
    (hinj : Function.Injective (mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin n) × ℝ) e p))
    (k : ℕ) (hk : k ≤ n)
    (hnd : IsNondegenerateCriticalPointAt I (fun x => (e x).2) p)
    (hindex : sigNeg (chartHessianAt (fun y => (e ((extChartAt I p).symm y)).2)
      (extChartAt I p p)) = k) :
    ∃ r : ℝ, 0 < r ∧
      ∃ χ : PartialDiffeomorph 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) I
          (EuclideanSpace ℝ (Fin n)) M ∞,
        ∃ Φ : (EuclideanSpace ℝ (Fin n) × ℝ) ≃ₘ[ℝ] (EuclideanSpace ℝ (Fin n) × ℝ),
          closedBall 0 r ⊆ χ.source ∧ χ 0 = p ∧ (∀ z, (Φ z).2 = z.2) ∧
          ∀ y ∈ closedBall 0 r,
            Φ (y, morseNormalForm hk (e p).2 (EuclideanSpace.equiv (Fin n) ℝ y)) = e (χ y) := by
  let L := EuclideanSpace.equiv (Fin n) ℝ
  let C := L.prodCongr (ContinuousLinearEquiv.refl ℝ ℝ)
  have he' : ContMDiff I 𝓘(ℝ, MorseModel n × ℝ) ∞ (C ∘ e) :=
    C.contDiff.contMDiff.comp he
  have hinj' : Function.Injective (mfderiv I 𝓘(ℝ, MorseModel n × ℝ) (C ∘ e) p) := by
    rw [mfderiv_comp p C.differentiableAt.mdifferentiableAt
      (he.mdifferentiableAt (by simp)), C.mfderiv_eq]
    exact C.injective.comp hinj
  obtain ⟨χ, A, hχ0, hχp, hsource, hnormal⟩ :=
    exists_projected_morse_normal_form he' hinj' k hk hnd hindex
  let χ' := L.toDiffeomorph.toPartialDiffeomorph.trans χ
  let A' := (L.toDiffeomorph.toPartialDiffeomorph.trans A).trans
    L.symm.toDiffeomorph.toPartialDiffeomorph
  have h0χ' : (0 : EuclideanSpace ℝ (Fin n)) ∈ χ'.source := by
    change 0 ∈ univ ∧ L 0 ∈ χ.source
    simpa only [map_zero, mem_univ, true_and] using hχ0
  have hsource' : A'.source = χ'.source := by
    ext y
    change (y ∈ univ ∧ L y ∈ A.source) ∧ A (L y) ∈ univ ↔
      y ∈ univ ∧ L y ∈ χ.source
    simp only [mem_univ, true_and, and_true, hsource]
  obtain ⟨R, hR, hRsub⟩ := Metric.mem_nhds_iff.mp (χ'.open_source.mem_nhds h0χ')
  let r := R / 2
  have hr : 0 < r := half_pos hR
  have hrs : closedBall (0 : EuclideanSpace ℝ (Fin n)) r ⊆ χ'.source :=
    (closedBall_subset_ball (show r < R by dsimp [r]; linarith)).trans hRsub
  obtain ⟨B, hB⟩ :=
    DifferentialGeometry.Topology.Manifold.exists_diffeomorph_eqOn_of_partialDiffeomorph_closedBall
      A' hr (hsource'.symm ▸ hrs)
  let Φ : (EuclideanSpace ℝ (Fin n) × ℝ) ≃ₘ[ℝ] (EuclideanSpace ℝ (Fin n) × ℝ) :=
    { toEquiv := B.toEquiv.prodCongr (Equiv.refl ℝ)
      contMDiff_toFun := ((B.contMDiff.contDiff.comp contDiff_fst).prodMk contDiff_snd).contMDiff
      contMDiff_invFun :=
        ((B.symm.contMDiff.contDiff.comp contDiff_fst).prodMk contDiff_snd).contMDiff }
  refine ⟨r, hr, χ', Φ, hrs, ?_, fun _ => rfl, ?_⟩
  · change χ (L 0) = p
    simpa only [map_zero] using hχp
  · intro y hy
    have hys : L y ∈ χ.source := (hrs hy).2
    have hn : C (e (χ (L y))) = (A (L y), morseNormalForm hk (e p).2 (L y)) :=
      hnormal (L y) hys
    apply C.injective
    change (L (B y), morseNormalForm hk (e p).2 (L y)) = C (e (χ (L y)))
    rw [hn]
    apply Prod.ext
    · rw [hB hy]
      exact L.apply_symm_apply (A (L y))
    · rfl

end DifferentialGeometry.Topology.Morse
end
-- ====== end DifferentialGeometry/Topology/Morse/EmbeddedNormalFormGlobal.lean ======
