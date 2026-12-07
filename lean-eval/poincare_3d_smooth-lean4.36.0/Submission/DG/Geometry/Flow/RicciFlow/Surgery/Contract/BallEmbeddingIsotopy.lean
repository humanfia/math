-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Topology/Manifold/DiffeomorphFamily.lean, DifferentialGeometry/Topology/ThreeManifold/ConnectedSum/BallMarkingSupport.lean, DifferentialGeometry/Topology/ThreeManifold/ConnectedSum/BallMarkingRelativeIsotopy.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/Contract/BallEmbeddingIsotopy.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Mathlib.Geometry.Manifold.Diffeomorph
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Data.List.Nodup
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Finsupp.VectorSpace
import Submission.DG.Topology.Manifold.InverseFunction
import Submission.DG.Topology.ThreeManifold.ConnectedSum.BallMarkingIsotopy
import Submission.DG.Topology.ThreeManifold.ConnectedSum.BallChartTransitionIsotopy
import Submission.DG.Geometry.Flow.RicciFlow.Surgery.Contract.Reconstruction

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Topology/Manifold/DiffeomorphFamily.lean ======
section


noncomputable section
open scoped ContDiff Manifold

namespace DifferentialGeometry.Topology.Manifold

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  {I : ModelWithCorners ℝ E H} {ι : Type*}

def diffeomorphList (d : ι → ℝ → M ≃ₘ⟮I, I⟯ M)
    (l : List ι) (t : ι → ℝ) : M ≃ₘ⟮I, I⟯ M :=
  l.foldr (fun i e ↦ (d i (t i)).trans e) (Diffeomorph.refl I M ∞)

@[simp]
theorem diffeomorphList_zero (d : ι → ℝ → M ≃ₘ⟮I, I⟯ M)
    (hzero : ∀ i, d i 0 = Diffeomorph.refl I M ∞) (l : List ι) :
    diffeomorphList d l 0 = Diffeomorph.refl I M ∞ := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    change (d i 0).trans (diffeomorphList d l 0) = _
    rw [hzero, ih]
    rfl

theorem diffeomorphList_single [DecidableEq ι]
    (d : ι → ℝ → M ≃ₘ⟮I, I⟯ M)
    (hzero : ∀ i, d i 0 = Diffeomorph.refl I M ∞)
    (l : List ι) (hl : l.Nodup) (i : ι) (r : ℝ) :
    diffeomorphList d l (Pi.single i r) =
      if i ∈ l then d i r else Diffeomorph.refl I M ∞ := by
  classical
  induction l with
  | nil => simp [diffeomorphList]
  | cons j l ih =>
    have hn := List.nodup_cons.mp hl
    change (d j ((Pi.single i r : ι → ℝ) j)).trans
      (diffeomorphList d l (Pi.single i r)) = _
    rw [ih hn.2]
    by_cases hij : j = i
    · subst j
      simp [hn.1]
    · simp [hzero, hij, Ne.symm hij]

variable [Fintype ι]

theorem contMDiff_diffeomorphList (d : ι → ℝ → M ≃ₘ⟮I, I⟯ M)
    (hd : ∀ i, ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞
      (fun p : ℝ × M ↦ d i p.1 p.2)) (l : List ι) :
    ContMDiff (𝓘(ℝ, ι → ℝ).prod I) I ∞
      (fun p : (ι → ℝ) × M ↦ diffeomorphList d l p.1 p.2) := by
  induction l with
  | nil => exact contMDiff_snd
  | cons i l ih =>
    have ht : ContMDiff (𝓘(ℝ, ι → ℝ).prod I) 𝓘(ℝ, ℝ) ∞
        (fun p : (ι → ℝ) × M ↦ p.1 i) :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) i).contMDiff.comp
        contMDiff_fst
    exact ih.comp (contMDiff_fst.prodMk ((hd i).comp (ht.prodMk contMDiff_snd)))

theorem contMDiff_diffeomorphList_symm (d : ι → ℝ → M ≃ₘ⟮I, I⟯ M)
    (hd : ∀ i, ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞
      (fun p : ℝ × M ↦ (d i p.1).symm p.2)) (l : List ι) :
    ContMDiff (𝓘(ℝ, ι → ℝ).prod I) I ∞
      (fun p : (ι → ℝ) × M ↦ (diffeomorphList d l p.1).symm p.2) := by
  induction l with
  | nil => exact contMDiff_snd
  | cons i l ih =>
    have ht : ContMDiff (𝓘(ℝ, ι → ℝ).prod I) 𝓘(ℝ, ℝ) ∞
        (fun p : (ι → ℝ) × M ↦ p.1 i) :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) i).contMDiff.comp
        contMDiff_fst
    exact (hd i).comp (ht.prodMk ih)

set_option backward.isDefEq.respectTransparency false in
theorem mfderiv_diffeomorphList_single [DecidableEq ι]
    (d : ι → ℝ → M ≃ₘ⟮I, I⟯ M)
    (hzero : ∀ i, d i 0 = Diffeomorph.refl I M ∞)
    (hd : ∀ i, ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞
      (fun p : ℝ × M ↦ d i p.1 p.2))
    (l : List ι) (hl : l.Nodup) (i : ι) (hi : i ∈ l) (x : M) :
    mfderiv 𝓘(ℝ, ι → ℝ) I (fun t ↦ diffeomorphList d l t x) 0 (Pi.single i 1) =
      mfderiv 𝓘(ℝ, ℝ) I (fun r ↦ d i r x) 0 (1 : ℝ) := by
  let g : (ι → ℝ) → M := fun t ↦ diffeomorphList d l t x
  have hg : ContMDiff 𝓘(ℝ, ι → ℝ) I ∞ g :=
    (contMDiff_diffeomorphList d hd l).comp (contMDiff_id.prodMk contMDiff_const)
  have he : g ∘ (fun r : ℝ ↦ (Pi.single i r : ι → ℝ)) = (fun r ↦ d i r x) := by
    funext r
    simp [g, diffeomorphList_single d hzero l hl i r, hi]
  have hc := (hasFDerivAt_single (𝕜 := ℝ) (i := i) (E := fun _ : ι ↦ ℝ) 0).hasMFDerivAt
  have hchain := mfderiv_comp (I := 𝓘(ℝ, ℝ)) (I' := 𝓘(ℝ, ι → ℝ))
    (I'' := I) 0 ((hg _).mdifferentiableAt (by simp)) hc.mdifferentiableAt
  rw [he] at hchain
  rw [hc.mfderiv] at hchain
  have hz : (Pi.single i (0 : ℝ) : ι → ℝ) = 0 := Pi.single_zero i
  rw [hz] at hchain
  have hv := congrArg (fun L : ℝ →L[ℝ] E ↦ L 1) hchain
  change mfderiv 𝓘(ℝ, ℝ) I (fun r ↦ d i r x) 0 (1 : ℝ) =
    mfderiv 𝓘(ℝ, ι → ℝ) I g 0
      ((ContinuousLinearMap.pi (Pi.single i (ContinuousLinearMap.id ℝ ℝ))) (1 : ℝ)) at hv
  have hs : (ContinuousLinearMap.pi (Pi.single i (ContinuousLinearMap.id ℝ ℝ))) (1 : ℝ) =
      (Pi.single i 1 : ι → ℝ) := by
    ext j
    by_cases h : j = i <;> simp [h]
  rw [hs] at hv
  exact hv.symm

theorem isLocalDiffeomorphAt_diffeomorphList_of_basis
    [I.Boundaryless] [IsManifold I ∞ M]
    (d : ι → ℝ → M ≃ₘ⟮I, I⟯ M)
    (hzero : ∀ i, d i 0 = Diffeomorph.refl I M ∞)
    (hd : ∀ i, ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞
      (fun p : ℝ × M ↦ d i p.1 p.2))
    (l : List ι) (hl : l.Nodup) (hmem : ∀ i, i ∈ l)
    (x : M) (b : Module.Basis ι ℝ E)
    (hb : ∀ i, mfderiv 𝓘(ℝ, ℝ) I (fun r ↦ d i r x) 0 (1 : ℝ) = b i) :
    IsLocalDiffeomorphAt 𝓘(ℝ, ι → ℝ) I ∞ (fun t ↦ diffeomorphList d l t x) 0 := by
  classical
  let g : (ι → ℝ) → M := fun t ↦ diffeomorphList d l t x
  have hg : ContMDiff 𝓘(ℝ, ι → ℝ) I ∞ g :=
    (contMDiff_diffeomorphList d hd l).comp (contMDiff_id.prodMk contMDiff_const)
  let A := b.equivFunL.symm
  have hA : mfderiv 𝓘(ℝ, ι → ℝ) I g 0 = (A : (ι → ℝ) →L[ℝ] E) := by
    have hlin : (mfderiv 𝓘(ℝ, ι → ℝ) I g 0).toLinearMap = A.toLinearEquiv.toLinearMap := by
      apply (Pi.basisFun ℝ ι).ext
      intro i
      change mfderiv 𝓘(ℝ, ι → ℝ) I g 0 (Pi.single i 1) = A (Pi.single i 1)
      rw [mfderiv_diffeomorphList_single d hzero hd l hl i (hmem i) x, hb]
      exact (Basis.equivFun_symm_single b i).symm
    exact ContinuousLinearMap.ext (fun v ↦ LinearMap.congr_fun hlin v)
  apply isLocalDiffeomorphAt_of_hasMFDerivAt_equiv g hg 0 A
  rw [← hA]
  exact ((hg 0).mdifferentiableAt (by simp)).hasMFDerivAt

end DifferentialGeometry.Topology.Manifold
end
end
-- ====== end DifferentialGeometry/Topology/Manifold/DiffeomorphFamily.lean ======

-- ====== begin DifferentialGeometry/Topology/ThreeManifold/ConnectedSum/BallMarkingSupport.lean ======
section


set_option autoImplicit false
noncomputable section
open Set Metric
open scoped Topology Manifold ContDiff

namespace DifferentialGeometry.Topology.Manifold

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  {I : ModelWithCorners ℝ E H}

private theorem mem_of_mem_of_fixes_compl {ι : Type*} {U : ι → Set M}
    {i : ι} {D : Diffeomorph I I M M ∞} {y : M}
    (hfix : ∀ z ∉ U i, D z = z ∧ D.symm z = z) (hy : y ∈ U i) : D y ∈ U i := by
  by_contra hc
  have h2 : D.symm (D y) = D y := (hfix (D y) hc).2
  have h3 : D y = y := h2 ▸ Diffeomorph.symm_apply_apply D y
  exact hc (h3.symm ▸ hy)

theorem diffeomorphList_diagonal_apply_eq_of_forall_notMem {ι : Type*}
    (d : ι → ℝ → Diffeomorph I I M M ∞) (U : ι → Set M)
    (hfix : ∀ i t x, x ∉ U i → d i t x = x ∧ (d i t).symm x = x)
    (l : List ι) (t : ι → ℝ) {y : M} (hy : ∀ i ∈ l, y ∉ U i) :
    diffeomorphList d l t y = y := by
  revert hy
  induction l with
  | nil => intro hy; rfl
  | cons a rest ih =>
    intro hy
    change diffeomorphList d rest t ((d a (t a)) y) = y
    rw [(hfix a (t a) y (hy a (List.mem_cons.mpr (Or.inl rfl)))).1]
    exact ih (fun i hi ↦ hy i (List.mem_cons.mpr (Or.inr hi)))

theorem diffeomorphList_diagonal_one_apply_eq_of_disjoint_support {ι : Type*}
    (d : ι → ℝ → Diffeomorph I I M M ∞) (U : ι → Set M)
    (hdisj : ∀ i j, i ≠ j → Disjoint (U i) (U j))
    (hfix : ∀ i t x, x ∉ U i → d i t x = x ∧ (d i t).symm x = x)
    (l : List ι) (hl : l.Nodup) {i : ι} (hi : i ∈ l) {y : M}
    (hy : ∀ j ∈ l, j ≠ i → y ∉ U j) :
    diffeomorphList d l (fun _ ↦ (1 : ℝ)) y = d i 1 y := by
  revert hl hi hy
  induction l with
  | nil => intro hl hi hy; exact absurd hi (by simp)
  | cons a rest ih =>
    intro hl hi hy
    have hn := List.nodup_cons.mp hl
    change diffeomorphList d rest (fun _ ↦ (1 : ℝ)) ((d a 1) y) = d i 1 y
    by_cases hai : a = i
    · rw [← hai] at hy ⊢
      refine diffeomorphList_diagonal_apply_eq_of_forall_notMem d U hfix rest
        (fun _ ↦ (1 : ℝ)) ?_
      intro j hj
      have hja : j ≠ a := fun h ↦ hn.1 (h ▸ hj)
      by_cases hya : y ∈ U a
      · exact Set.disjoint_left.mp (hdisj a j (Ne.symm hja))
          (mem_of_mem_of_fixes_compl (hfix a 1) hya)
      · rw [(hfix a 1 y hya).1]
        exact hy j (List.mem_cons.mpr (Or.inr hj)) hja
    · rw [(hfix a 1 y (hy a (List.mem_cons.mpr (Or.inl rfl)) hai)).1]
      have hinew : i ∈ rest := by
        rcases List.mem_cons.mp hi with h | h
        · exact absurd h.symm hai
        · exact h
      exact ih hn.2 hinew (fun j hj hji ↦ hy j (List.mem_cons.mpr (Or.inr hj)) hji)

variable {ι : Type*} [Fintype ι]

theorem diffeomorphList_univ_diagonal_zero (d : ι → ℝ → Diffeomorph I I M M ∞)
    (hzero : ∀ i, d i 0 = Diffeomorph.refl I M ∞) :
    diffeomorphList d (Finset.univ : Finset ι).toList (fun _ ↦ (0 : ℝ)) =
      Diffeomorph.refl I M ∞ :=
  diffeomorphList_zero d hzero _

theorem contMDiff_diffeomorphList_univ_diagonal (d : ι → ℝ → Diffeomorph I I M M ∞)
    (hd : ∀ i, ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ (fun p : ℝ × M ↦ d i p.1 p.2)) :
    ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞
      (fun q : ℝ × M ↦
        diffeomorphList d (Finset.univ : Finset ι).toList (fun _ ↦ q.1) q.2) := by
  have hdiag : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ι → ℝ) ∞
      (fun q : ℝ × M ↦ (fun _ : ι ↦ q.1 : ι → ℝ)) := by
    rw [contMDiff_pi_space]
    exact fun _ ↦ contMDiff_fst
  exact (contMDiff_diffeomorphList d hd _).comp (hdiag.prodMk contMDiff_snd)

theorem contMDiff_diffeomorphList_univ_diagonal_symm (d : ι → ℝ → Diffeomorph I I M M ∞)
    (hdi : ∀ i, ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞
      (fun p : ℝ × M ↦ (d i p.1).symm p.2)) :
    ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞
      (fun q : ℝ × M ↦
        (diffeomorphList d (Finset.univ : Finset ι).toList (fun _ ↦ q.1)).symm q.2) := by
  have hdiag : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ι → ℝ) ∞
      (fun q : ℝ × M ↦ (fun _ : ι ↦ q.1 : ι → ℝ)) := by
    rw [contMDiff_pi_space]
    exact fun _ ↦ contMDiff_fst
  exact (contMDiff_diffeomorphList_symm d hdi _).comp (hdiag.prodMk contMDiff_snd)

end DifferentialGeometry.Topology.Manifold

namespace DifferentialGeometry.Topology

universe u

private abbrev E₃ := EuclideanSpace ℝ (Fin 3)

variable {M : ClosedOrientedManifold.{u} 3} {I : Type u} [Fintype I]

theorem BallMarking.isotopic_of_supportFamily (B B' : BallMarking M I)
    (J : I → ℝ → Diffeomorph (𝓡 3) (𝓡 3) M.Carrier M.Carrier ∞)
    (U : I → Set M.Carrier)
    (hJ : ∀ i, ContMDiff (𝓘(ℝ).prod (𝓡 3)) (𝓡 3) ∞
      (fun q : ℝ × M.Carrier ↦ J i q.1 q.2))
    (hJi : ∀ i, ContMDiff (𝓘(ℝ).prod (𝓡 3)) (𝓡 3) ∞
      (fun q : ℝ × M.Carrier ↦ (J i q.1).symm q.2))
    (hJ0 : ∀ i, J i 0 = Diffeomorph.refl (𝓡 3) M.Carrier ∞)
    (hdisj : ∀ i j, i ≠ j → Disjoint (U i) (U j))
    (hfix : ∀ i t x, x ∉ U i → J i t x = x ∧ (J i t).symm x = x)
    (hU : ∀ i j, i ≠ j → ∀ x ∈ Metric.closedBall (0 : E₃) 2, (B.ball i).chart x ∉ U j)
    (hJ1 : ∀ i, ∀ x ∈ Metric.closedBall (0 : E₃) 2,
      J i 1 ((B.ball i).chart x) = (B'.ball i).chart x) :
    B.Isotopic B' := by
  refine ⟨fun t ↦ Manifold.diffeomorphList J (Finset.univ : Finset I).toList (fun _ ↦ t),
    Manifold.contMDiff_diffeomorphList_univ_diagonal J hJ,
    Manifold.contMDiff_diffeomorphList_univ_diagonal_symm J hJi,
    Manifold.diffeomorphList_univ_diagonal_zero J hJ0, ?_⟩
  intro i x hx
  have hmem : i ∈ (Finset.univ : Finset I).toList := Finset.mem_toList.mpr (Finset.mem_univ i)
  have hy : ∀ j ∈ (Finset.univ : Finset I).toList, j ≠ i → (B.ball i).chart x ∉ U j :=
    fun j _ hji ↦ hU i j (Ne.symm hji) x hx
  rw [Manifold.diffeomorphList_diagonal_one_apply_eq_of_disjoint_support J U hdisj hfix _
    (Finset.nodup_toList _) hmem hy]
  exact hJ1 i x hx

theorem BallMarking.transport_of_supportDiffeomorphFamily (B B' : BallMarking M I)
    (F : I → Diffeomorph (𝓡 3) (𝓡 3) M.Carrier M.Carrier ∞) (U : I → Set M.Carrier)
    (hdisj : ∀ i j, i ≠ j → Disjoint (U i) (U j))
    (hfix : ∀ i x, x ∉ U i → F i x = x ∧ (F i).symm x = x)
    (hU : ∀ i j, i ≠ j → ∀ x ∈ Metric.closedBall (0 : E₃) 2, (B.ball i).chart x ∉ U j)
    (hF1 : ∀ i, ∀ x ∈ Metric.closedBall (0 : E₃) 2,
      F i ((B.ball i).chart x) = (B'.ball i).chart x) :
    B.Transport B' := by
  refine ⟨Manifold.diffeomorphList (fun i _ ↦ F i) (Finset.univ : Finset I).toList
    (fun _ ↦ (1 : ℝ)), ?_⟩
  intro i x hx
  have hmem : i ∈ (Finset.univ : Finset I).toList := Finset.mem_toList.mpr (Finset.mem_univ i)
  have hy : ∀ j ∈ (Finset.univ : Finset I).toList, j ≠ i → (B.ball i).chart x ∉ U j :=
    fun j _ hji ↦ hU i j (Ne.symm hji) x hx
  rw [Manifold.diffeomorphList_diagonal_one_apply_eq_of_disjoint_support (fun i _ ↦ F i) U hdisj
    (fun i t x hx ↦ hfix i x hx) _ (Finset.nodup_toList _) hmem hy]
  exact hF1 i x hx

theorem BallMarking.transport_of_supportDiffeomorphFamily_refl (B : BallMarking M I) :
    B.Transport B :=
  B.transport_of_supportDiffeomorphFamily B (fun _ ↦ Diffeomorph.refl (𝓡 3) M.Carrier ∞)
    (fun _ ↦ ∅) (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ ⟨rfl, rfl⟩)
    (fun _ _ _ _ _ ↦ by simp) (fun _ _ _ ↦ rfl)

theorem connectedBallMarkingIsotopy_of_supportFamily
    (h : ∀ (M : ClosedOrientedManifold.{u} 3) [ConnectedSpace M.Carrier] (I : Type u) [Fintype I]
      (B B' : BallMarking M I),
      ∃ (J : I → ℝ → Diffeomorph (𝓡 3) (𝓡 3) M.Carrier M.Carrier ∞)
        (U : I → Set M.Carrier),
        (∀ i, ContMDiff (𝓘(ℝ).prod (𝓡 3)) (𝓡 3) ∞
          (fun q : ℝ × M.Carrier ↦ J i q.1 q.2)) ∧
        (∀ i, ContMDiff (𝓘(ℝ).prod (𝓡 3)) (𝓡 3) ∞
          (fun q : ℝ × M.Carrier ↦ (J i q.1).symm q.2)) ∧
        (∀ i, J i 0 = Diffeomorph.refl (𝓡 3) M.Carrier ∞) ∧
        (∀ i j, i ≠ j → Disjoint (U i) (U j)) ∧
        (∀ i t x, x ∉ U i → J i t x = x ∧ (J i t).symm x = x) ∧
        (∀ i j, i ≠ j → ∀ x ∈ Metric.closedBall (0 : E₃) 2,
          (B.ball i).chart x ∉ U j) ∧
        (∀ i, ∀ x ∈ Metric.closedBall (0 : E₃) 2,
          J i 1 ((B.ball i).chart x) = (B'.ball i).chart x)) :
    connectedBallMarkingIsotopy.{u} := by
  intro M _ I _ B B'
  obtain ⟨J, U, hJ, hJi, hJ0, hdisj, hfix, hU, hJ1⟩ := h M I B B'
  exact B.isotopic_of_supportFamily B' J U hJ hJi hJ0 hdisj hfix hU hJ1

theorem BallMarking.isotopic_of_supportFamily_refl (B : BallMarking M I) : B.Isotopic B :=
  B.isotopic_of_supportFamily B (fun _ _ ↦ Diffeomorph.refl (𝓡 3) M.Carrier ∞)
    (fun _ ↦ ∅)
    (fun _ ↦ contMDiff_snd) (fun _ ↦ contMDiff_snd) (fun _ ↦ rfl)
    (fun _ _ _ ↦ by simp) (fun _ _ _ _ ↦ ⟨rfl, rfl⟩) (fun _ _ _ _ _ ↦ by simp)
    (fun _ _ _ ↦ rfl)

end DifferentialGeometry.Topology
end
end
-- ====== end DifferentialGeometry/Topology/ThreeManifold/ConnectedSum/BallMarkingSupport.lean ======

-- ====== begin DifferentialGeometry/Topology/ThreeManifold/ConnectedSum/BallMarkingRelativeIsotopy.lean ======
section


set_option autoImplicit false
noncomputable section
open Set Metric Filter Manifold
open scoped ContDiff Manifold Topology

namespace DifferentialGeometry.Topology

universe u

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {M : ClosedOrientedManifold.{u} 3} {I : Type u} [Fintype I]

theorem BallMarking.isotopic_of_relative_transition_tube (B B' : BallMarking M I)
    (hover : ∀ i, ∀ x ∈ Metric.closedBall (0 : E3) 2,
      (B.ball i).chart x ∈ (B'.ball i).chart.target)
    (V : I → Set E3) (hVopen : ∀ i, IsOpen (V i))
    (hVsub : ∀ i, V i ⊆ (B'.ball i).chart.source)
    (hVψ : ∀ i, ∀ x ∈ Metric.closedBall (0 : E3) 2,
      (B'.ball i).chart.symm ((B.ball i).chart x) ∈ V i)
    (hVball : ∀ i, Metric.closedBall (0 : E3) 2 ⊆ V i)
    (hseg : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1,
      (1 - t) • (B'.ball i).chart.symm ((B.ball i).chart 0) + t • (0 : E3) ∈ V i)
    (hdisj : ∀ i j, i ≠ j →
      Disjoint ((B'.ball i).chart '' V i) ((B'.ball j).chart '' V j))
    (havoid : ∀ i j, i ≠ j → ∀ x ∈ Metric.closedBall (0 : E3) 2,
      (B.ball i).chart x ∉ (B'.ball j).chart '' V j) :
    B.Isotopic B' := by
  have hdata : ∀ i, ∃ (J : ℝ → Diffeomorph (𝓡 3) (𝓡 3) M.Carrier M.Carrier ∞)
      (K : Set E3),
      ContMDiff (𝓘(ℝ).prod (𝓡 3)) (𝓡 3) ∞ (fun q : ℝ × M.Carrier => J q.1 q.2) ∧
      ContMDiff (𝓘(ℝ).prod (𝓡 3)) (𝓡 3) ∞
        (fun q : ℝ × M.Carrier => (J q.1).symm q.2) ∧
      J 0 = Diffeomorph.refl (𝓡 3) M.Carrier ∞ ∧
      IsCompact K ∧ K ⊆ V i ∧
      (∀ t x, x ∉ (B'.ball i).chart '' K → J t x = x ∧ (J t).symm x = x) ∧
      ∀ x ∈ Metric.closedBall (0 : E3) 2, J 1 ((B.ball i).chart x) = (B'.ball i).chart x :=
    fun i => exists_supported_isotopy_of_transition_tube (B.ball i) (B'.ball i) (hover i)
      (hVopen i) (hVsub i) (hVψ i) (hVball i) (hseg i)
  choose J K hJc hJi hJ0 hKc hKV hJfix hJ1 using hdata
  refine B.isotopic_of_supportFamily B' J (fun i => (B'.ball i).chart '' V i)
    hJc hJi hJ0 hdisj ?_ ?_ ?_
  · intro i t x hx
    exact hJfix i t x fun h => hx (Set.image_mono (hKV i) h)
  · intro i j hij x hx
    exact havoid i j hij x hx
  · intro i x hx
    exact hJ1 i x hx

theorem BallMarking.singleton_isotopic_of_affine (c : OrientedBallChart M) (s : E3) (r : ℝ)
    (hr : 0 < r) (hs : ‖s‖ + 2 * r ≤ 2) :
    (BallMarking.singleton c).Isotopic (BallMarking.singleton (c.affine s r hr hs)) :=
  BallMarking.isotopic_of_ballChartIsotopic _ _
    (i := PUnit.unit) (ballChartIsotopic_affine c s r hr hs)

theorem BallMarking.isotopic_of_transition_tube [Subsingleton I] (B B' : BallMarking M I)
    (i : I)
    (hover : ∀ x ∈ Metric.closedBall (0 : E3) 2, (B.ball i).chart x ∈ (B'.ball i).chart.target)
    {V : Set E3} (hVopen : IsOpen V) (hVsub : V ⊆ (B'.ball i).chart.source)
    (hVψ : ∀ x ∈ Metric.closedBall (0 : E3) 2, (B'.ball i).chart.symm ((B.ball i).chart x) ∈ V)
    (hVball : Metric.closedBall (0 : E3) 2 ⊆ V)
    (hseg : ∀ t ∈ Icc (0 : ℝ) 1,
      (1 - t) • (B'.ball i).chart.symm ((B.ball i).chart 0) + t • (0 : E3) ∈ V) :
    B.Isotopic B' :=
  BallMarking.isotopic_of_ballChartIsotopic B B' (i := i)
    (ballChartIsotopic_of_transition_tube (B.ball i) (B'.ball i) hover hVopen hVsub hVψ
      hVball hseg)

theorem connectedBallMarkingIsotopy_of_relative_transition_tube
    (h : ∀ (M : ClosedOrientedManifold.{u} 3) [ConnectedSpace M.Carrier] (I : Type u)
      [Fintype I] (B B' : BallMarking M I),
      (∀ i, ∀ x ∈ Metric.closedBall (0 : E3) 2,
        (B.ball i).chart x ∈ (B'.ball i).chart.target) ∧
      ∃ V : I → Set E3,
        (∀ i, IsOpen (V i)) ∧
        (∀ i, V i ⊆ (B'.ball i).chart.source) ∧
        (∀ i, ∀ x ∈ Metric.closedBall (0 : E3) 2,
          (B'.ball i).chart.symm ((B.ball i).chart x) ∈ V i) ∧
        (∀ i, Metric.closedBall (0 : E3) 2 ⊆ V i) ∧
        (∀ i, ∀ t ∈ Icc (0 : ℝ) 1,
          (1 - t) • (B'.ball i).chart.symm ((B.ball i).chart 0) + t • (0 : E3) ∈ V i) ∧
        (∀ i j, i ≠ j →
          Disjoint ((B'.ball i).chart '' V i) ((B'.ball j).chart '' V j)) ∧
        ∀ i j, i ≠ j → ∀ x ∈ Metric.closedBall (0 : E3) 2,
          (B.ball i).chart x ∉ (B'.ball j).chart '' V j) :
    connectedBallMarkingIsotopy.{u} := by
  intro M _ I _ B B'
  obtain ⟨hover, V, hVopen, hVsub, hVψ, hVball, hseg, hdisj, havoid⟩ := h M I B B'
  exact B.isotopic_of_relative_transition_tube B' hover V hVopen hVsub hVψ hVball hseg
    hdisj havoid

end DifferentialGeometry.Topology
end
end
-- ====== end DifferentialGeometry/Topology/ThreeManifold/ConnectedSum/BallMarkingRelativeIsotopy.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/Contract/BallEmbeddingIsotopy.lean ======
section


set_option autoImplicit false

noncomputable section

open Bundle Manifold Set Topology
open scoped Manifold ContDiff Topology
open DifferentialGeometry.Topology.Manifold

namespace DifferentialGeometry.Topology.Manifold

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  {I : ModelWithCorners ℝ E H}

theorem eqOn_symm_of_eqOn_compl {Φ : Diffeomorph I I M M ∞} {K : Set M}
    (h : Set.EqOn Φ id Kᶜ) : Set.EqOn Φ.symm id Kᶜ := by
  intro x hx
  have h1 : Φ x = x := h hx
  calc Φ.symm x = Φ.symm (Φ x) := by rw [h1]
    _ = x := Φ.symm_apply_apply x

end DifferentialGeometry.Topology.Manifold

namespace DifferentialGeometry.PDE.RicciFlow.Surgery.Topology

universe u

def BallEmbeddingAmbientIsotopic (ι : Type u) (U : Type u) [TopologicalSpace U]
    [ChartedSpace ThreeSpace U] [IsManifold ThreeModel ∞ U]
    (o : ManifoldOrientation ThreeModel U 3) (e e' : ι → OrientedBallEmbedding U o) : Prop :=
  ∃ H : ℝ → Diffeomorph ThreeModel ThreeModel U U ∞,
    H 0 = Diffeomorph.refl ThreeModel U ∞ ∧
    ContMDiff (𝓘(ℝ, ℝ).prod ThreeModel) ThreeModel ∞ (fun q : ℝ × U => H q.1 q.2) ∧
    ContMDiff (𝓘(ℝ, ℝ).prod ThreeModel) ThreeModel ∞
      (fun q : ℝ × U => (H q.1).symm q.2) ∧
    ∃ K : Set U, IsCompact K ∧
      (∀ t, Set.EqOn (H t) (id : U → U) Kᶜ) ∧
      (∀ t, Set.EqOn (H t).symm (id : U → U) Kᶜ) ∧
      ∃ r : ℝ, 0 < r ∧ r ≤ 1 ∧ ∀ i : ι, ∀ x : ThreeSpace,
        x ∈ Metric.closedBall 0 r → H 1 ((e i).chart x) = (e' i).chart x

def SupportedBallEmbeddingIsotopy (ι : Type u) (U : Type u) [TopologicalSpace U]
    [ChartedSpace ThreeSpace U] [IsManifold ThreeModel ∞ U]
    (o : ManifoldOrientation ThreeModel U 3) (e e' : ι → OrientedBallEmbedding U o) : Prop :=
  ∃ (J : ι → ℝ → Diffeomorph ThreeModel ThreeModel U U ∞) (V : ι → Set U) (r : ℝ),
    (∀ i, ContMDiff (𝓘(ℝ, ℝ).prod ThreeModel) ThreeModel ∞
      (fun q : ℝ × U => J i q.1 q.2)) ∧
    (∀ i, ContMDiff (𝓘(ℝ, ℝ).prod ThreeModel) ThreeModel ∞
      (fun q : ℝ × U => (J i q.1).symm q.2)) ∧
    (∀ i, J i 0 = Diffeomorph.refl ThreeModel U ∞) ∧
    (∀ i, IsCompact (V i)) ∧
    (∀ i j, i ≠ j → Disjoint (V i) (V j)) ∧
    (∀ i t, Set.EqOn (J i t) (id : U → U) (V i)ᶜ) ∧
    0 < r ∧ r ≤ 1 ∧
    (∀ i, ∀ x : ThreeSpace, x ∈ Metric.closedBall 0 r →
      J i 1 ((e i).chart x) = (e' i).chart x) ∧
    (∀ i j, i ≠ j → ∀ x : ThreeSpace, x ∈ Metric.closedBall 0 r →
      (e i).chart x ∉ V j)

theorem ballEmbeddingIsotopy_iff_ambientIsotopic :
    ballEmbeddingIsotopy.{u} ↔
      ∀ (ι : Type u) [Fintype ι] (U : Type u) [TopologicalSpace U]
        [ChartedSpace ThreeSpace U] [IsManifold ThreeModel ∞ U] [T2Space U] [ConnectedSpace U]
        (o : ManifoldOrientation ThreeModel U 3) (e e' : ι → OrientedBallEmbedding U o),
        (Pairwise fun i j =>
          Disjoint ((e i).chart '' Metric.closedBall (0 : ThreeSpace) 1)
            ((e j).chart '' Metric.closedBall (0 : ThreeSpace) 1)) →
        (Pairwise fun i j =>
          Disjoint ((e' i).chart '' Metric.closedBall (0 : ThreeSpace) 1)
            ((e' j).chart '' Metric.closedBall (0 : ThreeSpace) 1)) →
        BallEmbeddingAmbientIsotopic ι U o e e' :=
  Iff.rfl

theorem ballEmbeddingAmbientIsotopic_of_supportedBallEmbeddingIsotopy {ι : Type u} [Finite ι]
    {U : Type u} [TopologicalSpace U] [ChartedSpace ThreeSpace U] [IsManifold ThreeModel ∞ U]
    {o : ManifoldOrientation ThreeModel U 3} {e e' : ι → OrientedBallEmbedding U o}
    (h : SupportedBallEmbeddingIsotopy ι U o e e') :
    BallEmbeddingAmbientIsotopic ι U o e e' := by
  classical
  let _ : Fintype ι := Fintype.ofFinite ι
  obtain ⟨J, V, r, hJc, hJi, hJ0, hVc, hVd, hVfix, hr0, hr1, hJ1, havoid⟩ := h
  have hfix : ∀ (i : ι) (t : ℝ) (x : U), x ∉ V i → (J i t) x = x ∧ (J i t).symm x = x :=
    fun i t x hx =>
      ⟨by simpa using hVfix i t hx, by
        have hx' : (J i t) x = x := by simpa using hVfix i t hx
        calc (J i t).symm x = (J i t).symm ((J i t) x) := by rw [hx']
          _ = x := (J i t).symm_apply_apply x⟩
  refine ⟨fun t => diffeomorphList J
      (Finset.univ : Finset ι).toList (fun _ => t),
    diffeomorphList_univ_diagonal_zero J hJ0,
    contMDiff_diffeomorphList_univ_diagonal J hJc,
    contMDiff_diffeomorphList_univ_diagonal_symm J hJi,
    ⋃ i, V i, isCompact_iUnion hVc, ?_, ?_, r, hr0, hr1, ?_⟩
  · intro t x hx
    exact diffeomorphList_diagonal_apply_eq_of_forall_notMem
      J V hfix (Finset.univ : Finset ι).toList (fun _ => t) (y := x)
      (fun i _ hyi => hx (Set.mem_iUnion.mpr ⟨i, hyi⟩))
  · intro t x hx
    exact eqOn_symm_of_eqOn_compl
      (Φ := diffeomorphList J
        (Finset.univ : Finset ι).toList (fun _ => t))
      (K := ⋃ i, V i)
      (fun y hy =>
        diffeomorphList_diagonal_apply_eq_of_forall_notMem
          J V hfix (Finset.univ : Finset ι).toList (fun _ => t) (y := y)
          (fun i _ hyi => hy (Set.mem_iUnion.mpr ⟨i, hyi⟩))) hx
  · intro i x hx
    have hmem : i ∈ (Finset.univ : Finset ι).toList := Finset.mem_toList.mpr (Finset.mem_univ i)
    rw [diffeomorphList_diagonal_one_apply_eq_of_disjoint_support
      J V hVd hfix (Finset.univ : Finset ι).toList (Finset.nodup_toList _) hmem
      (fun j _ hji => havoid i j (Ne.symm hji) x hx)]
    exact hJ1 i x hx

theorem ballEmbeddingIsotopy_of_supportedBallEmbeddingIsotopy
    (h : ∀ (ι : Type u) [Fintype ι] (U : Type u) [TopologicalSpace U]
      [ChartedSpace ThreeSpace U] [IsManifold ThreeModel ∞ U] [T2Space U] [ConnectedSpace U]
      (o : ManifoldOrientation ThreeModel U 3) (e e' : ι → OrientedBallEmbedding U o),
      SupportedBallEmbeddingIsotopy ι U o e e') :
    ballEmbeddingIsotopy.{u} := by
  rw [ballEmbeddingIsotopy_iff_ambientIsotopic]
  intro ι _ U _ _ _ _ _ o e e' _ _
  exact ballEmbeddingAmbientIsotopic_of_supportedBallEmbeddingIsotopy (h ι U o e e')

theorem supportedBallEmbeddingIsotopy_self {ι : Type u} {U : Type u}
    [TopologicalSpace U] [ChartedSpace ThreeSpace U] [IsManifold ThreeModel ∞ U]
    (o : ManifoldOrientation ThreeModel U 3) (e : ι → OrientedBallEmbedding U o) :
    SupportedBallEmbeddingIsotopy ι U o e e :=
  ⟨fun _ _ => Diffeomorph.refl ThreeModel U ∞, fun _ => ∅, 1, fun _ => contMDiff_snd,
    fun _ => contMDiff_snd, fun _ => rfl, fun _ => isCompact_empty, fun _ _ _ => by simp,
    fun _ _ _ _ => rfl, by norm_num, le_rfl, fun _ _ _ => rfl,
    fun _ _ _ _ _ => by simp⟩

theorem ballEmbeddingAmbientIsotopic_self {ι : Type u} {U : Type u} [TopologicalSpace U]
    [ChartedSpace ThreeSpace U] [IsManifold ThreeModel ∞ U]
    (o : ManifoldOrientation ThreeModel U 3) (e : ι → OrientedBallEmbedding U o) :
    BallEmbeddingAmbientIsotopic ι U o e e :=
  ⟨fun _ => Diffeomorph.refl ThreeModel U ∞, rfl, contMDiff_snd, contMDiff_snd,
    ∅, isCompact_empty, fun _ _ _ => rfl, fun _ _ _ => rfl, 1, by norm_num, le_rfl,
    fun _ _ _ => rfl⟩

theorem ballEmbeddingAmbientIsotopic_of_isEmpty {ι : Type u} [IsEmpty ι] {U : Type u}
    [TopologicalSpace U] [ChartedSpace ThreeSpace U] [IsManifold ThreeModel ∞ U]
    (o : ManifoldOrientation ThreeModel U 3) (e e' : ι → OrientedBallEmbedding U o) :
    BallEmbeddingAmbientIsotopic ι U o e e' :=
  ⟨fun _ => Diffeomorph.refl ThreeModel U ∞, rfl, contMDiff_snd, contMDiff_snd,
    ∅, isCompact_empty, fun _ _ _ => rfl, fun _ _ _ => rfl, 1, by norm_num, le_rfl,
    fun i => isEmptyElim i⟩

theorem supportedBallEmbeddingIsotopy_of_isEmpty {ι : Type u} [IsEmpty ι]
    {U : Type u} [TopologicalSpace U] [ChartedSpace ThreeSpace U] [IsManifold ThreeModel ∞ U]
    (o : ManifoldOrientation ThreeModel U 3) (e e' : ι → OrientedBallEmbedding U o) :
    SupportedBallEmbeddingIsotopy ι U o e e' :=
  ⟨fun _ _ => Diffeomorph.refl ThreeModel U ∞, fun _ => ∅, 1, fun _ => contMDiff_snd,
    fun _ => contMDiff_snd, fun _ => rfl, fun _ => isCompact_empty, fun _ _ _ => by simp,
    fun _ _ _ _ => rfl, by norm_num, le_rfl, fun i => isEmptyElim i,
    fun i => isEmptyElim i⟩

def OrientedBallEmbedding.ofOrientedBallChart
    {M : DifferentialGeometry.Topology.ClosedOrientedManifold.{u} 3}
    (c : DifferentialGeometry.Topology.OrientedBallChart M) :
    OrientedBallEmbedding M.Carrier M.orientation where
  chart := c.chart
  closedBall_subset_source := c.closedBall_subset_source
  preserves_orientation := c.preserves_orientation

theorem ballEmbeddingAmbientIsotopic_of_ballMarkingIsotopic
    {M : DifferentialGeometry.Topology.ClosedOrientedManifold.{u} 3}
    (I : Type u) [Fintype I] (B B' : DifferentialGeometry.Topology.BallMarking M I)
    (h : B.Isotopic B') :
    BallEmbeddingAmbientIsotopic I M.Carrier M.orientation
      (fun i => OrientedBallEmbedding.ofOrientedBallChart (B.ball i))
      (fun i => OrientedBallEmbedding.ofOrientedBallChart (B'.ball i)) := by
  obtain ⟨H, hHc, hHi, hH0, hH1⟩ := h
  refine ⟨H, hH0, hHc, hHi, Set.univ, isCompact_univ, ?_, ?_, 1, by norm_num, le_rfl,
    fun i x hx => hH1 i x (Metric.closedBall_subset_closedBall (by norm_num) hx)⟩
  · intro t x hx
    exact absurd (Set.mem_univ x) hx
  · intro t x hx
    exact absurd (Set.mem_univ x) hx

theorem ballEmbeddingAmbientIsotopic_standardThreeSphere :
    BallEmbeddingAmbientIsotopic PUnit
      DifferentialGeometry.Topology.standardThreeSphereLift.{u}.Carrier
      DifferentialGeometry.Topology.standardThreeSphereLift.{u}.orientation
      (fun _ => OrientedBallEmbedding.ofOrientedBallChart
        (DifferentialGeometry.Topology.orientedBallChart
          DifferentialGeometry.Topology.standardThreeSphereLift.{u}))
      (fun _ => OrientedBallEmbedding.ofOrientedBallChart
        (DifferentialGeometry.Topology.OrientedBallChart.affine
          (DifferentialGeometry.Topology.orientedBallChart
            DifferentialGeometry.Topology.standardThreeSphereLift.{u})
          (0 : ThreeSpace) (1 / 2) (by norm_num) (by norm_num))) := by
  exact ballEmbeddingAmbientIsotopic_of_ballMarkingIsotopic PUnit _ _
    (DifferentialGeometry.Topology.BallMarking.singleton_isotopic_of_affine
      (DifferentialGeometry.Topology.orientedBallChart
        DifferentialGeometry.Topology.standardThreeSphereLift.{u})
      (0 : ThreeSpace) (1 / 2) (by norm_num) (by norm_num))

end DifferentialGeometry.PDE.RicciFlow.Surgery.Topology
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/Contract/BallEmbeddingIsotopy.lean ======
