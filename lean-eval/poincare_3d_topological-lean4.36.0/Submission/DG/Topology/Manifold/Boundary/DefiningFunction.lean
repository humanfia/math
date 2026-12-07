-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Topology/Manifold/BoundaryCollar/DefiningFunction.lean, DifferentialGeometry/Topology/Manifold/BoundaryCollar/UnitSpeedField.lean, DifferentialGeometry/Topology/Manifold/Boundary/DefiningFunction.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
import Submission.DG.Topology.Manifold.BoundaryCollar.Conormal
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Submission.DG.Topology.Manifold.BoundaryCollar.InwardField

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Topology/Manifold/BoundaryCollar/DefiningFunction.lean ======
section


open Set Function Topology
open scoped Manifold ContDiff
set_option autoImplicit false
noncomputable section

namespace DifferentialGeometry.Manifold.BoundaryCollar

variable {n : ℕ} [NeZero n] {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace n) M] [IsManifold (𝓡∂ n) ∞ M]
  [T2Space M] [SigmaCompactSpace M]

theorem exists_smooth_boundary_definingFunction (hK : IsCompact ((𝓡∂ n).boundary M)) :
    ∃ U : TopologicalSpace.Opens M, (𝓡∂ n).boundary M ⊆ U ∧
      ∃ f : M → ℝ, ContMDiff (𝓡∂ n) 𝓘(ℝ, ℝ) ∞ f ∧
        (∀ y, 0 ≤ f y) ∧
        (∀ y ∈ U, f y = 0 ↔ (𝓡∂ n).IsBoundaryPoint y) ∧
        ∀ y, (𝓡∂ n).IsBoundaryPoint y →
          ∃ c : ℝ, 0 < c ∧ mfderiv (𝓡∂ n) 𝓘(ℝ, ℝ) f y =
            c • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin n) := by
  classical
  let C : M → Set M := fun p => (chartAt (EuclideanHalfSpace n) p).source
  have hC (p : M) : IsOpen (C p) := (chartAt (EuclideanHalfSpace n) p).open_source
  have hcover : (𝓡∂ n).boundary M ⊆ ⋃ p, C p := by
    intro y _
    exact mem_iUnion.mpr ⟨y, mem_chart_source (EuclideanHalfSpace n) y⟩
  obtain ⟨a, ha⟩ := hK.elim_finite_subcover C hC hcover
  let e : Fin a.card ≃ ↥a := by
    simpa only [Fintype.card_coe] using (Fintype.equivFin ↥a).symm
  let p : Fin a.card → M := fun i => (e i).val
  obtain ⟨ρ, hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate (I := 𝓡∂ n)
    hK.isClosed (fun i : Fin a.card => C (p i)) (fun i => hC (p i)) (by
      intro y hy
      obtain ⟨j, hj, hyj⟩ := mem_iUnion₂.mp (ha hy)
      exact mem_iUnion.mpr ⟨e.symm ⟨j, hj⟩, by simpa only [p, Equiv.apply_symm_apply] using hyj⟩)
  let g : Fin a.card → M → ℝ := fun i y => ρ i y * chartHeight (n := n) (p i) y
  have hg (i : Fin a.card) : ContMDiff (𝓡∂ n) 𝓘(ℝ, ℝ) ∞ (g i) := by
    exact ρ.contMDiff_smul (fun y hy =>
      (contMDiffOn_chartHeight (n := n) (k := ∞) (p i)).contMDiffAt
        ((hC (p i)).mem_nhds (hρ i hy)))
  let f : M → ℝ := fun y => ∑ i, g i y
  have hf : ContMDiff (𝓡∂ n) 𝓘(ℝ, ℝ) ∞ f := ContMDiff.sum (fun i _ => hg i)
  have hgn (i : Fin a.card) (y : M) : 0 ≤ g i y :=
    mul_nonneg (ρ.nonneg _ _) (chartHeight_nonneg (n := n) _ _)
  have hfn (y : M) : 0 ≤ f y := Finset.sum_nonneg (fun i _ => hgn i y)
  let U : TopologicalSpace.Opens M :=
    ⟨{y | 0 < ∑ i : Fin a.card, ρ i y}, isOpen_lt continuous_const
      (continuous_finsetSum _ (fun i _ => (ρ i).contMDiff.continuous))⟩
  have hKU : (𝓡∂ n).boundary M ⊆ U := by
    intro y hy
    change 0 < ∑ i : Fin a.card, ρ i y
    have hh := ρ.sum_eq_one hy
    rw [finsum_eq_sum_of_fintype] at hh
    rw [hh]
    exact zero_lt_one
  have hz (y : M) (hy : (𝓡∂ n).IsBoundaryPoint y) : f y = 0 := by
    apply Finset.sum_eq_zero
    intro i _
    change ρ i y * chartHeight (n := n) (p i) y = 0
    by_cases hi : ρ i y = 0
    · rw [hi, zero_mul]
    · rw [(chartHeight_eq_zero_iff (n := n) (p i) (hρ i (subset_tsupport _ hi))).mpr hy,
        mul_zero]
  have hfzero (y : M) (hy : y ∈ U) : f y = 0 ↔ (𝓡∂ n).IsBoundaryPoint y := by
    refine ⟨fun hh => ?_, hz y⟩
    obtain ⟨i, _, hi⟩ := (Finset.sum_pos_iff_of_nonneg
      (fun (i : Fin a.card) _ => ρ.nonneg i y)).mp (show 0 < ∑ i : Fin a.card, ρ i y from hy)
    have hgi := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => hgn i y)).mp hh i
      (Finset.mem_univ i)
    have hheight : chartHeight (n := n) (p i) y = 0 :=
      (mul_eq_zero.mp hgi).resolve_left (ne_of_gt hi)
    exact (chartHeight_eq_zero_iff (n := n) (p i) (hρ i (subset_tsupport _ (ne_of_gt hi)))).mp hheight
  refine ⟨U, hKU, f, hf, hfn, hfzero, ?_⟩
  intro y hy
  let u : TangentSpace (𝓡∂ n) y := EuclideanSpace.single (0 : Fin n) (1 : ℝ)
  have hterm (i : Fin a.card) : mvfderiv (𝓡∂ n) (g i) y u =
      ρ i y * mvfderiv (𝓡∂ n) (chartHeight (n := n) (p i)) y u := by
    by_cases hi : y ∈ tsupport (ρ i)
    · have hheight := (contMDiffOn_chartHeight (n := n) (k := ∞) (p i)).contMDiffAt
        ((hC (p i)).mem_nhds (hρ i hi))
      have hheight0 := (chartHeight_eq_zero_iff (n := n) (p i) (hρ i hi)).mpr hy
      have hh := congrArg (fun L : TangentSpace (𝓡∂ n) y →L[ℝ] ℝ => L u)
        (mvfderiv_fun_mul (((ρ i).contMDiff y).mdifferentiableAt (by simp))
          (hheight.mdifferentiableAt (by simp)))
      simpa only [hheight0, zero_smul, add_zero, smul_apply, smul_eq_mul] using! hh
    · have heq : g i =ᶠ[𝓝 y] fun _ => 0 := by
        filter_upwards [(isClosed_tsupport (ρ i)).isOpen_compl.mem_nhds hi] with z hz
        change ρ i z * chartHeight (n := n) (p i) z = 0
        rw [image_eq_zero_of_notMem_tsupport hz, zero_mul]
      have hg0 : mvfderiv (𝓡∂ n) (g i) y = 0 := by
        unfold mvfderiv
        erw [heq.mfderiv_eq, mfderiv_const]
        exact ContinuousLinearMap.comp_zero _
      rw [hg0, image_eq_zero_of_notMem_tsupport hi, zero_mul]
      rfl
  have hsum : mvfderiv (𝓡∂ n) f y =
      ∑ i : Fin a.card, mvfderiv (𝓡∂ n) (g i) y := by
    have hsumDeriv := HasMFDerivAt.sum (fun i (_ : i ∈ (Finset.univ : Finset (Fin a.card))) =>
      ((hg i y).mdifferentiableAt (by simp)).hasMFDerivAt)
    have heq : (∑ i : Fin a.card, g i) = f := by
      funext z
      simp only [Finset.sum_apply, f]
    rw [heq] at hsumDeriv
    exact hsumDeriv.mfderiv
  have hsum' : mvfderiv (𝓡∂ n) f y u = ∑ i, mvfderiv (𝓡∂ n) (g i) y u := by
    rw [hsum, sum_apply]
  have hheightpos (i : Fin a.card) (hi : 0 < ρ i y) :
      0 < mvfderiv (𝓡∂ n) (chartHeight (n := n) (p i)) y u := by
    obtain ⟨c, hc, he⟩ := mfderiv_chartHeight_eq_pos_smul_proj (n := n) (p i)
      (hρ i (subset_tsupport _ (ne_of_gt hi))) hy
    change 0 < (show ℝ from mfderiv (𝓡∂ n) 𝓘(ℝ, ℝ) (chartHeight (n := n) (p i)) y u)
    erw [he]
    change 0 < c * (EuclideanSpace.single (0 : Fin n) (1 : ℝ)) 0
    simpa using hc
  have hdf : 0 < mvfderiv (𝓡∂ n) f y u := by
    rw [hsum']
    simp_rw [hterm]
    apply Finset.sum_pos'
    · intro i _
      by_cases hi : ρ i y = 0
      · rw [hi, zero_mul]
      · exact mul_nonneg (ρ.nonneg _ _) (hheightpos i (lt_of_le_of_ne (ρ.nonneg i y) (Ne.symm hi))).le
    · obtain ⟨i, hi⟩ := ρ.exists_pos_of_mem hy
      exact ⟨i, Finset.mem_univ _, mul_pos hi (hheightpos i hi)⟩
  apply mfderiv_eq_pos_smul_proj_of_nonneg ((hf y).mdifferentiableAt (by simp))
    hy (hz y hy) (Filter.Eventually.of_forall hfn)
  intro hzero
  change 0 < (show ℝ from mfderiv (𝓡∂ n) 𝓘(ℝ, ℝ) f y u) at hdf
  erw [hzero] at hdf
  exact lt_irrefl (0 : ℝ) hdf

end DifferentialGeometry.Manifold.BoundaryCollar
end
end
-- ====== end DifferentialGeometry/Topology/Manifold/BoundaryCollar/DefiningFunction.lean ======

-- ====== begin DifferentialGeometry/Topology/Manifold/BoundaryCollar/UnitSpeedField.lean ======
section


open Set Function Topology Bundle
open scoped Manifold ContDiff
open DifferentialGeometry.Integral.DivergenceTheorem.WithBoundary
set_option autoImplicit false
noncomputable section

namespace DifferentialGeometry.Manifold.BoundaryCollar

private theorem contMDiff_mvfderiv_apply_section
    {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    (I : ModelWithCorners ℝ E H) [IsManifold I ∞ M]
    {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f)
    {V : (y : M) → TangentSpace I y}
    (hV : ContMDiff I I.tangent ∞ (fun y => (⟨y, V y⟩ : TangentBundle I M))) :
    ContMDiff I 𝓘(ℝ, ℝ) ∞ (fun y => mvfderiv I f y (V y)) := by
  have ht := (hf.contMDiff_tangentMap (m := ∞) (by simp)).comp hV
  exact (contMDiff_snd_tangentBundle_modelSpace ℝ 𝓘(ℝ, ℝ)).comp ht

variable {n : ℕ} [NeZero n] {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace n) M] [IsManifold (𝓡∂ n) ∞ M]
  [T2Space M] [SigmaCompactSpace M]

theorem exists_smooth_unitSpeed_boundaryField (hK : IsCompact ((𝓡∂ n).boundary M)) :
    ∃ O : TopologicalSpace.Opens M, (𝓡∂ n).boundary M ⊆ O ∧
      ∃ f : M → ℝ, ContMDiff (𝓡∂ n) 𝓘(ℝ, ℝ) ∞ f ∧
        (∀ y, 0 ≤ f y) ∧ (∀ y ∈ O, f y = 0 ↔ (𝓡∂ n).IsBoundaryPoint y) ∧
        ∃ V : (y : M) → TangentSpace (𝓡∂ n) y,
          ContMDiff (𝓡∂ n) (𝓡∂ n).tangent ∞
            (fun y => (⟨y, V y⟩ : TangentBundle (𝓡∂ n) M)) ∧
          IsCompact (tsupport V) ∧
          (∀ y ∈ O, (mfderiv (𝓡∂ n) 𝓘(ℝ, ℝ) f y) (V y) = (1 : ℝ)) ∧
          ∀ y : BoundaryManifold (𝓡∂ n) M,
            0 < (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin n)) (V y) := by
  classical
  obtain ⟨U, hKU, f, hf, hfn, hfzero, hdf⟩ := exists_smooth_boundary_definingFunction hK
  obtain ⟨Y, hY, _, hYpos⟩ := exists_smooth_inwardField hK
  let a : M → ℝ := fun y => mvfderiv (𝓡∂ n) f y (Y y)
  have ha : ContMDiff (𝓡∂ n) 𝓘(ℝ, ℝ) ∞ a := contMDiff_mvfderiv_apply_section (𝓡∂ n) hf hY
  have haK (y : BoundaryManifold (𝓡∂ n) M) : 0 < a y := by
    obtain ⟨c, hc, he⟩ := hdf y y.2
    change 0 < (show ℝ from mfderiv (𝓡∂ n) 𝓘(ℝ, ℝ) f y (Y y))
    erw [he]
    change 0 < c * (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin n)) (Y y)
    exact mul_pos hc (hYpos y).1
  let A : Set M := U ∩ {y | 0 < a y}
  have hA : IsOpen A := U.isOpen.inter (isOpen_lt continuous_const ha.continuous)
  have hKA : (𝓡∂ n).boundary M ⊆ A := fun y hy => ⟨hKU hy, haK ⟨y, hy⟩⟩
  let _ : LocallyCompactSpace (EuclideanHalfSpace n) := (𝓡∂ n).locallyCompactSpace
  let _ : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace (EuclideanHalfSpace n) M
  obtain ⟨W, hW, hKW, hclW, hWc⟩ := exists_open_between_and_isCompact_closure hK hA hKA
  obtain ⟨Q, hQ, hKQ, hclQ, _⟩ := exists_open_between_and_isCompact_closure hK hW hKW
  have hWA : W ⊆ A := subset_closure.trans hclW
  have hQW : Q ⊆ W := subset_closure.trans hclQ
  obtain ⟨ρ, hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate (I := 𝓡∂ n)
    (show IsClosed (closure Q) from isClosed_closure) (fun _ : Unit => W) (fun _ => hW) (by
      intro y hy
      exact mem_iUnion.mpr ⟨(), hclQ hy⟩)
  have hρone (y : M) (hy : y ∈ Q) : ρ () y = 1 := by
    simpa only [finsum_eq_sum_of_fintype, Fintype.sum_unique] using ρ.sum_eq_one (subset_closure hy)
  let Z : (y : M) → TangentSpace (𝓡∂ n) y := fun y => (a y)⁻¹ • Y y
  have hZ : ContMDiffOn (𝓡∂ n) (𝓡∂ n).tangent ∞
      (fun y => (⟨y, Z y⟩ : TangentBundle (𝓡∂ n) M)) W := by
    apply ContMDiffOn.smul_section
    · exact ha.contMDiffOn.inv₀ (fun y hy => ne_of_gt (hWA hy).2)
    · exact hY.contMDiffOn
  let V : (y : M) → TangentSpace (𝓡∂ n) y := fun y => ρ () y • Z y
  have hV : ContMDiff (𝓡∂ n) (𝓡∂ n).tangent ∞
      (fun y => (⟨y, V y⟩ : TangentBundle (𝓡∂ n) M)) :=
    ContMDiffOn.smul_section_of_tsupport (ρ ()).contMDiff.contMDiffOn hW (hρ ()) hZ
  have hsupp : Function.support V ⊆ W := by
    intro y hy
    by_contra hn
    apply hy
    change ρ () y • Z y = 0
    rw [image_eq_zero_of_notMem_tsupport (fun hh => hn (hρ () hh)), zero_smul]
  have hunit (y : M) (hy : y ∈ Q) :
      (mfderiv (𝓡∂ n) 𝓘(ℝ, ℝ) f y) (V y) = (1 : ℝ) := by
    let L := mvfderiv (𝓡∂ n) f y
    change L (ρ () y • ((a y)⁻¹ • Y y)) = 1
    rw [hρone y hy, one_smul, map_smul]
    change (a y)⁻¹ * a y = 1
    exact inv_mul_cancel₀ (ne_of_gt (hWA (hQW hy)).2)
  refine ⟨⟨Q, hQ⟩, hKQ, f, hf, hfn,
    (fun y hy => hfzero y (hWA (hQW hy)).1), V, hV,
    hWc.of_isClosed_subset (isClosed_tsupport V) (closure_mono hsupp), hunit, ?_⟩
  intro y
  obtain ⟨c, hc, he⟩ := hdf y y.2
  have hh := hunit y (hKQ y.2)
  erw [he] at hh
  change c * (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin n)) (V y) = 1 at hh
  apply (mul_pos_iff_of_pos_left hc).mp
  rw [hh]
  exact zero_lt_one

end DifferentialGeometry.Manifold.BoundaryCollar
end
end
-- ====== end DifferentialGeometry/Topology/Manifold/BoundaryCollar/UnitSpeedField.lean ======

-- ====== begin DifferentialGeometry/Topology/Manifold/Boundary/DefiningFunction.lean ======
section


set_option autoImplicit false
noncomputable section
open Set Filter Function Bundle
open scoped Manifold ContDiff Topology
open DifferentialGeometry.Integral.DivergenceTheorem.WithBoundary
namespace DifferentialGeometry.Manifold.Boundary
variable {n : ℕ} [NeZero n] {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace n) M] [IsManifold (𝓡∂ n) ∞ M]
  [T2Space M] [SigmaCompactSpace M]


theorem exists_global_boundary_definingFunction (hK : IsCompact ((𝓡∂ n).boundary M)) :
    ∃ (r : M → ℝ) (W : TopologicalSpace.Opens M), ContMDiff (𝓡∂ n) 𝓘(ℝ, ℝ) ∞ r ∧
      (∀ x, 0 ≤ r x) ∧ (∀ x, r x = 0 ↔ (𝓡∂ n).IsBoundaryPoint x) ∧
      (∀ x, (𝓡∂ n).IsInteriorPoint x → 0 < r x) ∧ (𝓡∂ n).boundary M ⊆ W ∧
      ∃ V : (y : M) → TangentSpace (𝓡∂ n) y,
        ContMDiff (𝓡∂ n) (𝓡∂ n).tangent ∞ (fun y => (⟨y,V y⟩ : TangentBundle (𝓡∂ n) M)) ∧
        IsCompact (tsupport V) ∧
        (∀ y ∈ W, (mfderiv (𝓡∂ n) 𝓘(ℝ, ℝ) r y) (V y) = (1 : ℝ)) ∧
        ∀ y : BoundaryManifold (𝓡∂ n) M,
          0 < (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin n)) (V y) := by
  classical
  obtain ⟨O,hBO,f,hf,hfn,hfzero,V,hV,hVc,hunit,hpos⟩ :=
    DifferentialGeometry.Manifold.BoundaryCollar.exists_smooth_unitSpeed_boundaryField hK
  let _ : LocallyCompactSpace (EuclideanHalfSpace n) := (𝓡∂ n).locallyCompactSpace
  let _ : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace (EuclideanHalfSpace n) M
  obtain ⟨W,hW,hBW,hclW,_⟩ := exists_open_between_and_isCompact_closure hK O.isOpen hBO
  obtain ⟨ρ,hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate (I := 𝓡∂ n)
    (show IsClosed (closure W) from isClosed_closure) (fun _ : Unit => (O : Set M))
    (fun _ => O.isOpen) (fun x hx => mem_iUnion.mpr ⟨(),hclW hx⟩)
  have hone : ∀ x ∈ W, ρ () x = 1 := by
    intro x hx
    simpa only [finsum_eq_sum_of_fintype,Fintype.sum_unique] using ρ.sum_eq_one (subset_closure hx)
  let r : M → ℝ := fun x => ρ () x * f x + (1 - ρ () x)
  have hr : ContMDiff (𝓡∂ n) 𝓘(ℝ, ℝ) ∞ r :=
    ((ρ ()).contMDiff.mul hf).add (contMDiff_const.sub (ρ ()).contMDiff)
  have hrn : ∀ x, 0 ≤ r x := fun x =>
    add_nonneg (mul_nonneg (ρ.nonneg () x) (hfn x)) (sub_nonneg.mpr (ρ.le_one () x))
  have hreq : EqOn r f W := by
    intro x hx
    simp only [r,hone x hx,one_mul,sub_self,add_zero]
  have hrzero : ∀ x, r x = 0 ↔ (𝓡∂ n).IsBoundaryPoint x := by
    intro x
    constructor
    · intro hx
      have hm : ρ () x * f x = 0 := (add_eq_zero_iff_of_nonneg
        (mul_nonneg (ρ.nonneg () x) (hfn x)) (sub_nonneg.mpr (ρ.le_one () x))).mp hx |>.1
      have h1 : 1 - ρ () x = 0 := (add_eq_zero_iff_of_nonneg
        (mul_nonneg (ρ.nonneg () x) (hfn x)) (sub_nonneg.mpr (ρ.le_one () x))).mp hx |>.2
      have hρ1 : ρ () x = 1 := (sub_eq_zero.mp h1).symm
      have hxO : x ∈ O := hρ () (subset_tsupport _ (by change ρ () x ≠ 0; rw [hρ1]; exact one_ne_zero))
      apply (hfzero x hxO).mp
      simpa only [hρ1,one_mul] using hm
    · intro hx
      exact (hreq (hBW hx)).trans ((hfzero x (hBO hx)).mpr hx)
  have hrpositive : ∀ x, (𝓡∂ n).IsInteriorPoint x → 0 < r x := by
    intro x hx
    exact lt_of_le_of_ne (hrn x) (fun he =>
      ((𝓡∂ n).isInteriorPoint_iff_not_isBoundaryPoint x).mp hx ((hrzero x).mp he.symm))
  refine ⟨r,⟨W,hW⟩,hr,hrn,hrzero,hrpositive,hBW,V,hV,hVc,?_,hpos⟩
  intro y hy
  have heq : r =ᶠ[𝓝 y] f := by
    filter_upwards [hW.mem_nhds hy] with z hz
    exact hreq hz
  have he : mfderiv (𝓡∂ n) 𝓘(ℝ, ℝ) r y = mfderiv (𝓡∂ n) 𝓘(ℝ, ℝ) f y := heq.mfderiv_eq
  exact (congrArg (fun L : TangentSpace (𝓡∂ n) y →L[ℝ] ℝ => L (V y)) he).trans
    (hunit y (hclW (subset_closure hy)))

end DifferentialGeometry.Manifold.Boundary
end
end
-- ====== end DifferentialGeometry/Topology/Manifold/Boundary/DefiningFunction.lean ======
