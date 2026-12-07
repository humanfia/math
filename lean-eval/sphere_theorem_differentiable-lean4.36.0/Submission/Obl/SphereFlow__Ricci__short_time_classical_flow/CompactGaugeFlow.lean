import Submission.Obl.SphereFlow__Ricci__short_time_classical_flow.FlowComposition
import Submission.Obl.SphereFlow__Ricci__short_time_classical_flow.SupportTube
import Submission.Obl.SphereFlow__Ricci__short_time_classical_flow.Scaling

/-! Short-time smooth flows of time-dependent fields on compact manifolds. -/

open Bundle Set Filter
open scoped Manifold ContDiff Topology

set_option linter.unusedSectionVars false
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000

namespace Submission.Obl.SphereFlow__Ricci__short_time_classical_flow
namespace ChartFlow

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M]

/-- A smooth solution family with actual diffeomorphisms at every valid time. -/
structure FlowFamily (W : ℝ → (x : M) → TangentSpace I x) (T : ℝ) where
  map : ℝ → M → M
  diffeo : Icc (0 : ℝ) T → M ≃ₘ⟮I, I⟯ M
  diffeo_eq : ∀ (t : Icc (0 : ℝ) T) x, map t x = diffeo t x
  initial : ∀ x, map 0 x = x
  smooth : ContMDiffOn (𝓘(ℝ, ℝ).prod I) I ∞ (Function.uncurry map) (Icc 0 T ×ˢ univ)
  solves : Solves W map (Icc 0 T)

namespace FlowFamily

variable {W : ℝ → (x : M) → TangentSpace I x} {T S : ℝ}

def mono (F : FlowFamily W T) (hST : S ≤ T) : FlowFamily W S where
  map := F.map
  diffeo t := F.diffeo ⟨t, t.property.1, t.property.2.trans hST⟩
  diffeo_eq t x := F.diffeo_eq ⟨t, t.property.1, t.property.2.trans hST⟩ x
  initial := F.initial
  smooth := F.smooth.mono (prod_mono (Icc_subset_Icc_right hST) subset_rfl)
  solves := F.solves.mono (Icc_subset_Icc_right hST)

lemma invertible (F : FlowFamily W T) {t : ℝ} (ht : t ∈ Icc 0 T) (x : M) :
    (mfderiv I I (F.map t) x).IsInvertible := by
  have heq : F.map t = F.diffeo ⟨t, ht⟩ := funext (F.diffeo_eq ⟨t, ht⟩)
  rw [heq]
  exact diffeomorph_mfderiv_isInvertible _ x

noncomputable def zero (T : ℝ) : FlowFamily (I := I) (M := M) (fun _ _ => 0) T where
  map _ := id
  diffeo _ := Diffeomorph.refl I M ∞
  diffeo_eq _ _ := rfl
  initial _ := rfl
  smooth := contMDiffOn_snd
  solves := by
    intro t ht x
    apply (hasMFDerivAt_const (I := 𝓘(ℝ, ℝ)) (I' := I) x t).hasMFDerivWithinAt.congr_mfderiv
    apply ContinuousLinearMap.ext
    intro a
    exact (smul_zero ((1 : ℝ →L[ℝ] ℝ) a)).symm

variable [CompactSpace M] {d : ℕ} (e : E ≃L[ℝ] Sys.Rn d)

include e in
/-- Add one chart-supported field by solving its pullback under the preceding flow. -/
theorem add_chartSupported (F : FlowFamily W T) (hT : 0 < T)
    (V : ℝ → (x : M) → TangentSpace I x) (hV : JointlySmoothField V (Icc 0 T))
    (x₀ : M) (K : Set M) (hK : IsCompact K) (hKs : K ⊆ (chartAt H x₀).source)
    (hsupp : ∀ t ∈ Icc 0 T, Function.support (V t) ⊆ K) :
    ∃ S : ℝ, 0 < S ∧ S ≤ T ∧ Nonempty (FlowFamily (fun t x => W t x + V t x) S) := by
  obtain ⟨S, L, hS, hST, hL, hLs, hpre⟩ := shortTime_preimage_compact_support hT F.map
    F.smooth.continuousOn F.initial hK (chartAt H x₀).open_source hKs
  let V' := fun t x => (mfderiv I I (F.map t) x).inverse (V t (F.map t x))
  have hV' : JointlySmoothField V' (Icc 0 S) :=
    (hV.mpullback (uniqueDiffOn_Icc hT) F.map F.smooth (fun _ ht => F.invertible ht)).mono
      (prod_mono (Icc_subset_Icc_right hST) subset_rfl)
  have hsupp' (t : ℝ) (ht : t ∈ Icc 0 S) : Function.support (V' t) ⊆ L := by
    intro x hx
    apply hpre t ht
    apply hsupp t ⟨ht.1, ht.2.trans hST⟩
    apply Function.mem_support.mpr
    intro hz
    apply Function.mem_support.mp hx
    change (mfderiv I I (F.map t) x).inverse (V t (F.map t x)) = 0
    exact (congrArg (mfderiv I I (F.map t) x).inverse hz).trans
      (mfderiv I I (F.map t) x).inverse.map_zero
  obtain ⟨G, Ψ, hG0, hGsm, hGΨ, hGode, _⟩ :=
    exists_chartSupported_flow e x₀ V' S hS hV' L hL hLs hsupp'
  have hFs := F.smooth.mono (prod_mono (Icc_subset_Icc_right hST) subset_rfl)
  refine ⟨S, hS, hST, ⟨{
    map := fun t x => F.map t (G t x)
    diffeo := fun t => (Ψ t).trans (F.diffeo ⟨t, t.property.1, t.property.2.trans hST⟩)
    diffeo_eq := ?_
    initial := ?_
    smooth := ?_
    solves := ?_ }⟩⟩
  · intro t x
    change F.map t (G t x) = F.diffeo ⟨t, t.property.1, t.property.2.trans hST⟩ (Ψ t x)
    rw [F.diffeo_eq ⟨t, t.property.1, t.property.2.trans hST⟩, hGΨ]
  · intro x
    rw [hG0, F.initial]
  · exact hFs.comp (contMDiffOn_fst.prodMk hGsm) (fun p hp => ⟨hp.1, mem_univ _⟩)
  · exact (F.solves.mono (Icc_subset_Icc_right hST)).comp_mpullback hGode (uniqueDiffOn_Icc hS)
      hFs (fun t ht => F.invertible ⟨ht.1, ht.2.trans hST⟩)

end FlowFamily

variable [CompactSpace M] {d : ℕ} (e : E ≃L[ℝ] Sys.Rn d)

include e in
/-- A finite sum of chart-supported time-dependent fields has a common positive flow interval. -/
theorem exists_flow_finset {ι : Type*} (s : Finset ι) (pt : ι → M)
    (W : ι → ℝ → (x : M) → TangentSpace I x) (T : ℝ) (hT : 0 < T)
    (hW : ∀ i, JointlySmoothField (W i) (Icc 0 T))
    (K : ι → Set M) (hK : ∀ i, IsCompact (K i))
    (hKs : ∀ i, K i ⊆ (chartAt H (pt i)).source)
    (hsupp : ∀ i t, t ∈ Icc 0 T → Function.support (W i t) ⊆ K i) :
    ∃ S : ℝ, 0 < S ∧ S ≤ T ∧
      Nonempty (FlowFamily (fun t x => ∑ i ∈ s, W i t x) S) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    exact ⟨T, hT, le_rfl, by simpa using (show Nonempty (FlowFamily (I := I) (M := M) (fun _ _ => 0) T) from ⟨FlowFamily.zero T⟩)⟩
  | @insert i s hi ih =>
    obtain ⟨S, hS, hST, ⟨F⟩⟩ := ih
    have hWi : JointlySmoothField (W i) (Icc 0 S) :=
      (hW i).mono (prod_mono (Icc_subset_Icc_right hST) subset_rfl)
    obtain ⟨R, hR, hRS, hflow⟩ := F.add_chartSupported e hS (W i) hWi (pt i) (K i) (hK i) (hKs i)
      (fun t ht => hsupp i t ⟨ht.1, ht.2.trans hST⟩)
    refine ⟨R, hR, hRS.trans hST, ?_⟩
    have heq : (fun t x => (∑ j ∈ s, W j t x) + W i t x) =
        (fun t x => ∑ j ∈ insert i s, W j t x) := by
      funext t x
      rw [Finset.sum_insert hi, add_comm]
    rw [heq] at hflow
    exact hflow

/-- Every jointly smooth time-dependent field on a compact manifold has a short-time
jointly smooth flow of diffeomorphisms, including the initial endpoint. -/
theorem exists_compactManifold_flow (T : ℝ) (hT : 0 < T)
    (W : ℝ → (x : M) → TangentSpace I x) (hW : JointlySmoothField W (Icc 0 T)) :
    ∃ S : ℝ, 0 < S ∧ S ≤ T ∧ Nonempty (FlowFamily W S) := by
  classical
  let e : E ≃L[ℝ] Sys.Rn (Module.finrank ℝ E) :=
    ContinuousLinearEquiv.ofFinrankEq (by simp [Sys.Rn])
  obtain ⟨A, pt, hch, _, hσ⟩ := SystemGeometry.exists_system_atlas (I := I) (M := M) e
  let : Fintype A.ι := A.instFintype
  let Wi : A.ι → ℝ → (x : M) → TangentSpace I x := fun i t x => (A.σ i x ^ 2) • W t x
  have hWi (i : A.ι) : JointlySmoothField (Wi i) (Icc 0 T) := by
    intro p hp
    exact contMDiffWithinAt_smul_totalSpace
      (((hσ i).pow 2).comp contMDiff_snd).contMDiffAt.contMDiffWithinAt (hW p hp)
  have hKs (i : A.ι) : tsupport (A.σ i) ⊆ (chartAt H (pt i)).source := by
    simpa only [hch i, SystemGeometry.euclideanChart_source] using A.σ_supp i
  have hsupp (i : A.ι) (t : ℝ) (_ht : t ∈ Icc 0 T) :
      Function.support (Wi i t) ⊆ tsupport (A.σ i) := by
    intro x hx
    by_contra hx'
    apply Function.mem_support.mp hx
    change (A.σ i x ^ 2) • W t x = 0
    rw [image_eq_zero_of_notMem_tsupport hx', zero_pow (by decide)]
    exact zero_smul ℝ _
  obtain ⟨S, hS, hST, hflow⟩ := exists_flow_finset e Finset.univ pt Wi T hT hWi
    (fun i => tsupport (A.σ i)) (fun i => (isClosed_tsupport (A.σ i)).isCompact) hKs hsupp
  refine ⟨S, hS, hST, ?_⟩
  have heq : (fun t x => ∑ i ∈ (Finset.univ : Finset A.ι), Wi i t x) = W := by
    funext t x
    change (∑ i : A.ι, (A.σ i x ^ 2) • W t x) = W t x
    rw [← Finset.sum_smul, A.σ_sum, one_smul]
  rw [heq] at hflow
  exact hflow

end ChartFlow
end Submission.Obl.SphereFlow__Ricci__short_time_classical_flow
