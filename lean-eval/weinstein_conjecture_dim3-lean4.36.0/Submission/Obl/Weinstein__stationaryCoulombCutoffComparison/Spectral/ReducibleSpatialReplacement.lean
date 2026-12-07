-- Adapted from this LOT tree, o060/x0158 at 0829e7d, ReducibleSpatialReplacement.lean.
import Submission.Obl.Weinstein__stationaryCoulombCutoffComparison.Spectral.ReducibleGaugeIndex
import Submission.Obl.Weinstein__stationaryCoulombCutoffComparison.Spectral.TrialGaugeProjection

/-! # Replacing the spatial block of a reducible cutoff Hessian -/

noncomputable section
namespace Submission.Obl.Weinstein__stationaryCoulombCutoffComparison.Spectral.MorseIndex

open Module Filter GaugeInertia
open scoped Topology RealInnerProductSpace
open scoped Submission.Obl.Weinstein__stationaryCoulombCutoffComparison.Spectral.MorseIndex

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  (D : Reference V) (S B : End ℝ V) (hs : S.IsSymmetric) (hb : B.IsSymmetric)
  (idem : ∀ v, S (S v) = S v) (same : ∀ f, S f = f → B f = D.op f)
  (sq : ∀ f, B (B (S f)) = S (B (B (S f))))

include hs hb idem same sq in
theorem reducible_preserves_spatial (n : ℕ) (inv : ∀ x ∈ space D n, S x ∈ space D n)
    {v : V} (hv : v ∈ spatialSpace D S n) :
    (space D n).starProjection (B v) ∈ spatialSpace D S n := by
  obtain ⟨_,sv,dv⟩ := (mem_spatialSpace D S n v).mp hv
  apply proj_spatial D S n inv hs
  · apply ext_inner_right ℝ
    intro y
    rw [hs,hb,same _ (idem y),← D.symmetric,← hs,dv]
  · apply ext_inner_right ℝ
    intro y
    calc
      ⟪S (D.op (B v)),y⟫ = ⟪v,B (B (S y))⟫ := by rw [hs,D.symmetric,hb,same (S y) (idem y)]
      _ = ⟪v,S (B (B (S y)))⟫ := congrArg (fun x => ⟪v,x⟫) (sq y)
      _ = ⟪(0:V),y⟫ := by rw [← hs,sv,inner_zero_left,inner_zero_left]

/-- Change the quadratic form on the chosen spatial subspace, keeping the
two scalar column identities used in the reducible index formula. -/
def replaceSpatial (C : Submodule ℝ V) [FiniteDimensional ℝ C] (B J : End ℝ V) : End ℝ V :=
  B + C.starProjection.toLinearMap.comp ((J-B).comp C.starProjection.toLinearMap)

theorem replaceSpatial_symmetric (C : Submodule ℝ V) [FiniteDimensional ℝ C] {B J : End ℝ V}
    (hb : B.IsSymmetric) (hj : J.IsSymmetric) : (replaceSpatial C B J).IsSymmetric := by
  apply hb.add
  intro v w
  change ⟪C.starProjection ((J-B) (C.starProjection v)),w⟫ =
    ⟪v,C.starProjection ((J-B) (C.starProjection w))⟫
  rw [C.inner_starProjection_left_eq_right,(hj.sub hb),← C.inner_starProjection_left_eq_right]

theorem compression_replaceSpatial (C : Submodule ℝ V) [FiniteDimensional ℝ C] (B J : End ℝ V) :
    compression (replaceSpatial C B J) C = compression J C := by
  ext1 v
  apply Subtype.ext
  change C.starProjection (B v + C.starProjection (J (C.starProjection (v:V)) -
    B (C.starProjection (v:V)))) = C.starProjection (J v)
  rw [Submodule.starProjection_eq_self_iff.mpr v.property,map_add,
    Submodule.starProjection_eq_self_iff.mpr (C.starProjection_apply_mem _),map_sub]
  abel

include hs in
private theorem spatial_annihilates (n : ℕ) (f : V) :
    let C := spatialSpace D S n
    C.starProjection (S f) = 0 ∧ C.starProjection (D.op (S f)) = 0 := by
  dsimp only
  constructor <;> apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero (Submodule.zero_mem _)
  · intro w hw
    rw [sub_zero,hs,((mem_spatialSpace D S n w).mp hw).2.1,inner_zero_right]
  · intro w hw
    rw [sub_zero,D.symmetric,hs,((mem_spatialSpace D S n w).mp hw).2.2,inner_zero_right]

include hs hb idem same sq in
theorem reducible_replacement_count (refGauge : ∀ v, S (D.op (S v)) = 0) (n : ℕ)
    (inv : ∀ v ∈ space D n, S v ∈ space D n) (J : End ℝ V) (hj : J.IsSymmetric) :
    let C := spatialSpace D S n
    below (compress D n (replaceSpatial C B J)) 0 =
      below (compression J C) 0 + (finrank ℝ (D.op.comp (scalarSpace D S n).subtype).range : ℤ) := by
  let C := spatialSpace D S n
  let L := replaceSpatial C B J
  have fixed (v : V) (hv : C.starProjection v = 0) : L v = B v := by
    change B v+C.starProjection ((J-B) (C.starProjection v)) = B v
    rw [hv,map_zero,map_zero,add_zero]
  have cols (f : V) (hf : S f = f) : L f = D.op f := by
    apply (fixed _ _).trans (same _ hf)
    exact hf ▸ (spatial_annihilates D S hs n f).1
  have square (f : V) : L (L (S f)) = S (L (L (S f))) := by
    rw [cols _ (idem f),fixed _ (spatial_annihilates D S hs n f).2,← same _ (idem f)]
    exact sq f
  have count := reducible_index_range D S L (replaceSpatial_symmetric C hb hj) hs idem refGauge n inv cols square
  dsimp only
  rw [count,compression_replaceSpatial]

include hs hb idem same sq in
/-- A reducible center leaves the spatial window invariant. Consequently a
relative perturbation on that window extends with at most twice its size
in the full compressed graph norm, independently of the raw connection. -/
theorem replaceSpatial_graph {M : ℝ} (hM : 0 ≤ M) (bound : ∀ v, ‖B v-D.op v‖ ≤ M*‖v‖)
    (inv : ∀ n v, v ∈ space D n → S v ∈ space D n) :
    ∀ᶠ n : ℕ in atTop, ∀ (J : End ℝ V) {e : ℝ}, 0 ≤ e →
      (∀ v, ‖J v-B v‖ ≤ e*(‖v‖+‖B v‖)) → ∀ v : space D n,
      ‖compress D n (replaceSpatial (spatialSpace D S n) B J) v-compress D n B v‖ ≤
        (2*e)*(‖v‖+‖compress D n B v‖) := by
  filter_upwards [comparable_graph_norms D B hM bound] with n estimate J e he close v
  let W := space D n
  let C := spatialSpace D S n
  let P := C.starProjection
  let A : End ℝ V := W.starProjection.toLinearMap.comp (B.comp W.starProjection.toLinearMap)
  have kw : C ≤ W := inf_le_left
  have sym : A.IsSymmetric := by
    intro x y
    change ⟪W.starProjection (B (W.starProjection x)),y⟫ = ⟪x,W.starProjection (B (W.starProjection y))⟫
    rw [W.inner_starProjection_left_eq_right,hb,← W.inner_starProjection_left_eq_right]
  have invariant (x : V) (hx : x ∈ C) : A x ∈ C := by
    change W.starProjection (B (W.starProjection x)) ∈ C
    rw [Submodule.starProjection_eq_self_iff.mpr (kw hx)]
    exact reducible_preserves_spatial D S B hs hb idem same sq n (inv n) hx
  have comm : P (A v) = A (P v) := by
    apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero (invariant _ (C.starProjection_apply_mem _))
    intro w hw
    rw [← map_sub,sym]
    exact C.starProjection_inner_eq_zero _ _ (invariant _ hw)
  have peel (w : W) : A w = W.starProjection (B w) := by
    change W.starProjection (B (W.starProjection (w:V))) = _
    rw [Submodule.starProjection_eq_self_iff.mpr w.property]
  let p : W := ⟨P v,kw (C.starProjection_apply_mem _)⟩
  have small : ‖compress D n B p‖ ≤ ‖compress D n B v‖ := by
    change ‖W.starProjection (B p)‖ ≤ ‖W.starProjection (B v)‖
    rw [← peel p,← peel v]
    change ‖A (P v)‖ ≤ ‖A v‖
    rw [← comm]
    exact C.norm_starProjection_apply_le _
  have graph := (estimate p).trans (mul_le_mul_of_nonneg_left
    (add_le_add (C.norm_starProjection_apply_le (v:V)) small) (by norm_num : (0:ℝ) ≤ 2))
  change ‖W.starProjection (B v+P (J (P v)-B (P v))) - W.starProjection (B v)‖ ≤ _
  rw [map_add,add_sub_cancel_left]
  calc
    _ ≤ ‖P (J (P v)-B (P v))‖ := W.norm_starProjection_apply_le _
    _ ≤ ‖J (P v)-B (P v)‖ := C.norm_starProjection_apply_le _
    _ ≤ e*(‖P v‖+‖B (P v)‖) := close _
    _ ≤ e*(2*(‖v‖+‖compress D n B v‖)) := mul_le_mul_of_nonneg_left graph he
    _ = _ := by ring

end Submission.Obl.Weinstein__stationaryCoulombCutoffComparison.Spectral.MorseIndex
