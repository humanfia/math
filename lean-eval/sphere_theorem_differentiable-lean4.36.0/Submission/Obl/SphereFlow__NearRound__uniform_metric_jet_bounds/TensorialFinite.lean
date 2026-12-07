/- Adapted from the same proof tree, o084/x0245 at f32046e90a3ff8a7d45f4e1f0b86209debe219ba. -/
import Submission.Obl.SphereFlow__NearRound__uniform_metric_jet_bounds.TensorNormGeometry

/-! Multilinear tensors constructed from operations tensorial in finitely many sections. -/

open Bundle FiberBundle Set Filter Function
open scoped Manifold ContDiff Topology

namespace Submission.Obl.SphereFlow__NearRound__uniform_metric_jet_bounds

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [ModelWithCorners.Boundaryless I]
  {ι : Type*} [Fintype ι]

/-- Tensoriality in every argument, with all remaining sections differentiable. -/
def TensorialFamilyAt (Φ : (ι → (y : M) → TangentSpace I y) → ℝ) (x : M) : Prop := by
  classical
  exact ∀ [DecidableEq ι] (Y : ι → (y : M) → TangentSpace I y),
    (∀ i, MDifferentiableAt I I.tangent (fun y => TotalSpace.mk' E y (Y i y)) x) →
    ∀ i, TensorialAt I E (fun Z => Φ (Function.update Y i Z)) x

lemma tensorialFamily_pointwise
    {Φ : (ι → (y : M) → TangentSpace I y) → ℝ} {x : M}
    (hΦ : TensorialFamilyAt (I := I) Φ x)
    {Y Z : ι → (y : M) → TangentSpace I y}
    (hY : ∀ i, MDifferentiableAt I I.tangent (fun y => TotalSpace.mk' E y (Y i y)) x)
    (hZ : ∀ i, MDifferentiableAt I I.tangent (fun y => TotalSpace.mk' E y (Z i y)) x)
    (hYZ : ∀ i, Y i x = Z i x) : Φ Y = Φ Z := by
  classical
  have hs : ∀ s : Finset ι, Φ (fun i => if i ∈ s then Z i else Y i) = Φ Y := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
      let W := fun j => if j ∈ s then Z j else Y j
      have hW (j : ι) : MDifferentiableAt I I.tangent (fun y => TotalSpace.mk' E y (W j y)) x := by
        by_cases hj : j ∈ s
        · simpa only [W, if_pos hj] using hZ j
        · simpa only [W, if_neg hj] using hY j
      have he : (fun j => if j ∈ insert i s then Z j else Y j) = update W i (Z i) := by
        funext j
        by_cases hji : j = i
        · subst j; simp
        · simp [W, hji]
      rw [he]
      have hpoint := (hΦ W hW i).pointwise (hZ i) (hW i)
        (by simpa only [W, if_neg hi] using (hYZ i).symm)
      rw [update_eq_self] at hpoint
      exact hpoint.trans ih
  have hh := hs Finset.univ
  simpa only [Finset.mem_univ, ite_true] using hh.symm

lemma extendFamily_update (x : M) [DecidableEq ι] (v : ι → TangentSpace I x) (i : ι)
    (w : TangentSpace I x) :
    (fun j => FiberBundle.extend E (update v i w j)) =
      update (fun j => FiberBundle.extend E (v j)) i (FiberBundle.extend E w) := by
  funext j
  by_cases hji : j = i
  · subst j; simp
  · simp [hji]

/-- A finite tensorial operation on sections defines a multilinear form on one fibre. -/
noncomputable def tensorialMultilinearMap
    (Φ : (ι → (y : M) → TangentSpace I y) → ℝ) (x : M)
    (hΦ : TensorialFamilyAt (I := I) Φ x) :
    MultilinearMap (RingHom.id ℝ) (fun _ : ι => TangentSpace I x) ℝ := by
  classical
  exact {
    toFun := fun v => Φ (fun i => FiberBundle.extend E (v i))
    map_update_add' := by
      intro _ v i a b
      rw [extendFamily_update, extendFamily_update, extendFamily_update]
      have h := hΦ (fun j => FiberBundle.extend E (v j)) (fun _ => mdifferentiableAt_extend ..) i
      simpa only [TensorialAt.mkHom_apply_eq_extend] using (TensorialAt.mkHom _ x h).map_add a b
    map_update_smul' := by
      intro _ v i r a
      rw [extendFamily_update, extendFamily_update]
      have h := hΦ (fun j => FiberBundle.extend E (v j)) (fun _ => mdifferentiableAt_extend ..) i
      simpa only [TensorialAt.mkHom_apply_eq_extend, RingHom.id_apply] using
        (TensorialAt.mkHom _ x h).map_smul r a }

lemma tensorialMultilinearMap_apply
    (Φ : (ι → (y : M) → TangentSpace I y) → ℝ) (x : M)
    (hΦ : TensorialFamilyAt (I := I) Φ x) (Y : ι → (y : M) → TangentSpace I y)
    (hY : ∀ i, MDifferentiableAt I I.tangent (fun y => TotalSpace.mk' E y (Y i y)) x) :
    tensorialMultilinearMap Φ x hΦ (fun i => Y i x) = Φ Y :=
  tensorialFamily_pointwise hΦ (fun _ => mdifferentiableAt_extend ..) hY (fun _ => by simp)

end Submission.Obl.SphereFlow__NearRound__uniform_metric_jet_bounds
