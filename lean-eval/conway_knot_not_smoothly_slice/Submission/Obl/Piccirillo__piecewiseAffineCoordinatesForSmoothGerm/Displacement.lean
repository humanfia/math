import Mathlib
import ChallengeDeps

namespace Submission.Obl.Piccirillo__piecewiseAffineCoordinatesForSmoothGerm

open Set Filter Metric LeanEval.KnotTheory Function
open scoped ContDiff Topology NNReal

noncomputable section

private abbrev GraphError := R3 × (R3 →L[ℝ] R3)

private def graphSlope (B : R3 →L[ℝ] R3) : R3 →L[ℝ] R3 × R3 :=
  (ContinuousLinearMap.id ℝ R3).prod B

private theorem continuous_graphSlope : Continuous graphSlope := by
  let e : (R3 →L[ℝ] R3) × (R3 →L[ℝ] R3) ≃ₗᵢ[ℝ] R3 →L[ℝ] R3 × R3 :=
    ContinuousLinearMap.prodₗᵢ ℝ
  exact e.continuous.comp (continuous_const.prodMk continuous_id)

private theorem horizontal_derivative {Φ : R3 × R3 → R3} (smooth : ContDiff ℝ ∞ Φ)
    (hz : ∀ x, Φ (x,0) = 0) (x : R3) : (fderiv ℝ Φ (x,0)).comp (graphSlope 0) = 0 := by
  have hp : HasFDerivAt (fun y : R3 => (y,(0 : R3))) (graphSlope 0) x :=
    (hasFDerivAt_id x (𝕜 := ℝ)).prodMk (hasFDerivAt_const (0 : R3) x)
  have hd : HasFDerivAt (fun y : R3 => Φ (y,0)) ((fderiv ℝ Φ (x,0)).comp (graphSlope 0)) x :=
    (smooth.differentiable (by simp) (x,0)).hasFDerivAt.comp x hp
  rw [show (fun y : R3 => Φ (y,0)) = fun _ => (0 : R3) from funext hz] at hd
  exact hd.unique (hasFDerivAt_const 0 x)

private theorem neighborhood_of_zero_graph {K : Set R3} (hc : IsCompact K)
    {V : Set (R3 × GraphError)} (ho : IsOpen V) (hin : ∀ x ∈ K, (x,0) ∈ V) :
    ∃ δ > 0, ∀ x ∈ K, ∀ a : GraphError, ‖a‖ < δ → (x,a) ∈ V := by
  have sub : K ×ˢ ({0} : Set GraphError) ⊆ V := by
    rintro ⟨x,j⟩ ⟨hx,hj⟩
    have h : j = 0 := hj
    rw [h]
    exact hin x hx
  obtain ⟨W,N,_,hn,hW,hN,ht⟩ := generalized_tube_lemma hc isCompact_singleton ho sub
  have h0 : (0 : GraphError) ∈ N := hN (mem_singleton _)
  obtain ⟨δ,hδ,hball⟩ := Metric.mem_nhds_iff.mp (hn.mem_nhds h0)
  refine ⟨δ,hδ,fun x hx a ha => ht (Set.mk_mem_prod (hW hx) (hball ?_))⟩
  rwa [mem_ball,dist_zero_right]

/-- A smooth displacement vanishing on the zero section stays small in value
and in first derivative along all sufficiently small first-order graphs. -/
theorem graph_tolerance (Φ : R3 × R3 → R3) (smooth : ContDiff ℝ ∞ Φ)
    (zero : ∀ x, Φ (x,0) = 0) {K : Set R3} (hc : IsCompact K) {r : ℝ} (hr : 0 < r) :
    ∃ δ > 0, ∀ x ∈ K, ∀ (a : R3) (B : R3 →L[ℝ] R3), ‖a‖ < δ → ‖B‖ < δ →
      ‖Φ (x,a)‖ < r ∧
      ‖(fderiv ℝ Φ (x,a)).comp ((ContinuousLinearMap.id ℝ R3).prod B)‖ < 1/2 := by
  let base (p : R3 × GraphError) : R3 × R3 := (p.1, p.2.1)
  let slope (p : R3 × GraphError) := graphSlope p.2.2
  have cbase : Continuous base := continuous_fst.prodMk (continuous_fst.comp continuous_snd)
  have cslope : Continuous slope := continuous_graphSlope.comp (continuous_snd.comp continuous_snd)
  let J (p : R3 × GraphError) := (fderiv ℝ Φ (base p)).comp (slope p)
  have cJ : Continuous J := ((smooth.continuous_fderiv (by simp)).comp cbase).clm_comp cslope
  let V := {p : R3 × GraphError | ‖Φ (base p)‖ < r ∧ ‖J p‖ < 1/2}
  have hV : IsOpen V := (isOpen_lt (smooth.continuous.comp cbase).norm continuous_const).inter
    (isOpen_lt cJ.norm continuous_const)
  have hin (x) (_ : x ∈ K) : (x,0) ∈ V := by
    change ‖Φ (x,0)‖ < r ∧ ‖(fderiv ℝ Φ (x,0)).comp (graphSlope 0)‖ < 1/2
    rw [zero, horizontal_derivative smooth zero, norm_zero]
    exact ⟨hr,by norm_num⟩
  obtain ⟨δ,hδ,ht⟩ := neighborhood_of_zero_graph hc hV hin
  refine ⟨δ,hδ,fun x hx a B ha hB => ht x hx (a,B) ?_⟩
  exact max_lt ha hB

/-- The first derivative of a smooth formula obtained by substituting an
affine map for the approximation on one closed cell. -/
theorem affine_graph_deriv {Φ : R3 × R3 → R3} (sΦ : ContDiff ℝ ∞ Φ)
    {h : R3 → R3} (sh : ContDiff ℝ ∞ h) (A : R3 →ᵃ[ℝ] R3) (x : R3) :
    HasFDerivAt (fun y => Φ (y,A y - h y))
      ((fderiv ℝ Φ (x,A x - h x)).comp ((ContinuousLinearMap.id ℝ R3).prod
        (A.linear.toContinuousLinearMap - fderiv ℝ h x))) x := by
  let C : R3 →ᴬ[ℝ] R3 := ⟨A,A.continuous_of_finiteDimensional⟩
  exact ((sΦ.differentiable (by simp) _).hasFDerivAt.comp x
    ((hasFDerivAt_id x (𝕜 := ℝ)).prodMk (C.hasFDerivAt.sub (sh.differentiable (by simp) x).hasFDerivAt)))

/-- A displacement of Lipschitz constant at most one half yields an ambient homeomorphism. -/
theorem homeomorph_of_displacement (d : R3 → R3) (hd : LipschitzWith (1/2 : ℝ≥0) d) :
    ∃ v : R3 ≃ₜ R3, ∀ x, v x = x + d x := by
  let f (x : R3) := x + d x
  let I := ContinuousLinearEquiv.refl ℝ R3
  have close : ApproximatesLinearOn f (I : R3 →L[ℝ] R3) univ (1/2 : ℝ≥0) := by
    intro x _ y _
    change ‖(x + d x) - (y + d y) - (x-y)‖ ≤ _
    rw [show (x + d x) - (y + d y) - (x-y) = d x - d y by abel]
    simpa only [dist_eq_norm] using hd.dist_le_mul x y
  exact ⟨close.toHomeomorph f (.inr (by norm_num [I])),fun _ => rfl⟩

/-- On the open set where the derivative of a smooth displacement has norm
less than one, adding it to the identity has injective derivative. -/
theorem injective_of_small_deriv {d : R3 → R3} (hd : ContDiff ℝ ∞ d) {x : R3}
    (hx : ‖fderiv ℝ d x‖ < 1) : Injective (fderiv ℝ (fun y => y + d y) x) := by
  change Injective (fderiv ℝ (id + d) x)
  rw [((hasFDerivAt_id x (𝕜 := ℝ)).add (hd.differentiable (by simp) x).hasFDerivAt).fderiv]
  apply LinearMap.ker_eq_bot.mp
  apply LinearMap.ker_eq_bot'.mpr
  intro z hz
  change z + (fderiv ℝ d x) z = 0 at hz
  by_contra hn
  have he : (fderiv ℝ d x) z = -z := eq_neg_of_add_eq_zero_right hz
  have hb := (fderiv ℝ d x).le_opNorm z
  rw [he,norm_neg] at hb
  exact (lt_irrefl ‖z‖) (hb.trans_lt ((mul_lt_mul_of_pos_right hx (norm_pos_iff.mpr hn)).trans_eq (one_mul _)))

end

end Submission.Obl.Piccirillo__piecewiseAffineCoordinatesForSmoothGerm
