import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.OfCompLeft
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ApproximatesLinearOn
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.TangentCone.Prod

open scoped ContDiff Topology NNReal
open Set Filter ContinuousLinearMap

namespace Submission.Lib.SmoothPerturbations

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- On sets with unique derivatives, a continuous right inverse to a smooth map
with invertible derivative is smooth. Both sets may have boundary. -/
theorem contDiffOn_rightInverse {s : Set E} {t : Set F} (hs : UniqueDiffOn ℝ s)
    (ht : UniqueDiffOn ℝ t) {f : E → F} {g : F → E}
    (hf : ContDiffOn ℝ ∞ f s) (hg : ContinuousOn g t) (hm : MapsTo g t s)
    (hinv : ∀ y ∈ t, f (g y) = y)
    (hd : ∀ x ∈ s, (fderivWithin ℝ f s x).IsInvertible) :
    ContDiffOn ℝ ∞ g t := by
  let D := fderivWithin ℝ f s
  have hD : ContDiffOn ℝ ∞ D s := ((contDiffOn_infty_iff_fderivWithin hs).mp hf).2
  have hder (y : F) (hy : y ∈ t) :
      HasFDerivWithinAt g (inverse (D (g y))) t y := by
    obtain ⟨A, hA⟩ := hd _ (hm hy)
    have ha : HasFDerivWithinAt f (A : E →L[ℝ] F) s (g y) := by
      rw [hA]
      exact (hf.differentiableOn (by simp) _ (hm hy)).hasFDerivWithinAt
    have h := HasFDerivWithinAt.of_local_left_inverse ((hg y hy).tendsto_nhdsWithin hm) ha hy
      (eventually_mem_nhdsWithin.mono (fun z hz ↦ hinv z hz))
    simpa only [D, ← hA, ContinuousLinearMap.inverse_equiv] using h
  apply contDiffOn_infty.mpr
  intro n
  induction n with
  | zero => simpa using hg
  | succ n ih =>
    rw [Nat.cast_succ, contDiffOn_succ_iff_hasFDerivWithinAt_of_uniqueDiffOn ht]
    refine ⟨by simp, inverse ∘ D ∘ g, ?_, hder⟩
    intro y hy
    apply ContDiffAt.comp_contDiffWithinAt (g := inverse) (f := D ∘ g) y
      (hd _ (hm hy)).contDiffAt_map_inverse
    exact
      (hD.of_le (by simp)).comp ih hm y hy

section Families

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [CompleteSpace P]
  [Nontrivial E]

/-- On a convex parameter set a smooth displacement with small derivative
defines a family of permutations with jointly smooth inverse. -/
theorem exists_smoothPerturbation {s : Set P} (hs : Convex ℝ s) (hu : UniqueDiffOn ℝ s)
    (u : P × E → E) (hf : ContDiffOn ℝ ∞ u (s ×ˢ univ))
    (hsmall : ∀ z ∈ s ×ˢ (univ : Set E), ‖fderivWithin ℝ u (s ×ˢ univ) z‖ ≤ 1/2) :
    ∃ e : P → Equiv.Perm E, (∀ b ∈ s, ∀ v, e b v = v + u (b, v)) ∧
      ContDiffOn ℝ ∞ (fun z : P × E ↦ (e z.1).symm z.2) (s ×ˢ univ) := by
  classical
  let T := s ×ˢ (univ : Set E)
  let i := ContinuousLinearMap.inr ℝ P E
  let Φ (z : P × E) := z + i (u z)
  have hT : UniqueDiffOn ℝ T := hu.prod uniqueDiffOn_univ
  have hLip : LipschitzOnWith (1/2) u T :=
    (hs.prod convex_univ).lipschitzOnWith_of_nnNorm_fderivWithin_le (hf.differentiableOn (by simp))
      (fun z hz ↦ (show ((‖fderivWithin ℝ u T z‖₊ : ℝ≥0) : ℝ) ≤ ((1/2 : ℝ≥0) : ℝ) by
        simpa using hsmall z hz))
  have happ (b : P) (hb : b ∈ s) : ApproximatesLinearOn (fun v ↦ v + u (b, v))
      ((ContinuousLinearEquiv.refl ℝ E) : E →L[ℝ] E) univ (1/2) := by
    intro v _ w _
    have h := (lipschitzOnWith_iff_norm_sub_le.mp hLip)
      (show (b, v) ∈ T from ⟨hb, trivial⟩) (show (b, w) ∈ T from ⟨hb, trivial⟩)
    change ‖(v + u (b,v)) - (w + u (b,w)) - (v - w)‖ ≤ _
    convert h using 1
    · congr 1
      abel
    · simp
  have hc : (1/2 : ℝ≥0) < ‖((ContinuousLinearEquiv.refl ℝ E).symm : E →L[ℝ] E)‖₊⁻¹ := by
    change (1/2 : ℝ≥0) < ‖ContinuousLinearMap.id ℝ E‖₊⁻¹
    norm_num
  let e (b : P) : Equiv.Perm E :=
    if hb : b ∈ s then ((happ b hb).toHomeomorph _ (.inr hc)).toEquiv else Equiv.refl E
  have he (b : P) (hb : b ∈ s) (v : E) : e b v = v + u (b, v) := by
    unfold e
    rw [dite_eq_left hb]
    rfl
  let g (z : P × E) : P × E := (z.1, (e z.1).symm z.2)
  have hgT : MapsTo g T T := fun _ h ↦ ⟨h.1, trivial⟩
  have hinv (z : P × E) (hz : z ∈ T) : Φ (g z) = z := by
    ext1
    · exact add_zero _
    · change (e z.1).symm z.2 + u (z.1, (e z.1).symm z.2) = z.2
      rw [← he _ hz.1, Equiv.apply_symm_apply]
  have hΦ : ContDiffOn ℝ ∞ Φ T := contDiffOn_id.add (i.contDiff.contDiffOn.comp hf (mapsTo_univ _ _))
  have hA : ApproximatesLinearOn Φ ((ContinuousLinearEquiv.refl ℝ (P × E)) : _ →L[ℝ] _) T (1/2) := by
    intro x hx y hy
    change ‖(x + i (u x)) - (y + i (u y)) - (x - y)‖ ≤ _
    have heq : (x + i (u x)) - (y + i (u y)) - (x - y) = i (u x - u y) := by
      rw [map_sub]; abel
    rw [heq]
    simpa [i] using lipschitzOnWith_iff_norm_sub_le.mp hLip hx hy
  have hc' : (1/2 : ℝ≥0) < ‖((ContinuousLinearEquiv.refl ℝ (P × E)).symm : (P × E) →L[ℝ] (P × E))‖₊⁻¹ := by
    change (1/2 : ℝ≥0) < ‖ContinuousLinearMap.id ℝ (P × E)‖₊⁻¹
    norm_num
  have hAnti := hA.antilipschitzWith (.inr hc')
  have hg : ContinuousOn g T := by
    apply LipschitzOnWith.continuousOn
    intro x hx y hy
    have h := hAnti (⟨g x, hgT hx⟩ : T) ⟨g y, hgT hy⟩
    change edist (g x) (g y) ≤ _ * edist (Φ (g x)) (Φ (g y)) at h
    rwa [hinv x hx, hinv y hy] at h
  have hinvert (z : P × E) (hz : z ∈ T) : (fderivWithin ℝ Φ T z).IsInvertible := by
    let D := fderivWithin ℝ u T z
    have hD := (hf.differentiableOn (by simp) z hz).hasFDerivWithinAt
    have hF := (hasFDerivWithinAt_id z T).add (i.hasFDerivAt.comp_hasFDerivWithinAt z hD)
    have hbound : ‖i.comp D‖ < 1 := calc
      _ ≤ ‖i‖ * ‖D‖ := i.opNorm_comp_le D
      _ ≤ 1 * (1/2 : ℝ) := mul_le_mul (norm_inr_le_one ..) (hsmall z hz) (norm_nonneg _) zero_le_one
      _ < 1 := by norm_num
    have hunit : IsUnit (1 + i.comp D) := by
      simpa using isUnit_one_sub_of_norm_lt_one (x := -(i.comp D)) (by simpa using hbound)
    obtain ⟨U, hU⟩ := hunit
    refine ⟨ContinuousLinearEquiv.ofUnit U, ?_⟩
    erw [hF.fderivWithin (hT z hz)]
    exact hU
  exact ⟨e, he, contDiffOn_snd.comp
    (contDiffOn_rightInverse hT hT hΦ hg hgT hinv hinvert) (mapsTo_univ _ _)⟩

end Families

end Submission.Lib.SmoothPerturbations
