import Mathlib

noncomputable section

section
section
namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.SmoothDisk.Source.Obl.hs_neat_double_immersion_normal_position
open Set Function Filter
open scoped Topology ContDiff
section Linear
variable {A X F V : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup V] [NormedSpace ℝ V]

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_double_immersion_normal_position.surjective_right_of_kernel_projection, obligation o332, Submission/Obl/hs_neat_double_immersion_normal_position/ZeroProjection.lean:17-32, lib 73afa41051ce.
/-- If the kernel of a surjection projects onto the parameter directions, its
restriction to the other directions is surjective. -/
theorem surjective_right_of_kernel_projection (L : (A × X) →L[ℝ] F)
    (T : V →L[ℝ] A × X) (hL : Surjective L) (hLT : L.comp T = 0)
    (hp : Surjective ((ContinuousLinearMap.fst ℝ A X).comp T)) :
    Surjective (L.comp (ContinuousLinearMap.inr ℝ A X)) := by
  intro y
  obtain ⟨⟨a, x⟩, hax⟩ := hL y
  obtain ⟨v, hv⟩ := hp a
  have hva : (T v).1 = a := hv
  have hTv : L (T v) = 0 := congrArg (fun R : V →L[ℝ] F => R v) hLT
  refine ⟨x - (T v).2, ?_⟩
  change L (0, x - (T v).2) = y
  have heq : ((0 : A), x - (T v).2) = (a, x) - T v := by
    ext <;> simp [hva]
  rw [heq, map_sub, hax, hTv, sub_zero]

end Linear
end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.SmoothDisk.Source.Obl.hs_neat_double_immersion_normal_position
end
end

section
section
namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.SmoothDisk.Source.Obl.hs_neat_double_immersion_normal_position
open Set Function Filter
open scoped Topology ContDiff
section ZeroChart
variable {A X F K : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup K] [NormedSpace ℝ K]

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_double_immersion_normal_position.zeroParam, obligation o332, Submission/Obl/hs_neat_double_immersion_normal_position/ZeroProjection.lean:43-45, lib 73afa41051ce.
/-- Redundantly parametrize a chart's zero section by the full source vector space. -/
def zeroParam (p : (A × X) →L[ℝ] K)
    (e : OpenPartialHomeomorph (A × X) (K × F)) (v : A × X) : A × X := e.symm (p v, 0)

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_double_immersion_normal_position.zeroProjection, obligation o332, Submission/Obl/hs_neat_double_immersion_normal_position/ZeroProjection.lean:47-49, lib 73afa41051ce.
/-- Its projection to the parameter space. -/
def zeroProjection (p : (A × X) →L[ℝ] K)
    (e : OpenPartialHomeomorph (A × X) (K × F)) (v : A × X) : A := (zeroParam p e v).1

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_double_immersion_normal_position.contDiffAt_zeroParam, obligation o332, Submission/Obl/hs_neat_double_immersion_normal_position/ZeroProjection.lean:51-56, lib 73afa41051ce.
lemma contDiffAt_zeroParam {p : (A × X) →L[ℝ] K}
    {e : OpenPartialHomeomorph (A × X) (K × F)}
    (he : ContDiffOn ℝ ∞ e.symm e.target) {v : A × X} (hv : (p v, 0) ∈ e.target) :
    ContDiffAt ℝ ∞ (zeroParam p e) v :=
  (he.contDiffAt (e.open_target.mem_nhds hv)).comp v
    (p.contDiff.contDiffAt.prodMk contDiffAt_const)

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_double_immersion_normal_position.contDiffAt_zeroProjection, obligation o332, Submission/Obl/hs_neat_double_immersion_normal_position/ZeroProjection.lean:58-61, lib 73afa41051ce.
lemma contDiffAt_zeroProjection {p : (A × X) →L[ℝ] K}
    {e : OpenPartialHomeomorph (A × X) (K × F)}
    (he : ContDiffOn ℝ ∞ e.symm e.target) {v : A × X} (hv : (p v, 0) ∈ e.target) :
    ContDiffAt ℝ ∞ (zeroProjection p e) v := (contDiffAt_zeroParam he hv).fst

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_double_immersion_normal_position.zeroProjection_not_surjective, obligation o332, Submission/Obl/hs_neat_double_immersion_normal_position/ZeroProjection.lean:63-111, lib 73afa41051ce.
/-- A nonregular spatial fiber is a critical value of the zero-set projection. -/
theorem zeroProjection_not_surjective {f : (A × X) → F} {W : Set (A × X)}
    (hW : IsOpen W) (hf : ContDiffOn ℝ ∞ f W)
    {a₀ x : A × X} {p : (A × X) →L[ℝ] K}
    {e : OpenPartialHomeomorph (A × X) (K × F)} (hsource : e.source ⊆ W)
    (hformula : ∀ y, e y = (p y - p a₀, f y))
    (hei : ContDiffOn ℝ ∞ e.symm e.target)
    (hx : x ∈ e.source) (hfzero : f x = 0)
    (hsub : Surjective (fderiv ℝ f x))
    (hbad : ¬ Surjective (fderiv ℝ (fun u : X => f (x.1, u)) x.2)) :
    ¬ Surjective (fderiv ℝ (zeroProjection p e) (x - a₀)) := by
  let v := x - a₀
  have heval : e x = (p v, 0) := by rw [hformula, map_sub, hfzero]
  have hvt : (p v, 0) ∈ e.target := heval ▸ e.map_source hx
  have hσ : zeroParam p e v = x := by
    change e.symm (p v, 0) = x
    rw [← heval]
    exact e.left_inv hx
  have hσc := contDiffAt_zeroParam hei hvt
  let T := fderiv ℝ (zeroParam p e) v
  have hσd : HasFDerivAt (zeroParam p e) T v :=
    (hσc.differentiableAt (by simp)).hasFDerivAt
  have hfd : HasFDerivAt f (fderiv ℝ f x) x :=
    ((hf x (hsource hx)).differentiableWithinAt (by simp)).differentiableAt
      (hW.mem_nhds (hsource hx)) |>.hasFDerivAt
  have hfdσ : HasFDerivAt f (fderiv ℝ f x) (zeroParam p e v) := hσ.symm ▸ hfd
  have hcomp := hfdσ.comp v hσd
  have hzero : (f ∘ zeroParam p e) =ᶠ[𝓝 v] fun _ => 0 := by
    have hc : Continuous (fun v : A × X => (p v, (0 : F))) := p.continuous.prodMk continuous_const
    filter_upwards [hc.continuousAt.preimage_mem_nhds (e.open_target.mem_nhds hvt)] with w hw
    have hright := e.right_inv hw
    have hsnd := congrArg Prod.snd hright
    rw [hformula] at hsnd
    exact hsnd
  have hLT : (fderiv ℝ f x).comp T = 0 :=
    (hcomp.congr_of_eventuallyEq hzero.symm).unique (hasFDerivAt_const (0 : F) v)
  have hproj : fderiv ℝ (zeroProjection p e) v = (ContinuousLinearMap.fst ℝ A X).comp T :=
    (hasFDerivAt_fst.comp v hσd).fderiv
  intro hsurj
  have hright := surjective_right_of_kernel_projection (fderiv ℝ f x) T hsub hLT
    (by rwa [← hproj])
  have hin : HasFDerivAt (fun u : X => (x.1, u)) (ContinuousLinearMap.inr ℝ A X) x.2 := by
    convert (hasFDerivAt_const x.1 x.2).prodMk (hasFDerivAt_id (𝕜 := ℝ) x.2) using 1
    · rfl
    · rfl
  have hpartial : fderiv ℝ (fun u : X => f (x.1, u)) x.2 =
      (fderiv ℝ f x).comp (ContinuousLinearMap.inr ℝ A X) :=
    (hfd.comp x.2 hin).fderiv
  exact hbad (hpartial ▸ hright)

end ZeroChart
end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.SmoothDisk.Source.Obl.hs_neat_double_immersion_normal_position
end
end

end
