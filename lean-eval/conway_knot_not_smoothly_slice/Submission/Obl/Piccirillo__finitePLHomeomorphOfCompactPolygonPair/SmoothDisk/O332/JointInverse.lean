import Mathlib
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.SmoothDisk.O332.AmbientFamily
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.SmoothDisk.O332.Basic
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.SmoothDisk.O332.ParametricInverse
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.SmoothDisk.O332.SmoothFamilyCoordinates

noncomputable section

section
section
namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.SmoothDisk.Source.Obl.hs_neat_double_immersion_normal_position
open Set Filter
open scoped Topology ContDiff
variable {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A] {Y : Type*} [TopologicalSpace Y] {q : Y → E} {ρ : E → ℝ}

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_double_immersion_normal_position.JointInverse, obligation o332, Submission/Obl/hs_neat_double_immersion_normal_position/JointInverse.lean:15-26, lib 73afa41051ce.
structure JointInverse (H : AmbientFamily A q ρ) (O : Set Y) (y₀ : Y) where
  e : OpenPartialHomeomorph (A × E) (A × E)
  N : Set Y
  open_N : IsOpen N
  mem_N : y₀ ∈ N
  mem_target : (0, q y₀) ∈ e.target
  smooth_symm : ContDiffOn ℝ ∞ e.symm e.target
  first_symm : ∀ p ∈ e.target, (e.symm p).1 = p.1
  inverse_source : ∀ p ∈ e.target, (e.symm p).2 ∈ q '' O
  zero_symm : ∀ x, (0, x) ∈ e.target → e.symm (0, x) = (0, x)
  actual_inverse : ∀ a y, y ∈ N → (a, q y) ∈ e.target →
    q ((H.map a).symm y) = (e.symm (a, q y)).2 ∧ (H.map a).symm y ∈ O

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_double_immersion_normal_position.exists_jointInverse, obligation o332, Submission/Obl/hs_neat_double_immersion_normal_position/JointInverse.lean:28-102, lib 73afa41051ce.
theorem exists_jointInverse (H : AmbientFamily A q ρ) (hq : IsLocalHomeomorph q)
    {O : Set Y} (hO : IsOpen O) {y₀ : Y} (hy₀ : y₀ ∈ O) : Nonempty (JointInverse H O y₀) := by
  let B := hq.localInverseAt y₀
  have hx₀ : q y₀ ∈ B.source := hq.apply_self_mem_localInverseAt_source
  have hyN : y₀ ∈ B.target := hq.self_mem_localInverseAt_target
  have hB₀ : B (q y₀) = y₀ := hq.localInverseAt_apply_self
  let U : Set E := B.source ∩ B ⁻¹' O
  have hU : IsOpen U := B.continuousOn.isOpen_inter_preimage B.open_source hO
  let W : Set (A × E) := univ ×ˢ U
  have hW : IsOpen W := isOpen_univ.prod hU
  have hp₀ : ((0 : A), q y₀) ∈ W := by
    refine ⟨mem_univ _, hx₀, ?_⟩
    change B (q y₀) ∈ O
    rwa [hB₀]
  let F := coordinateFamily (fun a y => H.map a y) hq y₀
  have hF : ContDiffOn ℝ ∞ F W :=
    (contDiffOn_coordinateFamily H.smooth_family hq y₀).mono (fun _ hp => ⟨hp.1, hp.2.1⟩)
  have hbase : (fun x => F (0, x)) =ᶠ[𝓝 (q y₀)] id := by
    filter_upwards [B.open_source.mem_nhds hx₀] with x hx
    exact coordinateFamily_zero H.zero hq y₀ hx
  obtain ⟨e₀, hp₀e, he₀W, he₀, _, hei₀, he₀base, _⟩ :=
    exists_parametric_inverse_chart hW hF hp₀ hbase
  let L : A × E → Y := fun p => H.map p.1 (B p.2)
  have hLc : ContinuousOn L W := H.continuous.comp_continuousOn
    (continuous_fst.continuousOn.prodMk
      (B.continuousOn.comp (continuous_snd.continuousOn : ContinuousOn (Prod.snd : A × E → E) W) (fun _ hp => hp.2.1)))
  let S : Set (A × E) := W ∩ L ⁻¹' B.target
  have hS : IsOpen S := hLc.isOpen_inter_preimage hW B.open_target
  have hp₀S : ((0 : A), q y₀) ∈ S := by
    refine ⟨hp₀, ?_⟩
    change H.map 0 (B (q y₀)) ∈ B.target
    rw [H.zero, hB₀]
    exact hyN
  let e := e₀.restrOpen S hS
  have hpe : ((0 : A), q y₀) ∈ e.source := ⟨hp₀e, hp₀S⟩
  have he (p : A × E) : e p = (p.1, F p) := he₀ p
  have hebase : e (0, q y₀) = (0, q y₀) := he₀base
  have hfirst (p : A × E) (hp : p ∈ e.target) : (e.symm p).1 = p.1 := by
    have h := congrArg Prod.fst (e.right_inv hp)
    rw [he] at h
    exact h
  have hinvsrc (p : A × E) (hp : p ∈ e.target) :
      (e.symm p).2 ∈ B.source ∧ B (e.symm p).2 ∈ O :=
    (he₀W (e.map_target hp).1).2
  have hBout (p : A × E) (hp : p ∈ e.target) :
      H.map (e.symm p).1 (B (e.symm p).2) ∈ B.target := (e.map_target hp).2.2
  refine ⟨{
    e := e
    N := B.target
    open_N := B.open_target
    mem_N := hyN
    mem_target := hebase ▸ e.map_source hpe
    smooth_symm := hei₀.mono inter_subset_left
    first_symm := hfirst
    inverse_source := ?_
    zero_symm := ?_
    actual_inverse := ?_ }⟩
  · intro p hp
    exact ⟨B (e.symm p).2, (hinvsrc p hp).2, hq.apply_localInverseAt_of_mem (hinvsrc p hp).1⟩
  · intro x hx
    have hs := congrArg Prod.snd (e.right_inv hx)
    rw [he] at hs
    change q (H.map (e.symm (0, x)).1 (B (e.symm (0, x)).2)) = x at hs
    rw [hfirst _ hx, H.zero, hq.apply_localInverseAt_of_mem (hinvsrc _ hx).1] at hs
    exact Prod.ext (hfirst _ hx) hs
  · intro a y hy hp
    have heqy := congrArg Prod.snd (e.right_inv hp)
    rw [he] at heqy
    change q (H.map (e.symm (a, q y)).1 (B (e.symm (a, q y)).2)) = q y at heqy
    have hy' := hBout (a, q y) hp
    rw [hfirst _ hp] at heqy hy'
    have hY : H.map a (B (e.symm (a, q y)).2) = y := hq.injOn_localInverseAt_target hy' hy heqy
    have hi : (H.map a).symm y = B (e.symm (a, q y)).2 := (H.map a).symm_apply_eq.mpr hY.symm
    rw [hi]
    exact ⟨hq.apply_localInverseAt_of_mem (hinvsrc _ hp).1, (hinvsrc _ hp).2⟩

end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.SmoothDisk.Source.Obl.hs_neat_double_immersion_normal_position
end
end

section
section
namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.SmoothDisk.Source.Obl.hs_neat_double_immersion_normal_position
open Set Filter
open scoped Topology ContDiff
variable {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A] {Y : Type*} [TopologicalSpace Y] {q : Y → E} {ρ : E → ℝ}
namespace JointInverse
variable {H : AmbientFamily A q ρ} {O : Set Y} {y₀ : Y} (J : JointInverse H O y₀)

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_double_immersion_normal_position.JointInverse.domain, obligation o332, Submission/Obl/hs_neat_double_immersion_normal_position/JointInverse.lean:107-107, lib 73afa41051ce.
def domain : Set (A × Y) := (univ ×ˢ J.N) ∩ (fun p => (p.1, q p.2)) ⁻¹' J.e.target

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_double_immersion_normal_position.JointInverse.open_domain, obligation o332, Submission/Obl/hs_neat_double_immersion_normal_position/JointInverse.lean:109-111, lib 73afa41051ce.
lemma open_domain (hq : Continuous q) : IsOpen J.domain :=
  (isOpen_univ.prod J.open_N).inter
    (J.e.open_target.preimage (continuous_fst.prodMk (hq.comp continuous_snd)))

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_double_immersion_normal_position.JointInverse.mem_domain, obligation o332, Submission/Obl/hs_neat_double_immersion_normal_position/JointInverse.lean:113-113, lib 73afa41051ce.
lemma mem_domain : ((0 : A), y₀) ∈ J.domain := ⟨⟨mem_univ _, J.mem_N⟩, J.mem_target⟩

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_double_immersion_normal_position.JointInverse.actual_inverse_of_mem, obligation o332, Submission/Obl/hs_neat_double_immersion_normal_position/JointInverse.lean:115-117, lib 73afa41051ce.
lemma actual_inverse_of_mem {a : A} {y : Y} (hp : (a, y) ∈ J.domain) :
    q ((H.map a).symm y) = (J.e.symm (a, q y)).2 ∧ (H.map a).symm y ∈ O :=
  J.actual_inverse a y hp.1.2 hp.2

end JointInverse
end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.SmoothDisk.Source.Obl.hs_neat_double_immersion_normal_position
end
end

end
