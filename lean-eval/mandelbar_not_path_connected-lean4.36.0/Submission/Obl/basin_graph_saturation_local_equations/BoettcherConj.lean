import Submission.Port.RealIrreducible
import Submission.Obl.basin_graph_saturation_local_equations.Green
import Submission.Obl.parabolic_boundary_conjugacy_germs.Dynamics

/-!
# The Böttcher coordinate of the conjugate parameter

If `b` is the normalized Böttcher coordinate of `T̄_c`, then `conj ∘ b ∘ conj` is the normalized
Böttcher coordinate of `T̄_{conj c} = conj ∘ T̄_c ∘ conj`.
-/

namespace Submission.Obl.basin_graph_saturation_local_equations

open Set Filter Topology Function Metric
open LeanEval.ComplexAnalysis
open scoped ComplexConjugate
open Submission.Obl.root_parabolic_basin_boettcher (Escapes)

/-- Complex conjugation as an open partial homeomorphism. -/
noncomputable def conjOPH : OpenPartialHomeomorph ℂ ℂ :=
  Complex.conjCLE.toHomeomorph.toOpenPartialHomeomorph

@[simp] lemma conjOPH_apply (w : ℂ) : conjOPH w = conj w := rfl

@[simp] lemma conjOPH_symm_apply (w : ℂ) : conjOPH.symm w = conj w := by
  apply Complex.conjCLE.toHomeomorph.injective
  change Complex.conjCLE.toHomeomorph (Complex.conjCLE.toHomeomorph.symm w) =
    Complex.conjCLE.toHomeomorph (conj w)
  rw [Homeomorph.apply_symm_apply]
  simp

@[simp] lemma conjOPH_source : conjOPH.source = univ := rfl

@[simp] lemma conjOPH_target : conjOPH.target = univ := rfl

/-- The conjugated coordinate `conj ∘ b ∘ conj`. -/
noncomputable def conjBoettcher (b : OpenPartialHomeomorph ℂ ℂ) : OpenPartialHomeomorph ℂ ℂ :=
  (conjOPH.trans b).trans conjOPH

lemma conjBoettcher_apply (b : OpenPartialHomeomorph ℂ ℂ) (w : ℂ) :
    conjBoettcher b w = conj (b (conj w)) := rfl

lemma conjBoettcher_symm_apply (b : OpenPartialHomeomorph ℂ ℂ) (ζ : ℂ) :
    (conjBoettcher b).symm ζ = conj (b.symm (conj ζ)) := by
  simp [conjBoettcher, OpenPartialHomeomorph.trans_symm_eq_symm_trans_symm]

lemma conjBoettcher_source (b : OpenPartialHomeomorph ℂ ℂ) :
    (conjBoettcher b).source = {w | conj w ∈ b.source} := by
  ext w
  simp [conjBoettcher, OpenPartialHomeomorph.trans_source]

lemma conjBoettcher_target (b : OpenPartialHomeomorph ℂ ℂ) :
    (conjBoettcher b).target = {ζ | conj ζ ∈ b.target} := by
  ext ζ
  simp [conjBoettcher, OpenPartialHomeomorph.trans_target]

lemma escapes_conjParam_iff {c w : ℂ} : Escapes (conj c) w ↔ Escapes c (conj w) := by
  unfold Escapes
  apply not_congr
  have h : ∀ n : ℕ, ‖(Tantibar (conj c))^[n] w‖ = ‖(Tantibar c)^[n] (conj w)‖ := by
    intro n
    have := Submission.Obl.parabolic_boundary_conjugacy_germs.conj_tantibar_iterate c n (conj w)
    rw [Complex.conj_conj] at this
    rw [this, Complex.norm_conj]
  simp only [h]

variable {c : ℂ} {b : OpenPartialHomeomorph ℂ ℂ}

/-- **Conjugated Böttcher coordinate.** -/
theorem IsBoettcher.conjugate (hb : IsBoettcher c b) :
    IsBoettcher (conj c) (conjBoettcher b) := by
  have hsrc : (conjBoettcher b).source = {w | Escapes (conj c) w} := by
    rw [conjBoettcher_source, hb.source_eq]
    ext w
    simp [escapes_conjParam_iff]
  have htgt : (conjBoettcher b).target = {ζ : ℂ | 1 < ‖ζ‖} := by
    rw [conjBoettcher_target, hb.target_eq]
    ext ζ
    simp
  refine ⟨hsrc, htgt, ?_, ?_, ?_, ?_⟩
  · have hopen : IsOpen (conjBoettcher b).source := (conjBoettcher b).open_source
    refine DifferentiableOn.analyticOnNhd (fun w hw => ?_) hopen
    have hw' : conj w ∈ b.source := by rw [conjBoettcher_source] at hw; exact hw
    have hd : DifferentiableAt ℂ (fun u => b u) (conj w) :=
      (hb.analytic (conj w) hw').differentiableAt
    have := hd.conj_conj
    rw [Complex.conj_conj] at this
    exact this.differentiableWithinAt
  · have hopen : IsOpen (conjBoettcher b).target := (conjBoettcher b).open_target
    refine DifferentiableOn.analyticOnNhd (fun ζ hζ => ?_) hopen
    have hζ' : conj ζ ∈ b.target := by rw [conjBoettcher_target] at hζ; exact hζ
    have hd : DifferentiableAt ℂ (fun u => b.symm u) (conj ζ) :=
      (hb.symm_analytic (conj ζ) hζ').differentiableAt
    have := hd.conj_conj
    rw [Complex.conj_conj] at this
    have heq : (fun u => (conjBoettcher b).symm u) = (conj ∘ (fun u => b.symm u) ∘ conj) := by
      funext u; simp [conjBoettcher_symm_apply]
    rw [heq]
    exact this.differentiableWithinAt
  · intro w hw
    have hw' : conj w ∈ b.source := by rw [conjBoettcher_source] at hw; exact hw
    have hT : conj (Tantibar (conj c) w) = Tantibar c (conj w) := by
      simp [Tantibar, map_add, map_pow]
    rw [conjBoettcher_apply, conjBoettcher_apply, hT, hb.conj_sq _ hw']
    simp [map_pow]
  · have hconj : Tendsto (fun w : ℂ => conj w) (cocompact ℂ) (cocompact ℂ) :=
      Complex.conjCLE.toHomeomorph.isClosedEmbedding.tendsto_cocompact
    have h1 := (Complex.continuous_conj.tendsto 1).comp (hb.ratio.comp hconj)
    rw [map_one] at h1
    refine h1.congr fun w => ?_
    simp only [Function.comp_def, conjBoettcher_apply, map_div₀, Complex.conj_conj]

end Submission.Obl.basin_graph_saturation_local_equations
