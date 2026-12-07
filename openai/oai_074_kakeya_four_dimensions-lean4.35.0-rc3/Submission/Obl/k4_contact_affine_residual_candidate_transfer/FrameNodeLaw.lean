import Submission.Obl.k4_contact_affine_residual_candidate_transfer.FrameSlopeStep
import Submission.Obl.k4_contact_affine_residual_candidate_transfer.FrameCaps

namespace Submission.Obl.k4_contact_affine_residual_candidate_transfer

open Set MeasureTheory MvPolynomial
open Submission.Lib.K4AffineMeshCaps (baseMesh)
open Submission.Obl.k4_critical_switching_state_preparation

noncomputable section

variable {α : Type} [MeasurableSpace α] {D : Data α} {k : ℕ} {s₀ U' : ℝ}
variable {f : Frame D k s₀ U'} {Rk θ K₂ e₀' : ℝ}

theorem Frame.resBase_eq_point (f : Frame D k s₀ U') (p : α × ℝ) :
    f.resBase p = Submission.Lib.K4ContactNormalization.point (f.coeff p.1) p.2 ∘ Fin.castSucc := by
  funext i
  fin_cases i <;> rfl

theorem Frame.resBase_toChart (f : Frame D k s₀ U') (p : α × ℝ) :
    f.resBase (f.toChart p) =
      contactBaseFrame f.t₀ f.q₀ f.Z₀ f.Y₀ (D.x k p.1 p.2 ∘ Fin.castSucc) := by
  rw [f.resBase_eq_point]
  exact f.point_coeff_base p.1 p.2

/-- A node law is the time pushforward of its actual original child
source, divided by the ORIGINAL parent reference. -/
theorem FrameGood.nodeLaw_eq_map (hg : FrameGood f Rk θ K₂ e₀')
    {h : ℕ} (hh : h ≤ f.m) (i : Fin (f.retained h).card) :
    f.nodeLaw h i = f.scale⁻¹ •
      (((D.μ k).restrict (f.event h (f.node h i).1 (f.node h i).2 ∩ f.core)).map f.toChart) := by
  have hlabel := hg.measurableSet_labelSet hh i
  rw [Frame.nodeLaw, Frame.resμ, Measure.restrict_smul,
    Measure.restrict_map f.measurable_toChart hlabel,
    Measure.restrict_restrict (f.measurable_toChart hlabel)]
  rw [show f.toChart ⁻¹' f.labelSet h i = _ from hg.preimage_label hh i]

/-- A child-source base cap passes to the actual node law without
changing its scalar-density or original velocity numerator. -/
theorem FrameGood.nodeLaw_code_cap (hg : FrameGood f Rk θ K₂ e₀')
    {h : ℕ} (hh : h ≤ f.m) (i : Fin (f.retained h).card)
    (angular : Bool) (r v : ℝ) (q : Fin 3 → ℤ) (v₀ : ℤ) (C : ENNReal)
    (hcap : (f.scale⁻¹ • (D.μ k).restrict
        (f.event h (f.node h i).1 (f.node h i).2 ∩ f.core))
      {p | baseMesh (D.N k ^ (-r))
        (Submission.Lib.K4AffineMeshCaps.affineBase
          (contactFrameMatrix f.t₀ f.q₀ f.Z₀) (contactFrameOffset f.t₀ f.q₀ f.Z₀ f.Y₀)
          (D.x k p.1 p.2 ∘ Fin.castSucc)) = q ∧
        (if angular then ⌊D.b k p.1 3 / D.N k ^ (-v)⌋ = v₀ else True)} ≤ C) :
    f.nodeLaw h i {p | baseMesh (D.N k ^ (-r)) (f.resBase p) = q ∧
      (if angular then f.velocityCode v p = v₀ else True)} ≤ C := by
  have hcode : Measurable (fun p => baseMesh (D.N k ^ (-r)) (f.resBase p)) :=
    (Submission.Lib.K4AffineMeshCaps.measurable_baseMesh _).comp hg.measurable_resBase
  have hvelocity : Measurable (f.velocityCode v) := by
    have hb := f.measurable_coeff hg.bmeas
    unfold Frame.velocityCode
    fun_prop
  have hang : MeasurableSet {p : α × ℝ | if angular then f.velocityCode v p = v₀ else True} := by
    cases angular
    · simp
    · exact measurableSet_eq_fun hvelocity measurable_const
  have hE : MeasurableSet {p | baseMesh (D.N k ^ (-r)) (f.resBase p) = q ∧
      (if angular then f.velocityCode v p = v₀ else True)} :=
    (measurableSet_eq_fun hcode measurable_const).inter hang
  rw [hg.nodeLaw_eq_map hh i, Measure.smul_apply, smul_eq_mul,
    Measure.map_apply f.measurable_toChart hE]
  have heq : f.toChart ⁻¹' {p | baseMesh (D.N k ^ (-r)) (f.resBase p) = q ∧
      (if angular then f.velocityCode v p = v₀ else True)} =
      {p | baseMesh (D.N k ^ (-r))
        (Submission.Lib.K4AffineMeshCaps.affineBase
          (contactFrameMatrix f.t₀ f.q₀ f.Z₀) (contactFrameOffset f.t₀ f.q₀ f.Z₀ f.Y₀)
          (D.x k p.1 p.2 ∘ Fin.castSucc)) = q ∧
        (if angular then ⌊D.b k p.1 3 / D.N k ^ (-v)⌋ = v₀ else True)} := by
    ext p
    simp only [mem_preimage, mem_setOf_eq, f.resBase_toChart,
      contactBaseFrame_eq_affine, Submission.Lib.K4AffineMeshCaps.affineBase,
      f.velocityCode_toChart]
  rw [heq]
  simpa only [Measure.smul_apply, smul_eq_mul] using hcap

end

end Submission.Obl.k4_contact_affine_residual_candidate_transfer
