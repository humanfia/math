import Submission.Obl.br3_forced_root_gap_rate_improvement.SmallGridGeometry
import Submission.Obl.br3_forced_root_gap_rate_improvement.TimeGridEntropy
import Submission.Obl.br3_forced_root_gap_rate_improvement.IsotropicReplacement

namespace Submission.Obl.br3_forced_root_gap_rate_improvement

open MeasureTheory
open Submission.Lib.BR3PacketCut
open Submission.Lib.BR3PacketFinite
open Submission.Lib.BR3PacketFinite.Information
open scoped Classical

namespace IsotropicMenu

variable {S : PacketSystem} {b : ℝ} (I : IsotropicMenu S b)

noncomputable def vector (q : Fin I.count) : Fin 4 → ℤ :=
  ![(I.key q).2.1.1, (I.key q).2.1.2, (I.key q).2.2.1, (I.key q).2.2.2]

theorem vector_key_injective : Function.Injective (fun q => ((I.key q).1, I.vector q)) := by
  intro q q' h
  have ht : (I.key q).1 = (I.key q').1 := congrArg (fun p : ℤ × (Fin 4 → ℤ) => p.1) h
  have hv : I.vector q = I.vector q' := congrArg (fun p : ℤ × (Fin 4 → ℤ) => p.2) h
  apply I.key_injective
  apply Prod.ext ht
  apply Prod.ext
  · exact Prod.ext (congrFun hv 0) (congrFun hv 1)
  · exact Prod.ext (congrFun hv 2) (congrFun hv 3)

theorem vector_index (O : Fin S.m) : I.vector (I.index O) =
    ![⌊S.W O 0 / S.ε ^ b⌋, ⌊S.W O 1 / S.ε ^ b⌋,
      ⌊S.refPos O 0 / S.ε ^ (b + S.t)⌋, ⌊S.refPos O 1 / S.ε ^ (b + S.t)⌋] := by
  unfold vector
  rw [I.key_index]
  rfl

end IsotropicMenu

namespace ExtendedLaw

/-- Every small isotropic aperture label is reconstructible from the
coarser prepared base and the actual fine time, at a cost depending only
on the missing duration. Both coordinate predictions are derived from
literal physical transport and use the base's own velocity center. -/
theorem small_isotropic_entropy_given_base
    {S : PacketSystem} {B : ClassBounds} (hS : S.InClass B)
    {T : Type*} {cT : T → ℝ} {VT YT : T → E2} {C r u b : ℝ}
    (hC : 1 ≤ C) (hr : 0 ≤ r) (hrt : r ≤ S.t) (hbu : b ≤ u)
    {j : Fin 16} (M : BufferedMenu S cT VT YT C r u j)
    (N : FiniteMenu (baseGridKey M b))
    (Times : FiniteMenu (fun O : Fin S.m => S.box (S.c O))) (I : IsotropicMenu S b)
    {k : ℕ} {D : Fin k → Aperture} {Ω : Type*}
    [Fintype Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    (p : ExtendedLaw S D Ω) :
    conditional (tableMeasure p.probability) (fun ω => I.index (p.site ω))
      (fun ω => N.index (M.output (p.site ω))) ≤
        5 * (S.t - r) * S.ℓ + Real.log 2 + 4 * Real.log (2048 * C + 5) := by
  letI := tableMeasure_probability p.probability p.nonneg p.total
  have hpositive := Submission.Lib.BR3PacketAssembly.Information.tableMeasure_ae_positive p.probability p.nonneg
  haveI : Nonempty (Fin I.count) := by
    obtain ⟨ω, hω⟩ := hpositive.exists
    exact ⟨I.index (p.site ω)⟩
  let scale := S.ε ^ (-(S.t - r))
  have hscale : 0 < scale := Real.rpow_pos_of_pos hS.1 _
  have hscale1 : 1 ≤ scale := Real.one_le_rpow_of_pos_of_le_one_of_nonpos
    hS.1 hS.2.1.le (by linarith)
  have hC0 : 0 < C := lt_of_lt_of_le zero_lt_one hC
  let Nv := Nat.ceil (1024 * C * scale)
  have hceil : 1024 * C * scale ≤ (Nv : ℝ) := Nat.le_ceil _
  have hvelocity : 256 * C ≤ (Nv : ℝ) := by
    have h : 256 * C ≤ 1024 * C * scale := by nlinarith only [hscale1, hC0]
    exact h.trans hceil
  let query := fun ω => (Times.index (p.site ω), N.index (M.output (p.site ω)))
  let predict := fun q : Fin Times.count × Fin N.count =>
    ![⌊((FiniteMenu.baseVelocity (M := M) N q.2).re) / S.ε ^ b⌋,
      ⌊((FiniteMenu.baseVelocity (M := M) N q.2).im) / S.ε ^ b⌋,
      ⌊((FiniteMenu.finePosition (M := M) N q.2 (Times.decode q.1)).re) / S.ε ^ (b + S.t)⌋,
      ⌊((FiniteMenu.finePosition (M := M) N q.2 (Times.decode q.1)).im) / S.ε ^ (b + S.t)⌋]
  have herrors (O : Fin S.m) : ∀ i : Fin 4,
      |I.vector (I.index O) i - predict (Times.index O, N.index (M.output O)) i| ≤
        ((Nv + 1 : ℕ) : ℤ) := by
    have hcols := physical_columns_near_base hS.1 hS.2.1 hC hbu M N O
    have hpos := physical_fine_position_near_base hS hC hrt hbu M N O
    have hv : ‖planeComplex (S.W O) - FiniteMenu.baseVelocity (M := M) N (N.index (M.output O))‖ ≤
        (Nv : ℝ) * S.ε ^ b :=
      hcols.1.trans (mul_le_mul_of_nonneg_right hvelocity (Real.rpow_pos_of_pos hS.1 _).le)
    have hrad : 1024 * C * S.ε ^ (r + b) ≤ (Nv : ℝ) * S.ε ^ (b + S.t) := by
      have heq : S.ε ^ (r + b) = scale * S.ε ^ (b + S.t) := by
        dsimp [scale]
        rw [← Real.rpow_add hS.1]
        congr 1
        ring
      rw [heq]
      calc
        _ = (1024 * C * scale) * S.ε ^ (b + S.t) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right hceil (Real.rpow_pos_of_pos hS.1 (b + S.t)).le
    have hx := hpos.trans hrad
    have hvr := scaled_floor_prediction_error (N := Nv) (Real.rpow_pos_of_pos hS.1 b)
      ((Complex.abs_re_le_norm _).trans hv)
    have hvi := scaled_floor_prediction_error (N := Nv) (Real.rpow_pos_of_pos hS.1 b)
      ((Complex.abs_im_le_norm _).trans hv)
    have hxr := scaled_floor_prediction_error (N := Nv) (Real.rpow_pos_of_pos hS.1 (b + S.t))
      ((Complex.abs_re_le_norm _).trans hx)
    have hxi := scaled_floor_prediction_error (N := Nv) (Real.rpow_pos_of_pos hS.1 (b + S.t))
      ((Complex.abs_im_le_norm _).trans hx)
    simp only [Complex.sub_re, Complex.sub_im, planeComplex_re, planeComplex_im] at hvr hvi hxr hxi
    intro i
    rw [I.vector_index]
    fin_cases i
    · simpa [predict, Times.decode_index] using hvr
    · simpa [predict, Times.decode_index] using hvi
    · simpa [predict, Times.decode_index] using hxr
    · simpa [predict, Times.decode_index] using hxi
  have hknown (ω : Ω) : (I.key (I.index (p.site ω))).1 = Times.decode (Times.index (p.site ω)) := by
    rw [I.key_index, Times.decode_index]
    rfl
  have hfour := Information.conditional_vector_entropy_of_known_label
    (tableMeasure p.probability) (fun ω => I.index (p.site ω)) query I.vector
    (fun label => (I.key label).1) (fun q => Times.decode q.1) I.vector_key_injective
    (Filter.Eventually.of_forall hknown) predict (Nv + 1)
    (Filter.Eventually.of_forall (fun ω => herrors (p.site ω)))
  have hlog := Information.rounded_grid_log_bound hS.1 hS.2.1.le
    (show 0 ≤ S.t - r by linarith) (show 0 ≤ 1024 * C by positivity)
  have hfour' : conditional (tableMeasure p.probability) (fun ω => I.index (p.site ω)) query ≤
      4 * ((S.t - r) * S.ℓ + Real.log (2048 * C + 5)) := by
    refine hfour.trans ?_
    have hc := mul_le_mul_of_nonneg_left hlog (show (0 : ℝ) ≤ 4 by norm_num)
    simpa only [Nv, scale, Submission.Obl.br3_packet_preliminary_rate.PacketSystem.ℓ,
      Fintype.card_fin, Nat.cast_ofNat,
      show 2 * (1024 * C) + 5 = 2048 * C + 5 by ring] using hc
  have htime := p.time_entropy_given_base hS hr hrt M N Times
  have htri := conditional_triangle (tableMeasure p.probability)
    (X := fun ω => I.index (p.site ω)) (P := fun ω => Times.index (p.site ω))
    (Z := fun ω => N.index (M.output (p.site ω)))
    (measurable_of_finite _) (measurable_of_finite _) (measurable_of_finite _)
  change _ ≤ _ + conditional (tableMeasure p.probability) (fun ω => I.index (p.site ω)) query at htri
  linarith

end ExtendedLaw

end Submission.Obl.br3_forced_root_gap_rate_improvement
