import Mathlib
import ChallengeDeps
import Submission.Lib.HS304LocalInterfaces
import Submission.Seed.HSPort.hs_newman.BallCollapse

open Set Metric Topology

namespace Submission.Obl.hs304_pinch_transport

noncomputable section

section Params

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Centers and positive radii whose closed balls lie in `W`. -/
def ballParams (W : Set E) : Set (E × ℝ) :=
  {q | 0 < q.2 ∧ closedBall q.1 q.2 ⊆ W}

lemma joinedIn_ballParams_radius {W : Set E} {z : E} {r s : ℝ} (hs : 0 < s)
    (hsr : s ≤ r) (hz : closedBall z r ⊆ W) :
    JoinedIn (ballParams W) (z, r) (z, s) := by
  apply JoinedIn.of_segment_subset
  rintro q ⟨a, b, ha, hb, hab, rfl⟩
  have hrad : s ≤ a * r + b * s := by nlinarith
  refine ⟨?_, ?_⟩
  · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
    linarith
  · simp only [Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd, smul_eq_mul]
    rw [← add_smul, hab, one_smul]
    exact (closedBall_subset_closedBall (by nlinarith)).trans hz

lemma joinedIn_ballParams {W : Set E} (hW : IsOpen W) (hWc : IsConnected W)
    {z₀ z₁ : E} {r₀ r₁ : ℝ} (hr₀ : 0 < r₀) (hr₁ : 0 < r₁)
    (h₀ : closedBall z₀ r₀ ⊆ W) (h₁ : closedBall z₁ r₁ ⊆ W) :
    JoinedIn (ballParams W) (z₀, r₀) (z₁, r₁) := by
  have hpc : IsPathConnected W := hW.isConnected_iff_isPathConnected.mp hWc
  have hz₀ : z₀ ∈ W := h₀ (mem_closedBall_self hr₀.le)
  have hz₁ : z₁ ∈ W := h₁ (mem_closedBall_self hr₁.le)
  have hj : JoinedIn W z₀ z₁ := hpc.joinedIn z₀ hz₀ z₁ hz₁
  have hK : IsCompact (range hj.somePath) := isCompact_range hj.somePath.continuous
  have hKW : range hj.somePath ⊆ W := by
    rintro _ ⟨t, rfl⟩
    exact hj.somePath_mem t
  obtain ⟨δ, hδ, hδW⟩ := hK.exists_cthickening_subset_open hW hKW
  set ρ := min δ (min r₀ r₁) with hρdef
  have hρ : 0 < ρ := lt_min hδ (lt_min hr₀ hr₁)
  have hρδ : ρ ≤ δ := min_le_left _ _
  have hρ₀ : ρ ≤ r₀ := (min_le_right _ _).trans (min_le_left _ _)
  have hρ₁ : ρ ≤ r₁ := (min_le_right _ _).trans (min_le_right _ _)
  have step1 : JoinedIn (ballParams W) (z₀, r₀) (z₀, ρ) :=
    joinedIn_ballParams_radius hρ hρ₀ h₀
  have step2 : JoinedIn (ballParams W) (z₀, ρ) (z₁, ρ) := by
    refine ⟨hj.somePath.prod (Path.refl ρ), fun t => ⟨hρ, ?_⟩⟩
    have hmem : hj.somePath t ∈ range hj.somePath := mem_range_self t
    exact ((closedBall_subset_cthickening hmem ρ).trans (cthickening_mono hρδ _)).trans hδW
  have step3 : JoinedIn (ballParams W) (z₁, ρ) (z₁, r₁) :=
    (joinedIn_ballParams_radius hρ hρ₁ h₁).symm
  exact (step1.trans step2).trans step3

end Params

section Transport

open Submission.Seed.HSPort.hs_newman

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The compactly supported transport of ball collapses along a path of ball parameters. -/
theorem exists_pinch_homotopy {W : Set E} {z₀ z₁ : E} {r₀ r₁ : ℝ} (γ : Path (z₀, r₀) (z₁, r₁))
    (hγ : ∀ t, γ t ∈ ballParams W) [ProperSpace E]
    (f₀ f₁ : C(OnePoint ↥W, OnePoint E))
    (hf₀ : ∀ w : ↥W, f₀ (OnePoint.some w) = ballCollapse z₀ r₀ (w : E))
    (hf₁ : ∀ w : ↥W, f₁ (OnePoint.some w) = ballCollapse z₁ r₁ (w : E))
    (hf₀i : f₀ OnePoint.infty = OnePoint.infty)
    (hf₁i : f₁ OnePoint.infty = OnePoint.infty) :
    ∃ H : ContinuousMap.Homotopy f₀ f₁,
      ∃ C : Set ↥W, IsCompact C ∧
        ∀ (t : ↥unitInterval) (x : OnePoint ↥W),
          x ∉ OnePoint.some '' C → H (t, x) = OnePoint.infty := by
  -- the common compact support in `E`
  let K : Set E := (fun q : unitInterval × E => (γ q.1).1 + (γ q.1).2 • q.2) ''
    (univ ×ˢ closedBall 0 1)
  have hK : IsCompact K :=
    (isCompact_univ.prod (isCompact_closedBall 0 1)).image (by fun_prop)
  have hKW : K ⊆ W := by
    rintro _ ⟨⟨t, u⟩, ⟨-, hu⟩, rfl⟩
    apply (hγ t).2
    rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      abs_of_pos (hγ t).1]
    rw [mem_closedBall, dist_zero_right] at hu
    nlinarith [(hγ t).1]
  have hout : ∀ (t : unitInterval) (w : E), w ∉ K →
      ballCollapse (γ t).1 (γ t).2 w = OnePoint.infty := by
    intro t w hw
    apply ballCollapse_of_le_dist _ _ _ (hγ t).1
    by_contra hlt
    push Not at hlt
    apply hw
    refine ⟨(t, (γ t).2⁻¹ • (w - (γ t).1)), ⟨mem_univ _, ?_⟩, ?_⟩
    · rw [mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs,
        abs_inv, abs_of_pos (hγ t).1, ← dist_eq_norm]
      rw [inv_mul_le_iff₀ (hγ t).1, mul_one]
      exact hlt.le
    · simp only [smul_smul, mul_inv_cancel₀ (hγ t).1.ne', one_smul, add_sub_cancel]
  let C : Set ↥W := (↑) ⁻¹' K
  have hC : IsCompact C := by
    rw [Subtype.isCompact_iff, Subtype.image_preimage_coe, inter_eq_right.mpr hKW]
    exact hK
  -- the homotopy
  let F : unitInterval × OnePoint ↥W → OnePoint E := fun q =>
    OnePoint.elim q.2 OnePoint.infty (fun w => ballCollapse (γ q.1).1 (γ q.1).2 (w : E))
  have hFinf : ∀ (t : unitInterval) (x : OnePoint ↥W), x ∉ OnePoint.some '' C →
      F (t, x) = OnePoint.infty := by
    intro t x hx
    induction x using OnePoint.rec with
    | infty => rfl
    | coe w =>
      have hw : (w : E) ∉ K := fun h => hx ⟨w, h, rfl⟩
      exact hout t w hw
  have hFc : Continuous F := by
    rw [continuous_iff_continuousAt]
    rintro ⟨t, x⟩
    induction x using OnePoint.rec with
    | infty =>
      have hopen : IsOpen (univ ×ˢ (OnePoint.some '' C)ᶜ : Set (unitInterval × OnePoint ↥W)) :=
        isOpen_univ.prod (OnePoint.isOpen_compl_image_coe.mpr ⟨hC.isClosed, hC⟩)
      have hmem : (t, (OnePoint.infty : OnePoint ↥W)) ∈
          (univ ×ˢ (OnePoint.some '' C)ᶜ : Set (unitInterval × OnePoint ↥W)) :=
        ⟨mem_univ _, OnePoint.infty_notMem_image_coe⟩
      have hev : F =ᶠ[𝓝 (t, OnePoint.infty)] fun _ => OnePoint.infty := by
        filter_upwards [hopen.mem_nhds hmem] with q hq
        exact hFinf q.1 q.2 hq.2
      exact continuousAt_const.congr hev.symm
    | coe w =>
      have he : IsOpenEmbedding (Prod.map (id : unitInterval → unitInterval)
          ((↑) : ↥W → OnePoint ↥W)) :=
        IsOpenEmbedding.id.prodMap OnePoint.isOpenEmbedding_coe
      change ContinuousAt F (Prod.map id (↑) (t, w))
      rw [← he.continuousAt_iff]
      have hcomp : F ∘ Prod.map id ((↑) : ↥W → OnePoint ↥W) =
          fun q : unitInterval × ↥W => ballCollapse (γ q.1).1 (γ q.1).2 (q.2 : E) := rfl
      rw [hcomp]
      apply Continuous.continuousAt
      exact continuous_ballCollapse (by fun_prop) (by fun_prop) (by fun_prop)
        (fun q => (hγ q.1).1.ne')
  have h0 : ∀ x, F (0, x) = f₀ x := by
    intro x
    induction x using OnePoint.rec with
    | infty => exact hf₀i.symm
    | coe w =>
      change ballCollapse (γ 0).1 (γ 0).2 (w : E) = f₀ w
      rw [γ.source, hf₀]
  have h1 : ∀ x, F (1, x) = f₁ x := by
    intro x
    induction x using OnePoint.rec with
    | infty => exact hf₁i.symm
    | coe w =>
      change ballCollapse (γ 1).1 (γ 1).2 (w : E) = f₁ w
      rw [γ.target, hf₁]
  let H : ContinuousMap.Homotopy f₀ f₁ :=
    { toFun := F
      continuous_toFun := hFc
      map_zero_left := h0
      map_one_left := h1 }
  exact ⟨H, C, hC, hFinf⟩

/-- Transport of ball pinches inside a connected open set (`PinchTransport`). -/
theorem pinch_transport (d : ℕ) (W : Set (EuclideanSpace ℝ (Fin d)))
    (hW : IsOpen W) (hWc : IsConnected W)
    (z₀ z₁ : EuclideanSpace ℝ (Fin d)) (r₀ r₁ : ℝ) (hr₀ : 0 < r₀) (hr₁ : 0 < r₁)
    (h₀ : Metric.closedBall z₀ r₀ ⊆ W) (h₁ : Metric.closedBall z₁ r₁ ⊆ W)
    (f₀ f₁ : C(OnePoint ↥W, OnePoint (EuclideanSpace ℝ (Fin d))))
    (hf₀ : ∀ w : ↥W, f₀ (OnePoint.some w) =
      Submission.Seed.HSPort.hs_newman.ballCollapse z₀ r₀ (w : EuclideanSpace ℝ (Fin d)))
    (hf₁ : ∀ w : ↥W, f₁ (OnePoint.some w) =
      Submission.Seed.HSPort.hs_newman.ballCollapse z₁ r₁ (w : EuclideanSpace ℝ (Fin d)))
    (hf₀i : f₀ OnePoint.infty = OnePoint.infty)
    (hf₁i : f₁ OnePoint.infty = OnePoint.infty) :
    ∃ H : ContinuousMap.Homotopy f₀ f₁,
      ∃ C : Set ↥W, IsCompact C ∧
        ∀ (t : ↥unitInterval) (x : OnePoint ↥W),
          x ∉ OnePoint.some '' C → H (t, x) = OnePoint.infty := by
  obtain ⟨γ, hγ⟩ := joinedIn_ballParams hW hWc hr₀ hr₁ h₀ h₁
  exact exists_pinch_homotopy γ hγ f₀ f₁ hf₀ hf₁ hf₀i hf₁i

end Transport

end

end Submission.Obl.hs304_pinch_transport

/-- The frozen statement of o011. -/
theorem Submission.hs304_pinch_transport :
    Submission.Lib.HS304LocalInterfaces.PinchTransport :=
  Submission.Obl.hs304_pinch_transport.pinch_transport
