import Submission.Lib.K4AffineMeshCaps.Saturation
import Submission.Obl.k4_contact_affine_residual_candidate_transfer.VelocityCellCore

namespace Submission.Obl.k4_contact_affine_residual_candidate_transfer

open Set MeasureTheory
open Submission.Lib.K4AffineMeshCaps

noncomputable section

/-- Original-law cell caps produce a measurable base witness set of the
required volume. Three actual source witnesses in every occupied cell
remain within the same mesh distance of every point of this set. -/
theorem exists_mesh_three_witness_set {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (G : Set Ω) (Z : Ω → Fin 3 → ℝ) (v : Ω → ℝ)
    {δ C η r : ℝ} (hδ : 0 < δ) (hC : 0 < C)
    (hmass : ENNReal.ofReal (C * η) ≤ μ G)
    (hcap : ∀ q, μ {ω | baseMesh δ (Z ω) = q ∧ ω ∈ G} ≤ ENNReal.ofReal (C * δ ^ 3))
    (hbuffer : ∀ ω ∈ G, ∀ i, δ ≤ Z ω i ∧ Z ω i ≤ 1 - δ)
    (hwit : ∀ q, (∃ ω ∈ G, baseMesh δ (Z ω) = q) →
      ∃ ω₀ ∈ G, ∃ ω₁ ∈ G, ∃ ω₂ ∈ G,
        baseMesh δ (Z ω₀) = q ∧ baseMesh δ (Z ω₁) = q ∧ baseMesh δ (Z ω₂) = q ∧
        r < |v ω₀ - v ω₁| ∧ r < |v ω₀ - v ω₂| ∧ r < |v ω₁ - v ω₂|) :
    ∃ E : Set (Fin 3 → ℝ), MeasurableSet E ∧ E ⊆ Icc (0 : Fin 3 → ℝ) 1 ∧
      ENNReal.ofReal η ≤ volume E ∧
      ∀ p ∈ E, ∃ ω₀ ∈ G, ∃ ω₁ ∈ G, ∃ ω₂ ∈ G,
        (∀ i, |Z ω₀ i - p i| ≤ δ) ∧ (∀ i, |Z ω₁ i - p i| ≤ δ) ∧
        (∀ i, |Z ω₂ i - p i| ≤ δ) ∧
        r < |v ω₀ - v ω₁| ∧ r < |v ω₀ - v ω₂| ∧ r < |v ω₁ - v ω₂| := by
  classical
  let S : Set (Fin 3 → ℝ) := Z '' G
  let E : Set (Fin 3 → ℝ) := meshSaturation δ S
  have hsub : E ⊆ Icc (0 : Fin 3 → ℝ) 1 := by
    intro p hp
    obtain ⟨w, ⟨ω, hω, rfl⟩, hnear⟩ := meshSaturation_close hδ S hp
    constructor
    · intro i
      have hb := (hbuffer ω hω i).1
      have hn := (abs_le.mp (hnear i)).1
      change (0 : ℝ) ≤ p i
      linarith
    · intro i
      have hb := (hbuffer ω hω i).2
      have hn := (abs_le.mp (hnear i)).2
      change p i ≤ (1 : ℝ)
      linarith
  have hmass' : ENNReal.ofReal (C * η) ≤ μ {ω | Z ω ∈ S ∧ ω ∈ G} := by
    have heq : {ω | Z ω ∈ S ∧ ω ∈ G} = G := by
      ext ω
      exact ⟨fun h => h.2, fun h => ⟨mem_image_of_mem Z h, h⟩⟩
    rwa [heq]
  refine ⟨E, measurableSet_meshSaturation δ S, hsub,
    ofReal_le_meshSaturation_volume μ Z (fun ω : Ω => ω ∈ G) hδ hC hcap S hmass', ?_⟩
  intro p hp
  obtain ⟨q, hpq⟩ := mem_iUnion.mp hp
  have hq : ∃ ω ∈ G, baseMesh δ (Z ω) = q := by
    unfold selectedMeshCell at hpq
    split_ifs at hpq with h
    · obtain ⟨w, ⟨ω, hω, rfl⟩, hcode⟩ := h
      exact ⟨ω, hω, hcode⟩
    · exact hpq.elim
  have hpbox : p ∈ meshBox δ q := selectedMeshCell_subset δ S q hpq
  obtain ⟨ω₀, hω₀, ω₁, hω₁, ω₂, hω₂, hq₀, hq₁, hq₂, hv₀₁, hv₀₂, hv₁₂⟩ := hwit q hq
  exact ⟨ω₀, hω₀, ω₁, hω₁, ω₂, hω₂,
    meshBox_coordinate_distance hδ hq₀ hpbox,
    meshBox_coordinate_distance hδ hq₁ hpbox,
    meshBox_coordinate_distance hδ hq₂ hpbox, hv₀₁, hv₀₂, hv₁₂⟩

/-- Prune light cells against the original law once, then build the
positive-volume set of three-velocity witnesses. No successful-source
mass is used as a normalizer. -/
theorem exists_filled_three_witness_core {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (G : Set Ω) (hG : MeasurableSet G)
    (Z : Ω → Fin 3 → ℝ) (hZ : Measurable Z) (v : Ω → ℝ)
    {δ C η θ b r : ℝ}
    (F : Finset (Fin 3 → ℤ)) (hcover : ∀ ω ∈ G, baseMesh δ (Z ω) ∈ F)
    (hδ : 0 < δ) (hC : 0 < C) (_hη : 0 < η)
    (hθ : 0 < θ) (hb : 0 ≤ b) (hsmall : 2 * b < θ)
    (hmass : ENNReal.ofReal (2 * C * η) ≤ μ G)
    (hbudget : (F.card : ℝ) * θ ≤ C * η)
    (hcap : ∀ q, μ {ω | baseMesh δ (Z ω) = q ∧ ω ∈ G} ≤ ENNReal.ofReal (C * δ ^ 3))
    (hinterval : ∀ q ∈ F, ∀ c : ℝ,
      μ {ω | ω ∈ G ∧ baseMesh δ (Z ω) = q ∧ |v ω - c| ≤ r} ≤ ENNReal.ofReal b)
    (hbuffer : ∀ ω ∈ G, ∀ i, δ ≤ Z ω i ∧ Z ω i ≤ 1 - δ) :
    ∃ G' : Set Ω, MeasurableSet G' ∧ G' ⊆ G ∧
      ENNReal.ofReal (C * η) ≤ μ G' ∧
      ∃ E : Set (Fin 3 → ℝ), MeasurableSet E ∧ E ⊆ Icc (0 : Fin 3 → ℝ) 1 ∧
        ENNReal.ofReal η ≤ volume E ∧
        ∀ p ∈ E, ∃ ω₀ ∈ G', ∃ ω₁ ∈ G', ∃ ω₂ ∈ G',
          (∀ i, |Z ω₀ i - p i| ≤ δ) ∧ (∀ i, |Z ω₁ i - p i| ≤ δ) ∧
          (∀ i, |Z ω₂ i - p i| ≤ δ) ∧
          r < |v ω₀ - v ω₁| ∧ r < |v ω₀ - v ω₂| ∧ r < |v ω₁ - v ω₂| := by
  obtain ⟨G', hG', hsub, hloss, hkept⟩ := finite_velocity_cell_core (Ω := Ω) (Q := Fin 3 → ℤ) μ
    (fun ω => baseMesh δ (Z ω)) ((measurable_baseMesh δ).comp hZ)
    G hG F hcover v hθ hb hsmall hinterval
  have hm : 2 * C * η ≤ μ.real G := by
    rw [← ofReal_measureReal (μ := μ) (s := G),
      ENNReal.ofReal_le_ofReal_iff measureReal_nonneg] at hmass
    exact hmass
  have hm' : C * η ≤ μ.real G' := by linarith
  have hmass' : ENNReal.ofReal (C * η) ≤ μ G' := by
    exact (ENNReal.ofReal_le_ofReal hm').trans_eq (ofReal_measureReal (μ := μ) (s := G'))
  have hcap' (q : Fin 3 → ℤ) :
      μ {ω | baseMesh δ (Z ω) = q ∧ ω ∈ G'} ≤ ENNReal.ofReal (C * δ ^ 3) := by
    apply (measure_mono (show {ω | baseMesh δ (Z ω) = q ∧ ω ∈ G'} ⊆
      {ω | baseMesh δ (Z ω) = q ∧ ω ∈ G} from ?_)).trans (hcap q)
    exact fun _ h => ⟨h.1, hsub h.2⟩
  have hbuffer' : ∀ ω ∈ G', ∀ i, δ ≤ Z ω i ∧ Z ω i ≤ 1 - δ :=
    fun ω hω => hbuffer ω (hsub hω)
  obtain ⟨E, hE, hEc, hEv, hEwit⟩ := exists_mesh_three_witness_set μ G' Z v hδ hC hmass'
    hcap' hbuffer' (fun q hq => (hkept q hq).2)
  exact ⟨G', hG', hsub, hmass', E, hE, hEc, hEv, hEwit⟩

end

end Submission.Obl.k4_contact_affine_residual_candidate_transfer
