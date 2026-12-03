import Submission.Obl.k4_profile_adapted_degree_reduction.OriginalLevelCover
import Submission.Obl.k4_profile_adapted_degree_reduction.OriginalTimeBlocks
import Submission.Obl.k4_profile_adapted_degree_reduction.SourcePreparation
import Submission.Obl.k4_scalar_graph_residual_discovery.OriginalWorldChoice

namespace Submission.Obl.k4_profile_adapted_degree_reduction

open Set MeasureTheory

noncomputable section

open Classical in
/-- The ACTUAL original packets touched by a specified source. This
records intersection only; it asserts no whole-packet window enclosure. -/
def AtlasData.compatibleOriginalPackets {W C : ℕ} (d : AtlasData W C)
    (lev : Fin C → ℕ) (γ : Fin C → Fin W) (F : Fin C → Set Ev)
    (a : Fin d.C₂) (Source : Set Ev) (iFine : ℕ) : Finset (Fin C) :=
  Finset.univ.filter (fun b => lev b = iFine ∧ γ b = γ (d.Χ a) ∧ (Source ∩ F b).Nonempty)

variable {Nk L : ℝ} {W : ℕ} {ω : Fin W → ℝ} {ν : Fin W → Measure Ln}
    {E : Fin W → Set Ev} {B : Fin W → ℝ} {m : ℕ} {s r : ℕ → ℝ}
    {T : ℕ → ℕ} {nw : ℕ → ℝ} {gain κ : ℝ}
    {Mf Df q : ℕ} {α e : ℝ} {C : ℕ}
    {lev : Fin C → ℕ} {γ : Fin C → Fin W} {j : Fin C → ℕ}
    {R : Fin C → Po} {A : Fin C → Set Ln} {F : Fin C → Set Ev}
    {H : Fin W → Set Ev} {d : AtlasData W C}
    {f : ℝ → ℝ} {κ₁ δ₀ σ : ℝ} {Mp Dp : ℕ}
    {par : Fin C → Fin C} {c u : Fin C → P2}
    {Q : Fin C → Matrix (Fin 2) (Fin 2) ℝ}
    {lst : ℕ → Fin W → Ob → Finset (Fin C)}

set_option maxHeartbeats 1600000 in
/-- A genuine compatible FULL-prior capacity, WHEN established by
geometry, is sufficient to select a literal original packet. This lemma
does NOT infer that capacity or any window enclosure from intersection. -/
theorem AtlasData.Valid.original_packet_of_compatible_capacity
    [∀ w, IsFiniteMeasure (originalLaw ν E w)]
    (hpath : Ψ Nk L W ω ν E B f κ₁ m s δ₀ Mp Dp σ r T nw κ C lev par γ j c u Q R A F lst)
    (hd : d.Valid Nk L W ω ν E B m s r T nw gain κ Mf Df q α e C lev γ j R A F H)
    (hN : 1 ≤ Nk) (hL : 0 ≤ L) (hα : 0 ≤ α)
    (hj : ∀ a, j (d.Χ a) < 2^T d.i) (hHm : ∀ w, MeasurableSet (H w))
    (hH : ∀ w, H w ⊆ {p | ∃ b : Fin C, lev b = m-1 ∧ γ b = w ∧ p ∈ F b})
    (a : Fin d.C₂) (Source : Set Ev) (hSm : MeasurableSet Source)
    (hSF : Source ⊆ d.F₂ a ∩ H (γ (d.Χ a)))
    (iFine : ℕ) (hiFine : iFine < m)
    (hdeep : (2 : ℝ)^T d.i*Nk^(d.β*L+|nw d.i|+4*α) ≤ (2 : ℝ)^T iFine)
    {Kmass Kcapacity fSupport fFine : ℝ} (hKm : 0 < Kmass) (hKc : 0 < Kcapacity)
    (hmass : ENNReal.ofReal (Kmass*(((2 : ℝ)^T d.i)⁻¹*|Matrix.det (d.Q₂ a)|)*Nk^(-fSupport)) ≤
      originalLaw ν E (γ (d.Χ a)) Source)
    (hcapacity : (∑ b ∈ d.compatibleOriginalPackets lev γ F a Source iFine,
      ENNReal.ofReal (((2 : ℝ)^T iFine)⁻¹)*ν (γ (d.Χ a)) (A b)) ≤
        ENNReal.ofReal (Kcapacity*(((2 : ℝ)^T d.i)⁻¹*|Matrix.det (d.Q₂ a)|)*Nk^(-fFine))) :
    ∃ b : Fin C, lev b = iFine ∧ γ b = γ (d.Χ a) ∧ ν (γ b) (A b) ≠ 0 ∧
      MeasurableSet (Source ∩ F b) ∧ Source ∩ F b ⊆ d.F₂ a ∩ F b ∩ H (γ b) ∧
      ((ν (γ b)).prod volume) (Source ∩ F b) ≠ 0 ∧
      ENNReal.ofReal ((Kmass/(2*Kcapacity))*Nk^(-(fSupport-fFine)))*
        (ENNReal.ofReal (((2 : ℝ)^T iFine)⁻¹)*ν (γ b) (A b)) ≤
          ((ν (γ b)).prod volume) (Source ∩ F b) ∧
      Icc ((j b : ℝ)/(2 : ℝ)^T (lev b)) (((j b : ℝ)+1)/(2 : ℝ)^T (lev b)) ⊆
        Icc ((j (d.Χ a) : ℝ)/(2 : ℝ)^T d.i) (((j (d.Χ a) : ℝ)+1)/(2 : ℝ)^T d.i) := by
  classical
  let world := γ (d.Χ a)
  let μ := originalLaw ν E world
  let packets := d.compatibleOriginalPackets lev γ F a Source iFine
  let J := ↥packets
  let prior (b : J) := ENNReal.ofReal (((2 : ℝ)^T iFine)⁻¹)*ν world (A b)
  let mass (b : J) := μ (Source ∩ F b)
  let jac := ((2 : ℝ)^T d.i)⁻¹*|Matrix.det (d.Q₂ a)|
  let scale := ENNReal.ofReal (Kcapacity*jac*Nk^(-fFine))
  let density := (Kmass/Kcapacity)*Nk^(-(fSupport-fFine))
  have hN0 : 0 < Nk := zero_lt_one.trans_le hN
  have hdet := (hd.2.2.2.2.2.2.2.2.1 a).2.1.1
  have hJac : 0 < jac := mul_pos (by positivity) (abs_pos.mpr hdet)
  have hscale : scale ≠ 0 := by dsimp [scale]; positivity
  have hscalet : scale ≠ ⊤ := ENNReal.ofReal_ne_top
  have hden : 0 < density := by dsimp [density]; positivity
  have hmem (b : J) : lev b = iFine ∧ γ b = world ∧ (Source ∩ F b).Nonempty :=
    (Finset.mem_filter.mp b.property).2
  have hcover : Source ⊆ ⋃ b : J, Source ∩ F b := by
    intro p hp
    obtain ⟨b,hb,hw,hpb⟩ := original_level_cover hpath hH hiFine (hSF hp).2
    exact mem_iUnion.mpr ⟨⟨b,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hb,hw,⟨p,hp,hpb⟩⟩⟩,hp,hpb⟩
  have hprior : (∑' b : J, scale⁻¹*prior b) ≤ 1 := by
    rw [tsum_fintype,← Finset.mul_sum]
    apply (mul_le_mul' le_rfl ?_).trans_eq (ENNReal.inv_mul_cancel hscale hscalet)
    change (∑ b : packets, ENNReal.ofReal (((2 : ℝ)^T iFine)⁻¹)*ν world (A b)) ≤ scale
    have hh := hcapacity
    rw [← Finset.sum_coe_sort (d.compatibleOriginalPackets lev γ F a Source iFine)] at hh
    exact hh
  have hzero b (hz : prior b = 0) : mass b = 0 := by
    have hh : ν world (A b) = 0 := (mul_eq_zero.mp hz).resolve_left (by positivity)
    apply le_antisymm ?_ zero_le
    apply (Measure.restrict_apply_le _ _).trans
    have hs : Source ∩ F b ⊆ A b ×ˢ (univ : Set ℝ) := by
      intro p hp
      have hFb := (hpath.2.2.2.2.2.2.2 (b : Fin C)).2.2.2.2.2.2.2.2.2.2.2.2.1 p hp.2
      exact ⟨hFb.2.1,mem_univ _⟩
    exact (measure_mono hs).trans_eq (by rw [Measure.prod_prod,hh,zero_mul])
  have hidentity : ENNReal.ofReal density = scale⁻¹*
      ENNReal.ofReal (Kmass*jac*Nk^(-fSupport)) := by
    rw [mul_comm,← div_eq_mul_inv]
    dsimp only [scale]
    rw [← ENNReal.ofReal_div_of_pos (by positivity : 0 < Kcapacity*jac*Nk^(-fFine))]
    congr 1
    dsimp [density]
    rw [show -(fSupport-fFine) = -fSupport-(-fFine) by ring,Real.rpow_sub hN0]
    field_simp
  have htotal : ENNReal.ofReal density ≤ ∑' b : J, scale⁻¹*mass b := by
    rw [hidentity,tsum_fintype,← Finset.mul_sum]
    apply mul_le_mul' le_rfl
    exact hmass.trans ((measure_mono hcover).trans (measure_iUnion_fintype_le _ _))
  obtain ⟨b,hw,hp,hfloor⟩ := Submission.Obl.k4_scalar_graph_residual_discovery.exists_original_weighted_dense_component
    (fun _ : J => scale⁻¹) prior mass hden hprior htotal hzero
  have hworld := (hmem b).2.1
  have hFb : MeasurableSet (F b) := (hpath.2.2.2.2.2.2.2 (b : Fin C)).2.2.2.2.2.2.2.2.2.1
  have hsub : Source ∩ F b ⊆ E world := by
    intro p hp
    exact hd.selectedEvents_subset (fun _ => True) a ⟨True.intro,hSF hp.1⟩
  have hlaw : μ (Source ∩ F b) = ((ν world).prod volume) (Source ∩ F b) := by
    rw [show μ = ((ν world).prod volume).restrict (E world) from rfl,
      Measure.restrict_apply (hSm.inter hFb),inter_eq_left.mpr hsub]
  have hcoef : density/2 = (Kmass/(2*Kcapacity))*Nk^(-(fSupport-fFine)) := by dsimp [density]; ring
  have hfloor' : ENNReal.ofReal ((Kmass/(2*Kcapacity))*Nk^(-(fSupport-fFine)))*
      (ENNReal.ofReal (((2 : ℝ)^T iFine)⁻¹)*ν (γ b) (A b)) ≤
      ((ν (γ b)).prod volume) (Source ∩ F b) := by
    simpa only [hcoef,prior,mass,hlaw,hworld] using hfloor
  have hpriorPos : ν (γ b) (A b) ≠ 0 := by
    intro hz
    rw [hworld] at hz
    exact hp (by simp only [prior,hz,mul_zero])
  have hmassPos : ((ν (γ b)).prod volume) (Source ∩ F b) ≠ 0 := by
    exact ne_of_gt ((by positivity : 0 < ENNReal.ofReal ((Kmass/(2*Kcapacity))*Nk^(-(fSupport-fFine)))*
      (ENNReal.ofReal (((2 : ℝ)^T iFine)⁻¹)*ν (γ b) (A b))).trans_le hfloor')
  have hs : Source ∩ F b ⊆ d.F₂ a ∩ F b ∩ H (γ b) :=
    fun p hp => ⟨⟨(hSF hp.1).1,hp.2⟩,by simpa only [hworld] using (hSF hp.1).2⟩
  refine ⟨b,(hmem b).1,hworld,hpriorPos,hSm.inter hFb,hs,hmassPos,hfloor',?_⟩
  apply hd.source_block_contained hpath hN hL hα hj a b (Source ∩ F b)
    (fun p hp => (hs hp).1) hmassPos
  simpa only [(hmem b).1] using hdeep

end
end Submission.Obl.k4_profile_adapted_degree_reduction
