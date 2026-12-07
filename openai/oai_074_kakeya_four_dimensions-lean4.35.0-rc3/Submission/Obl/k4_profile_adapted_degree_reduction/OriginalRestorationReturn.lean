import Submission.Obl.k4_profile_adapted_degree_reduction.CompatibleOriginalSelection
import Submission.Obl.k4_physical_parent_potential_candidates.Restoration

namespace Submission.Obl.k4_profile_adapted_degree_reduction

open Set MeasureTheory MvPolynomial
open Submission.Obl.k4_physical_parent_potential_candidates (RestorationOutput)

noncomputable section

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

set_option maxHeartbeats 2000000 in
/-- Analytic restoration plus a GENUINE compatible full-prior capacity
returns literal cd on the original packet. The capacity is explicit and
must still be proved geometrically; no enclosure follows from touching. -/
theorem AtlasData.Valid.cd_of_restoration_and_compatible_capacity
    [∀ w, IsFiniteMeasure (originalLaw ν E w)]
    (hpath : Ψ Nk L W ω ν E B f κ₁ m s δ₀ Mp Dp σ r T nw κ C lev par γ j c u Q R A F lst)
    (hd : d.Valid Nk L W ω ν E B m s r T nw gain κ Mf Df q α e C lev γ j R A F H)
    (hN : 1 ≤ Nk) (hL : 0 ≤ L) (hα : 0 ≤ α) (hB : ∀ w, 0 < B w)
    (hj : ∀ a, j (d.Χ a) < 2^T d.i) (hHm : ∀ w, MeasurableSet (H w))
    (hH : ∀ w, H w ⊆ {p | ∃ b : Fin C, lev b = m-1 ∧ γ b = w ∧ p ∈ F b})
    (a : Fin d.C₂) (Source : Set Ev) (hSm : MeasurableSet Source)
    (hSF : Source ⊆ d.F₂ a ∩ H (γ (d.Χ a)))
    (Lines : Set Ln) (hLA : Lines ⊆ d.A₂ a)
    (iFine : ℕ) (hiFine : iFine < m)
    (hdeep : (2 : ℝ)^T d.i*Nk^(d.β*L+|nw d.i|+4*α) ≤ (2 : ℝ)^T iFine)
    {Kmass Kcapacity fSupport fFine Cr Mcoef width : ℝ}
    (hKm : 0 < Kmass) (hKc : 0 < Kcapacity) (hCr : 0 < Cr) (hw : 0 < width)
    (hmass : ENNReal.ofReal (Kmass*(((2 : ℝ)^T d.i)⁻¹*|Matrix.det (d.Q₂ a)|)*Nk^(-fSupport)) ≤
      originalLaw ν E (γ (d.Χ a)) Source)
    (hcapacity : (∑ b ∈ d.compatibleOriginalPackets lev γ F a Source iFine,
      ENNReal.ofReal (((2 : ℝ)^T iFine)⁻¹)*ν (γ (d.Χ a)) (A b)) ≤
        ENNReal.ofReal (Kcapacity*(((2 : ℝ)^T d.i)⁻¹*|Matrix.det (d.Q₂ a)|)*Nk^(-fFine)))
    (hrestore : RestorationOutput ((ν (γ (d.Χ a))).prod volume) Mcoef Cr (B (γ (d.Χ a)))
      width 1 (T d.i) (j (d.Χ a)) Lines Source)
    {Mc cc J D : ℕ} {d₁ ρ τ ag : ℝ}
    (hformat : Mcoef ≤ Nk^Mc) (hgain : gain ≤ ag) (hag : ag ≤ 1/8)
    (hroom : r iFine+2*ag*L ≤ L)
    (hwidthLo : δ Nk (r iFine+ag*L) ≤ width) (hwidthHi : width ≤ 2*δ Nk (r iFine+ag*L))
    (hsmall : 2*Cr ≤ Nk^(ρ*gain*L+τ))
    (hmassBudget : Nk^(-((d₁*ag+ρ*gain)*L)-τ) ≤
      ((Kmass/Cr)/(2*Kcapacity))*Nk^(-(fSupport-fFine))) :
    cd cc J D Nk L W ν B Mc d₁ ρ gain τ r T C lev γ j A H := by
  classical
  let world := γ (d.Χ a)
  let jac := ((2 : ℝ)^T d.i)⁻¹*|Matrix.det (d.Q₂ a)|
  have hN0 : 0 < Nk := zero_lt_one.trans_le hN
  have hdet := (hd.2.2.2.2.2.2.2.2.1 a).2.1.1
  have hJac : 0 < jac := mul_pos (by positivity) (abs_pos.mpr hdet)
  obtain ⟨Rtest,Aold,S0,hdeg,hcoef,hAold,hALines,hS0,hS0Source,hS0A,hwhole,hregular,hretain⟩ := hrestore
  simp only [mul_one] at hwhole
  have hS0F : S0 ⊆ d.F₂ a ∩ H world := hS0Source.trans hSF
  have hlaw (S' : Set Ev) (hS' : MeasurableSet S') (hs : S' ⊆ d.F₂ a ∩ H world) :
      originalLaw ν E world S' = ((ν world).prod volume) S' := by
    rw [originalLaw,Measure.restrict_apply hS',inter_eq_left.mpr]
    intro p hp
    exact hd.selectedEvents_subset (fun _ => True) a ⟨True.intro,hs hp⟩
  have hMass0 : ENNReal.ofReal ((Kmass/Cr)*jac*Nk^(-fSupport)) ≤ originalLaw ν E world S0 := by
    rw [hlaw S0 hS0 hS0F]
    have heq : (Kmass/Cr)*jac*Nk^(-fSupport) = (Kmass*jac*Nk^(-fSupport))/Cr := by ring
    rw [heq,ENNReal.ofReal_div_of_pos hCr]
    apply (ENNReal.div_le_iff (ne_of_gt (ENNReal.ofReal_pos.mpr hCr)) ENNReal.ofReal_ne_top).mpr
    have hh := (hmass.trans_eq (hlaw Source hSm hSF)).trans hretain
    simpa only [mul_comm] using hh
  have hpackets : d.compatibleOriginalPackets lev γ F a S0 iFine ⊆
      d.compatibleOriginalPackets lev γ F a Source iFine := by
    intro b hb
    obtain ⟨_,hl,hw,p,hp,hpF⟩ := Finset.mem_filter.mp hb
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hl,hw,p,hS0Source hp,hpF⟩
  have hcapacity0 : (∑ b ∈ d.compatibleOriginalPackets lev γ F a S0 iFine,
      ENNReal.ofReal (((2 : ℝ)^T iFine)⁻¹)*ν world (A b)) ≤
        ENNReal.ofReal (Kcapacity*jac*Nk^(-fFine)) :=
    (Finset.sum_le_sum_of_subset hpackets).trans hcapacity
  obtain ⟨b,hlev,hworld,hprior,hSb,hSbSub,hSbPos,hSbFloor,hblock⟩ :=
    hd.original_packet_of_compatible_capacity hpath hN hL hα hj hHm hH a S0 hS0 hS0F
      iFine hiFine hdeep (div_pos hKm hCr) hKc hMass0 hcapacity0
  let Anew := Aold ∩ A b
  have hAb : MeasurableSet (A b) := (hpath.2.2.2.2.2.2.2 b).2.2.2.2.2.2.2.2.1
  have hANew : MeasurableSet Anew := hAold.inter hAb
  have hCrSmall : Cr ≤ Nk^(ρ*gain*L+τ) := by linarith
  have hdelta : 0 < δ Nk (r iFine+ag*L) := by dsimp [δ]; positivity
  have hvalue : Cr*width ≤ Nk^(ρ*gain*L+τ)*δ Nk (r iFine+ag*L) := by
    have hh := mul_le_mul_of_nonneg_left hwidthHi hCr.le
    nlinarith [mul_le_mul_of_nonneg_right hsmall hdelta.le]
  have hcurv : Cr*(B (γ b))^2/width ≤ Nk^(ρ*gain*L+τ)*(B (γ b))^2/δ Nk (r iFine+ag*L) := by
    calc
      _ ≤ Cr*(B (γ b))^2/δ Nk (r iFine+ag*L) := div_le_div_of_nonneg_left (by positivity) hdelta hwidthLo
      _ ≤ _ := by gcongr
  have hmassTarget : ENNReal.ofReal (Nk^(-((d₁*ag+ρ*gain)*L)-τ)/(2 : ℝ)^T (lev b))*ν (γ b) (A b) ≤
      ((ν (γ b)).prod volume) (S0 ∩ F b) := by
    rw [hlev,div_eq_mul_inv,ENNReal.ofReal_mul (by positivity : 0 ≤ Nk^(-((d₁*ag+ρ*gain)*L)-τ)),mul_assoc]
    exact (mul_le_mul' (ENNReal.ofReal_le_ofReal hmassBudget) le_rfl).trans hSbFloor
  apply Or.inl
  refine ⟨b,ag,hgain,hag,(by simpa only [hlev] using hroom),Rtest,Anew,hdeg,
    (fun e => (hcoef e).trans hformat),hANew,inter_subset_right,?_,?_⟩
  · intro l hl t ht
    have hh := hwhole l hl.1 t (hblock ht)
    refine ⟨hh.1.trans ?_,hh.2.1.trans ?_,hh.2.2.trans ?_⟩
    · simpa only [hlev] using hvalue
    · simpa only [hworld] using mul_le_mul_of_nonneg_right hCrSmall (hB world).le
    · simpa only [hworld,hlev] using hcurv
  · apply hmassTarget.trans
    apply measure_mono
    intro p hp
    have hpF := (hSbSub hp).1.2
    have horiginal := (hpath.2.2.2.2.2.2.2 b).2.2.2.2.2.2.2.2.2.2.2.2.1 p hpF
    refine ⟨(hSbSub hp).2,⟨hS0A p hp.1,horiginal.2.1⟩,horiginal.2.2.1,?_⟩
    have hh := hregular p hp.1
    have hbnd := (div_le_div_of_nonneg_left (hB world).le hCr hCrSmall).trans hh
    simpa only [hworld,Submission.Obl.k4_physical_parent_potential_candidates.xp] using hbnd

end
end Submission.Obl.k4_profile_adapted_degree_reduction
