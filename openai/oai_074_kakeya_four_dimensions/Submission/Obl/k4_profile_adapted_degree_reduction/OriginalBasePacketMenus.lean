import Submission.Obl.k4_profile_adapted_degree_reduction.OriginalCompactCellMenus
import Submission.Obl.k4_profile_adapted_degree_reduction.NativeHiddenBinLists
import Submission.Obl.k4_profile_adapted_degree_reduction.BasePacketMenus
import Submission.Obl.k4_profile_adapted_degree_reduction.CoarseQueryPruning
import Submission.Obl.k4_finite_positive_mixed_cover_realization.TimeNumerics

namespace Submission.Obl.k4_profile_adapted_degree_reduction

open Set MeasureTheory Classical
open Submission.Lib.K4ChartLifting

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

/-- A single arbitrarily small ORIGINAL-world exception and a common
mesh ceiling give bounded original packet menus on the actual BASE
cells for every later fixed potential window of every atlas chart.
The exception and ceiling precede the choice of source and window. -/
theorem AtlasData.Valid.original_base_packet_menus
    [∀ w, IsFiniteMeasure (originalLaw ν E w)]
    (hpath : Ψ Nk L W ω ν E B f κ₁ m s δ₀ Mp Dp σ r T nw κ C
      lev par γ j c u Q R A F lst)
    (hd : d.Valid Nk L W ω ν E B m s r T nw gain κ Mf Df q α e C lev γ j R A F H)
    (hN : 1 ≤ Nk) (hB : ∀ w, 0 < B w) (hα : 0 ≤ α)
    (hωcap : ∀ w, ω w ≤ 1) (hj : ∀ a, j (d.Χ a) < 2^T d.i)
    (iFine : ℕ) (hr : 0 ≤ r iFine) (queryDepth : ℝ) (hrQuery : r iFine ≤ queryDepth)
    {windowSlack : ℝ} (hs : 0 ≤ windowSlack) {loss : ENNReal} (hloss : loss ≠ 0) :
    ∃ bad : Fin W → Set Ev, (∀ w, MeasurableSet (bad w)) ∧
      (∑ w,ENNReal.ofReal (ω w)*originalLaw ν E w (bad w)) ≤ loss ∧
      ∃ meshMax : ℝ, 0 < meshMax ∧ ∀ mesh : ℝ, 0 < mesh → mesh ≤ meshMax →
        ∀ (a : Fin d.C₂) (Source : Set Ev) (center : ℝ), Source ⊆ d.F₂ a →
          (∀ p ∈ Source, |MvPolynomial.eval (graphPoint p.1 p.2) (R (d.Χ a))-
            MvPolynomial.eval (fun i : Fin 3 => graphPoint p.1 p.2 i.castSucc) (d.P₂ a)-center| ≤
              windowSlack*δ Nk queryDepth) →
          ∃ menus : (Fin 3 → ℤ) → Finset (Fin C),
            (∀ code, ((menus code).card : ℝ) ≤
              (16*(1+(2*Nk^α+windowSlack+2)^2))*(⌈κ⌉₊ : ℝ)) ∧
            ∀ b : Fin C, lev b = iFine → γ b = γ (d.Χ a) →
              ∀ p ∈ Source ∩ F b, p ∉ bad (γ (d.Χ a)) →
                b ∈ menus (d.nativeCell T j γ B (δ Nk queryDepth) mesh a p) := by
  classical
  let μ := originalLaw ν E
  let world (a : Fin d.C₂) := γ (d.Χ a)
  let denom : ENNReal := (d.C₂ : ENNReal)+1
  let ε := loss/denom
  have hden0 : denom ≠ 0 := by positivity
  have hdent : denom ≠ ⊤ := by finiteness
  have hε : ε ≠ 0 := by simp only [ε,ne_eq,ENNReal.div_eq_zero_iff]; tauto
  have hq a : (d.frameOf T j a).q ≠ 0 := by dsimp [AtlasData.frameOf]; positivity
  have hD a : IsUnit (d.frameOf T j a).D.det :=
    isUnit_iff_ne_zero.mpr (hd.2.2.2.2.2.2.2.2.1 a).2.1.1
  have hdata (a : Fin d.C₂) := original_packet_compact_cell_menus hpath hN (world a) iFine
    hr queryDepth hrQuery (d.frameOf T j a) (hq a) (hD a) hε
  choose K omitted hOm hLoss hPackets mPacket hmPacket hPacketGrid using hdata
  have hw : 0 < δ Nk queryDepth := by dsimp [δ]; positivity
  have hhidden (a : Fin d.C₂) := hd.exists_native_hidden_list_mesh hN hB hα hj a hw hs
  choose mHidden hmHidden hHidden using hhidden
  obtain ⟨meshMax,hmMax,_,hmin⟩ :=
    Submission.Obl.k4_finite_positive_mixed_cover_realization.finite_pos_lower
      (fun a => min (mPacket a) (mHidden a)) (fun a => lt_min (hmPacket a) (hmHidden a))
  let bad := worldOmission world omitted
  have hbudget : (∑ a,ENNReal.ofReal (ω (world a))*μ (world a) (omitted a)) ≤ loss := by
    have hweight a : ENNReal.ofReal (ω (world a)) ≤ 1 := by
      simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal (hωcap (world a))
    calc
      _ ≤ ∑ _a : Fin d.C₂, ε := Finset.sum_le_sum (fun a _ =>
        (mul_le_mul' (hweight a) (hLoss a)).trans_eq (one_mul _))
      _ = (d.C₂ : ENNReal)*ε := by simp
      _ ≤ denom*ε := mul_le_mul' (by dsimp [denom]; exact le_add_right le_rfl) le_rfl
      _ = loss := by dsimp only [ε]; exact ENNReal.mul_div_cancel hden0 hdent
  refine ⟨bad,worldOmission_measurable world omitted hOm,
    (worldOmission_mass μ (fun w => ENNReal.ofReal (ω w)) world omitted).trans hbudget,
    meshMax,hmMax,?_⟩
  intro mesh hm hsmall a Source center hSource hfit
  have hmP : mesh ≤ mPacket a := hsmall.trans ((hmin a).trans (min_le_left _ _))
  have hmH : mesh ≤ mHidden a := hsmall.trans ((hmin a).trans (min_le_right _ _))
  obtain ⟨lists,hlist,hknown⟩ := hHidden a mesh hm hmH Source center hSource hfit
  refine ⟨basePacketMenu (K a) mesh lists,
    basePacketMenu_card (K a) mesh lists (hPacketGrid a mesh hm hmP) hlist,?_⟩
  intro b hb hw p hp hnot
  let Fsel (b : Fin C) : Set Ev := if lev b = iFine ∧ γ b = world a then F b else ∅
  have hK : ∀ b p, p ∈ Source ∩ Fsel b → p ∉ omitted a →
      NativeObservation.transform (d.frameOf T j a) (obs (B (world a)) (δ Nk queryDepth) p) ∈ K a b := by
    intro b p hp hn
    have hcond : lev b = iFine ∧ γ b = world a := by
      by_contra hn
      simpa only [Fsel,ite_eq_right hn,mem_empty_iff_false] using hp.2
    have hpF : p ∈ F b := by simpa only [Fsel,ite_eq_left hcond] using hp.2
    exact (hPackets a b).2.2 p hpF hcond.1 hcond.2 hn
  have hnot' : p ∉ omitted a := fun hn => hnot ⟨a,rfl,hn⟩
  rw [d.nativeCell_eq_baseLineCode]
  apply original_packet_mem_basePacketMenu (d.frameOf T j a) (B (world a)) (δ Nk queryDepth)
    mesh (K a) Fsel Source (omitted a) lists hK ?_ b p ?_ hnot'
  · intro p hp
    simpa only [d.nativeCell_eq_baseLineCode] using hknown p hp
  · have hcond : lev b = iFine ∧ γ b = world a := ⟨hb,hw⟩
    exact ⟨hp.1,by simpa only [Fsel,ite_eq_left hcond] using hp.2⟩

end
end Submission.Obl.k4_profile_adapted_degree_reduction
