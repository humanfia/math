import Submission.Obl.k4_profile_adapted_degree_reduction.BroadOriginalGroups
import Submission.Obl.k4_profile_adapted_degree_reduction.CoarseGroupCaps

namespace Submission.Obl.k4_profile_adapted_degree_reduction

open Set MeasureTheory
open Submission.Lib.K4PotentialPlaneMenus Submission.Lib.K4PotentialStripAtlas

noncomputable section

/-- A positive WHOLE fine component inside a coarse original source.
It retains its own unchanged efficient line prior, same-grid strip caps
and genuine fine-group witnesses. No continuous normalized fine cap is
asserted; its mass-free occupied-cell floor follows from actual MK. -/
def AtlasData.FineOriginalPiece {W C : ℕ} (d : AtlasData W C)
    (Nk α e g : ℝ) (q : ℕ) (r : ℕ → ℝ) (T : ℕ → ℕ) (j : Fin C → ℕ)
    (γ : Fin C → Fin W) (R : Fin C → Po) (H : Fin W → Set Ev) (B : Fin W → ℝ)
    (ν : Fin W → Measure Ln) (E : Fin W → Set Ev)
    (aL mesh : ℝ) (a : Fin d.C₂) (Source : Set Ev) : Prop :=
  ∃ fineCenter : ℝ, ∃ Sf Uf : Set Ev, ∃ Λf : Set Ln,
    MeasurableSet Sf ∧ MeasurableSet Uf ∧ MeasurableSet Λf ∧
    Sf ⊆ Source ∧ Uf ⊆ d.F₂ a ∩ H (γ (d.Χ a)) ∧ Sf ⊆ Uf ∧
    Λf ⊆ d.A₂ a ∧ Sf ⊆ Prod.fst ⁻¹' Λf ∧
    originalLaw ν E (γ (d.Χ a)) Sf ≠ 0 ∧
    (ENNReal.ofReal (Nk^(-100*α))*ENNReal.ofReal (((2 : ℝ)^T d.i)⁻¹))*
      ν (γ (d.Χ a)) Λf ≤ 2*originalLaw ν E (γ (d.Χ a)) Sf ∧
    (∀ p ∈ Uf, ∀ t ∈ Icc ((j (d.Χ a) : ℝ)/(2 : ℝ)^T d.i)
      (((j (d.Χ a) : ℝ)+1)/(2 : ℝ)^T d.i),
      |MvPolynomial.eval (x p.1 t) (R (d.Χ a))-
        MvPolynomial.eval (fun i => x p.1 t i.castSucc) (d.P₂ a)-fineCenter| ≤
        5*d.originalFitError Nk r T α e) ∧
    (∀ state (normal : P2) (offset : ℝ), ‖normal‖ = 1 →
      originalLaw ν E (γ (d.Χ a))
        ((Sf ∩ (d.nativeCell T j γ B aL mesh a) ⁻¹' {state}) ∩
          {p | |inner ℝ normal
            (CoarsePlaneAssignments.nativeVelocity (d.frameOf T j a) p.1)-offset| ≤
              Nk^(-(narrowPowerCost q : ℝ)*g)}) ≤
      (2*ENNReal.ofReal (Nk^(-20*α)))*originalLaw ν E (γ (d.Χ a))
        (Sf ∩ (d.nativeCell T j γ B aL mesh a) ⁻¹' {state})) ∧
    ∃ hq : 2 ≤ q, ∀ p ∈ Sf, d.ManyJetsAt (2*q+1) Nk α e r T j γ B aL mesh
      (Nk^(-(narrowPowerCost q : ℝ)*g)) q hq a Uf p

/-- Keeping the fine component inside a larger coarse source changes
none of its own source, witnesses, line prior or cell bounds. -/
theorem AtlasData.FineOriginalPiece.mono_source
    {W C : ℕ} {d : AtlasData W C} {Nk α e g : ℝ} {q : ℕ} {r : ℕ → ℝ} {T : ℕ → ℕ}
    {j : Fin C → ℕ} {γ : Fin C → Fin W} {R : Fin C → Po} {H : Fin W → Set Ev}
    {B : Fin W → ℝ} {ν : Fin W → Measure Ln} {E : Fin W → Set Ev}
    {aL mesh : ℝ} {a : Fin d.C₂} {Source Source' : Set Ev}
    (h : d.FineOriginalPiece Nk α e g q r T j γ R H B ν E aL mesh a Source)
    (hSS : Source ⊆ Source') :
    d.FineOriginalPiece Nk α e g q r T j γ R H B ν E aL mesh a Source' := by
  rcases h with ⟨cf,Sf,Uf,Λf,hm,hu,hl,hs,hrest⟩
  exact ⟨cf,Sf,Uf,Λf,hm,hu,hl,hs.trans hSS,hrest⟩

variable {Nk L : ℝ} {W : ℕ} {ω : Fin W → ℝ} {ν : Fin W → Measure Ln}
    {E : Fin W → Set Ev} {B : Fin W → ℝ} {m : ℕ} {s r : ℕ → ℝ}
    {T : ℕ → ℕ} {nw : ℕ → ℝ} {gain κ : ℝ}
    {Mf Df q : ℕ} {α e g : ℝ} {C : ℕ}
    {lev : Fin C → ℕ} {γ : Fin C → Fin W} {j : Fin C → ℕ}
    {R : Fin C → Po} {A : Fin C → Set Ln} {F : Fin C → Set Ev}
    {H : Fin W → Set Ev} {d : AtlasData W C}

/-- Every actual positive efficient fine group supplies the discovery
component before any whole-group coarsening. -/
theorem AtlasData.Valid.fine_piece_of_efficient_fine_group
    (hd : d.Valid Nk L W ω ν E B m s r T nw gain κ Mf Df q α e C lev γ j R A F H)
    (hN : 1 ≤ Nk) (hj : ∀ b, j (d.Χ b) < 2^T d.i)
    (G : Finset ℤ) (a : Fin d.C₂ × G) (aL mesh : ℝ)
    (Sf Uf : Set Ev) (Λf : Set Ln)
    (hSm : MeasurableSet Sf) (hUm : MeasurableSet Uf) (hΛm : MeasurableSet Λf)
    (hUS : Uf ⊆ d.groupSource T j R γ hj (fun _ => True) H
      (4*d.originalFitError Nk r T α e) G a)
    (hSU : Sf ⊆ Uf)
    (hΛA : Λf ⊆ d.A₂ a.1) (hSΛ : Sf ⊆ Prod.fst ⁻¹' Λf)
    (hpos : originalLaw ν E (γ (d.Χ a.1)) Sf ≠ 0)
    (hprior : (ENNReal.ofReal (Nk^(-100*α))*ENNReal.ofReal (((2 : ℝ)^T d.i)⁻¹))*
      ν (γ (d.Χ a.1)) Λf ≤ 2*originalLaw ν E (γ (d.Χ a.1)) Sf)
    (hcap : ∀ state (normal : P2) (offset : ℝ), ‖normal‖ = 1 →
      originalLaw ν E (γ (d.Χ a.1))
        ((Sf ∩ (d.nativeCell T j γ B aL mesh a.1) ⁻¹' {state}) ∩
          {p | |inner ℝ normal (CoarsePlaneAssignments.nativeVelocity (d.frameOf T j a.1) p.1)-offset| ≤
            Nk^(-(narrowPowerCost q : ℝ)*g)}) ≤
      (2*ENNReal.ofReal (Nk^(-20*α)))*originalLaw ν E (γ (d.Χ a.1))
        (Sf ∩ (d.nativeCell T j γ B aL mesh a.1) ⁻¹' {state}))
    (hq : 2 ≤ q)
    (hjets : ∀ p ∈ Sf, d.ManyJetsAt (2*q+1) Nk α e r T j γ B aL mesh
      (Nk^(-(narrowPowerCost q : ℝ)*g)) q hq a.1 Uf p) :
    d.FineOriginalPiece Nk α e g q r T j γ R H B ν E aL mesh a.1 Sf := by
  refine ⟨(a.2 : ℤ)*(4*d.originalFitError Nk r T α e),Sf,Uf,Λf,hSm,hUm,hΛm,
    subset_rfl,(fun p hp => (hUS hp).1.2),hSU,hΛA,hSΛ,hpos,hprior,?_,hcap,hq,hjets⟩
  intro p hp t ht
  have hFitPos : 0 < d.originalFitError Nk r T α e := by
    have hN0 : 0 < Nk := zero_lt_one.trans_le hN
    dsimp [AtlasData.originalFitError,δ]
    positivity
  have hline := hd.groupSource_subset_groupLines hj (fun _ => True)
    (4*d.originalFitError Nk r T α e) G a (hUS hp)
  have hh := hd.coarse_group_whole_block_fit hj (by positivity : 0 < 4*d.originalFitError Nk r T α e)
    G a p.1 hline t ht
  convert hh using 1 <;> ring

end
end Submission.Obl.k4_profile_adapted_degree_reduction
