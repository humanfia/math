import Submission.Obl.k4_profile_adapted_degree_reduction.AtlasData
import Submission.Lib.K4XInterface.Charts

namespace Submission.Obl.k4_profile_adapted_degree_reduction

open Set MeasureTheory
open Submission.Lib.K4XInterface

noncomputable section

open Classical in
/-- Reindex an actual finite family, retaining its ORIGINAL parent map. -/
def AtlasData.ofFamily {ι : Type} [Fintype ι] {W C : ℕ}
    (i : ℕ) (β : ℝ) (parent : ι → Fin C) (γ : Fin C → Fin W)
    (c₂ u₂ : ι → P2) (Q₂ : ι → Matrix (Fin 2) (Fin 2) ℝ)
    (A₂ : ι → Set Ln) (F₂ : ι → Set Ev) (P₂ : ι → MvPolynomial (Fin 3) ℝ)
    (B : Fin W → ℝ) (Nk L : ℝ) : AtlasData W C where
  i := i
  β := β
  C₂ := Fintype.card ι
  Χ := parent ∘ (Fintype.equivFin ι).symm
  c₂ := c₂ ∘ (Fintype.equivFin ι).symm
  u₂ := u₂ ∘ (Fintype.equivFin ι).symm
  Q₂ := Q₂ ∘ (Fintype.equivFin ι).symm
  A₂ := A₂ ∘ (Fintype.equivFin ι).symm
  F₂ := F₂ ∘ (Fintype.equivFin ι).symm
  P₂ := P₂ ∘ (Fintype.equivFin ι).symm
  lst₂ := fun w o => (Finset.univ.filter fun b => γ (parent b) = w ∧
    ∃ p ∈ F₂ b, obs (B w) (δ Nk L) p = o).map (Fintype.equivFin ι).toEmbedding

open Classical in
/-- Packaging a finite geometric family into the exact frozen atlas does not
alter mass, lists, deep original-packet multiplicity, or the original prior. -/
theorem AtlasData.ofFamily_valid
    {ι : Type} [Fintype ι] {Nk L : ℝ} {W C : ℕ} {ω : Fin W → ℝ}
    {ν : Fin W → Measure Ln} {E : Fin W → Set Ev} {B : Fin W → ℝ}
    {m : ℕ} {s r : ℕ → ℝ} {T : ℕ → ℕ} {nw : ℕ → ℝ} {gain κ : ℝ}
    {Mf Df q : ℕ} {α e : ℝ} {lev : Fin C → ℕ} {γ : Fin C → Fin W}
    {j : Fin C → ℕ} {R : Fin C → Po} {A : Fin C → Set Ln}
    {F : Fin C → Set Ev} {H : Fin W → Set Ev}
    (i : ℕ) (β : ℝ) (parent : ι → Fin C)
    (c₂ u₂ : ι → P2) (Q₂ : ι → Matrix (Fin 2) (Fin 2) ℝ)
    (A₂ : ι → Set Ln) (F₂ : ι → Set Ev) (P₂ : ι → MvPolynomial (Fin 3) ℝ)
    (hi : i < m) (hs : 1/4 ≤ s i) (hs' : s i ≤ 1/2) (hβ : 0 < β) (hβ' : β ≤ gain)
    (hcard : (Fintype.card ι : ℝ) ≤ Nk^Mf)
    (hdisj : ∀ b b', b ≠ b' → γ (parent b) = γ (parent b') →
      j (parent b) = j (parent b') → Disjoint (A₂ b) (A₂ b'))
    (hlist : ∀ w o, ((Finset.univ.filter fun b => γ (parent b) = w ∧
      ∃ p ∈ F₂ b, obs (B w) (δ Nk L) p = o).card : ℝ) ≤ Nk^α)
    (hlev : ∀ b, lev (parent b) = i)
    (hchart : ∀ b, gchart Nk Mf Df (Nk^α) (T i) (j (parent b) : ℝ) (r i)
      (B (γ (parent b))) (E (γ (parent b))) (c₂ b) (u₂ b) (Q₂ b) (R (parent b)) (A₂ b) (F₂ b) True)
    (hA : ∀ b, A₂ b ⊆ A (parent b)) (hF : ∀ b, F₂ b ⊆ F (parent b))
    (hdet : ∀ b, Nk^(-(nw i+β*L+α)) ≤ |(Q₂ b).det| * (4 : ℝ)^T i ∧
      |(Q₂ b).det| * (4 : ℝ)^T i ≤ Nk^(-(nw i+β*L)))
    (hP : ∀ b, (P₂ b).totalDegree ≤ q ∧ ∀ a, |(P₂ b).coeff a| ≤ Nk^Mf)
    (hfit : ∀ b, ∀ l ∈ A₂ b,
      ∀ t ∈ Icc ((j (parent b) : ℝ)/(2 : ℝ)^T i) (((j (parent b) : ℝ)+1)/(2 : ℝ)^T i),
      |(MvPolynomial.eval (xp l t) (R (parent b))-
          MvPolynomial.eval (fun a : Fin 3 => xp l t a.castSucc) (P₂ b))-
        (MvPolynomial.eval (xp l ((j (parent b) : ℝ)/(2 : ℝ)^T i)) (R (parent b))-
          MvPolynomial.eval (fun a : Fin 3 => xp l ((j (parent b) : ℝ)/(2 : ℝ)^T i) a.castSucc) (P₂ b))| ≤
        Nk^α*δ Nk (r i+e*(Real.log ((2 : ℝ)^T i)/Real.log Nk)))
    (hdeep : ∀ b : Fin C, i < lev b →
      (2 : ℝ)^T i*Nk^(β*L+|nw i|+4*α) ≤ (2 : ℝ)^T (lev b) →
      (({a : ι | γ (parent a) = γ b ∧ (F₂ a ∩ F b).Nonempty}).ncard : ℝ) ≤ Nk^α)
    (hmass : ENNReal.ofReal (Nk^(-α)*κ⁻¹/16) ≤
      ∑ b, ENNReal.ofReal (ω (γ (parent b)))*((ν (γ (parent b))).prod volume) (F₂ b ∩ H (γ (parent b)))) :
    (AtlasData.ofFamily i β parent γ c₂ u₂ Q₂ A₂ F₂ P₂ B Nk L).Valid
      Nk L W ω ν E B m s r T nw gain κ Mf Df q α e C lev γ j R A F H := by
  classical
  let equiv := Fintype.equivFin ι
  refine ⟨hi, hs, hs', hβ, hβ', hcard, ?_, ?_, ?_, ?_, ?_⟩
  · intro b b' hne hw ht
    exact hdisj (equiv.symm b) (equiv.symm b')
      (fun h => hne (equiv.symm.injective h)) hw ht
  · intro w o
    simpa only [ofFamily, Finset.card_map] using hlist w o
  · intro b
    let a := equiv.symm b
    obtain ⟨h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,_⟩ := hchart a
    refine ⟨hlev a, ⟨h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,?_⟩,
      hA a, hF a, (hdet a).1, (hdet a).2, (hP a).1, (hP a).2, hfit a⟩
    intro p hp
    apply Finset.mem_map.mpr
    refine ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl, p, hp, rfl⟩, ?_⟩
    exact equiv.apply_symm_apply b
  · intro b hb ht
    have heq : ({a : Fin (Fintype.card ι) |
        γ (parent (equiv.symm a)) = γ b ∧ (F₂ (equiv.symm a) ∩ F b).Nonempty}).ncard =
        ({a : ι | γ (parent a) = γ b ∧ (F₂ a ∩ F b).Nonempty}).ncard := by
      let S : Set ι := {a | γ (parent a) = γ b ∧ (F₂ a ∩ F b).Nonempty}
      change (equiv.symm ⁻¹' S).ncard = S.ncard
      exact Set.ncard_preimage_of_injective_subset_range equiv.symm.injective (by simp)
    change (({a : Fin (Fintype.card ι) | γ (parent (equiv.symm a)) = γ b ∧
      (F₂ (equiv.symm a) ∩ F b).Nonempty}).ncard : ℝ) ≤ Nk^α
    rw [heq]
    exact hdeep b hb ht
  · exact hmass.trans_eq ((Fintype.sum_equiv equiv.symm _ _ (fun _ => rfl)).symm)

end
end Submission.Obl.k4_profile_adapted_degree_reduction
