import Submission.Obl.k4_profile_adapted_degree_reduction.OriginalNormalizedCap
import Submission.Obl.k4_profile_adapted_degree_reduction.BroadDeepSource
import Submission.Obl.k4_profile_adapted_degree_reduction.ProblemGridCuts
import Submission.Obl.k4_profile_adapted_degree_reduction.OriginalTimeBlocks

namespace Submission.Obl.k4_profile_adapted_degree_reduction

open Set MeasureTheory

noncomputable section

/-- Original group assignments and genuine same-group jet witnesses on a
selected packet source. Groups are retained as actual finite data. -/
def AtlasData.GroupedJetsOn {W C : ℕ} (d : AtlasData W C)
    (Nk α e g : ℝ) (q : ℕ) (hq : 2 ≤ q)
    (r : ℕ → ℝ) (T : ℕ → ℕ) (j : Fin C → ℕ) (γ : Fin C → Fin W)
    (R : Fin C → Po) (H : Fin W → Set Ev) (B : Fin W → ℝ)
    (hj : ∀ b, j (d.Χ b) < 2^T d.i) (aL : ℝ)
    (a : Fin d.C₂) (Source : Set Ev) : Prop :=
  ∃ G : Finset ℤ, ∃ U V : (Fin d.C₂ × G) → Set Ev,
    (∀ a', MeasurableSet (U a') ∧
      U a' ⊆ d.groupSource T j R γ hj (fun _ => True) H
        (4*d.originalFitError Nk r T α e) G a') ∧
    (∀ p ∈ Source, ∃ g' : G, p ∈ V (a, g') ∧ V (a, g') ⊆ U (a, g') ∧
      d.ManyJetsAt (2*q+1) Nk α e r T j γ B aL
        (Nk^(-(narrowPowerCost q : ℝ)*g)) (Nk^(-(narrowPowerCost q : ℝ)*g))
        q hq a (U (a, g')) p)

/-- A concrete source in a true original packet, with whole-block containment,
full prior reference, normalized native cap and actual grouped witnesses. -/
def AtlasData.BroadPacketSource {W C : ℕ} (d : AtlasData W C)
    (Nk L α e gain κ₁ S : ℝ) (q : ℕ) (hq : 2 ≤ q) (m : ℕ)
    (s r : ℕ → ℝ) (T : ℕ → ℕ) (lev j : Fin C → ℕ) (γ : Fin C → Fin W)
    (R : Fin C → Po) (A : Fin C → Set Ln) (F : Fin C → Set Ev)
    (H : Fin W → Set Ev) (B ω : Fin W → ℝ) (ν : Fin W → Measure Ln) (E : Fin W → Set Ev)
    (hj : ∀ a, j (d.Χ a) < 2^T d.i) : Prop :=
    ∃ a : Fin d.C₂, ∃ b : Fin C, ∃ Source : Set Ev,
      lev b < m ∧ d.i < lev b ∧
      4*gain/κ₁ ≤ s (lev b)-s d.i ∧ s (lev b)-s d.i ≤ 5*gain/κ₁ ∧
      r (lev b)+2*gain*L ≤ L ∧ γ (d.Χ a) = γ b ∧
      ENNReal.ofReal (ω (γ b)) ≠ 0 ∧ ν (γ b) (A b) ≠ 0 ∧
      MeasurableSet Source ∧ Source ⊆ d.F₂ a ∩ F b ∩ H (γ b) ∧
      ENNReal.ofReal (Nk^(-6*α)) *
        (ENNReal.ofReal (((2 : ℝ)^T (lev b))⁻¹)*ν (γ b) (A b)) ≤
          ((ν (γ b)).prod volume) Source ∧
      Icc ((j b : ℝ)/(2 : ℝ)^T (lev b)) (((j b : ℝ)+1)/(2 : ℝ)^T (lev b)) ⊆
        Icc ((j (d.Χ a) : ℝ)/(2 : ℝ)^T d.i) (((j (d.Χ a) : ℝ)+1)/(2 : ℝ)^T d.i) ∧
      ((originalLaw ν E (γ b)).restrict Source).map (d.nativeBasePoint T j a) ≤
        (ENNReal.ofReal (Nk^((30+10/κ₁+S)*(gain*L)))*
          originalLaw ν E (γ b) Source) • volume ∧
      d.GroupedJetsOn Nk α e (gain*L) q hq r T j γ R H B hj (δ Nk L) a Source

variable {N K : ℕ → ℝ} {L dDim S η : ℝ} {W : ℕ → ℕ}
    {ω : (k : ℕ) → Fin (W k) → ℝ}
    {ν : (k : ℕ) → Fin (W k) → Measure Ln}
    {E : (k : ℕ) → Fin (W k) → Set Ev}
    {P : (k : ℕ) → Fin (W k) → Po} {B : (k : ℕ) → Fin (W k) → ℝ}
    {f : ℝ → ℝ} {g : (k : ℕ) → Fin (W k) → ℝ → Ob → ENNReal}
    {G : (k : ℕ) → Fin (W k) → ℝ → (Ob × (Fin 2 → ℤ)) → ENNReal}

set_option maxHeartbeats 1800000 in
/-- A literal broad family in the original problem yields a real deep
original packet source with its full prior floor and a normalized native
base cap. All geometry, time, laws and witnesses are supplied by the inputs. -/
theorem original_broad_deep_source_cap
    (hp : pb N K L dDim S η W ω ν E P B f g G) (k : ℕ)
    {m Mp Dp Mf Df q C : ℕ} {s r : ℕ → ℝ} {T : ℕ → ℕ} {nw : ℕ → ℝ}
    {κ₁ ρ gain δ₀ u0 κ α e uAng ζ σ : ℝ}
    {lev : Fin C → ℕ} {parent : Fin C → Fin C}
    {γ : Fin C → Fin (W k)} {j : Fin C → ℕ} {c u : Fin C → P2}
    {Q : Fin C → Matrix (Fin 2) (Fin 2) ℝ} {R : Fin C → Po}
    {A : Fin C → Set Ln} {F : Fin C → Set Ev}
    {lst : ℕ → Fin (W k) → Ob → Finset (Fin C)} {H : Fin (W k) → Set Ev}
    {dd : AtlasData (W k) C}
    (hpath : Ψ (N k) L (W k) (ω k) (ν k) (E k) (B k) f κ₁ m s δ₀ Mp Dp σ r T nw κ C
      lev parent γ j c u Q R A F lst)
    (hd : dd.Valid (N k) L (W k) (ω k) (ν k) (E k) (B k) m s r T nw gain κ Mf Df q α e
      C lev γ j R A F H)
    (hq : 2 ≤ q) (hκ₁ : 0 < κ₁) (hκ₁1 : κ₁ ≤ 1) (he : 0 < e) (he8 : e ≤ 1/8)
    (hgrid : Ο κ₁ ρ m s gain δ₀ u0) (hge : gain ≤ e*κ₁^2/64)
    (hα : 0 ≤ α) (hαg : α ≤ gain*L/100) (hκcap : κ ≤ (N k)^α) (hlarge : 32 ≤ (N k)^α)
    (hζ : ζ ≤ S*(gain*L))
    (hj : ∀ a, j (dd.Χ a) < 2^T dd.i)
    (hH : ∀ w, H w ⊆ {p | ∃ b : Fin C, lev b = m-1 ∧ γ b = w ∧ p ∈ F b})
    (hbroad : dd.BroadOriginalGroups (N k) α e (gain*L) q hq r T j γ R H (B k) (ω k)
      (ν k) (E k) hj (δ (N k) L)
      (originalPreparationBad (N k) L S uAng ζ (B k) f
        (fun i : Fin m => s i*L) (g k) (G k))) :
    ∃ a : Fin dd.C₂, ∃ b : Fin C, ∃ Source : Set Ev,
      lev b < m ∧ dd.i < lev b ∧
      4*gain/κ₁ ≤ s (lev b)-s dd.i ∧ s (lev b)-s dd.i ≤ 5*gain/κ₁ ∧
      r (lev b)+2*gain*L ≤ L ∧ γ (dd.Χ a) = γ b ∧
      ENNReal.ofReal (ω k (γ b)) ≠ 0 ∧ ν k (γ b) (A b) ≠ 0 ∧
      MeasurableSet Source ∧ Source ⊆ dd.F₂ a ∩ F b ∩ H (γ b) ∧
      ENNReal.ofReal ((N k)^(-6*α)) *
        (ENNReal.ofReal (((2 : ℝ)^T (lev b))⁻¹)*ν k (γ b) (A b)) ≤
          ((ν k (γ b)).prod volume) Source ∧
      Icc ((j b : ℝ)/(2 : ℝ)^T (lev b)) (((j b : ℝ)+1)/(2 : ℝ)^T (lev b)) ⊆
        Icc ((j (dd.Χ a) : ℝ)/(2 : ℝ)^T dd.i) (((j (dd.Χ a) : ℝ)+1)/(2 : ℝ)^T dd.i) ∧
      ((originalLaw (ν k) (E k) (γ b)).restrict Source).map (dd.nativeBasePoint T j a) ≤
        (ENNReal.ofReal ((N k)^((30+10/κ₁+S)*(gain*L)))*
          originalLaw (ν k) (E k) (γ b) Source) • volume ∧
      dd.GroupedJetsOn (N k) α e (gain*L) q hq r T j γ R H (B k) hj (δ (N k) L) a Source := by
  have hN2 : 2 ≤ N k := hp.1 k
  have hN : 1 ≤ N k := by linarith
  have hN0 : 0 < N k := by linarith
  have hL : 0 < L := hp.2.2.2.1
  have hκ : 0 < κ := zero_lt_one.trans_le hpath.1
  obtain ⟨hprob, hω, hωsum, hB, hEm, hEs⟩ := problem_original_world_facts hp k
  have hgrid0 := hgrid
  obtain ⟨hFirst, hgain, hgain8, hδ, hδρ, heven, hm2, hs, hstep, hδg, hδu,
    hδρ100, hu0, hu0cap⟩ := hgrid0
  have hgκ : gain ≤ κ₁/100 := by
    have hh : κ₁^2 ≤ κ₁ := by nlinarith
    have hh' : gain ≤ κ₁/512 := by nlinarith
    linarith
  obtain ⟨iFine, hFine, hideep, hgap, hgap', hdeep⟩ := hd.exists_deep_original_level
    hpath hN hL.le (by omega) hκ₁ hgain hgκ hδg hαg hs hFirst.2.2.2 hstep
  let bad := originalPreparationBad (N k) L S uAng ζ (B k) f
    (fun i : Fin m => s i*L) (g k) (G k)
  obtain ⟨a, b, Source, hb, hw, hωb, hprior, hSm, hSF, hfloor, hAvoid, hData⟩ :=
    hd.exists_broad_deep_source hpath hq hN0 (by linarith) hprob hω hωsum hH hj bad hbroad
      iFine hFine hideep hdeep
  have hdensity := hp.2.2.2.2.2.2.2.2.2.1 k (γ (dd.Χ a)) (s dd.i*L)
    (mul_nonneg (by linarith [hd.2.1]) hL.le) (by nlinarith [hd.2.2.1])
  have hcut : ∀ p ∈ Source, g k (γ (dd.Χ a)) (s dd.i*L)
      (obs (B k (γ (dd.Χ a))) (δ (N k) (s dd.i*L)) p) ≤
        ENNReal.ofReal ((N k)^(-f (s dd.i*L)+ζ)) := by
    intro p hpS
    have hn : p ∉ bad (γ (dd.Χ a)) := by simpa only [hw] using hAvoid p hpS
    apply le_of_not_gt
    intro hh
    apply hn
    right
    exact mem_iUnion.mpr ⟨⟨dd.i, hd.1⟩, hh⟩
  have hcap := hd.relative_original_native_base_cap hpath hN hL hα hκ₁ hκ₁1 hgain hgκ hδ.le
    hδg hαg hκ hκcap hlarge hζ hp.2.2.2.2.2.2.2.2.2.2.2.1
    hFine hgap hgap' a b hb hw (hB _)
    (g k (γ (dd.Χ a)) (s dd.i*L)) hdensity.1 hdensity.2
    Source hSm (fun p hpS => (hSF hpS).1.1) hcut hfloor
  have hroom : r iFine+2*gain*L ≤ L := by
    have hf := hpath.2.2.2.2.1 iFine hFine
    have hr := (abs_le.mp hf.1).2
    have hratio : gain/κ₁ ≤ 1/100 := (div_le_iff₀ hκ₁).mpr (by linarith)
    have hsj : s iFine ≤ 3/4 := by
      have hh : s iFine-s dd.i ≤ 5*(gain/κ₁) := by convert hgap' using 1 <;> ring
      nlinarith [hd.2.2.1]
    have hg1 : gain ≤ 1/100 := by linarith
    have hδ1 : δ₀ ≤ 1/100 := by linarith
    nlinarith [mul_le_mul_of_nonneg_right hsj hL.le,
      mul_le_mul_of_nonneg_right hg1 hL.le, mul_le_mul_of_nonneg_right hδ1 hL.le]
  have hsource0 : ((ν k (γ b)).prod volume) Source ≠ 0 := by
    intro hz
    have hpriorPos : 0 < ν k (γ b) (A b) := pos_iff_ne_zero.mpr hprior
    have hh : 0 < ENNReal.ofReal ((N k)^(-6*α)) *
        (ENNReal.ofReal (((2 : ℝ)^T iFine)⁻¹)*ν k (γ b) (A b)) := by positivity
    rw [hz] at hfloor
    exact not_le_of_gt hh hfloor
  have hblock := hd.source_block_contained hpath hN hL.le hα hj a b Source
    (fun p hpS => (hSF hpS).1) hsource0 (by simpa only [hb] using hdeep)
  refine ⟨a, b, Source, by simpa only [hb] using hFine, by simpa only [hb] using hideep,
    by simpa only [hb] using hgap, by simpa only [hb] using hgap', by simpa only [hb] using hroom,
    hw, hωb, hprior, hSm, hSF, ?_, hblock, ?_, hData⟩
  · simpa only [hb] using hfloor
  · simpa only [hw] using hcap

end
end Submission.Obl.k4_profile_adapted_degree_reduction
