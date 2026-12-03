import Submission.Obl.br3_affine_block_law_closure_rules.DirectionBinBounds
import Submission.Lib.BR3LateHomogenization

namespace Submission.Obl.br3_affine_block_law_closure_rules

open Filter Set Finset
open scoped Topology
open Submission.Lib.BR3Homogenization Submission.Lib.BR3LateHomogenization

noncomputable def directionPrecision (ρ : ℝ) : ℝ := Real.log (1 / ρ) / Real.log 2

theorem directionPrecision_normalization (ρ : ℝ) :
    directionPrecision ρ * Real.log 2 = Real.log (1 / ρ) := by
  unfold directionPrecision
  exact div_mul_cancel₀ _ (ne_of_gt (Real.log_pos (by norm_num)))

theorem directionPrecision_ge_one {ρ : ℝ} (hρ : 0 < ρ) (hρhalf : ρ ≤ 1 / 2) :
    1 ≤ directionPrecision ρ := by
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlarge : (2 : ℝ) ≤ 1 / ρ := (le_div_iff₀ hρ).mpr (by linarith)
  exact (one_le_div hlog).mpr (Real.log_le_log (by norm_num) hlarge)

noncomputable def directionSurprise {Ω P : Type*} [Fintype Ω] [Fintype P]
    (ρ L : ℝ) (p : Ω → ℝ) (D : Ω → ProjectiveDirection) (X : Ω → P) (d : ℝ) (ω : Ω) : ℝ :=
  FiniteObservations.surprise ρ p X
    (fun a => ProjectiveDirection.dyadicCode (directionDepth L d) (D a)) ω

def testedPinDepth (j : ℕ) : Fin 2 × ℚ :=
  (Encodable.decode (α := Fin 2 × ℚ) j).getD (0, 0)

theorem testedPinDepth_encode (i : Fin 2) (q : ℚ) :
    testedPinDepth (Encodable.encode (i, q)) = (i, q) := by
  simp [testedPinDepth]

/-- The true finite direction alphabet has polynomial size at each fixed
tested depth; the extra exponent pays only for the bounded charts. -/
theorem direction_alphabet_bound {ρ : ℝ} (hρ : 0 < ρ) (hρsix : ρ ≤ 1 / 6) (d : ℝ) :
    (Fintype.card (ProjectiveDirection.Code (directionDepth (directionPrecision ρ) d)) : ℝ) ≤
      ρ ^ (-(max d 0 + 1)) := by
  let b := directionDepth (directionPrecision ρ) d
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlarge : (6 : ℝ) ≤ 1 / ρ := (le_div_iff₀ hρ).mpr (by linarith)
  have hell : Real.log 6 ≤ Real.log (1 / ρ) := Real.log_le_log (by norm_num) hlarge
  have hL : 0 ≤ directionPrecision ρ := by
    have := directionPrecision_ge_one hρ (by linarith : ρ ≤ 1 / 2)
    linarith
  have hb : (b : ℝ) ≤ max d 0 * directionPrecision ρ :=
    Nat.floor_le (mul_nonneg (le_max_right d 0) hL)
  have hb' : (b : ℝ) * Real.log 2 ≤ max d 0 * Real.log (1 / ρ) := by
    calc
      _ ≤ (max d 0 * directionPrecision ρ) * Real.log 2 :=
        mul_le_mul_of_nonneg_right hb hlog.le
      _ = _ := by rw [mul_assoc, directionPrecision_normalization]
  have hcard : (Fintype.card (ProjectiveDirection.Code b) : ℝ) ≤ 6 * (2 : ℝ) ^ b := by
    have hpow : 1 ≤ (2 : ℕ) ^ b := Nat.one_le_pow b 2 (by decide)
    have hn : Fintype.card (ProjectiveDirection.Code b) ≤ 6 * (2 : ℕ) ^ b := by
      rw [ProjectiveDirection.card_code]
      omega
    exact_mod_cast hn
  have hcardpos : 0 < (Fintype.card (ProjectiveDirection.Code b) : ℝ) := by
    rw [ProjectiveDirection.card_code]
    positivity
  apply (Real.log_le_log_iff hcardpos (Real.rpow_pos_of_pos hρ _)).mp
  calc
    _ ≤ Real.log (6 * (2 : ℝ) ^ b) := Real.log_le_log hcardpos hcard
    _ = Real.log 6 + b * Real.log 2 := by
      rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]
    _ ≤ (max d 0 + 1) * Real.log (1 / ρ) := by nlinarith [hb', hell]
    _ = Real.log (ρ ^ (-(max d 0 + 1))) := by
      rw [Real.log_rpow hρ, one_div, Real.log_inv]
      ring

/-- A single late selection on both full-pin observations and all rational
depths. The real-depth bins use these same profiles and the original law. -/
structure DirectionProfileSelection {Ω P : ℕ → Type*}
    [∀ n, Fintype (Ω n)] [∀ n, Fintype (P n)]
    (ρ : ℕ → ℝ) (p : ∀ n, Ω n → ℝ)
    (D : ∀ n, Ω n → ProjectiveDirection) (X : ∀ n, Fin 2 → Ω n → P n) where
  index : ℕ → ℕ
  index_strict : StrictMono index
  law : ∀ n, Ω (index n) → ℝ
  density : ℕ → ℝ
  density_pos : ∀ n, 0 < density n
  nonneg : ∀ n ω, 0 ≤ law n ω
  total : ∀ n, ∑ ω, law n ω = 1
  domination : ∀ n ω, law n ω ≤ density n * p (index n) ω
  density_cost : Tendsto
    (fun n => Real.log (density n) / Real.log (1 / ρ (index n))) atTop (𝓝 0)
  profile : Fin 2 → ℝ → ℝ
  lipschitz : ∀ i, LipschitzWith 1 (profile i)
  zero : ∀ i, profile i 0 = 0
  original_bins : ∀ i d η, 0 < η → ∀ᶠ n in atTop, ∀ ω, 0 < law n ω →
    |FiniteObservations.surprise (ρ (index n)) (p (index n)) (X (index n) i)
      (fun a => ProjectiveDirection.dyadicCode (directionDepth (directionPrecision (ρ (index n))) d)
        (D (index n) a)) ω - profile i d| ≤ η

theorem exists_directionProfileSelection {Ω P : ℕ → Type*}
    [∀ n, Fintype (Ω n)] [∀ n, Fintype (P n)]
    (ρ : ℕ → ℝ) (hρ : ∀ n, 0 < ρ n) (hρhalf : ∀ n, ρ n ≤ 1 / 2)
    (hρlim : Tendsto ρ atTop (𝓝 0))
    (p : ∀ n, Ω n → ℝ) (hp : ∀ n ω, 0 ≤ p n ω) (hp1 : ∀ n, ∑ ω, p n ω = 1)
    (D : ∀ n, Ω n → ProjectiveDirection) (X : ∀ n, Fin 2 → Ω n → P n) :
    Nonempty (DirectionProfileSelection ρ p D X) := by
  classical
  let L := fun n => directionPrecision (ρ n)
  have hL (n : ℕ) : 1 ≤ L n := directionPrecision_ge_one (hρ n) (hρhalf n)
  have hLlim : Tendsto L atTop atTop :=
    (Submission.Lib.BR3DepthProfiles.log_precision_tendsto hρ hρlim).atTop_div_const
      (Real.log_pos (by norm_num))
  have hρ1 (n : ℕ) : ρ n < 1 := (hρhalf n).trans_lt (by norm_num)
  let cap := fun j : ℕ => max ((testedPinDepth j).2 : ℝ) 0 + 1
  let parent := fun n j => X n (testedPinDepth j).1
  let child := fun n j a => ProjectiveDirection.dyadicCode
    (directionDepth (L n) (testedPinDepth j).2) (D n a)
  have hcap (j : ℕ) : 0 ≤ cap j := by dsimp [cap]; positivity
  have hcard (j : ℕ) : ∀ᶠ n in atTop,
      (Fintype.card (ProjectiveDirection.Code
        (directionDepth (L n) (testedPinDepth j).2)) : ℝ) ≤ (ρ n) ^ (-cap j) := by
    filter_upwards [hρlim.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 6))] with n hn
    exact direction_alphabet_bound (hρ n) hn.le _
  obtain ⟨S⟩ := exists_countableSubpowerSelection (X := parent) (Y := child)
    hp hp1 hcap hρ hρ1 hρlim hcard
  obtain ⟨F, ψ, hψ, hF, hz, hlim⟩ := exists_two_direction_profile_limits
    (fun n => L (S.index n)) (fun n => hL (S.index n))
    (hLlim.comp S.index_strict.tendsto_atTop) S.law S.law_nonneg S.law_total
    (fun n => D (S.index n)) (fun n => X (S.index n))
  have hprofile (j : ℕ) : S.profile j = F (testedPinDepth j).1 (testedPinDepth j).2 := by
    have hhom := (S.homogeneous hp hp1 hρ hρ1 hρlim j).1
    have heq (n : ℕ) :
        FiniteObservations.entropy (S.law n) (parent (S.index n) j)
          (child (S.index n) j) / Real.log (1 / ρ (S.index n)) =
        finiteDirectionProfile (L (S.index n)) (S.law n) (D (S.index n))
          (X (S.index n) (testedPinDepth j).1) (testedPinDepth j).2 := by
      simp only [parent, child]
      rw [observation_entropy_eq_condEnt _ (S.law_nonneg n)]
      unfold finiteDirectionProfile
      rw [show L (S.index n) * Real.log 2 = Real.log (1 / ρ (S.index n)) from
        directionPrecision_normalization _]
    simp_rw [heq] at hhom
    exact tendsto_nhds_unique (hhom.comp hψ.tendsto_atTop)
      (hlim (testedPinDepth j).1 (testedPinDepth j).2)
  have hrational (i : Fin 2) (q : ℚ) (η : ℝ) (hη : 0 < η) :
      ∀ᶠ n in atTop, ∀ ω, 0 < S.law (ψ n) ω →
        |FiniteObservations.surprise (ρ (S.index (ψ n))) (p (S.index (ψ n)))
          (X (S.index (ψ n)) i)
          (fun a => ProjectiveDirection.dyadicCode (directionDepth (L (S.index (ψ n))) q)
            (D (S.index (ψ n)) a)) ω - F i q| ≤ η := by
    have h := hψ.tendsto_atTop.eventually (S.original_bins hp (Encodable.encode (i, q)) hη)
    change ∀ᶠ n in atTop, ∀ ω, 0 < S.law (ψ n) ω →
      |directionSurprise (ρ (S.index (ψ n))) (L (S.index (ψ n))) (p (S.index (ψ n)))
        (D (S.index (ψ n))) (X (S.index (ψ n)) (testedPinDepth (Encodable.encode (i, q))).1)
        (testedPinDepth (Encodable.encode (i, q))).2 ω - S.profile (Encodable.encode (i, q))| ≤ η at h
    rw [hprofile] at h
    simp only [testedPinDepth_encode] at h
    unfold directionSurprise at h
    exact h
  have hall (i : Fin 2) : ∀ d η : ℝ, 0 < η → ∀ᶠ n in atTop,
      ∀ ω, 0 < S.law (ψ n) ω →
        |FiniteObservations.surprise (ρ (S.index (ψ n))) (p (S.index (ψ n)))
          (X (S.index (ψ n)) i)
          (fun a => ProjectiveDirection.dyadicCode (directionDepth (L (S.index (ψ n))) d)
            (D (S.index (ψ n)) a)) ω - F i d| ≤ η := by
    apply uniform_real_bins_of_rational (fun n => {ω | 0 < S.law (ψ n) ω}) _ (F i) (hF i)
    · intro n ω hω
      have hpω : 0 < p (S.index (ψ n)) ω := by
        have h := S.original_domination hp (ψ n) ω
        exact pos_of_mul_pos_right (hω.trans_le h) (S.density_pos (ψ n)).le
      exact direction_surprise_mono _ (hp _) _ _ (by linarith [hL (S.index (ψ n))])
        (hρ _) (hρ1 _) ω hpω
    · exact hrational i
  refine ⟨{
    index := S.index ∘ ψ, index_strict := S.index_strict.comp hψ
    law := fun n => S.law (ψ n), density := fun n => S.density (ψ n)
    density_pos := fun n => S.density_pos (ψ n)
    nonneg := fun n => S.law_nonneg (ψ n), total := fun n => S.law_total (ψ n)
    domination := fun n => S.original_domination hp (ψ n)
    density_cost := (S.density_cost hp hp1 hρ hρ1).comp hψ.tendsto_atTop
    profile := F, lipschitz := hF, zero := hz, original_bins := hall }⟩

namespace DirectionProfileSelection

variable {Ω P : ℕ → Type*} [∀ n, Fintype (Ω n)] [∀ n, Fintype (P n)]
    {ρ : ℕ → ℝ} {p : ∀ n, Ω n → ℝ}
    {D : ∀ n, Ω n → ProjectiveDirection} {X : ∀ n, Fin 2 → Ω n → P n}
    (S : DirectionProfileSelection ρ p D X)

theorem original_atom_bound (hp : ∀ n ω, 0 ≤ p n ω)
    (hρ : ∀ n, 0 < ρ n) (hρ1 : ∀ n, ρ n < 1) (i : Fin 2) (d η : ℝ) (hη : 0 < η) :
    ∀ᶠ n in atTop, ∀ ω, 0 < S.law n ω →
      FiniteObservations.table (p (S.index n)) (X (S.index n) i)
        (fun a => ProjectiveDirection.dyadicCode
          (directionDepth (directionPrecision (ρ (S.index n))) d) (D (S.index n) a))
        (X (S.index n) i ω)
        (ProjectiveDirection.dyadicCode (directionDepth (directionPrecision (ρ (S.index n))) d)
          (D (S.index n) ω)) ≤
        (ρ (S.index n)) ^ (S.profile i d - η) *
          Submission.Lib.BR3PacketFinite.Information.fiberMass (p (S.index n))
            (X (S.index n) i) (X (S.index n) i ω) := by
  filter_upwards [S.original_bins i d η hη] with n hn
  intro ω hω
  have hpω : 0 < p (S.index n) ω :=
    pos_of_mul_pos_right (hω.trans_le (S.domination n ω)) (S.density_pos n).le
  obtain ⟨hlo, hhi⟩ := abs_le.mp (hn ω hω)
  have hbin : S.profile i d - η ≤ FiniteObservations.surprise (ρ (S.index n)) (p (S.index n))
      (X (S.index n) i) (fun a => ProjectiveDirection.dyadicCode
        (directionDepth (directionPrecision (ρ (S.index n))) d) (D (S.index n) a)) ω ∧
      FiniteObservations.surprise (ρ (S.index n)) (p (S.index n)) (X (S.index n) i)
        (fun a => ProjectiveDirection.dyadicCode
          (directionDepth (directionPrecision (ρ (S.index n))) d) (D (S.index n) a)) ω ≤
        (S.profile i d - η) + 2 * η := ⟨by linarith, by linarith⟩
  have h := (FiniteObservations.probability_bounds_of_surprise_bin (hp (S.index n))
    (hρ (S.index n)) (hρ1 (S.index n)) _ _ hpω hbin).2
  let Y := fun a => ProjectiveDirection.dyadicCode
    (directionDepth (directionPrecision (ρ (S.index n))) d) (D (S.index n) a)
  have hpos := (FiniteObservations.table_pos_iff (hp (S.index n)) (X (S.index n) i) Y _ _).mpr
    ⟨ω, rfl, rfl, hpω⟩
  have hr := FiniteConditioning.row_pos
    (FiniteObservations.table_nonneg (hp (S.index n)) (X (S.index n) i) Y) hpos
  simpa only [FiniteObservations.table_row] using (div_le_iff₀ hr).mp h

theorem original_bins_of_dominated (ψ : ℕ → ℕ) (hψ : StrictMono ψ)
    (K : ℕ → ℝ) (hK : ∀ n, 0 ≤ K n) (q : ∀ n, Ω (S.index (ψ n)) → ℝ)
    (hdom : ∀ n ω, q n ω ≤ K n * S.law (ψ n) ω) (i : Fin 2) (d η : ℝ) (hη : 0 < η) :
    ∀ᶠ n in atTop, ∀ ω, 0 < q n ω →
      |FiniteObservations.surprise (ρ (S.index (ψ n))) (p (S.index (ψ n))) (X (S.index (ψ n)) i)
        (fun a => ProjectiveDirection.dyadicCode
          (directionDepth (directionPrecision (ρ (S.index (ψ n)))) d) (D (S.index (ψ n)) a)) ω -
          S.profile i d| ≤ η := by
  filter_upwards [hψ.tendsto_atTop.eventually (S.original_bins i d η hη)] with n hn
  intro ω hω
  exact hn ω (pos_of_mul_pos_right (hω.trans_le (hdom n ω)) (hK n))

/-- All subsequent normalized subpower restrictions keep the two original
profiles, including their uniform bins at every real depth. -/
noncomputable def reindexDominated
    (ψ : ℕ → ℕ) (hψ : StrictMono ψ) (K : ℕ → ℝ) (hK : ∀ n, 0 < K n)
    (q : ∀ n, Ω (S.index (ψ n)) → ℝ) (hq : ∀ n ω, 0 ≤ q n ω)
    (hq1 : ∀ n, ∑ ω, q n ω = 1)
    (hdom : ∀ n ω, q n ω ≤ K n * S.law (ψ n) ω)
    (hcost : Tendsto (fun n => Real.log (K n) / Real.log (1 / ρ (S.index (ψ n))))
      atTop (𝓝 0)) : DirectionProfileSelection ρ p D X where
  index := S.index ∘ ψ
  index_strict := S.index_strict.comp hψ
  law := q
  density := fun n => K n * S.density (ψ n)
  density_pos := fun n => mul_pos (hK n) (S.density_pos (ψ n))
  nonneg := hq
  total := hq1
  domination := fun n ω => (hdom n ω).trans (by
    have h := mul_le_mul_of_nonneg_left (S.domination (ψ n) ω) (hK n).le
    simpa only [mul_assoc, Function.comp_apply] using h)
  density_cost := by
    have h := hcost.add (S.density_cost.comp hψ.tendsto_atTop)
    simpa only [Real.log_mul (hK _).ne' (S.density_pos _).ne', add_div, add_zero,
      Function.comp_apply] using h
  profile := S.profile
  lipschitz := S.lipschitz
  zero := S.zero
  original_bins := fun i d η hη => S.original_bins_of_dominated ψ hψ K (fun n => (hK n).le)
    q hdom i d η hη

end DirectionProfileSelection

end Submission.Obl.br3_affine_block_law_closure_rules
