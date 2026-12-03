import Submission.Obl.k4_profile_adapted_degree_reduction.NativeGroupStepDichotomy
import Submission.Obl.k4_profile_adapted_degree_reduction.HeavyCoarseGroups
import Submission.Obl.k4_profile_adapted_degree_reduction.CoarseCensusPreparation
import Submission.Obl.k4_profile_adapted_degree_reduction.CoarseCutBudget

namespace Submission.Obl.k4_profile_adapted_degree_reduction

open Set MeasureTheory Filter
open Submission.Lib.K4PotentialStripAtlas Submission.Lib.K4ObservedSourceShares

noncomputable section

set_option maxHeartbeats 2400000 in
/-- The real small-step source producer, coarse ORIGINAL query shares,
compact census, duration repair, whole-group coarsening and original MK
combine into an actual narrow source or a heavy normalized coarse source.
The sample cutoff precedes ALL original paths, atlases and state meshes. -/
theorem eventually_native_coarse_step_below_mesh (q : ℕ) (hq : 2 ≤ q) (Mf Df : ℕ)
    {g t α u S ζ : ℝ} (hg : 0 < g) (hgap : (narrowPowerCost q : ℝ)*g < t)
    (hα : 0 < α) (hα1 : α ≤ 1) (hαg : 2*α < g)
    (hu : 0 < u) (hαu : α ≤ u) (hug : u ≤ g) (hball : 60*α+2*ζ < S*u) :
    ∀ᶠ Nk : ℝ in atTop, ∀ meshCeiling : ℝ, 0 < meshCeiling →
    ∀ {L : ℝ} {W C : ℕ} {ω : Fin W → ℝ} {ν : Fin W → Measure Ln}
      {E : Fin W → Set Ev} {B : Fin W → ℝ} {m : ℕ} {s r : ℕ → ℝ}
      {T : ℕ → ℕ} {nw : ℕ → ℝ} {gain κ e fL : ℝ}
      {lev : Fin C → ℕ} {γ : Fin C → Fin W} {j : Fin C → ℕ}
      {R : Fin C → Po} {A : Fin C → Set Ln} {F : Fin C → Set Ev}
      {H : Fin W → Set Ev} {f : ℝ → ℝ} {κ₁ δ₀ σ : ℝ} {Mp Dp : ℕ}
      {par : Fin C → Fin C} {c uChart : Fin C → P2}
      {Q : Fin C → Matrix (Fin 2) (Fin 2) ℝ}
      {lst : ℕ → Fin W → Ob → Finset (Fin C)}
      [∀ w, IsFiniteMeasure (originalLaw ν E w)] (d : AtlasData W C),
    Ψ Nk L W ω ν E B f κ₁ m s δ₀ Mp Dp σ r T nw κ C lev par γ j c uChart Q R A F lst →
    d.Valid Nk L W ω ν E B m s r T nw gain κ Mf Df q α e C lev γ j R A F H →
    0 ≤ L → (∀ w, 0 < B w) → ∀ hj : (∀ b, j (d.Χ b) < 2^T d.i),
    (∀ w, MeasurableSet (H w)) →
    (∀ w, H w ⊆ {p | ∃ b : Fin C, lev b = m-1 ∧ γ b = w ∧ p ∈ F b}) →
    r d.i+e*(Real.log ((2 : ℝ)^T d.i)/Real.log Nk) ≤ L →
    t ≤ (e/2)*(Real.log ((2 : ℝ)^T d.i)/Real.log Nk) →
    (∀ b, (d.F₂ b).Nonempty →
      δ Nk (r d.i+(e/2)*(Real.log ((2 : ℝ)^T d.i)/Real.log Nk)) <
        4*2^q*Nk^((2*q : ℝ)*α)*d.higherMass T j b) →
    0 < κ → κ ≤ Nk^α →
    (∀ w, IsProbabilityMeasure (ν w)) → (∀ w, 0 ≤ ω w) → (∑ w,ω w) = 1 →
    (∑ w, ENNReal.ofReal (ω w)*originalLaw ν E w univ ≤ 1) →
    ∀ densityL : Fin W → Ob → ENNReal, (∀ w, Measurable (densityL w)) →
    (∀ w, (originalLaw ν E w).map (obs (B w) (δ Nk L)) =
      (volume.prod Measure.count).withDensity (densityL w)) →
    ∀ angle : Fin W → (Ob × (Fin 2 → ℤ)) → ENNReal, (∀ w, Measurable (angle w)) →
    (∀ w, (originalLaw ν E w).map (fun p : Ev =>
      (obs (B w) (δ Nk L) p, fun a => ⌊v p.1 a/δ Nk u⌋)) =
      ((volume.prod Measure.count).prod Measure.count).withDensity (angle w)) →
    ∀ badBase : Fin W → Set Ev, (∀ w, MeasurableSet (badBase w)) →
    (∑ w, ENNReal.ofReal (ω w)*originalLaw ν E w (badBase w) ≤ ENNReal.ofReal (Nk^(-100*α))) →
    (∀ w p, p ∉ badBase w →
      angle w (obs (B w) (δ Nk L) p, fun a => ⌊v p.1 a/δ Nk u⌋) ≤
        ENNReal.ofReal (Nk^(-fL-S*u+ζ)) ∧
      ENNReal.ofReal (Nk^(-fL-ζ)) ≤ densityL w (obs (B w) (δ Nk L) p)) →
    ∀ iFine : ℕ, iFine < m → d.i < iFine →
    (2 : ℝ)^T d.i*Nk^(d.β*L+|nw d.i|+4*α) ≤ (2 : ℝ)^T iFine →
    ∀ depth : ℝ, 0 ≤ r iFine → r iFine ≤ depth →
    δ Nk depth ≤ δ Nk (r d.i) → 4*d.originalFitError Nk r T α e ≤ δ Nk depth →
    ∀ (density : Fin W → Ob → ENNReal) (densityFloor ceiling : ℝ),
    0 < densityFloor → 0 ≤ ceiling → (∀ w, Measurable (density w)) →
    (∀ w, (originalLaw ν E w).map (obs (B w) (δ Nk depth)) =
      (volume.prod Measure.count).withDensity (density w)) →
    (∀ w p, p ∉ badBase w → ENNReal.ofReal densityFloor ≤
      density w (obs (B w) (δ Nk depth) p) ∧
      density w (obs (B w) (δ Nk depth) p) ≤ ENNReal.ofReal ceiling) →
    ∀ Cmk : ℝ, 0 ≤ Cmk → Submission.Lib.K4ContinuousKakeya.FiniteMK 3 Cmk →
    ∀ threshold : ℝ, 0 < threshold →
    coarseCensusCost Nk α g q Cmk (Nk^(-1000*α))*threshold*(⌈Nk^α⌉₊ : ℝ) < Nk^(-5*α) →
    d.CoherentSource Nk (32*α) κ ((1+2*Nk^α)/(Nk^(2*g))) T j γ H ω ν ∨
      ∃ bad : Fin W → Set Ev, (∀ w, MeasurableSet (bad w)) ∧ (∀ w, badBase w ⊆ bad w) ∧
        (∑ w, ENNReal.ofReal (ω w)*originalLaw ν E w (bad w) ≤ 2*ENNReal.ofReal (Nk^(-80*α))) ∧
        ∃ mesh width : ℝ, 0 < mesh ∧ mesh ≤ min (Nk^(-(narrowPowerCost q : ℝ)*g)) meshCeiling ∧
          δ Nk depth ≤ width ∧ width ≤ 2*δ Nk depth ∧
          d.HeavyOriginalSource Nk α e g q r T j γ R H B ν E (δ Nk L) mesh width
            threshold densityFloor (ceiling*16*(1+(Nk^α+3)^2)/(threshold*densityFloor)) bad := by
  have hProto := eventually_native_group_step_dichotomy q hq Mf Df hg hgap hα hα1 hαg
    hu hαu hug hball (show 20*α ≤ 80*α by linarith)
  filter_upwards [hProto,eventually_ge_atTop (2 : ℝ),
    (tendsto_rpow_atTop hα).eventually_ge_atTop (2000 : ℝ)] with Nk hProto hN2 hlarge
  have hN : 1 ≤ Nk := by linarith
  have hN0 : 0 < Nk := by linarith
  have h20 : 2000 ≤ Nk^(20*α) := hlarge.trans
    (Real.rpow_le_rpow_of_exponent_le hN (by linarith))
  have h96 : 8 ≤ Nk^(96*α) := (by linarith : (8 : ℝ) ≤ 2000).trans (hlarge.trans
    (Real.rpow_le_rpow_of_exponent_le hN (by linarith)))
  have hmargin : 8*Nk^(-100*α) ≤ Nk^(-4*α) := by
    have hh := mul_le_mul_of_nonneg_right h96 (Real.rpow_nonneg hN0.le (-100*α))
    rw [← Real.rpow_add hN0] at hh
    convert hh using 1 <;> congr 1 <;> ring
  have hθ : 2*ENNReal.ofReal (Nk^(-20*α)) ≤ 1/1000 := by
    have hh : 2*Nk^(-20*α) ≤ (1 : ℝ)/1000 := by
      rw [show -20*α = -(20*α) by ring,Real.rpow_neg hN0.le,← div_eq_mul_inv]
      exact (div_le_iff₀ (by positivity : 0 < Nk^(20*α))).mpr (by linarith)
    simpa only [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2),ENNReal.ofReal_ofNat,
      ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 1000),ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hh
  intro meshCeiling hMeshCeiling
  intro L W C ω ν E B m s r T nw gain κ e fL lev γ j R A F H f κ₁ δ₀ σ Mp Dp par c uChart Q lst
    hfin d hpath hd hL hB hj hHm hH hwindow hfitclock hhigh hκ hκcap hprob hω hωsum htotal
    densityL hdenL hmapL angle hangle hmapAngle badBase hbadBase hbadBaseMass hterminal
    iFine hiFine hideep hdeep depth hrFine hquery hwidth hfitWidth
    density densityFloor ceiling hfloor hceiling hden hmap hcoarseGood Cmk hCmk hMK threshold hthreshold hsmall
  letI := hfin
  letI : ∀ w, IsProbabilityMeasure (ν w) := hprob
  let share := Nk^(-1000*α)
  have hshare : 0 < share := by dsimp [share]; positivity
  have hqueryWidth : 0 < δ Nk depth := by dsimp [δ]; positivity
  have hfitPos : 0 < d.originalFitError Nk r T α e := by dsimp [AtlasData.originalFitError,δ]; positivity
  obtain ⟨multiple,hmultiple,hcoarse,hcoarseMax⟩ := exists_original_group_coarse_multiple
    (by positivity : 0 < 4*d.originalFitError Nk r T α e) hqueryWidth hfitWidth
  let width := (4*d.originalFitError Nk r T α e)*(multiple : ℝ)
  have hωcap w : ω w ≤ 1 := by
    calc
      _ ≤ ∑ w,ω w := Finset.single_le_sum (fun w _ => hω w) (Finset.mem_univ w)
      _ = _ := hωsum
  obtain ⟨badShare,hbadShare,hshareGood,hshareMass⟩ := hd.coarse_query_share_cut hpath hN hHm hH
    hiFine hideep hdeep depth hrFine hquery (ENNReal.ofReal share)
  obtain ⟨badCompact,hbadCompact,hcompactMass,meshMax,hmeshMax,hmeshStrip,hcensus⟩ :=
    hd.coarse_census_preparation hN hB hα.le hj hHm hωcap depth density hden hmap
      (share := share) (densityFloor := densityFloor) (ceiling := ceiling) (loss := share)
      (stripWidth := min (Nk^(-(narrowPowerCost q : ℝ)*g)) meshCeiling) (coarseWidth := width)
      hshare hfloor hshare (lt_min (by positivity) hMeshCeiling) hwidth (by linarith) hcoarse
  let bad w := (badBase w ∪ badShare w) ∪ badCompact w
  have hbad w : MeasurableSet (bad w) := ((hbadBase w).union (hbadShare w)).union (hbadCompact w)
  have havoidBase w p (hp : p ∉ bad w) : p ∉ badBase w := fun h => hp (Or.inl (Or.inl h))
  have havoidShare w p (hp : p ∉ bad w) : p ∉ badShare w := fun h => hp (Or.inl (Or.inr h))
  have havoidCompact w p (hp : p ∉ bad w) : p ∉ badCompact w := fun h => hp (Or.inr h)
  have hbudget : (∑ w,ENNReal.ofReal (ω w)*originalLaw ν E w (bad w)) ≤
      2*ENNReal.ofReal (Nk^(-80*α)) := by
    apply le_trans ?_ (coarse_cut_budget hN hα.le hκ.le hκcap (by linarith) hbadBaseMass
      (hshareMass.trans (by simpa only [mul_one] using mul_le_mul' le_rfl htotal)) hcompactMass)
    calc
      _ ≤ ∑ w,ENNReal.ofReal (ω w)*(originalLaw ν E w (badBase w)+
          originalLaw ν E w (badShare w)+originalLaw ν E w (badCompact w)) := by
        apply Finset.sum_le_sum
        intro w _
        exact mul_le_mul' le_rfl ((measure_union_le _ _).trans (add_le_add (measure_union_le _ _) le_rfl))
      _ = _ := by simp only [mul_add,Finset.sum_add_distrib]
  have hraw := hProto d hd hL hB hj hHm hwindow hfitclock hhigh hκ hκcap htotal
    densityL hdenL hmapL angle hangle hmapAngle fL bad hbad (by simpa only [neg_mul] using hbudget)
    (fun w p hp => hterminal w p (havoidBase w p hp)) meshMax hmeshMax (hmeshStrip.trans (min_le_left _ _))
  rcases hraw with hnarrow | hbroad
  · exact Or.inl hnarrow
  right
  have hefficient := hd.regularize_broad_original_groups_at hq hN hα hj (δ Nk L) meshMax bad
    hprob hω hωsum hmargin (by linarith) hbroad
  have hcoarsened := hd.coarsen_efficient_original_groups hj (δ Nk L) meshMax
    (4*d.originalFitError Nk r T α e) bad hefficient multiple
  obtain ⟨catalogue,lists,hcover,hcount,hlists,hknown⟩ := hcensus meshMax hmeshMax le_rfl
  have hgood a p (hp : p ∈ d.F₂ a ∩ H (γ (d.Χ a))) (hn : p ∉ bad (γ (d.Χ a))) :
      obs (B (γ (d.Χ a))) (δ Nk depth) p ∈ goodObservations (originalLaw ν E (γ (d.Χ a)))
        (obs (B (γ (d.Χ a))) (δ Nk depth)) (d.F₂ a ∩ H (γ (d.Χ a)))
        (density (γ (d.Χ a))) (ENNReal.ofReal share) (ENNReal.ofReal densityFloor) (ENNReal.ofReal ceiling) :=
    ⟨hshareGood a p hp (havoidShare _ p hn),hcoarseGood _ p (havoidBase _ p hn)⟩
  have hWbudget : d.originalFitError Nk r T α e+width ≤ (Nk^α+3)*δ Nk depth := by
    have hh : 0 ≤ Nk^α*δ Nk depth := by positivity
    nlinarith
  have hheavy := hd.heavy_coarse_group_of_original_census hN hB hα.le hj hHm htotal
    (δ Nk L) meshMax width (δ Nk depth) Cmk share densityFloor ceiling threshold (Nk^α+3)
    hmeshMax (hqueryWidth.trans_le hcoarse) hqueryWidth hCmk hMK hshare hfloor hceiling hthreshold
    (by linarith) hWbudget hθ bad hcoarsened density hden hmap
    (fun w p hp => (hcoarseGood w p (havoidBase w p hp)).2) catalogue
    (fun a p hp hn => hcover a p hp (hgood a p hp hn) (havoidCompact _ p hn))
    hcount lists hlists hknown hsmall
  exact ⟨bad,hbad,(fun w p hp => Or.inl (Or.inl hp)),hbudget,
    meshMax,width,hmeshMax,hmeshStrip,hcoarse,hcoarseMax,hheavy⟩


set_option maxHeartbeats 2400000 in
/-- Compatibility interface, choosing the mesh ceiling one. The stronger
constructor permits every positive ceiling before choosing the source. -/
theorem eventually_native_coarse_step (q : ℕ) (hq : 2 ≤ q) (Mf Df : ℕ)
    {g t α u S ζ : ℝ} (hg : 0 < g) (hgap : (narrowPowerCost q : ℝ)*g < t)
    (hα : 0 < α) (hα1 : α ≤ 1) (hαg : 2*α < g)
    (hu : 0 < u) (hαu : α ≤ u) (hug : u ≤ g) (hball : 60*α+2*ζ < S*u) :
    ∀ᶠ Nk : ℝ in atTop,
    ∀ {L : ℝ} {W C : ℕ} {ω : Fin W → ℝ} {ν : Fin W → Measure Ln}
      {E : Fin W → Set Ev} {B : Fin W → ℝ} {m : ℕ} {s r : ℕ → ℝ}
      {T : ℕ → ℕ} {nw : ℕ → ℝ} {gain κ e fL : ℝ}
      {lev : Fin C → ℕ} {γ : Fin C → Fin W} {j : Fin C → ℕ}
      {R : Fin C → Po} {A : Fin C → Set Ln} {F : Fin C → Set Ev}
      {H : Fin W → Set Ev} {f : ℝ → ℝ} {κ₁ δ₀ σ : ℝ} {Mp Dp : ℕ}
      {par : Fin C → Fin C} {c uChart : Fin C → P2}
      {Q : Fin C → Matrix (Fin 2) (Fin 2) ℝ}
      {lst : ℕ → Fin W → Ob → Finset (Fin C)}
      [∀ w, IsFiniteMeasure (originalLaw ν E w)] (d : AtlasData W C),
    Ψ Nk L W ω ν E B f κ₁ m s δ₀ Mp Dp σ r T nw κ C lev par γ j c uChart Q R A F lst →
    d.Valid Nk L W ω ν E B m s r T nw gain κ Mf Df q α e C lev γ j R A F H →
    0 ≤ L → (∀ w, 0 < B w) → ∀ hj : (∀ b, j (d.Χ b) < 2^T d.i),
    (∀ w, MeasurableSet (H w)) →
    (∀ w, H w ⊆ {p | ∃ b : Fin C, lev b = m-1 ∧ γ b = w ∧ p ∈ F b}) →
    r d.i+e*(Real.log ((2 : ℝ)^T d.i)/Real.log Nk) ≤ L →
    t ≤ (e/2)*(Real.log ((2 : ℝ)^T d.i)/Real.log Nk) →
    (∀ b, (d.F₂ b).Nonempty →
      δ Nk (r d.i+(e/2)*(Real.log ((2 : ℝ)^T d.i)/Real.log Nk)) <
        4*2^q*Nk^((2*q : ℝ)*α)*d.higherMass T j b) →
    0 < κ → κ ≤ Nk^α →
    (∀ w, IsProbabilityMeasure (ν w)) → (∀ w, 0 ≤ ω w) → (∑ w,ω w) = 1 →
    (∑ w, ENNReal.ofReal (ω w)*originalLaw ν E w univ ≤ 1) →
    ∀ densityL : Fin W → Ob → ENNReal, (∀ w, Measurable (densityL w)) →
    (∀ w, (originalLaw ν E w).map (obs (B w) (δ Nk L)) =
      (volume.prod Measure.count).withDensity (densityL w)) →
    ∀ angle : Fin W → (Ob × (Fin 2 → ℤ)) → ENNReal, (∀ w, Measurable (angle w)) →
    (∀ w, (originalLaw ν E w).map (fun p : Ev =>
      (obs (B w) (δ Nk L) p, fun a => ⌊v p.1 a/δ Nk u⌋)) =
      ((volume.prod Measure.count).prod Measure.count).withDensity (angle w)) →
    ∀ badBase : Fin W → Set Ev, (∀ w, MeasurableSet (badBase w)) →
    (∑ w, ENNReal.ofReal (ω w)*originalLaw ν E w (badBase w) ≤ ENNReal.ofReal (Nk^(-100*α))) →
    (∀ w p, p ∉ badBase w →
      angle w (obs (B w) (δ Nk L) p, fun a => ⌊v p.1 a/δ Nk u⌋) ≤
        ENNReal.ofReal (Nk^(-fL-S*u+ζ)) ∧
      ENNReal.ofReal (Nk^(-fL-ζ)) ≤ densityL w (obs (B w) (δ Nk L) p)) →
    ∀ iFine : ℕ, iFine < m → d.i < iFine →
    (2 : ℝ)^T d.i*Nk^(d.β*L+|nw d.i|+4*α) ≤ (2 : ℝ)^T iFine →
    ∀ depth : ℝ, 0 ≤ r iFine → r iFine ≤ depth →
    δ Nk depth ≤ δ Nk (r d.i) → 4*d.originalFitError Nk r T α e ≤ δ Nk depth →
    ∀ (density : Fin W → Ob → ENNReal) (densityFloor ceiling : ℝ),
    0 < densityFloor → 0 ≤ ceiling → (∀ w, Measurable (density w)) →
    (∀ w, (originalLaw ν E w).map (obs (B w) (δ Nk depth)) =
      (volume.prod Measure.count).withDensity (density w)) →
    (∀ w p, p ∉ badBase w → ENNReal.ofReal densityFloor ≤
      density w (obs (B w) (δ Nk depth) p) ∧
      density w (obs (B w) (δ Nk depth) p) ≤ ENNReal.ofReal ceiling) →
    ∀ Cmk : ℝ, 0 ≤ Cmk → Submission.Lib.K4ContinuousKakeya.FiniteMK 3 Cmk →
    ∀ threshold : ℝ, 0 < threshold →
    coarseCensusCost Nk α g q Cmk (Nk^(-1000*α))*threshold*(⌈Nk^α⌉₊ : ℝ) < Nk^(-5*α) →
    d.CoherentSource Nk (32*α) κ ((1+2*Nk^α)/(Nk^(2*g))) T j γ H ω ν ∨
      ∃ bad : Fin W → Set Ev, (∀ w, MeasurableSet (bad w)) ∧ (∀ w, badBase w ⊆ bad w) ∧
        (∑ w, ENNReal.ofReal (ω w)*originalLaw ν E w (bad w) ≤ 2*ENNReal.ofReal (Nk^(-80*α))) ∧
        ∃ mesh width : ℝ, 0 < mesh ∧ mesh ≤ Nk^(-(narrowPowerCost q : ℝ)*g) ∧
          δ Nk depth ≤ width ∧ width ≤ 2*δ Nk depth ∧
          d.HeavyOriginalSource Nk α e g q r T j γ R H B ν E (δ Nk L) mesh width
            threshold densityFloor (ceiling*16*(1+(Nk^α+3)^2)/(threshold*densityFloor)) bad := by
  have hNew := eventually_native_coarse_step_below_mesh q hq Mf Df hg hgap hα hα1 hαg
    hu hαu hug hball
  filter_upwards [hNew,eventually_ge_atTop (1 : ℝ)] with Nk hNk hN
  have hstrip : Nk^(-(narrowPowerCost q : ℝ)*g) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hN
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Nat.cast_nonneg _)) hg.le)
  specialize @hNk 1 one_pos
  simp only [min_eq_left hstrip] at hNk
  exact @hNk

end
end Submission.Obl.k4_profile_adapted_degree_reduction
