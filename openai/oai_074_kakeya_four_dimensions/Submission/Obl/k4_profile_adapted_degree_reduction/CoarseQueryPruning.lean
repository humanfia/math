import Submission.Obl.k4_profile_adapted_degree_reduction.CoarseObservationMenus
import Submission.Obl.k4_scalar_grid_cartesian_field.PacketCoverage

namespace Submission.Obl.k4_profile_adapted_degree_reduction

open Set MeasureTheory
open Submission.Lib.K4PotentialStripAtlas

noncomputable section

/-- Label-dependent omissions are encoded in a single ORIGINAL world
exception, without modifying any formatted atlas chart. -/
def worldOmission {I : Type*} {W : ℕ} (world : I → Fin W)
    (omitted : I → Set Ev) (w : Fin W) : Set Ev :=
  {p | ∃ a, world a = w ∧ p ∈ omitted a}

theorem worldOmission_measurable {I : Type*} [Fintype I] {W : ℕ} (world : I → Fin W)
    (omitted : I → Set Ev) (hm : ∀ a, MeasurableSet (omitted a)) (w : Fin W) :
    MeasurableSet (worldOmission world omitted w) := by
  classical
  have hh := MeasurableSet.iUnion (fun a : I =>
    show MeasurableSet (if world a = w then omitted a else ∅) by split_ifs <;> simp_all)
  convert hh using 1
  ext p
  simp only [worldOmission,mem_ofPred_eq,mem_iUnion]
  aesop

theorem worldOmission_mass {I : Type*} [Fintype I] {W : ℕ}
    (μ : Fin W → Measure Ev) (weight : Fin W → ENNReal)
    (world : I → Fin W) (omitted : I → Set Ev) :
    (∑ w,weight w*μ w (worldOmission world omitted w)) ≤
      ∑ a,weight (world a)*μ (world a) (omitted a) :=
  Submission.Obl.k4_scalar_grid_cartesian_field.weighted_packet_union_mass μ weight world omitted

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

/-- At a coarse ORIGINAL query the actual deep menus pay the full
conditional-share cut. Its global exception works in every later fine
state preparation, without charging the number of atlas fragments. -/
theorem AtlasData.Valid.coarse_query_share_cut
    [∀ w, IsFiniteMeasure (originalLaw ν E w)]
    (hpath : Ψ Nk L W ω ν E B f κ₁ m s δ₀ Mp Dp σ r T nw κ C lev par γ j c u Q R A F lst)
    (hd : d.Valid Nk L W ω ν E B m s r T nw gain κ Mf Df q α e C lev γ j R A F H)
    (hN : 1 ≤ Nk) (hHm : ∀ w, MeasurableSet (H w))
    (hH : ∀ w, H w ⊆ {p | ∃ b : Fin C, lev b = m-1 ∧ γ b = w ∧ p ∈ F b})
    {iFine : ℕ} (hiFine : iFine < m) (hideep : d.i < iFine)
    (hdepth : (2 : ℝ)^T d.i*Nk^(d.β*L+|nw d.i|+4*α) ≤ (2 : ℝ)^T iFine)
    (queryDepth : ℝ) (hrFine : 0 ≤ r iFine) (hquery : r iFine ≤ queryDepth)
    (θ : ENNReal) :
    ∃ bad : Fin W → Set Ev, (∀ w, MeasurableSet (bad w)) ∧
      (∀ a p, p ∈ d.F₂ a ∩ H (γ (d.Χ a)) → p ∉ bad (γ (d.Χ a)) →
        θ ≤ Submission.Lib.K4ObservedSourceShares.observationWeight
          (originalLaw ν E (γ (d.Χ a))) (obs (B (γ (d.Χ a))) (δ Nk queryDepth))
          (d.F₂ a ∩ H (γ (d.Χ a)))
          (obs (B (γ (d.Χ a))) (δ Nk queryDepth) p)) ∧
      (∑ w,ENNReal.ofReal (ω w)*originalLaw ν E w (bad w)) ≤
        (⌈κ*Nk^α⌉₊ : ENNReal)*θ*
          ∑ w,ENNReal.ofReal (ω w)*originalLaw ν E w univ := by
  classical
  let μ := originalLaw ν E
  let weight w := ENNReal.ofReal (ω w)
  let world a := γ (d.Χ a)
  let O w := obs (B w) (δ Nk queryDepth)
  let S a := d.F₂ a ∩ H (world a)
  have hSm a : MeasurableSet (S a) := by
    convert hd.selectedEvents_measurable (fun _ => True) hHm a using 1
    ext p
    simp only [S,world,AtlasData.selectedEvents,mem_inter_iff,mem_ofPred_eq,true_and]
  let menu w o := d.coarseObservationMenu γ lev F lst iFine w
    (Submission.Lib.K4XInterface.coarsenObs
      (Submission.Lib.K4XInterface.depthIdx Nk queryDepth-Submission.Lib.K4XInterface.depthIdx Nk (r iFine)) o)
  have hknown a p (hp : p ∈ S a) : a ∈ menu (world a) (O (world a) p) := by
    have hh := AtlasData.Valid.coarse_observation_menu_known (d := d) hpath hH hiFine a p hp
    have he := Submission.Lib.K4XInterface.gobs_coarsen hN hrFine hquery (B (world a)) p
    change obs (B (world a)) (δ Nk (r iFine)) p =
      Submission.Lib.K4XInterface.coarsenObs _ (O (world a) p) at he
    rw [he] at hh
    exact hh
  have hK w o : (menu w o).card ≤ ⌈κ*Nk^α⌉₊ := by
    exact_mod_cast (hd.coarse_observation_menu_card hpath (zero_le_one.trans hN) hideep hdepth w _).trans (Nat.le_ceil _)
  let Good := originalShareSource μ O world S θ
  let Omitted a := S a \ Good a
  obtain ⟨hGood,hret⟩ := original_share_pruning μ weight O
    (fun _ => Submission.Lib.K4AngularCharge.measurable_gobs _ _) world S hSm
    menu hknown ⌈κ*Nk^α⌉₊ hK θ
  have hsub a : Good a ⊆ S a := inter_subset_left
  have hsplit : (∑ a,weight (world a)*μ (world a) (Good a))+
      (∑ a,weight (world a)*μ (world a) (Omitted a)) =
      ∑ a,weight (world a)*μ (world a) (S a) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro a _
    rw [← mul_add]
    congr 1
    have hh := measure_inter_add_sdiff (μ := μ (world a)) (S a) (hGood a)
    change μ (world a) (S a ∩ Good a)+μ (world a) (S a \ Good a) = μ (world a) (S a) at hh
    rwa [inter_eq_right.mpr (hsub a)] at hh
  have hloss : (∑ a,weight (world a)*μ (world a) (Omitted a)) ≤
      (⌈κ*Nk^α⌉₊ : ENNReal)*θ*∑ w,weight w*μ w univ := by
    rw [← hsplit] at hret
    apply (ENNReal.add_le_add_iff_left ?_).mp hret
    apply ENNReal.sum_ne_top.mpr
    intro a ha
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top (originalLaw ν E (world a)) (Good a))
  let bad := worldOmission world Omitted
  refine ⟨bad,worldOmission_measurable world Omitted (fun a => (hSm a).diff (hGood a)),?_,
    (worldOmission_mass μ weight world Omitted).trans hloss⟩
  intro a p hp hnot
  by_contra hn
  apply hnot
  exact ⟨a,rfl,hp,fun hg => hn hg.2⟩

end
end Submission.Obl.k4_profile_adapted_degree_reduction
