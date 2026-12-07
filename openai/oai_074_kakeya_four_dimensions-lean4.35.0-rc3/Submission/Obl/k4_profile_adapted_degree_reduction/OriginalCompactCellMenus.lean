import Submission.Obl.k4_profile_adapted_degree_reduction.CompactObservationSources
import Submission.Obl.k4_profile_adapted_degree_reduction.NativeObservation
import Submission.Obl.k4_remainder_pure_profile_normalization.ObservationImages

namespace Submission.Obl.k4_profile_adapted_degree_reduction

open Set MeasureTheory Classical
open Submission.Lib.K4ChartLifting

noncomputable section

variable {Nk L : ℝ} {W : ℕ} {ω : Fin W → ℝ} {ν : Fin W → Measure Ln}
    {E : Fin W → Set Ev} {B : Fin W → ℝ} {m : ℕ} {s r : ℕ → ℝ}
    {T : ℕ → ℕ} {nw : ℕ → ℝ} {κ : ℝ} {C : ℕ}
    {lev : Fin C → ℕ} {γ : Fin C → Fin W} {j : Fin C → ℕ}
    {R : Fin C → Po} {A : Fin C → Set Ln} {F : Fin C → Set Ev}
    {f : ℝ → ℝ} {κ₁ δ₀ σ : ℝ} {Mp Dp : ℕ}
    {par : Fin C → Fin C} {c u : Fin C → P2}
    {Q : Fin C → Matrix (Fin 2) (Fin 2) ℝ}
    {lst : ℕ → Fin W → Ob → Finset (Fin C)}

set_option maxHeartbeats 800000 in
/-- Original finite-list knowledge at a deep level yields actual
compact query-observation packet supports with bounded cell menus.
Only arbitrarily small original-law mass is omitted; mesh fineness costs
no power of N and no packet-count factor in that loss. -/
theorem original_packet_compact_cell_menus
    [∀ w, IsFiniteMeasure (originalLaw ν E w)]
    (hpath : Ψ Nk L W ω ν E B f κ₁ m s δ₀ Mp Dp σ r T nw κ C
      lev par γ j c u Q R A F lst)
    (hN : 1 ≤ Nk) (world : Fin W) (iFine : ℕ)
    (hr : 0 ≤ r iFine) (queryDepth : ℝ) (hrQuery : r iFine ≤ queryDepth)
    (Fr : Frame) (hq : Fr.q ≠ 0) (hD : IsUnit Fr.D.det)
    {loss : ENNReal} (hloss : loss ≠ 0) :
    let Query := NativeObservation.transform Fr ∘ obs (B world) (δ Nk queryDepth)
    ∃ K : Fin C → Set CompactGridCensus.Observation, ∃ bad : Set Ev,
      MeasurableSet bad ∧ originalLaw ν E world bad ≤ loss ∧
      (∀ b, IsCompact (K b) ∧ K b ⊆ Query '' (if lev b = iFine ∧ γ b = world then F b else ∅) ∧
        ∀ p ∈ F b, lev b = iFine → γ b = world → p ∉ bad → Query p ∈ K b) ∧
      ∃ meshMax : ℝ, 0 < meshMax ∧ ∀ mesh : ℝ, 0 < mesh → mesh ≤ meshMax →
        ∀ code : CompactGridCensus.Code,
          (Finset.univ.filter (fun b => (CompactGridCensus.cell mesh code ∩ K b).Nonempty)).card ≤ ⌈κ⌉₊ := by
  let Query := NativeObservation.transform Fr ∘ obs (B world) (δ Nk queryDepth)
  let Fsel (b : Fin C) : Set Ev := if lev b = iFine ∧ γ b = world then F b else ∅
  have hFs (b : Fin C) (p : Ev) : p ∈ Fsel b ↔ lev b = iFine ∧ γ b = world ∧ p ∈ F b := by
    dsimp [Fsel]
    split_ifs with hb <;> simp_all
  have hFm (b : Fin C) : MeasurableSet (F b) :=
    (hpath.2.2.2.2.2.2.2 b).2.2.2.2.2.2.2.2.2.1
  have hFsel (b : Fin C) : MeasurableSet (Fsel b) := by
    dsimp [Fsel]
    split_ifs <;> simp_all
  have hTr := (NativeObservation.continuous_transform Fr).measurableEmbedding
    (NativeObservation.injective_transform Fr hq hD)
  have hQuery : Measurable Query := hTr.measurable.comp
    (Submission.Lib.K4AngularCharge.measurable_gobs _ _)
  have hImage (b : Fin C) : MeasurableSet (Query '' Fsel b) := by
    dsimp only [Query,Function.comp_def]
    rw [← image_image]
    apply hTr.measurableSet_image.mpr
    dsimp [Fsel]
    split_ifs with hb
    · obtain ⟨_,_,_,_,_,_,_,_,hfmt,_,_,_⟩ := (hpath.2.2.2.2.2.2.2 b).2.2
      exact Submission.Obl.k4_remainder_pure_profile_normalization.measurableSet_obs_image
        (B world) (δ Nk queryDepth) (fun i => (hfmt i).2)
    · simp
  have hknown (b : Fin C) (p : Ev) (hp : p ∈ Fsel b) :
      b ∈ lst iFine world (Submission.Lib.K4XInterface.coarsenObs
        (Submission.Lib.K4XInterface.depthIdx Nk queryDepth-Submission.Lib.K4XInterface.depthIdx Nk (r iFine))
        (obs (B world) (δ Nk queryDepth) p)) := by
    obtain ⟨hl,hw,hpF⟩ := (hFs b p).mp hp
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,hex⟩ := (hpath.2.2.2.2.2.2.2 b).2.2
    have hh := hex.2.2.2.2.1 p hpF
    simp only [hl,hw] at hh
    have he := Submission.Lib.K4XInterface.gobs_coarsen hN hr hrQuery (B world) p
    change obs (B world) (δ Nk (r iFine)) p = Submission.Lib.K4XInterface.coarsenObs _
      (obs (B world) (δ Nk queryDepth) p) at he
    rwa [he] at hh
  have hpoint (o : CompactGridCensus.Observation) :
      (Finset.univ.filter (fun b => o ∈ Query '' Fsel b)).card ≤ ⌈κ⌉₊ := by
    let touched := Finset.univ.filter (fun b => o ∈ Query '' Fsel b)
    change touched.card ≤ ⌈κ⌉₊
    by_cases ht : touched = ∅
    · simp [ht]
    obtain ⟨b0,hb0⟩ := Finset.nonempty_iff_ne_empty.mpr ht
    obtain ⟨p0,hp0,hp0o⟩ := (Finset.mem_filter.mp hb0).2
    let menu := lst iFine world (Submission.Lib.K4XInterface.coarsenObs
      (Submission.Lib.K4XInterface.depthIdx Nk queryDepth-Submission.Lib.K4XInterface.depthIdx Nk (r iFine))
      (obs (B world) (δ Nk queryDepth) p0))
    have hsubset : touched ⊆ menu := by
      intro b hb
      obtain ⟨p,hp,hpo⟩ := (Finset.mem_filter.mp hb).2
      have heq : obs (B world) (δ Nk queryDepth) p = obs (B world) (δ Nk queryDepth) p0 :=
        hTr.injective (hpo.trans hp0o.symm)
      simpa only [menu,heq] using hknown b p hp
    apply (Finset.card_le_card hsubset).trans
    exact_mod_cast (hpath.2.2.2.2.2.1 iFine world _).trans (Nat.le_ceil κ)
  obtain ⟨K,bad,hbad,hbudget,hK,meshMax,hmesh,hgrid⟩ :=
    compactify_finite_observation_sources (originalLaw ν E world) Query hQuery
      Fsel hFsel hImage ⌈κ⌉₊ hpoint hloss
  refine ⟨K,bad,hbad,hbudget,?_,meshMax,hmesh,hgrid⟩
  intro b
  refine ⟨(hK b).2.1,(hK b).1,?_⟩
  intro p hp hl hw hnot
  exact (hK b).2.2 p ((hFs b p).mpr ⟨hl,hw,hp⟩) hnot

end
end Submission.Obl.k4_profile_adapted_degree_reduction
