/- Adapted from this LOT tree, o289, branch x1048, commit d19f4f04.
Source: Submission/Obl/k4_profile_adapted_potential_completion/Quadratic/OriginalPairDichotomy.lean.
Concrete original-law construction; earlier same-tree provenance retained below. -/
/- Adapted from this LOT tree, o283, branch x1015, commit 2dc55c9aa24de2b53dd248fb781998584b975e84.
   Source: Submission/Obl/k4_quadratic_original_reference_completion/OriginalPairDichotomy.lean.
   Concrete original-law construction; no completion end theorem is used. -/
import Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource.OriginalBroadCandidate
import Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource.OriginalBroadScales
import Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource.PreparedPhysicalSource
import Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource.TaggedNarrowMenu

/-! An exhaustive candidate or genuine narrow source at an original pair. -/

namespace Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource

open MeasureTheory Set
open scoped ENNReal NNReal

noncomputable section

def originalPhysicalLaw {W : ℕ} (p : OriginalPath W) (ν : Measure Trajectory)
    (b : Fin p.C) (S : Set Incidence) : Measure Incidence :=
  ((ν.restrict (p.assigned b)).prod volume).restrict S

/-- A narrow source keeps its original group tags, actual physical
points and the displayed domination by the preceding prepared law. -/
structure OriginalNarrowSource {W : ℕ} (p : OriginalPath W) (a : AtlasData p)
    (H : Fin W → Set Incidence) (ν : Measure Trajectory) (weight : ℝ)
    (v : Fin a.n) (b : Fin p.C) (K width δ : ℝ) (prepared : Measure Incidence) where
  source : Set Incidence
  measurable : MeasurableSet source
  support : source ⊆ (a.counted v ∩ H (p.world b)) ∩ p.counted b
  open_block : ∀ z ∈ source, (p.bin b:ℝ)/(2:ℝ)^p.T (p.lev b) < z.2 ∧
    z.2 < ((p.bin b:ℝ)+1)/(2:ℝ)^p.T (p.lev b)
  mesh : ℝ≥0
  mesh_pos : 0 < mesh
  source_floor : (K^5)⁻¹*(((2:ℝ)^p.T (p.lev b))⁻¹*ν.real (p.assigned b)) ≤
    (originalPhysicalLaw p ν b source).real univ
  menu : EntryStateNarrowMenu (originalPhysicalLaw p ν b source)
    (originalGroupingState a v b mesh width)
    (fun z : Incidence => Support.frameVelocity (p.T (p.lev b)) (p.velocity b) (p.frame b) z.1)
    δ (1/16)
  captured_floor : ENNReal.ofReal
      ((K^5)⁻¹*(((2:ℝ)^p.T (p.lev b))⁻¹*ν.real (p.assigned b))/32) ≤
    originalPhysicalLaw p ν b source menu.captured
  dominated : ENNReal.ofReal ((K^4)⁻¹/2) •
    (ENNReal.ofReal weight • originalPhysicalLaw p ν b source) ≤ prepared

section Actual
variable {W m Mp Dp : ℕ} {p : OriginalPath W} {Nk L κ₁ δ₀ σp : ℝ}
    {ω : Fin W → ℝ} {ν : Fin W → Measure Trajectory}
    {E : Fin W → Set Incidence} {B : Fin W → ℝ} {f : ℝ → ℝ} {s : ℕ → ℝ}
    (hp : p.Valid 0 Nk L ω ν E B f κ₁ m s δ₀ Mp Dp σp)
    {a : AtlasData p} {Ξ : ℝ} {Mf Df : ℕ} {α e : ℝ}
    {H : Fin W → Set Incidence}
    (ha : a.Valid Nk L ω ν E B m s Ξ Mf Df 2 α e H)

include hp ha in
/-- The alternative is tested on actual original laws, after their
full-reference floor is obtained. The strip menu incurs no state count. -/
theorem original_source_candidate_or_narrow (hN : 2 ≤ Nk) (hL : 0 < L)
    (hν : ∀ w, IsProbabilityMeasure (ν w)) (hB : ∀ w, 0 < B w)
    {Cmk : ℝ} (hC : 0 < Cmk) (hMK : Submission.Lib.K4ContinuousKakeya.FiniteMK 3 Cmk)
    {ρ d₁ τ : ℝ} (hρΞ : 0 ≤ ρ*Ξ*L) (hδ₀ : δ₀ ≤ ρ*Ξ/100) (hτ : 0 ≤ τ)
    (hprofile : ∀ r, 0 ≤ r → r ≤ L → |f r-f 0-d₁*r| ≤ δ₀*L)
    {K : ℝ} (hK : 2000000 ≤ K) (hKupper : K ≤ Nk^(ρ*Ξ*L/1000))
    (hκK : p.κ ≤ K) (hCK : Cmk ≤ K)
    (v : Fin a.n) (b : Fin p.C) (hw : p.world (a.original v) = p.world b)
    {Mc : ℕ} (hMc : 3*Mf+9 ≤ Mc)
    (sc : OriginalCandidateScales p a Nk L ρ Ξ α e m b)
    (S : Set Incidence) (hS : MeasurableSet S)
    (hSsub : S ⊆ (a.counted v ∩ H (p.world b)) ∩ p.counted b)
    (hSopen : ∀ z ∈ S, (p.bin b:ℝ)/(2:ℝ)^p.T (p.lev b) < z.2 ∧
      z.2 < ((p.bin b:ℝ)+1)/(2:ℝ)^p.T (p.lev b))
    (hSterm : ∀ z ∈ S, ∃ b', p.lev b'=m-1 ∧ p.world b'=p.world b ∧ z ∈ p.counted b')
    (prepared : Measure Incidence)
    (hdom : ENNReal.ofReal ((K^4)⁻¹/2) •
      (ENNReal.ofReal (ω (p.world b)) • originalPhysicalLaw p (ν (p.world b)) b S) ≤ prepared)
    (hsource : (K^5)⁻¹*
      (((2:ℝ)^p.T (p.lev b))⁻¹*(ν (p.world b)).real (p.assigned b)) ≤
        (originalPhysicalLaw p (ν (p.world b)) b S).real univ) :
    DirectCandidate Nk L W ν B Mc d₁ ρ Ξ τ p.r p.T p.C p.lev p.world p.bin p.assigned H ∨
      Nonempty (OriginalNarrowSource p a H (ν (p.world b)) (ω (p.world b)) v b
        K sc.width K⁻¹ prepared) := by
  classical
  letI : ∀ w, IsProbabilityMeasure (ν w) := hν
  let prior := (ν (p.world b)).restrict (p.assigned b)
  let π : Measure Incidence := prior.prod volume
  let μ := originalPhysicalLaw p (ν (p.world b)) b S
  let V := fun z : Incidence => Support.frameVelocity (p.T (p.lev b)) (p.velocity b) (p.frame b) z.1
  have hμfin : IsFiniteMeasure μ := by
    constructor
    change (π.restrict S) univ < ⊤
    rw [Measure.restrict_apply_univ]
    apply lt_of_le_of_lt (b := prior univ) ?_ (measure_lt_top prior univ)
    have hSunit : S ⊆ univ ×ˢ Icc (0:ℝ) 1 := by
      intro z hz
      exact ⟨mem_univ _,Support.block_unit (hp.label_bin b) (hp.counted_support b z (hSsub hz).2).2.2.1⟩
    simpa only [π,Measure.prod_prod,Real.volume_Icc,sub_zero,ENNReal.ofReal_one,mul_one]
      using measure_mono hSunit (μ := π)
  letI := hμfin
  obtain ⟨bm,hbm,hbroad⟩ := exists_original_broad_candidate_mesh hp ha hN hL hν hB hC hMK
    hρΞ hδ₀ hτ hprofile hK hKupper hκK hCK v b hw sc.old_below hMc sc.steps sc.support_valid
    sc.gain sc.width sc.gain_nonneg sc.gain_lower sc.gain_upper sc.room sc.support_depth
    sc.width_pos sc.width_one sc.width_fine (sc.fit τ hτ).1 sc.depth sc.own_fit (sc.fit τ hτ).2
    S hS (fun z hz => (hSsub hz).1.1) (fun z hz => (hSsub hz).2)
    (fun z hz => (hSsub hz).1.2) hSopen hSterm
  let state := originalGroupingState a v b bm sc.width
  have hstate : Measurable state := measurable_originalGroupingState a v b bm sc.width
  have hV : Measurable V := (Support.measurable_frameVelocity _ _ _).comp measurable_fst
  obtain ⟨menu,hb | hn⟩ := entryState_broad_or_narrow_source μ state hstate V hV K⁻¹ (1/16)
  · left
    apply hbroad K⁻¹ (K^5)⁻¹ le_rfl (by exact inv_le_one_of_one_le₀ (by linarith : 1 ≤ K)) le_rfl
    let Broad := entryStateBroadSet μ state V K⁻¹ (1/16)
    have hBroad : MeasurableSet Broad := measurableSet_entryStateBroadSet μ hstate V K⁻¹ (1/16)
    have hbr := ENNReal.toReal_mono (measure_ne_top μ Broad) hb
    rw [ENNReal.toReal_div] at hbr
    norm_num only [ENNReal.toReal_ofNat] at hbr
    have heq : π (originalBroadMask a (ν (p.world b)) v b S bm sc.width K⁻¹) = μ Broad := by
      change π (S ∩ Broad) = (π.restrict S) Broad
      rw [Measure.restrict_apply hBroad,inter_comm]
    change (K^5)⁻¹*_ ≤ μ.real univ at hsource
    simp only [Measure.real] at hsource ⊢
    rw [heq]
    linarith
  · right
    have hsourceE : ENNReal.ofReal ((K^5)⁻¹*
        (((2:ℝ)^p.T (p.lev b))⁻¹*(ν (p.world b)).real (p.assigned b))) ≤ μ univ := by
      rw [← ENNReal.ofReal_toReal (measure_ne_top μ univ)]
      exact ENNReal.ofReal_le_ofReal hsource
    have hhalf : ENNReal.ofReal ((K^5)⁻¹*
        (((2:ℝ)^p.T (p.lev b))⁻¹*(ν (p.world b)).real (p.assigned b))/2) ≤ μ univ/2 := by
      rw [ENNReal.ofReal_div_of_pos (by norm_num)]
      norm_num only [ENNReal.ofReal_ofNat]
      exact ENNReal.div_le_div_right hsourceE 2
    have hcapture : ENNReal.ofReal ((K^5)⁻¹*
        (((2:ℝ)^p.T (p.lev b))⁻¹*(ν (p.world b)).real (p.assigned b))/32) ≤ μ menu.captured := by
      calc
        _ = (1/16:ENNReal)*ENNReal.ofReal ((K^5)⁻¹*
            (((2:ℝ)^p.T (p.lev b))⁻¹*(ν (p.world b)).real (p.assigned b))/2) := by
          have h16 : (1/16:ENNReal)=ENNReal.ofReal (1/16:ℝ) := by
            norm_num [ENNReal.ofReal_div_of_pos]
          rw [h16,← ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 1/16)]
          congr 1
          ring
        _ ≤ (1/16:ENNReal)*(μ univ/2) := mul_le_mul' le_rfl hhalf
        _ ≤ _ := hn
    exact ⟨⟨S,hS,hSsub,hSopen,bm,hbm,hsource,menu,hcapture,hdom⟩⟩

end Actual

section Prepared
variable {d : ProblemData} {Sdim η : ℝ} (hd : d.Valid Sdim η) {k : ℕ}
    {m Mp Dp : ℕ} {p : OriginalPath (d.W k)} {κ₁ δ₀ σp : ℝ} {s : ℕ → ℝ}
    (hp : p.Valid 0 (d.N k) d.L (d.ω k) (d.ν k) (d.E k) (d.B k) d.f κ₁ m s δ₀ Mp Dp σp)
    {a : AtlasData p} {Ξ : ℝ} {Mf Df : ℕ} {α e : ℝ}
    {H : Fin (d.W k) → Set Incidence}
    (ha : a.Valid (d.N k) d.L (d.ω k) (d.ν k) (d.E k) (d.B k) m s Ξ Mf Df 2 α e H)
    {τdensity : ℝ} {R U : Finset ℝ}

include hd hp ha in
/-- From every nonzero prepared original pair at the fixed stage, the
frozen candidate or a genuine narrow source is constructed. All source,
mesh, clock and support inputs are supplied internally. -/
theorem PreparedDensitySource.candidate_or_narrow_at_pair
    (q : PreparedDensitySource d k p a H m α Sdim τdensity R U)
    (hH : ∀ w, MeasurableSet (H w))
    (hHsub : ∀ w, H w ⊆ {z | ∃ b : Fin p.C,
      p.lev b=m-1 ∧ p.world b=w ∧ z ∈ p.counted b})
    {Cmk ρ d₁ τ u0 : ℝ} (hC : 0 < Cmk)
    (hMK : Submission.Lib.K4ContinuousKakeya.FiniteMK 3 Cmk)
    (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (hτ : 0 ≤ τ)
    (hprofile : ∀ r, 0 ≤ r → r ≤ d.L → |d.f r-d.f 0-d₁*r| ≤ δ₀*d.L)
    (hgrid : Grid κ₁ ρ m s Ξ δ₀ u0) (hκ : 0 < κ₁) (hκ1 : κ₁ ≤ 1)
    (he : 0 < e) (he1 : e ≤ 1/8) (hfitSmall : 2*Ξ ≤ e*κ₁^2/64)
    (hα : α ≤ groupToleranceBound d.L ρ Ξ)
    (hfour : 4 ≤ d.N k^(Ξ*d.L/2)) (htwo : 2 ≤ d.N k^(d.L/8))
    {K : ℝ} (hK : 2000000 ≤ K) (hKupper : K ≤ d.N k^(ρ*Ξ*d.L/1000))
    (hmK : 64*(m:ℝ) ≤ K)
    (hκK : p.κ ≤ K)
    (hαK : d.N k^α ≤ K)
    (hCK : Cmk ≤ K)
    (b : OriginalPair (a := a) (Nk := d.N k) (L := d.L) (α := α))
    (hb : q.packetLaw b.2 b.1 univ ≠ 0)
    (hlev : p.lev b.1 = groupDepth m s κ₁ Ξ a.level)
    {Mc : ℕ} (hMc : 3*Mf+9 ≤ Mc) :
    ∃ sc : OriginalCandidateScales p a (d.N k) d.L ρ Ξ α e m b.1,
      DirectCandidate (d.N k) d.L (d.W k) (d.ν k) (d.B k) Mc d₁ ρ Ξ τ
        p.r p.T p.C p.lev p.world p.bin p.assigned H ∨
      Nonempty (OriginalNarrowSource p a H (d.ν k (p.world b.1)) (d.ω k (p.world b.1))
        b.2 b.1 K sc.width K⁻¹
          (q.packetLaw b.2 b.1)) := by
  classical
  have hL : 0 < d.L := hd.2.2.2.1
  have hΞ : 0 < Ξ := hgrid.2.1
  have hNk : 2 ≤ d.N k := hd.1 k
  obtain ⟨M,D,hdata⟩ := hd.2.2.2.2.2.2.2.2.1
  obtain ⟨sc⟩ := exists_original_candidate_scales hp ha hNk hL hgrid hκ hκ1 he he1
    hfitSmall hρ.le hρ1 hα hfour htwo b.1 hlev
  obtain ⟨S,hSsub,hS,hSopen,hfloor,hdom⟩ := q.exists_open_physical_source hd hp ha hH
    hgrid.1.1 b hb (by linarith : 2 ≤ K) hmK hκK hαK
  have hw : p.world (a.original b.2)=p.world b.1 := (Finset.mem_filter.mp b.2.2).2.2.1
  refine ⟨sc,original_source_candidate_or_narrow hp ha hNk hL
    (fun w => ((hdata k).2.2.2.1 w).1) (fun w => ((hdata k).2.2.2.1 w).2.1)
    hC hMK (by positivity) hgrid.2.2.2.2.2.2.2.2.2.2.2.1 hτ hprofile
    hK hKupper hκK hCK b.2 b.1 hw hMc sc S hS hSsub hSopen
    (fun z hz => hHsub _ (hSsub hz).1.2) (q.packetLaw b.2 b.1) hdom ?_⟩
  simpa only [originalPhysicalLaw,Measure.real,Measure.restrict_apply_univ] using hfloor

end Prepared

end

end Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource
