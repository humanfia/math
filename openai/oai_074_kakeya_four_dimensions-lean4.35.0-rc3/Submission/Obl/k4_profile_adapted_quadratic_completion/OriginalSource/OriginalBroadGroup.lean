/- Adapted from this LOT tree, o289, branch x1048, commit d19f4f04.
Source: Submission/Obl/k4_profile_adapted_potential_completion/Quadratic/OriginalBroadGroup.lean.
Concrete original-law construction; earlier same-tree provenance retained below. -/
/- Adapted from this LOT tree, o283, branch x1015, commit 2dc55c9aa24de2b53dd248fb781998584b975e84.
   Source: Submission/Obl/k4_quadratic_original_reference_completion/OriginalBroadGroup.lean.
   Concrete original-law construction; no completion end theorem is used. -/
import Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource.OriginalMeshSupport
import Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource.TaggedBroadCore
import Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource.Support.HeavySourceGroup
import Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource.OriginalGroupEvents

/-! Heavy original groups from the actual broad part of one source. -/

namespace Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource

open MeasureTheory Set MvPolynomial
open Submission.Lib.K4OriginalGeometricReference.PhysicalGraphCells
open scoped ENNReal NNReal

noncomputable section

abbrev OriginalGroupingState := ℤ × (Fin 3 → ℤ)

def originalGroupingState {W : ℕ} {p : OriginalPath W} (a : AtlasData p)
    (v : Fin a.n) (b : Fin p.C) (bm width : ℝ) (z : Incidence) : OriginalGroupingState :=
  (a.interceptCode v width z.1,baseCode bm (originalSupportBase p b z))

def originalBroadMask {W : ℕ} {p : OriginalPath W} (a : AtlasData p)
    (ν : Measure Trajectory) (v : Fin a.n) (b : Fin p.C)
    (S : Set Incidence) (bm width δ : ℝ) : Set Incidence :=
  let prior := ν.restrict (p.assigned b)
  let V := fun z : Incidence =>
    Support.frameVelocity (p.T (p.lev b)) (p.velocity b) (p.frame b) z.1
  S ∩ entryStateBroadSet ((prior.prod volume).restrict S)
    (originalGroupingState a v b bm width) V δ (1/16)

theorem measurable_originalGroupingState {W : ℕ} {p : OriginalPath W} (a : AtlasData p)
    (v : Fin a.n) (b : Fin p.C) (bm width : ℝ) :
    Measurable (originalGroupingState a v b bm width) := by
  apply ((a.interceptCode_measurable v width).comp measurable_fst).prodMk
  exact Filling.measurable_affineCode
    (Support.measurable_frameIntercept _ _ _ _) (Support.measurable_frameVelocity _ _ _) bm

section Actual
variable {W m Mp Dp : ℕ} {p : OriginalPath W} {Nk L κ₁ δ₀ σp : ℝ}
    {ω : Fin W → ℝ} {ν : Fin W → Measure Trajectory}
    {E : Fin W → Set Incidence} {B : Fin W → ℝ} {f : ℝ → ℝ} {s : ℕ → ℝ}
    (hp : p.Valid 0 Nk L ω ν E B f κ₁ m s δ₀ Mp Dp σp)
    {a : AtlasData p} {Ξ : ℝ} {Mf Df : ℕ} {α e : ℝ}
    {H : Fin W → Set Incidence}
    (ha : a.Valid Nk L ω ν E B m s Ξ Mf Df 2 α e H)

include hp ha in
/-- The mesh and support are chosen BEFORE intercepts are selected.
If the actual tagged broad mask has the stated original-reference mass,
long-time pruning and MK3 yield an actual local heavy group. -/
theorem exists_original_broad_group_mesh (hN : 2 ≤ Nk)
    {Cmk : ℝ} (hC : 0 ≤ Cmk) (hMK : Submission.Lib.K4ContinuousKakeya.FiniteMK 3 Cmk)
    (v : Fin a.n) (b : Fin p.C) (hw : p.world (a.original v) = p.world b)
    [IsProbabilityMeasure (ν (p.world b))] (hB : 0 < B (p.world b))
    (n : ℕ) (hn : p.lev b+n < m)
    (S : Set Incidence) (hS : MeasurableSet S)
    (hSv : S ⊆ a.counted v) (hSb : S ⊆ p.counted b) (hSH : S ⊆ H (p.world b))
    (hSopen : ∀ z ∈ S, (p.bin b:ℝ)/(2:ℝ)^p.T (p.lev b) < z.2 ∧
      z.2 < ((p.bin b:ℝ)+1)/(2:ℝ)^p.T (p.lev b))
    (hSterm : ∀ z ∈ S, ∃ b', p.lev b'=m-1 ∧ p.world b'=p.world b ∧ z ∈ p.counted b')
    {width : ℝ} (hwidth : 0 < width)
    (hmdo : delta Nk (p.r (p.lev b+n)) ≤ delta Nk (p.r (p.lev (a.original v))))
    (hfit : Nk^α*delta Nk (p.r a.level+e*(Real.log ((2:ℝ)^p.T a.level)/Real.log Nk)) ≤ width) :
    ∃ bm : ℝ≥0, 0 < bm ∧ ∀ (δ γ : ℝ) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hγ : 0 < γ),
      let prior := (ν (p.world b)).restrict (p.assigned b)
      let R := ((2:ℝ)^p.T (p.lev b))⁻¹*(ν (p.world b)).real (p.assigned b)
      let rt : ℝ≥0 := NNReal.mk (γ*((2:ℝ)^p.T (p.lev b))⁻¹/64) (by positivity)
      γ*R/2 ≤ (prior.prod volume).real
        (originalBroadMask a (ν (p.world b)) v b S bm width δ) →
      ∃ g : ℤ,
        ENNReal.ofReal
          ((γ*R/4)*((δ/(120*(2*p.κ)^2))^3/2)/
            (((8*Cmk*(4:ℝ)^3)^2*(((rt⁻¹:ℝ≥0):ℝ))^3)*10*
              originalSupportVolume p Nk L δ₀ f b n width)) ≤
          ((ν (p.world b)).prod volume) (a.localGroupEvent H v b width g) := by
  have hN1 : 1 ≤ Nk := by linarith
  have hN0 : 0 < Nk := by linarith
  have hκ : 0 < p.κ := zero_lt_one.trans_le hp.one_le_slack
  have hv := ha.2.2.2.2.2.2.2.2.1 v
  have hSo : S ⊆ p.counted (a.original v) := hSv.trans hv.2.2.2.1
  obtain ⟨bm,hbm,Sj,hcard,hcover,hpot⟩ := exists_original_mesh_support hp hN1
    b (a.original v) hw hB n hn S hSb hSo hSopen hSterm (a.potential v) hwidth hmdo
  refine ⟨bm,hbm,?_⟩
  intro δ γ hδ hδ1 hγ
  dsimp only
  let prior := (ν (p.world b)).restrict (p.assigned b)
  let M : Measure Incidence := prior.prod volume
  let R := ((2:ℝ)^p.T (p.lev b))⁻¹*(ν (p.world b)).real (p.assigned b)
  let rt : ℝ≥0 := NNReal.mk (γ*((2:ℝ)^p.T (p.lev b))⁻¹/64) (by positivity)
  let state := originalGroupingState a v b bm width
  let V := fun z : Incidence =>
    Support.frameVelocity (p.T (p.lev b)) (p.velocity b) (p.frame b) z.1
  let T := originalBroadMask a (ν (p.world b)) v b S bm width δ
  intro hTmass
  have hstate : Measurable state := measurable_originalGroupingState a v b bm width
  have hVm : Measurable V := (Support.measurable_frameVelocity _ _ _).comp measurable_fst
  have hSunit : S ⊆ univ ×ˢ Icc (0:ℝ) 1 := fun z hz =>
    ⟨mem_univ _,Support.block_unit (hp.label_bin b) (hp.counted_support b z (hSb hz)).2.2.1⟩
  have hTsub : T ⊆ S := inter_subset_left
  have hTm : MeasurableSet T := hS.inter
    (measurableSet_entryStateBroadSet (M.restrict S) hstate V δ (1/16))
  have hMfin (A : Set Incidence) (hA : A ⊆ S) : M A ≠ ⊤ := by
    apply ne_top_of_le_ne_top (b := prior univ) (measure_ne_top prior univ)
    calc
      _ ≤ M (univ ×ˢ Icc (0:ℝ) 1) := measure_mono (hA.trans hSunit)
      _ = _ := by simp [M,Measure.prod_prod,Real.volume_Icc]
  obtain ⟨G,hGT,hG,hlong,hloss,hstrip⟩ := exists_tagged_broad_long_core prior S hS
    hSunit state hstate V hVm δ (1/16) (rt:ENNReal) (1/8) (by norm_num) (by norm_num)
  have hGS : G ⊆ S := hGT.trans hTsub
  have hGfin : M G ≠ ⊤ := hMfin G hGS
  have hTfin : M T ≠ ⊤ := hMfin T hTsub
  have hR : 0 < R := by
    have hprior : 0 < (ν (p.world b)).real (p.assigned b) := by
      exact ENNReal.toReal_pos (original_prior_ne_zero hp hN0 b) (measure_ne_top _ _)
    dsimp only [R]
    positivity
  have hrt : 0 < rt := by change 0 < γ*((2:ℝ)^p.T (p.lev b))⁻¹/64; positivity
  have hduration : ((rt:ENNReal)*prior univ).toReal = γ*R/64 := by
    rw [ENNReal.toReal_mul,ENNReal.coe_toReal]
    rw [show prior univ = (ν (p.world b)) (p.assigned b) from Measure.restrict_apply_univ (p.assigned b)]
    change (γ*((2:ℝ)^p.T (p.lev b))⁻¹/64)*
      ((ν (p.world b)) (p.assigned b)).toReal = γ*R/64
    dsimp only [R,Measure.real]
    ring
  have hthetaloss : ((1/8:ENNReal)*M T).toReal = M.real T/8 := by
    rw [ENNReal.toReal_mul]
    norm_num [Measure.real,div_eq_mul_inv]
    ring
  have hmassG : γ*R/4 ≤ M.real G := by
    have h := ENNReal.toReal_mono
      (ENNReal.add_ne_top.mpr ⟨hGfin,ENNReal.add_ne_top.mpr
        ⟨ENNReal.mul_ne_top (by exact ENNReal.coe_ne_top) (measure_ne_top _ _),
          ENNReal.mul_ne_top (by norm_num) hTfin⟩⟩) hloss
    rw [ENNReal.toReal_add hGfin (by finiteness),ENNReal.toReal_add (by finiteness)
      (by finiteness),hduration,hthetaloss] at h
    change M.real T ≤ M.real G+(γ*R/64+M.real T/8) at h
    nlinarith
  let af := Support.frameInterceptOn (p.assigned b) (p.T (p.lev b))
    (p.center b) (p.velocity b) (p.frame b)
  let Vf := Support.frameVelocityOn (p.assigned b) (p.T (p.lev b)) (p.velocity b) (p.frame b)
  have haf : Measurable af := Support.measurable_frameInterceptOn (hp.assigned_measurable b) _ _ _ _
  have hVf : Measurable Vf := Support.measurable_frameVelocityOn (hp.assigned_measurable b) _ _ _
  have hA (z : Incidence) (hz : z ∈ G) : z.1 ∈ p.assigned b :=
    (hp.counted_support b z (hSb (hGS hz))).2.1
  have hbase (z : Incidence) (hz : z ∈ G) :
      Support.affineBase af Vf z = originalSupportBase p b z :=
    Support.affineBase_frameOn (hA z hz)
  have hvel (z : Incidence) (hz : z ∈ G) : Vf z.1 = V z := by
    dsimp only [V,Vf,Support.frameVelocityOn]
    rw [if_pos (hA z hz)]
  have hatime : ∀ l, af l 0 = 0 := by
    intro l
    dsimp only [af,Support.frameInterceptOn]
    split_ifs <;> simp [Support.frameIntercept]
  have hBa : ∀ l, ‖af l‖ ≤ 3*p.κ := by
    intro l
    dsimp only [af,Support.frameInterceptOn]
    split_ifs with hl
    · exact originalSupportIntercept_bound hp b l hl
    · simpa using (by positivity : 0 ≤ 3*p.κ)
  have hspeed : ∀ l, ‖Vf l‖ ≤ 2*p.κ := by
    intro l
    dsimp only [Vf,Support.frameVelocityOn]
    split_ifs with hl
    · exact originalSupportVelocity_bound hp b l hl
    · simpa using (by positivity : 0 ≤ 2*p.κ)
  have hfitG : ∀ z ∈ G, |eval (point z.1 z.2) (p.test (a.original v))-
      originalSupportPotential p b (a.potential v) (Support.affineBase af Vf z)-
        a.ownIntercept v z.1| ≤ 1*width := by
    intro z hz
    rw [hbase z hz,originalSupportPotential_base p b (hp.chart b).1]
    have hvz := (hv.2.1.2.2.2.2.2.2.2.2.2.2.1 z (hSv (hGS hz)))
    have ht : z.2 ∈ Icc ((p.bin (a.original v):ℝ)/(2:ℝ)^p.T a.level)
        (((p.bin (a.original v):ℝ)+1)/(2:ℝ)^p.T a.level) := by
      simpa only [hv.1] using hvz.2.2.1
    simpa only [eval_residualTest,one_mul] using
      (ha.quadratic_own_fit v z.1 hvz.2.1 z.2 ht).trans hfit
  have hpotG : ∀ z ∈ G, ∀ z' ∈ G,
      baseCode bm (Support.affineBase af Vf z) = baseCode bm (Support.affineBase af Vf z') →
      |originalSupportPotential p b (a.potential v) (Support.affineBase af Vf z)-
        originalSupportPotential p b (a.potential v) (Support.affineBase af Vf z')| ≤ 1*width := by
    intro z hz z' hz' hc
    rw [hbase z hz,hbase z' hz'] at hc ⊢
    simpa only [one_mul] using hpot z (hSb (hGS hz)) z' (hSb (hGS hz')) hc
  let I₀ := Finset.Icc ⌊-(300*(Nk^Mf)^3)/width⌋ ⌊(300*(Nk^Mf)^3)/width⌋
  have hI₀ : ∀ z ∈ G, ⌊a.ownIntercept v z.1/width⌋ ∈ I₀ := by
    intro z hz
    have hl := (hv.2.1.2.2.2.2.2.2.2.2.2.2.1 z (hSv (hGS hz))).2.1
    have hb := abs_le.mp (ha.ownIntercept_bound hp hN v z.1 hl)
    exact Finset.mem_Icc.mpr ⟨Int.floor_mono (div_le_div_of_nonneg_right hb.1 hwidth.le),
      Int.floor_mono (div_le_div_of_nonneg_right hb.2 hwidth.le)⟩
  have hstripG : ∀ i ∈ I₀, ∀ k : Fin 3 → ℤ, ∀ nv : Plane, ‖nv‖ = 1 → ∀ c : ℝ,
      M (G ∩ (fun z : Incidence => ⌊a.ownIntercept v z.1/width⌋) ⁻¹' {i} ∩
        Filling.affineCode af Vf bm ⁻¹' {k} ∩
        (fun z : Incidence => Vf z.1) ⁻¹' Submission.Lib.K4VelocityStrips.affineStrip nv c δ) ≤
      M (G ∩ (fun z : Incidence => ⌊a.ownIntercept v z.1/width⌋) ⁻¹' {i} ∩
        Filling.affineCode af Vf bm ⁻¹' {k})/2 := by
    intro i hi k nv hnv c
    have hs := hstrip (i,k) nv hnv c
    have hVstrip : MeasurableSet (V ⁻¹' Submission.Lib.K4VelocityStrips.affineStrip nv c δ) :=
      (Submission.Lib.K4VelocityStrips.measurableSet_affineStrip nv c δ).preimage hVm
    have hsi : MeasurableSet (state ⁻¹' {(i,k)}) := hstate (measurableSet_singleton _)
    simp only [entryStateLaw,Measure.restrict_restrict hsi,Measure.restrict_apply hVstrip,
      Measure.restrict_apply_univ] at hs
    norm_num at hs
    convert hs using 1
    · congr 1
      ext z
      by_cases hz : z ∈ G
      · simp [hz,state,originalGroupingState,AtlasData.interceptCode,
          ← hbase z hz,Support.baseCode_affineBase,← hvel z hz,and_assoc,and_left_comm,and_comm]
      · simp [hz]
    · have hfrac : (16:ENNReal)⁻¹/(8:ENNReal)⁻¹ = (2:ENNReal)⁻¹ := by
        apply (ENNReal.toReal_eq_toReal_iff' (ENNReal.div_ne_top (by simp) (by simp)) (by simp)).mp
        norm_num [ENNReal.toReal_div]
      rw [hfrac,div_eq_mul_inv,mul_comm]
      congr 1
      congr 1
      ext z
      by_cases hz : z ∈ G
      · simp [hz,state,originalGroupingState,AtlasData.interceptCode,
          ← hbase z hz,Support.baseCode_affineBase,and_assoc,and_left_comm,and_comm]
      · simp [hz]
  have hVol := originalSupportVolume_pos hp hN0 b n hwidth
  obtain ⟨g,hgi,hgpos,hg⟩ := Support.heavy_group_in_source hC hMK prior G hG hGfin hrt
    hlong af haf hatime hBa Vf hVf (by linarith [hp.one_le_slack]) hspeed bm hbm
    (fun z => eval (point z.1 z.2) (p.test (a.original v))) (a.ownIntercept v)
    (a.ownIntercept_measurable v) (originalSupportPotential p b (a.potential v))
    hwidth (by norm_num : (0:ℝ) ≤ 1) (by norm_num : (0:ℝ) ≤ 1) hfitG hpotG Sj
    (fun z hz => by rw [hbase z hz]; exact hcover z (hGS hz)) hVol hcard I₀ hI₀ hδ hδ1
    hstripG (by positivity : 0 < γ*R/4) hmassG
  refine ⟨g,?_⟩
  have hπdom : M ≤ (ν (p.world b)).prod volume := by
    dsimp only [M,prior]
    rw [Measure.restrict_prod_eq_prod_univ]
    exact Measure.restrict_le_self
  have hsub : G ∩ (fun z : Incidence => ⌊a.ownIntercept v z.1/width⌋) ⁻¹' {g} ⊆
      a.localGroupEvent H v b width g := by
    intro z hz
    exact ⟨⟨⟨hSv (hGS hz.1),hSb (hGS hz.1)⟩,hSH (hGS hz.1)⟩,hz.2⟩
  have hgroupfin : M (G ∩ (fun z : Incidence => ⌊a.ownIntercept v z.1/width⌋) ⁻¹' {g}) ≠ ⊤ :=
    ne_top_of_le_ne_top hGfin (measure_mono inter_subset_left)
  have hbound := ENNReal.ofReal_le_ofReal hg
  rw [Measure.real,ENNReal.ofReal_toReal hgroupfin] at hbound
  norm_num only [one_mul,show 2*(2*(1:ℝ)+1+1)+2=10 by norm_num] at hbound
  simpa only [R,rt,show (4:ℝ)^3=64 by norm_num] using
    hbound.trans ((hπdom _).trans (measure_mono hsub))

end Actual

end

end Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource
