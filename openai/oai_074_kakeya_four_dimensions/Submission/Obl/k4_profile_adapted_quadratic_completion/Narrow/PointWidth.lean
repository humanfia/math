import Submission.Obl.k4_profile_adapted_quadratic_completion.Narrow.ActualWidthData
import Submission.Obl.k4_profile_adapted_quadratic_completion.Narrow.PinnedShading
import Submission.Obl.k4_profile_adapted_quadratic_completion.Narrow.ShadedPlankEvents
import Submission.Obl.k4_profile_adapted_quadratic_completion.Narrow.T1Constants
import Submission.Obl.k4_profile_adapted_quadratic_completion.Narrow.GlobalPlankMass
import Submission.Obl.k4_profile_adapted_quadratic_completion.Narrow.CompletionParameters
import Submission.Obl.k4_profile_adapted_quadratic_completion.Narrow.FormatClosure
import Submission.Obl.k4_profile_adapted_quadratic_completion.Narrow.OutputNumerics
import Submission.Obl.k4_profile_adapted_quadratic_completion.Narrow.MassNumerics
import Submission.Obl.k4_profile_adapted_quadratic_completion.Narrow.OriginalDetLower
import Submission.Obl.k4_profile_adapted_quadratic_completion.Narrow.FullGainNumerics
import Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource.FixedPreclassSource
import Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource.FiniteClassCatalog
import Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource.ClassReferenceBudget

/-!
# The actual width data at one index, from the fixed preclass source

`point_actual_width_data` manufactures `ActualWidthData` at one index from the prepared source `q`,
the fixed preclass source `src` and the scales. The stages are:
1. S1, fine-cell certificates and the genuine shading (`exists_pinned_certified_shading`);
2. class pruning at ratio `H^-13`;
3. the T1 class plank families (`shadedT1Cover`), with the S2 cap `hS2` and the sparse
   comparison;
4. the fixed formats, the full gain, the output numerics and the global mass.
-/

namespace Submission.Obl.k4_profile_adapted_quadratic_completion.Narrow

open MeasureTheory Set
open Submission.Lib.K4XInterface
open Submission.Lib.K4ContinuousPlanks Submission.Lib.K4FinitePlankAtlases
open Submission.Obl.k4_initial_horizon_bound (actualBaseCell incidenceDuration)
open Submission.Obl.k4_horizon_light_cell_mass (Raw rawChart)
open Submission.Obl.k4_native_base_flattening (baseCoordinates)
open Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource
open scoped ENNReal

noncomputable section
set_option autoImplicit false

/-- The fixed output format power of the point construction. -/
def pointFormatPower (Mp Mf MT ML meshPower MF : ℕ) : ℕ :=
  max ((4 * Mf + ML + 10) + (1 + 3 * (2 * (meshPower + 1)) + (MF + 2 * Mp + 11)))
    (plankOutputExponent Mp Mf MT (2 * (meshPower + 1))
      (1 + 3 * (2 * (meshPower + 1)) + (MF + 2 * Mp + 11)))

section Point

variable {d : ProblemData} {S₀ η : ℝ} (hd : d.Valid S₀ η)
    {k m Mp Dp : ℕ} {p : OriginalPath (d.W k)} {κ₁ δ₀ σp : ℝ} {s : ℕ → ℝ}
    (hp : p.Valid 0 (d.N k) d.L (d.ω k) (d.ν k) (d.E k) (d.B k) d.f κ₁ m s δ₀ Mp Dp σp)
    {a : AtlasData p} {Ξ α e : ℝ} {Mf Df : ℕ}
    {H : Fin (d.W k) → Set Incidence}
    (ha : a.Valid (d.N k) d.L (d.ω k) (d.ν k) (d.E k) (d.B k) m s Ξ Mf Df 2 α e H)

set_option maxHeartbeats 2000000 in
include hd hp ha in
/-- **The actual width data at one index.** -/
theorem point_actual_width_data
    (hHm : ∀ w, MeasurableSet (H w))
    (hHsub : ∀ w, H w ⊆ {z | ∃ b : Fin p.C, p.lev b = m - 1 ∧ p.world b = w ∧ z ∈ p.counted b})
    {d₁ ρgain : ℝ} (hd₁ : 0 ≤ d₁) (hd₁1 : d₁ < 1)
    (hlinear : ∀ r, 0 ≤ r → r ≤ d.L → |d.f r - d.f 0 - d₁ * r| ≤ δ₀ * d.L)
    (hδ₀1 : δ₀ ≤ 1) (hL : 0 ≤ d.L)
    -- the scale `H = N^λ`
    {lam : ℝ} (hlam : 0 < lam) (hlam100 : lam ≤ 1 / 100) (hH : 1936 ≤ d.N k ^ lam)
    (hHN : d.N k ^ lam ≤ d.N k)
    -- the prepared and fixed preclass sources
    {S : ℝ} {Ugrid : Finset ℝ}
    (q : PreparedDensitySource d k p a H m α S lam
      (Submission.Obl.k4_uncapped_native_capping.UWE.coarseDepthGrid d.L lam) Ugrid)
    {r t : ℝ} {hr : 0 < r} {ht : 0 < t} {θparent : ℝ≥0∞} {θ₂ Acrit : ℝ} {J j : ℕ}
    (src : FixedPreclassSource hp ha q hr ht θparent θ₂ Acrit J j)
    (hsrc : ENNReal.ofReal ((d.N k ^ lam) ^ 4)⁻¹ ≤ src.final univ)
    -- class depth and width
    (hjm : j ≤ m - 1) (hdeep : a.level < j)
    (hcomparison : (2 : ℝ) ^ p.T a.level *
      d.N k ^ (a.gain * d.L + |p.nw a.level| + 4 * α) ≤ (2 : ℝ) ^ p.T j)
    {ag : ℝ} (hag0 : 0 ≤ ag)
    (hrcgrid : p.r j + ag * d.L ∈
      Submission.Obl.k4_uncapped_native_capping.UWE.coarseDepthGrid d.L lam)
    (hrc0 : 0 ≤ p.r j + ag * d.L) (hrcL : p.r j + ag * d.L ≤ d.L)
    (hdepth : p.r a.level ≤ p.r j + ag * d.L)
    {width : ℝ} (hwid : 0 < width) {ML : ℕ} (hwidthML : (d.N k ^ ML)⁻¹ ≤ width)
    (hα : 0 ≤ α)
    (hprecision : d.N k ^ α * delta (d.N k) (p.r a.level + e *
      (Real.log ((2 : ℝ) ^ p.T a.level) / Real.log (d.N k))) + width / 2 ≤
        4 * d.N k ^ (2 * α) * delta (d.N k) (p.r j + ag * d.L))
    (K : ℕ) (hK : p.κ * d.N k ^ α * (2 * (d.N k ^ α * delta (d.N k) (p.r a.level + e *
      (Real.log ((2 : ℝ) ^ p.T a.level) / Real.log (d.N k))) +
        d.N k ^ α * delta (d.N k) (p.r j + ag * d.L)) / width + 2) ≤ K)
    (hK3 : (K : ℝ) ≤ 3 * (d.N k ^ lam) ^ 2)
    -- the uniform flattening at the fine mesh
    (meshPower : ℕ)
    (hflat : ∀ l ∈ a.fullClassCatalog (d.N k) width Mf, ∃ raw g : Raw → ℝ, Measurable raw ∧
      (∀ x, 0 ≤ raw x) ∧ Integrable raw volume ∧
      (a.oldNativeClassLaw (d.ν k) width l).map rawChart =
        volume.withDensity (fun x => ENNReal.ofReal (raw x)) ∧
      Measurable g ∧ (∀ x, 0 ≤ g x) ∧
      (∀ x y, (∀ i ∉ baseCoordinates, x i = y i) →
        (∀ i ∈ baseCoordinates,
          ⌊(((⌈d.N k⌉₊ ^ meshPower : ℕ) : ℝ) * x i)⌋ =
            ⌊(((⌈d.N k⌉₊ ^ meshPower : ℕ) : ℝ) * y i)⌋) → g x = g y) ∧
      Submission.Lib.K4ModelReduction.densityL1Distance volume g raw ≤
        ENNReal.ofReal (d.N k ^ (4 * Mf + ML + 10 + 20))⁻¹)
    -- T1 constants
    {εT1 ζ : ℝ} (hεT1 : 0 < εT1) (hεT1_1 : εT1 ≤ 1) (hζ : 0 ≤ ζ)
    (hmeshζ : ((2 * (meshPower + 1) : ℕ) : ℝ) * εT1 ≤ ζ)
    (hCT1 : shadedT1Constant εT1 hεT1 ≤ d.N k ^ lam)
    (hηT1 : 6 * lam ≤ shadedT1Eta εT1 hεT1)
    -- the coarse mesh and the full gain
    (Dcoarse : ℕ) (hDc : 0 < Dcoarse) (hDcmesh : d.N k ^ (4 * Ξ * d.L) ≤ Dcoarse)
    (h128 : 128 ≤ d.N k ^ (Ξ * d.L)) (herror : 2 * σp + δ₀ * d.L ≤ 2 * Ξ * d.L)
    -- the S2 cap
    (hS2 : ∀ (flat : ℝ) (E : Set ((Fin a.n × Trajectory) × ℝ)), MeasurableSet E →
      (∀ z ∈ E, z.1.2 ∈ a.assigned z.1.1) →
      ENNReal.ofReal flat • ((a.trajectoryReference (d.ω k) (d.ν k)).prod volume).restrict E ≤
        src.final.map a.clockEncoding →
      ∀ v : Fin a.n, 0 < d.ω k (p.world (a.original v)) →
      ∀ (code : ℤ) (Sl : Set Trajectory) (cell : ℕ × (Fin 2 → ℤ)),
      (((ENNReal.ofReal flat • d.ν k (p.world (a.original v))).restrict Sl).prod volume).real
          (shadedClassSection a width E (v, code) ∩
            actualBaseCell Dcoarse (nativePlankStart (originalPlankFrame p (a.original v)))
              (nativePlankSpeed (originalPlankFrame p (a.original v))) ⁻¹' {cell}) ≤
        (originalClockLength p (a.original v)) ^ 2 *
          d.N k ^ (-d.f (p.r j + ag * d.L) - (1 - d₁) * ρgain * Ξ * d.L / 4) /
            (Dcoarse : ℝ) ^ 3)
    -- the scalar budgets
    (hδL : δ₀ * d.L ≤ (1 - d₁) * ρgain * Ξ * d.L / 1000)
    (hsparse : 2 * δ₀ * d.L + 33 * lam + ζ <
      (1 - d₁) * ρgain * Ξ * d.L / 4)
    {εOut : ℝ} (hεOut : 0 < εOut) (hεOut8 : εOut ≤ 1 / 8)
    (hsmall : 100 * lam + 2 * ζ ≤ εOut / 4) (htwo : 2 ≤ d.N k ^ (εOut / 8))
    (hαlam : d.N k ^ α ≤ d.N k ^ lam) (hslack : d.N k ^ α ≤ d.N k ^ εOut)
    (hsize : 64 * p.κ ^ 2 ≤ d.N k ^ εOut) (hσ : σp ≤ 1)
    (hroom : p.r a.level + 2 * Ξ * d.L ≤ d.L)
    {MT : ℕ} (hT : (2 : ℝ) ^ p.T a.level ≤ d.N k ^ MT) :
    Nonempty (ActualWidthData hd hp ha
      (pointFormatPower Mp Mf MT ML meshPower ⌈max (d.f 0 + 2 * d.L + 1) 0⌉₊) (max Df 2) εOut) := by
  classical
  -- basic constants
  have hN2 : 2 ≤ d.N k := hd.1 k
  have hN0 : 0 < d.N k := by linarith
  have hN1 : 1 ≤ d.N k := by linarith
  have hH0 : 0 < d.N k ^ lam := Real.rpow_pos_of_pos hN0 _
  obtain ⟨Mdat, Ddat, hdata⟩ := hd.2.2.2.2.2.2.2.2.1
  have hν : ∀ w, IsProbabilityMeasure (d.ν k w) := fun w => ((hdata k).2.2.2.1 w).1
  have hνfin : ∀ w, IsFiniteMeasure (d.ν k w) := fun w => by have := hν w; infer_instance
  obtain ⟨hω0, hω1⟩ :=
    Submission.Obl.k4_balanced_native_packet_transport.FullnessMass.valid_weights hd k
  have hB : ∀ w, 0 < d.B k w := fun w => ((hdata k).2.2.2.1 w).2.1
  -- stage 1: S1, fine-cell certificates and the shading
  have hjc : ∀ b : Fin p.C, p.lev b = j → p.r j ≤ p.r j + ag * d.L ∧ a.deep (d.N k) d.L α b :=
    fun b hb => ⟨by nlinarith [mul_nonneg hag0 hL], ⟨hb ▸ hdeep, hb ▸ hcomparison⟩⟩
  have hδc4 : delta (d.N k) (p.r j + ag * d.L) ≤ 4 * delta (d.N k) (p.r a.level) := by
    have hle : delta (d.N k) (p.r j + ag * d.L) ≤ delta (d.N k) (p.r a.level) :=
      Submission.Obl.k4_clean_cover_graph_atlas.delta_antitone hN1 hdepth
    have hpos : 0 ≤ delta (d.N k) (p.r a.level) := (Submission.Lib.K4XInterface.gδ_pos _ _).le
    linarith
  have hHterm := terminal_subset_levels hHsub hjm
  have hSlmem : ∀ v : Fin a.n, ∀ l ∈ a.assigned v,
      (v, a.interceptCode v width l) ∈ a.fullClassCatalog (d.N k) width Mf :=
    fun v l hl => ha.mem_fullClassCatalog hp hN2 hwid v l hl
  have hSlcard : ((a.fullClassCatalog (d.N k) width Mf).card : ℝ) ≤ d.N k ^ (4 * Mf + ML + 10) :=
    fullClassCatalog_card a hN2 ha.2.2.2.2.2.1 hwid hwidthML
  have hbudget := pinned_shading_budget hH hHN hK3 hSlcard hsrc
  obtain ⟨hNDc, G, Good, hG, hGoodfloor, Sh, hSh, E, hE, hEgood, hEunit, hdom, hmassE, hdur,
      hprior⟩ := exists_pinned_certified_shading hd hp ha q hHm hHterm
    (Finset.mem_insert_of_mem hrcgrid) hrc0 hrcL hjc hδc4 hα hwid K hK
    (θr := ((d.N k ^ lam) ^ 10)⁻¹) (by positivity) src.final (src.final_le.trans src.parent_le)
    (a.fullClassCatalog (d.N k) width Mf) hSlmem meshPower ENNReal.ofReal_ne_top hflat univ
    MeasurableSet.univ (Filter.Eventually.of_forall fun _ => trivial)
    (β := ((d.N k ^ lam) ^ 5)⁻¹) (by positivity) (beta_source_bounds hH).2 hbudget
  -- the pointwise properties of the shading
  have hcounted : ∀ z ∈ E, (a.clockEncoding.symm z).2 ∈ a.counted z.1.1 :=
    fun z hz => (hEgood z hz).1.1.2
  have hassigned : ∀ z ∈ E, z.1.2 ∈ a.assigned z.1.1 := fun z hz =>
    ((ha.2.2.2.2.2.2.2.2.1 z.1.1).2.1.2.2.2.2.2.2.2.2.2.2.1 _ (hcounted z hz)).2.1
  have hflagE : E ⊆ a.clockEncoding.symm ⁻¹'
      fineCellFlag a width (⌈d.N k⌉₊ ^ (meshPower + 1)) Good := fun z hz => (hEgood z hz).1.1.1.2
  have hpureE : E ⊆ a.clockEncoding.symm ⁻¹' pureCeilingSet d k a (p.r j + ag * d.L) lam :=
    fun z hz => (hEgood z hz).1.2
  -- stage 2: class pruning
  set flat : ℝ := ((d.N k ^ lam) ^ 5)⁻¹ / 2 with hflatdef
  have hflat1 : flat ≤ 1 := by
    have := (beta_source_bounds hH).2
    rw [hflatdef]
    linarith
  set Sl := a.fullClassCatalog (d.N k) width Mf with hSldef
  set εc : ℝ≥0∞ := ENNReal.ofReal ((d.N k ^ lam) ^ 13)⁻¹ with hεcdef
  set cs : Fin a.n × ℤ → ℝ≥0∞ := fun l =>
    classClockWeight a (d.ω k) l * shadedClassNativeMass a (d.ν k) flat width E l with hcsdef
  set co : Fin a.n × ℤ → ℝ≥0∞ := fun l =>
    classClockWeight a (d.ω k) l * a.oldNativeClassLaw (d.ν k) width l univ with hcodef
  set Keep := Sl.filter (fun l => 0 < cs l ∧ εc * co l ≤ cs l) with hKeepdef
  have hpart := shaded_class_mass_partition (θ := flat) ha hE hassigned Sl
    (fun v l hl => hSlmem v l hl)
  have hglobal : ENNReal.ofReal (((d.N k ^ lam) ^ 5)⁻¹ ^ 2 / 8) ≤ ∑ l ∈ Sl, cs l := by
    refine hmassE.trans (le_of_eq ?_)
    rw [Measure.smul_apply, smul_eq_mul, Measure.restrict_apply_univ]
    exact hpart
  have hprune := discard_small_relative_classes_enn Sl cs co εc
  have hbudgetOld : ∑ l ∈ Sl, co l ≤ 1 := by
    have h := ha.oldNativeClassLaw_budget hp hν hω0 hω1 width Sl
    rw [← Finset.sum_coe_sort Sl]
    exact h
  have hloss : εc * ∑ l ∈ Sl, co l ≤ εc := by
    calc εc * ∑ l ∈ Sl, co l ≤ εc * 1 := mul_le_mul' le_rfl hbudgetOld
      _ = εc := mul_one _
  have hretained : ENNReal.ofReal ((d.N k ^ lam) ^ 12)⁻¹ ≤ ∑ l ∈ Keep, cs l := by
    refine mass_floor_after_class_pruning (loss := εc * ∑ l ∈ Sl, co l)
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ne_top_of_le_ne_top ENNReal.one_ne_top hbudgetOld))
      hprune ?_
    calc ENNReal.ofReal ((d.N k ^ lam) ^ 12)⁻¹ + εc * ∑ l ∈ Sl, co l
        ≤ ENNReal.ofReal ((d.N k ^ lam) ^ 12)⁻¹ + ENNReal.ofReal ((d.N k ^ lam) ^ 13)⁻¹ :=
          add_le_add le_rfl hloss
      _ ≤ ENNReal.ofReal (((d.N k ^ lam) ^ 5)⁻¹ ^ 2 / 8) := retained_mass_numerics hH
      _ ≤ ∑ l ∈ Sl, cs l := hglobal
  -- per-class facts of the kept classes
  have hfinOld : ∀ l : Fin a.n × ℤ, a.oldNativeClassLaw (d.ν k) width l univ ≠ ⊤ := fun l => by
    have := isFiniteMeasure_oldNativeClassLaw a (d.ν k) width l
    exact measure_ne_top _ _
  have hshle : ∀ l : Fin a.n × ℤ, shadedClassNativeMass a (d.ν k) flat width E l ≤
      a.oldNativeClassLaw (d.ν k) width l univ := fun l =>
    shadedClassSection_mass_le_old hp ha hν hE hcounted l _ (shadedClassPrior_le a (d.ν k) hflat1 l)
  have hkeepE : ∀ l ∈ Keep, 0 < d.ω k (p.world (a.original l.1)) ∧
      0 < shadedClassNativeMass a (d.ν k) flat width E l ∧
      εc * a.oldNativeClassLaw (d.ν k) width l univ ≤ shadedClassNativeMass a (d.ν k) flat width E l := by
    intro l hl
    obtain ⟨_, hpos, hrat⟩ := Finset.mem_filter.mp hl
    have hcw : classClockWeight a (d.ω k) l ≠ 0 := fun h => by
      simp only [hcsdef, h, zero_mul, lt_self_iff_false] at hpos
    have hcwtop : classClockWeight a (d.ω k) l ≠ ⊤ :=
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
    refine ⟨?_, ?_, ?_⟩
    · by_contra hω
      apply hcw
      simp only [classClockWeight, ENNReal.ofReal_eq_zero.mpr (not_lt.mp hω), zero_mul]
    · exact pos_of_ne_zero fun h => by simp only [hcsdef, h, mul_zero, lt_self_iff_false] at hpos
    · have h2 : classClockWeight a (d.ω k) l * (εc * a.oldNativeClassLaw (d.ν k) width l univ) ≤
          classClockWeight a (d.ω k) l * shadedClassNativeMass a (d.ν k) flat width E l := by
        calc _ = εc * (classClockWeight a (d.ω k) l * a.oldNativeClassLaw (d.ν k) width l univ) :=
              by ring
          _ ≤ _ := hrat
      exact (ENNReal.mul_le_mul_iff_right hcw hcwtop).mp h2
  have hkeep : ∀ l : Keep, 0 < (a.oldNativeClassLaw (d.ν k) width l.val).real univ ∧
      0 < (shadedClassNativeMass a (d.ν k) flat width E l.val).toReal ∧
      ((d.N k ^ lam) ^ 13)⁻¹ * (a.oldNativeClassLaw (d.ν k) width l.val).real univ ≤
        (shadedClassNativeMass a (d.ν k) flat width E l.val).toReal := by
    intro l
    obtain ⟨_, hsh, hrat⟩ := hkeepE l.val l.property
    have hshtop : shadedClassNativeMass a (d.ν k) flat width E l.val ≠ ⊤ :=
      ne_top_of_le_ne_top (hfinOld l.val) (hshle l.val)
    refine ⟨?_, ENNReal.toReal_pos hsh.ne' hshtop, ?_⟩
    · exact ENNReal.toReal_pos (hsh.trans_le (hshle l.val)).ne' (hfinOld l.val)
    · have h := ENNReal.toReal_mono hshtop hrat
      rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)] at h
  -- stage 3: the T1 class plank families
  set Dfine : ℕ := ⌈d.N k⌉₊ ^ (meshPower + 1) with hDfinedef
  have hDf1 : 1 ≤ Dfine := Nat.one_le_pow _ _ (Nat.ceil_pos.mpr (by linarith))
  have hDf0 : (0 : ℝ) < Dfine := by exact_mod_cast hDf1
  have hDfmesh : (Dfine : ℝ) ≤ d.N k ^ (2 * (meshPower + 1)) :=
    integer_fine_mesh_upper hN2 (meshPower + 1)
  have hmeshpow : (Dfine : ℝ) ^ εT1 ≤ d.N k ^ ζ :=
    fine_mesh_power_cost hN1 (by omega) hεT1.le hDfmesh hmeshζ
  set θdur : ℝ := ((d.N k ^ lam) ^ 5)⁻¹ / 4 with hθdurdef
  have hθdur0 : 0 < θdur := by positivity
  have hθ6 : ((d.N k ^ lam) ^ 6)⁻¹ ≤ θdur := (beta_source_bounds hH).1
  have hη0 := shadedT1Eta_pos εT1 hεT1
  have hlong : (Dfine : ℝ) ^ (-(shadedT1Eta εT1 hεT1)) ≤ θdur :=
    (fine_mesh_duration hN0 hη0.le hNDc hηT1 hN1).trans hθ6
  set β1 : ℝ := d.N k ^ (-d.f (p.r j + ag * d.L) - lam) with hβ1def
  have hβ1 : 0 < β1 := Real.rpow_pos_of_pos hN0 _
  have hshare : (0 : ℝ) < ((d.N k ^ lam) ^ 10)⁻¹ := by positivity
  have hcells : ∀ l : Keep, ∀ cell ∈ Good l.val,
      ENNReal.ofReal (((d.N k ^ lam) ^ 10)⁻¹ * β1 *
        |(originalPlankFrame p (a.original l.val.1)).D.det| / (4 * (Dfine : ℝ) ^ 3)) ≤
        a.oldNativeClassLaw (d.ν k) width l.val
          (actualBaseCell Dfine physicalStart physicalVelocity ⁻¹' {cell}) := fun l cell hcell =>
    hGoodfloor l.val (Finset.mem_filter.mp l.property).1 cell hcell
  have hshade : ENNReal.ofReal flat •
      ((a.trajectoryReference (d.ω k) (d.ν k)).prod volume).restrict E ≤
        src.final.map a.clockEncoding :=
    hdom.trans (Measure.map_mono Measure.restrict_le_self a.clockEncoding.measurable)
  have hql : ∀ v : Fin a.n, originalClockLength p (a.original v) = a.clockLength := fun v => by
    unfold originalClockLength AtlasData.clockLength
    rw [(ha.2.2.2.2.2.2.2.2.1 v).1]
  let φc : Keep → ℝ := fun _ =>
    a.clockLength ^ 2 * d.N k ^ (-d.f (p.r j + ag * d.L) - (1 - d₁) * ρgain * Ξ * d.L / 4)
  have hφc : ∀ l, 0 ≤ φc l := fun l => by positivity
  have hcap : ∀ l : Keep, ∀ cell,
      (((shadedClassPrior a (d.ν k) flat l.val).restrict (shadedClassLines a width Sh l.val)).prod
          volume).real
        (shadedClassSection a width E l.val ∩
          actualBaseCell Dcoarse (nativePlankStart (originalPlankFrame p (a.original l.val.1)))
            (nativePlankSpeed (originalPlankFrame p (a.original l.val.1))) ⁻¹' {cell}) ≤
        φc l / (Dcoarse : ℝ) ^ 3 := by
    intro l cell
    have h := hS2 flat E hE hassigned hshade l.val.1 (hkeepE l.val l.property).1 l.val.2
      (shadedClassLines a width Sh l.val) cell
    rw [hql] at h
    exact h
  have hcost : 512 * shadedT1Constant εT1 hεT1 * (Dfine : ℝ) ^ εT1 ≤
      d.N k ^ (2 * lam + ζ) := by
    have h512 : (512 : ℝ) ≤ d.N k ^ lam := by linarith
    have hC0 := (shadedT1Constant_pos εT1 hεT1).le
    calc 512 * shadedT1Constant εT1 hεT1 * (Dfine : ℝ) ^ εT1
        ≤ d.N k ^ lam * d.N k ^ lam * d.N k ^ ζ :=
          mul_le_mul (mul_le_mul h512 hCT1 hC0 hH0.le) hmeshpow
            (Real.rpow_nonneg hDf0.le _) (mul_nonneg hH0.le hH0.le)
      _ = d.N k ^ (2 * lam + ζ) := by
          rw [← Real.rpow_add hN0, ← Real.rpow_add hN0]
          ring_nf
  have htime : d.N k ^ (-(6 * lam)) ≤ θdur := by
    refine le_trans (le_of_eq ?_) hθ6
    rw [subpower_inverse_pow hN0 lam 6]
    norm_num
  have hsparseAll : ∀ l : Keep, 512 * φc l / θdur <
      oldCellDensity (shadedClassNativeMass a (d.ν k) flat width E l.val).toReal
        (((d.N k ^ lam) ^ 10)⁻¹ * β1 * |(originalPlankFrame p (a.original l.val.1)).D.det| / 4)
        ((a.oldNativeClassLaw (d.ν k) width l.val).real univ) /
          (shadedT1Constant εT1 hεT1 * (Dfine : ℝ) ^ εT1) := by
    intro l
    obtain ⟨hold, _, hrat⟩ := hkeep l
    have hdet := original_parent_determinant_lower hp ha hN1 l.val.1
    have hdet' : a.clockLength ^ 2 * d.N k ^ (-2 * (δ₀ * d.L)) ≤
        |(originalPlankFrame p (a.original l.val.1)).D.det| := by
      rw [show -2 * (δ₀ * d.L) = -2 * δ₀ * d.L by ring]
      exact hdet
    have hdens := old_density_subpower_lower (f := d.f (p.r j + ag * d.L)) hN1 hold
      a.clockLength_pos (by linarith) le_rfl hdet' hrat
    refine sparse_cell_density_comparison (loss := 2 * (δ₀ * d.L) + 25 * lam)
      (cost := 2 * lam + ζ) (time := 6 * lam) (by linarith) a.clockLength_pos hθdur0
      (shadedT1Constant_pos εT1 hεT1) (Real.rpow_pos_of_pos hDf0 _) (hφc l) le_rfl ?_ hcost
      htime ?_
    · refine le_trans (le_of_eq ?_) hdens
      congr 2
      ring
    · linarith
  obtain ⟨family, hn, hthin, hmassC, htotalC⟩ := shadedT1Cover εT1 hεT1 hp ha hν width flat θdur
    ((d.N k ^ lam) ^ 13)⁻¹ ((d.N k ^ lam) ^ 10)⁻¹ β1 hflat1 hθdur0 hshare hβ1 Dfine Dcoarse hDf1
    hDc hlong Keep Sh E hSh hE hEunit hassigned hcounted hdur hkeep Good hflagE hcells φc hφc hcap
    hsparseAll
  -- stage 4: formats, full gain, numerics and mass
  have hNinv : ∀ n : ℕ, n ≤ 100 → (d.N k)⁻¹ ≤ ((d.N k ^ lam) ^ n)⁻¹ := by
    intro n hn
    apply inv_anti₀ (by positivity)
    have hpow : (d.N k ^ lam) ^ n = d.N k ^ (lam * (n : ℝ)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hN0.le]
    rw [hpow]
    calc d.N k ^ (lam * (n : ℝ)) ≤ d.N k ^ (1 : ℝ) := by
          apply Real.rpow_le_rpow_of_exponent_le hN1
          have hn' : (n : ℝ) ≤ 100 := by exact_mod_cast hn
          nlinarith
      _ = d.N k := Real.rpow_one _
  have hMF : (d.N k ^ ⌈max (d.f 0 + 2 * d.L + 1) 0⌉₊)⁻¹ ≤ β1 :=
    class_density_format_floor hN1 hL hd₁ hd₁1.le hδ₀1 hrc0 hrcL (by linarith)
      (hlinear _ hrc0 hrcL)
  have hn' : ∀ l : Keep, ((family l).n : ℝ) ≤ d.N k ^ (1 + 3 * (2 * (meshPower + 1)) +
      (⌈max (d.f 0 + 2 * d.L + 1) 0⌉₊ + 2 * Mp + 11)) := by
    intro l
    obtain ⟨hold, _, hrat⟩ := hkeep l
    exact class_plank_count_of_density hN2 hDf1 (shadedT1Constant_pos εT1 hεT1).le
      (hCT1.trans hHN) hεT1_1
      (shadedClassPrior_lines_real_le_one a (d.ν k) hν hflat1 Sh l.val) hDfmesh
      (hNinv 13 (by norm_num)) (hNinv 10 (by norm_num)) hMF
      (original_parent_determinant_format_lower hp ha hN0 l.val.1) hold hrat (hn l)
  have hKeepcard : ((Keep.card : ℕ) : ℝ) ≤ d.N k ^ (4 * Mf + ML + 10) :=
    (Nat.cast_le.mpr (Finset.card_filter_le _ _)).trans hSlcard
  obtain ⟨hcount, hchart⟩ := actual_family_format_closure hp ha family hN2 hσ hwid hT hDfmesh hn'
    hKeepcard hslack hsize hB
  have hdetAll : ∀ i : ClassPlankLabel Keep family,
      |(classPlankMatrix family i).det| * (4 : ℝ) ^ p.T a.level ≤
        d.N k ^ (-(p.nw a.level + Ξ * d.L)) := fun i =>
    actual_plank_full_gain hp ha hN1 (Dc := (Dcoarse : ℝ)) (by exact_mod_cast hDc) hDcmesh h128
      herror i.1.val.1 ((family i.1).matrix i.2) (hthin i.1 i.2).le
  obtain ⟨hfl0, hfltop, hKl0, hratio, hKl, hεm, hscale⟩ :=
    terminal_output_numerics (f := d.f (p.r j + ag * d.L)) (prepTau := lam) (α := α)
      (CT1 := shadedT1Constant εT1 hεT1) (thetaDur := θdur) (Dfe := (Dfine : ℝ) ^ εT1)
      hN2 hlam.le hζ le_rfl hαlam (shadedT1Constant_pos εT1 hεT1) hCT1 hH hθ6
      (Real.rpow_pos_of_pos hDf0 _) hmeshpow hsmall htwo
  -- the retained events of the output charts
  let Ev : ClassPlankLabel Keep family → Set Incidence := fun i => shadedPlankOriginalEvent family E i
  have hEveq : ∀ i, d.incidenceMeasure k (p.world (a.original i.1.val.1)) (Ev i) =
      ((d.ν k (p.world (a.original i.1.val.1))).prod volume) (Ev i) := fun i =>
    shadedPlankOriginalEvent_incidenceMeasure_eq hp ha family hE hcounted i
  set ρReal : ℝ := θdur * ((d.N k ^ lam) ^ 13)⁻¹ * ((d.N k ^ lam) ^ 10)⁻¹ * β1 /
    (1936 * shadedT1Constant εT1 hεT1 * (Dfine : ℝ) ^ εT1) with hρRealdef
  have hρReal0 : 0 ≤ ρReal := by
    have := shadedT1Constant_pos εT1 hεT1
    have := Real.rpow_pos_of_pos hDf0 εT1
    positivity
  have hmassAll : ∀ i : ClassPlankLabel Keep family,
      ENNReal.ofReal ρReal * ENNReal.ofReal (|(classPlankMatrix family i).det| *
        ((2 : ℝ) ^ p.T a.level)⁻¹) ≤ d.incidenceMeasure k (p.world (a.original i.1.val.1)) (Ev i) := by
    intro i
    rw [hEveq i, ← ENNReal.ofReal_mul hρReal0]
    refine le_trans (le_of_eq ?_) (hmassC i.1 i.2)
    congr 1
    change ρReal * (|(classPlankMatrix family i).det| * a.clockLength) = _
    rw [classPlankMatrix, hρRealdef]
    unfold shadedT1Constant
    ring
  have hcapAll : ∀ i : ClassPlankLabel Keep family, ∀ z ∈ Ev i,
      d.g k (p.world (a.original i.1.val.1)) (p.r j + ag * d.L)
        (gobs (d.B k (p.world (a.original i.1.val.1))) (gδ (d.N k) (p.r j + ag * d.L)) z) ≤
          ENNReal.ofReal (d.N k ^ (-d.f (p.r j + ag * d.L) + lam)) := fun i z hz =>
    shadedPlankOriginalEvent_pure_ceiling ha family hpureE i z hz
  have htotalAll : ENNReal.ofReal (2 * d.N k ^ (-εOut)) ≤
      ∑ i : ClassPlankLabel Keep family, ENNReal.ofReal (d.ω k (p.world (a.original i.1.val.1))) *
        d.incidenceMeasure k (p.world (a.original i.1.val.1)) (Ev i) := by
    simp only [hEveq]
    have hglob := global_original_plank_mass a (d.ω k) (d.ν k) hνfin hθdur0.le hEunit Keep family
      htotalC
    calc ENNReal.ofReal (2 * d.N k ^ (-εOut))
        ≤ ENNReal.ofReal ((d.N k ^ lam) ^ 19)⁻¹ :=
          ENNReal.ofReal_le_ofReal (output_total_numerics hN2 hlam.le hζ hsmall htwo (by norm_num))
      _ ≤ ENNReal.ofReal (((d.N k ^ lam) ^ 5)⁻¹ / 4 / 2) *
          ENNReal.ofReal ((d.N k ^ lam) ^ 12)⁻¹ := global_total_numerics hH
      _ ≤ ENNReal.ofReal (θdur / 2) * ∑ l ∈ Keep, cs l := mul_le_mul' le_rfl hretained
      _ ≤ _ := hglob
  have hUα : d.N k ^ α ≤ 4 * d.N k ^ (2 * α) := by
    have h1 : d.N k ^ α ≤ d.N k ^ (2 * α) := Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)
    have h2 : 0 ≤ d.N k ^ (2 * α) := Real.rpow_nonneg hN0.le _
    linarith
  exact ⟨{
    width := width
    D := Dfine
    Sl := Keep
    family := family
    E := Ev
    rc := p.r j + ag * d.L
    U := 4 * d.N k ^ (2 * α)
    Kl := d.N k ^ (3 * εOut / 4)
    floor := ENNReal.ofReal (d.N k ^ (-d.f (p.r j + ag * d.L) - εOut / 2))
    ceiling := ENNReal.ofReal (d.N k ^ (-d.f (p.r j + ag * d.L) + lam))
    ρ := ENNReal.ofReal ρReal
    εm := 1 / 4
    ε_pos := hεOut
    ε_le := hεOut8
    room := hroom
    count := hcount
    chart := hchart
    det := hdetAll
    width_pos := hwid
    rc_nonneg := hrc0
    rc_le := hrcL
    U_ge := hUα
    fit := hprecision
    E_meas := fun i => measurableSet_shadedPlankOriginalEvent ha family hE i
    E_sub := fun i => shadedPlankOriginalEvent_subset_incidence ha family hcounted i
    floor_ne_zero := hfl0
    floor_ne_top := hfltop
    Kl_nonneg := hKl0
    ratio := hratio
    Kl_le := hKl
    εm_le := hεm
    mass := hmassAll
    scale := hscale
    cap := hcapAll
    total := htotalAll }⟩

end Point

end

end Submission.Obl.k4_profile_adapted_quadratic_completion.Narrow
