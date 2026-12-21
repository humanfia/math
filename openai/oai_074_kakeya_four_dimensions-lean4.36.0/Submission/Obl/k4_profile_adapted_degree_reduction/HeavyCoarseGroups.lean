import Submission.Obl.k4_profile_adapted_degree_reduction.EfficientCoarseGroups
import Submission.Obl.k4_profile_adapted_degree_reduction.NativeGroupCensus
import Submission.Obl.k4_profile_adapted_degree_reduction.WeightedCensusSelection
import Submission.Obl.k4_profile_adapted_degree_reduction.CensusNumerics
import Submission.Obl.k4_profile_adapted_degree_reduction.OriginalRealBudgets
import Submission.Obl.k4_profile_adapted_degree_reduction.CoarseGroupCaps

namespace Submission.Obl.k4_profile_adapted_degree_reduction

open Set MeasureTheory
open Submission.Lib.K4PotentialPlaneMenus Submission.Lib.K4PotentialStripAtlas
open Submission.Lib.K4PotentialGroupSources

noncomputable section

/-- The mass-free filling floor of the actual efficient original groups. -/
def nativeGroupFilling (Nk α g : ℝ) (q : ℕ) : ℝ :=
  ((Nk^(-(narrowPowerCost q : ℝ)*g))^2/(1+4*Nk^α)^3/8)*(Nk^(-100*α)/4)^3

/-- The actual joint catalogue's cost per geometric source reference. -/
def coarseCensusCost (Nk α g : ℝ) (q : ℕ) (Cmk share : ℝ) : ℝ :=
  2*(1000*Cmk)^2*(12*Nk^α+5)/(share*nativeGroupFilling Nk α g q)

/-- A genuine coarse-window source with original mass, original whole-line
assignments, pointwise jet witnesses, and a normalized native base cap. -/
def AtlasData.HeavyOriginalSource {W C : ℕ} (d : AtlasData W C)
    (Nk α e g : ℝ) (q : ℕ) (r : ℕ → ℝ) (T : ℕ → ℕ) (j : Fin C → ℕ)
    (γ : Fin C → Fin W) (R : Fin C → Po) (H : Fin W → Set Ev) (B : Fin W → ℝ)
    (ν : Fin W → Measure Ln) (E : Fin W → Set Ev)
    (aL mesh width threshold densityFloor capRatio : ℝ) (bad : Fin W → Set Ev) : Prop :=
    ∃ a : Fin d.C₂, ∃ code : ℤ, ∃ Source U : Set Ev, ∃ Lines : Set Ln,
    MeasurableSet Source ∧ MeasurableSet U ∧ MeasurableSet Lines ∧
    Source ⊆ d.F₂ a ∩ H (γ (d.Χ a)) ∧ U ⊆ d.F₂ a ∩ H (γ (d.Χ a)) ∧
    Lines ⊆ d.A₂ a ∧ Source ⊆ Prod.fst ⁻¹' Lines ∧ Source ⊆ U ∧
    ENNReal.ofReal (threshold*(densityFloor*(((2 : ℝ)^T d.i)⁻¹*|Matrix.det (d.Q₂ a)|))) ≤
      originalLaw ν E (γ (d.Χ a)) Source ∧
    originalLaw ν E (γ (d.Χ a)) Source ≠ 0 ∧
    (∀ l ∈ Lines, ∀ t ∈ Icc ((j (d.Χ a) : ℝ)/(2 : ℝ)^T d.i)
      (((j (d.Χ a) : ℝ)+1)/(2 : ℝ)^T d.i),
      |MvPolynomial.eval (x l t) (R (d.Χ a))-
        MvPolynomial.eval (fun i => x l t i.castSucc) (d.P₂ a)-(code : ℝ)*width| ≤
        d.originalFitError Nk r T α e+width) ∧
    (∃ hq : 2 ≤ q, ∀ p ∈ Source, d.ManyJetsAt (2*q+1) Nk α e r T j γ B aL mesh
      (Nk^(-(narrowPowerCost q : ℝ)*g)) q hq a U p) ∧
    (∀ p ∈ Source, p ∉ bad (γ (d.Χ a))) ∧
    ((originalLaw ν E (γ (d.Χ a))).restrict Source).map (d.nativeBasePoint T j a) ≤
      (ENNReal.ofReal capRatio*
        originalLaw ν E (γ (d.Χ a)) Source) • volume ∧
    (∀ state (normal : P2) (offset : ℝ), ‖normal‖ = 1 →
      originalLaw ν E (γ (d.Χ a))
        ((Source ∩ (d.nativeCell T j γ B aL mesh a) ⁻¹' {state}) ∩
          {p | |inner ℝ normal
            (CoarsePlaneAssignments.nativeVelocity (d.frameOf T j a) p.1)-offset| ≤
              Nk^(-(narrowPowerCost q : ℝ)*g)}) ≤
      (2*ENNReal.ofReal (Nk^(-20*α)))*originalLaw ν E (γ (d.Χ a))
        (Source ∩ (d.nativeCell T j γ B aL mesh a) ⁻¹' {state})) ∧
    d.FineOriginalPiece Nk α e g q r T j γ R H B ν E aL mesh a Source ∧
    (ENNReal.ofReal (Nk^(-100*α))*ENNReal.ofReal (((2 : ℝ)^T d.i)⁻¹))*
      ν (γ (d.Χ a)) Lines ≤ 2*originalLaw ν E (γ (d.Χ a)) Source

variable {Nk L : ℝ} {W : ℕ} {ω : Fin W → ℝ} {ν : Fin W → Measure Ln}
    {E : Fin W → Set Ev} {B : Fin W → ℝ} {m : ℕ} {s r : ℕ → ℝ}
    {T : ℕ → ℕ} {nw : ℕ → ℝ} {gain κ : ℝ}
    {Mf Df q : ℕ} {α e g : ℝ} {C : ℕ}
    {lev : Fin C → ℕ} {γ : Fin C → Fin W} {j : Fin C → ℕ}
    {R : Fin C → Po} {A : Fin C → Set Ln} {F : Fin C → Set Ev}
    {H : Fin W → Set Ev} {d : AtlasData W C}

set_option maxHeartbeats 2000000 in
/-- Actual efficient original sources and the actual coarse-query census
produce a heavy original group with its matching NORMALIZED native cap.
All whole-line fits, pointwise witnesses and original-law mass survive. -/
theorem AtlasData.Valid.heavy_coarse_group_of_original_census
    [∀ w, IsFiniteMeasure (ν w)] [∀ w, IsFiniteMeasure (originalLaw ν E w)]
    (hd : d.Valid Nk L W ω ν E B m s r T nw gain κ Mf Df q α e C lev γ j R A F H)
    (hN : 1 ≤ Nk) (hB : ∀ w, 0 < B w) (hα : 0 ≤ α)
    (hj : ∀ b, j (d.Χ b) < 2^T d.i) (hHm : ∀ w, MeasurableSet (H w))
    (htotal : ∑ w, ENNReal.ofReal (ω w)*originalLaw ν E w univ ≤ 1)
    (aL mesh width queryWidth Cmk share densityFloor ceiling threshold slack : ℝ)
    (hmesh : 0 < mesh) (hw : 0 < width) (ha : 0 < queryWidth)
    (hCmk : 0 ≤ Cmk) (hMK : Submission.Lib.K4ContinuousKakeya.FiniteMK 3 Cmk)
    (hshare : 0 < share) (hfloor : 0 < densityFloor) (hceiling : 0 ≤ ceiling)
    (hthreshold : 0 < threshold) (hslack : Nk^α ≤ slack)
    (hwindow : d.originalFitError Nk r T α e+width ≤ slack*queryWidth)
    (hθ : 2*ENNReal.ofReal (Nk^(-20*α)) ≤ 1/1000)
    (bad : Fin W → Set Ev)
    (hbroad : d.EfficientOriginalGroupsAt Nk α e g q r T j γ R H B ω ν E hj aL mesh width bad)
    (density : Fin W → Ob → ENNReal) (hden : ∀ w, Measurable (density w))
    (hmap : ∀ w, (originalLaw ν E w).map (obs (B w) queryWidth) =
      (volume.prod Measure.count).withDensity (density w))
    (hcut : ∀ w p, p ∉ bad w → density w (obs (B w) queryWidth p) ≤ ENNReal.ofReal ceiling)
    (catalogue : Fin d.C₂ → Finset CompactGridCensus.Code)
    (hcover : ∀ a p, p ∈ d.F₂ a ∩ H (γ (d.Χ a)) → p ∉ bad (γ (d.Χ a)) →
      CompactGridCensus.code mesh (NativeObservation.transform (d.frameOf T j a)
        (obs (B (γ (d.Χ a))) queryWidth p)) ∈ catalogue a)
    (hcensus : ∀ a, (share*densityFloor*(((2 : ℝ)^T d.i)⁻¹*|Matrix.det (d.Q₂ a)|))*
      ((catalogue a).card*mesh^3) ≤ 2*(originalLaw ν E (γ (d.Χ a))).real (d.F₂ a ∩ H (γ (d.Χ a))))
    (lists : Fin d.C₂ → CompactGridCensus.Code → Finset ℤ)
    (hlists : ∀ a state, ((lists a state).card : ℝ) ≤ 12*Nk^α+5)
    (hknown : ∀ a p, p ∈ d.F₂ a →
      ⌊OwnInterceptMenus.intercept (R (d.Χ a)) (d.P₂ a) (d.frameOf T j a).t₀ p.1/width⌋ ∈
        lists a (CompactGridCensus.code mesh (NativeObservation.transform (d.frameOf T j a)
          (obs (B (γ (d.Χ a))) queryWidth p))))
    (hsmall : coarseCensusCost Nk α g q Cmk share*threshold*(⌈Nk^α⌉₊ : ℝ) < Nk^(-5*α)) :
    d.HeavyOriginalSource Nk α e g q r T j γ R H B ν E aL mesh width threshold densityFloor
      (ceiling*16*(1+slack^2)/(threshold*densityFloor)) bad := by
  classical
  obtain ⟨G,V,Λ,hVm,hΛm,hVS,hΛS,hVL,hprior,hMass,hcap,hq,U,hU⟩ := hbroad
  let μ := originalLaw ν E
  let world a := γ (d.Χ a)
  let weight a := (ENNReal.ofReal (ω (world a))).toReal
  let earlier a := (μ (world a)).real (d.F₂ a ∩ H (world a))
  let reference a := densityFloor*(((2 : ℝ)^T d.i)⁻¹*|Matrix.det (d.Q₂ a)|)
  let mass a (z : G) := (μ (world a)).real (V (a,z))
  let positive a := Finset.univ.filter (fun z : G => μ (world a) (V (a,z)) ≠ 0)
  have hN0 : 0 < Nk := zero_lt_one.trans_le hN
  have hη : 0 < nativeGroupFilling Nk α g q := by unfold nativeGroupFilling; positivity
  have hreference a : 0 < reference a := by
    have hdet := (hd.2.2.2.2.2.2.2.2.1 a).2.1.1
    dsimp [reference]
    exact mul_pos hfloor (mul_pos (by positivity) (abs_pos.mpr hdet))
  have hC : 0 ≤ coarseCensusCost Nk α g q Cmk share := by unfold coarseCensusCost; positivity
  have hcount a : ((positive a).card : ℝ)*reference a ≤ coarseCensusCost Nk α g q Cmk share*earlier a := by
    have hh := hd.native_positive_group_count hN (fun w => (hB w).le) hα hj a G width aL mesh
      queryWidth (Nk^(-(narrowPowerCost q : ℝ)*g)) Cmk (Nk^(-100*α)) (12*Nk^α+5)
      hmesh (by positivity) (by positivity) hCmk hMK
      (fun z => V (a,z)) (fun z => Λ (a,z)) (fun z => hVm (a,z)) (fun z => hΛm (a,z))
      (fun z => hVS (a,z)) (fun z => hΛS (a,z)) (fun z => hVL (a,z)) (fun z => hprior (a,z))
      hθ (fun z => hcap (a,z)) (catalogue a)
      (fun z p hp => hcover a p (hVS (a,z) hp).1.2 ((hU (a,z)).2.2.2.2.1 p hp))
      (lists a) (by positivity) (fun state _ => hlists a state)
      (fun z p hp => by
        have hh := hknown a p (hVS (a,z) hp).2.1
        have he := (hVS (a,z) hp).2.2
        change ⌊OwnInterceptMenus.intercept (R (d.Χ a)) (d.P₂ a) (d.frameOf T j a).t₀ p.1/width⌋ = (z : ℤ) at he
        rwa [he] at hh)
    rw [Fintype.card_subtype] at hh
    exact count_reference_of_census hη (sq_nonneg _) (by positivity) hshare (hreference a).le hh
      (by simpa only [reference,mul_assoc] using hcensus a)
  have hmass : Nk^(-5*α) ≤ ∑ a, weight a*∑ z : G, mass a z := by
    have hf : d.groupMass G ω ν E γ V ≠ ⊤ := by
      unfold AtlasData.groupMass
      exact ENNReal.sum_ne_top.mpr (fun _ _ => ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _))
    have hh := (ENNReal.toReal_le_toReal ENNReal.ofReal_ne_top hf).mpr hMass
    rw [ENNReal.toReal_ofReal (by positivity),d.groupMass_toReal] at hh
    exact hh
  obtain ⟨a,z,hz,hheavy,hpositive⟩ := exists_heavy_group_of_weighted_census weight earlier reference mass positive
    (fun _ => ENNReal.toReal_nonneg) (fun _ _ => ENNReal.toReal_nonneg) hreference hC hthreshold
    (fun a z hz => by
      have he : μ (world a) (V (a,z)) = 0 := by simpa only [positive,Finset.mem_filter,Finset.mem_univ,true_and,not_not] using hz
      simp only [mass,Measure.real,he,ENNReal.toReal_zero])
    hcount hmass (hd.original_real_source_budget hHm htotal) hsmall
  have hheavy' : ENNReal.ofReal (threshold*reference a) ≤ μ (world a) (V (a,z)) :=
    (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _)).mpr hheavy
  have hnonzero : μ (world a) (V (a,z)) ≠ 0 := by
    simpa only [positive,Finset.mem_filter,Finset.mem_univ,true_and] using hz
  have hnative := hd.coarse_group_native_cap hN0 hj hw ha hslack hwindow G (a,z) (hB _)
    (density (world a)) (hden _) (hmap _) (V (a,z)) (hVS (a,z)) (ENNReal.ofReal ceiling)
    (fun p hp => hcut _ p ((hU (a,z)).2.2.2.2.1 p hp))
  have hnormalize : (ENNReal.ofReal ceiling*ENNReal.ofReal (16*(1+slack^2)))*
      ENNReal.ofReal (((2 : ℝ)^T d.i)⁻¹*|Matrix.det (d.Q₂ a)|) ≤
        ENNReal.ofReal (ceiling*16*(1+slack^2)/(threshold*densityFloor))*μ (world a) (V (a,z)) := by
    have hid : (ENNReal.ofReal ceiling*ENNReal.ofReal (16*(1+slack^2)))*
        ENNReal.ofReal (((2 : ℝ)^T d.i)⁻¹*|Matrix.det (d.Q₂ a)|) =
        ENNReal.ofReal (ceiling*16*(1+slack^2)/(threshold*densityFloor))*
          ENNReal.ofReal (threshold*reference a) := by
      rw [← ENNReal.ofReal_mul hceiling,← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      dsimp [reference]
      field_simp
    rw [hid]
    exact mul_le_mul' le_rfl hheavy'
  refine ⟨a,(z : ℤ),V (a,z),U (a,z),Λ (a,z),hVm _,(hU _).1,hΛm _,
    (fun p hp => (hVS (a,z) hp).1.2),(fun p hp => ((hU (a,z)).2.1 hp).1.2),
    (fun l hl => (hΛS (a,z) hl).1),hVL _,(hU _).2.2.1,hheavy',hnonzero,?_,
    ⟨hq,(hU _).2.2.2.1⟩,(hU _).2.2.2.2.1,?_,hcap (a,z),(hU _).2.2.2.2.2 hnonzero,hprior (a,z)⟩
  · intro l hl t ht
    exact hd.coarse_group_whole_block_fit hj hw G (a,z) l (hΛS _ hl) t ht
  · apply hnative.trans
    apply Measure.le_iff.mpr
    intro Z hZ
    simp only [Measure.smul_apply,smul_eq_mul]
    exact mul_le_mul' hnormalize le_rfl

end
end Submission.Obl.k4_profile_adapted_degree_reduction
