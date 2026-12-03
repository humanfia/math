import Submission.Obl.k4_profile_adapted_degree_reduction.OriginalBaseCaps

namespace Submission.Obl.k4_profile_adapted_degree_reduction

open Set MeasureTheory MvPolynomial
open Submission.Lib.K4PotentialPlaneMenus
open Submission.Obl.k4_clean_cover_graph_atlas

noncomputable section

namespace PotentialWindowCaps

/-- A continuous moving potential changes only the constant term of each
quadratic hidden fiber. Its absolute size and derivatives cost no bins. -/
def support (R : Po) (center : P3 → ℝ) (ε β grid : ℝ) : Set (P3 × ℤ) :=
  closedBinSupport
    (fun u w => eval (Fin.snoc (fun i : Fin 3 => u i) w) R-center u)
    (fun u w => eval (Fin.snoc (fun i : Fin 3 => u i) w) (pderiv (3 : Fin 4) R)) ε β grid

theorem mem_support_iff (R : Po) (center : P3 → ℝ) (ε β grid : ℝ) (o : P3 × ℤ) :
    o ∈ support R center ε β grid ↔
      o ∈ polynomialBinSupport (R-C (center o.1)) ε β grid := by
  simp only [support,polynomialBinSupport,closedBinSupport,map_sub,pderiv_C,
    sub_zero,eval_sub,eval_C]
  rfl

theorem measurable_support (R : Po) {center : P3 → ℝ} (hc : Continuous center)
    (ε β grid : ℝ) : MeasurableSet (support R center ε β grid) := by
  apply measurableSet_closedBinSupport
  · exact (continuous_eval_snoc R).sub (hc.comp continuous_fst)
  · exact continuous_eval_snoc (pderiv (3 : Fin 4) R)

theorem count_support (R : Po) (hR : R.totalDegree ≤ 2) (center : P3 → ℝ)
    {a Bv slack : ℝ} (ha : 0 < a) (hB : 0 < Bv) (hs : 0 < slack) (u : P3) :
    (Measure.count : Measure ℤ) (Prod.mk u ⁻¹' support R center (slack*a) (Bv/slack) (a/Bv)) ≤
      ENNReal.ofReal (16*(1+slack^2)) := by
  have heq : Prod.mk u ⁻¹' support R center (slack*a) (Bv/slack) (a/Bv) =
      {k | (u,k) ∈ polynomialBinSupport (R-C (center u)) (slack*a) (Bv/slack) (a/Bv)} := by
    ext k
    exact mem_support_iff R center _ _ _ (u,k)
  rw [heq]
  exact count_candidate_support (R-C (center u)) ((totalDegree_sub_C_le _ _).trans hR) ha hB hs u

/-- The ACTUAL original observation density, on a moving potential window,
has the same finite hidden-fiber bound as a fixed quadratic sublevel. -/
theorem original_base_cap (μ : Measure Ev) (R : Po) (hR : R.totalDegree ≤ 2)
    (center : P3 → ℝ) (hc : Continuous center)
    {a Bv slack : ℝ} (ha : 0 < a) (hB : 0 < Bv) (hs : 0 < slack)
    (g : Ob → ENNReal) (hg : Measurable g)
    (hmap : μ.map (obs Bv a) = (volume.prod Measure.count).withDensity g)
    (Source : Set Ev) (M : ENNReal) (hcut : ∀ p ∈ Source, g (obs Bv a p) ≤ M)
    (hfit : ∀ p ∈ Source,
      |eval (x p.1 p.2) R-center (Submission.Lib.K4NativeNormalProjection.physicalBase p)| ≤ slack*a ∧
      Bv/slack ≤ |eval (x p.1 p.2) (pderiv (3 : Fin 4) R)|) :
    (μ.restrict Source).map Submission.Lib.K4NativeNormalProjection.physicalBase ≤
      (M*ENNReal.ofReal (16*(1+slack^2))) • volume := by
  let O := obs Bv a
  have hO : Measurable O := Submission.Lib.K4AngularCharge.measurable_gobs Bv a
  let S := support R center (slack*a) (Bv/slack) (a/Bv)
  have hSm : MeasurableSet S := measurable_support R hc _ _ _
  have hmem p (hp : p ∈ Source) : O p ∈ S := by
    rw [show S = support R center (slack*a) (Bv/slack) (a/Bv) from rfl,mem_support_iff]
    apply original_obs_mem_candidate_support (R-C (center (O p).1)) ha hB p
    · simpa [eval_sub,eval_C,O,obs,x,xp,Submission.Lib.K4NativeNormalProjection.physicalBase,
        Submission.Lib.K4ChartLifting.obs,Submission.Lib.K4ChartLifting.graphPoint,Submission.Lib.K4XInterface.gobs,Submission.Lib.K4XInterface.gx] using (hfit p hp).1
    · simpa [map_sub,pderiv_C,sub_zero,x,xp,Submission.Lib.K4XInterface.gx] using (hfit p hp).2
  have hdom := map_restrict_density_cutoff_le μ (volume.prod Measure.count) O hO g hg hmap M Source
    (fun p hp => hcut p hp)
  have hsupp := map_restrict_compl_eq_zero μ O hO Source S hSm hmem
  apply Measure.le_iff.mpr
  intro U hU
  rw [Measure.map_apply Submission.Lib.K4NativeNormalProjection.measurable_physicalBase hU,
    Measure.smul_apply,smul_eq_mul]
  have hcap := Submission.Lib.K4ListedExceptions.supported_product_first_marginal_bound
    ((μ.restrict Source).map O) volume Measure.count S hSm hsupp hdom
    (count_support R hR center ha hB hs) U hU
  rw [Measure.map_apply hO (hU.preimage measurable_fst)] at hcap
  exact hcap

end PotentialWindowCaps

variable {Nk L : ℝ} {W : ℕ} {ω : Fin W → ℝ} {ν : Fin W → Measure Ln}
    {E : Fin W → Set Ev} {B : Fin W → ℝ} {m : ℕ} {s r : ℕ → ℝ}
    {T : ℕ → ℕ} {nw : ℕ → ℝ} {gain κ : ℝ}
    {Mf Df q : ℕ} {α e : ℝ} {C : ℕ}
    {lev : Fin C → ℕ} {γ : Fin C → Fin W} {j : Fin C → ℕ}
    {R : Fin C → Po} {A : Fin C → Set Ln} {F : Fin C → Set Ev}
    {H : Fin W → Set Ev} {d : AtlasData W C}

/-- Coarse potential windows have a native density cap at their OWN
original observation width, with the exact old time/area Jacobian. -/
theorem AtlasData.Valid.potential_window_native_cap
    (hd : d.Valid Nk L W ω ν E B m s r T nw gain κ Mf Df q α e C lev γ j R A F H)
    (hN : 0 < Nk) (b : Fin d.C₂) (hB : 0 < B (γ (d.Χ b)))
    {a slack : ℝ} (ha : 0 < a) (hslack : Nk^α ≤ slack)
    (g : Ob → ENNReal) (hg : Measurable g)
    (hmap : (originalLaw ν E (γ (d.Χ b))).map (obs (B (γ (d.Χ b))) a) =
      (volume.prod Measure.count).withDensity g)
    (Source : Set Ev) (hSF : Source ⊆ d.F₂ b) (M : ENNReal)
    (hcut : ∀ p ∈ Source, g (obs (B (γ (d.Χ b))) a p) ≤ M)
    (offset : ℝ)
    (hfit : ∀ p ∈ Source,
      |eval (x p.1 p.2) (R (d.Χ b))-
        eval (fun i => Submission.Lib.K4NativeNormalProjection.physicalBase p i) (d.P₂ b)-offset| ≤ slack*a) :
    ((originalLaw ν E (γ (d.Χ b))).restrict Source).map (d.nativeBasePoint T j b) ≤
      ((M*ENNReal.ofReal (16*(1+slack^2)))*
        ENNReal.ofReal (((2 : ℝ)^T d.i)⁻¹*|Matrix.det (d.Q₂ b)|)) • volume := by
  have hκ : 0 < Nk^α := Real.rpow_pos_of_pos hN α
  have hs : 0 < slack := hκ.trans_le hslack
  let center : P3 → ℝ := fun u => eval (fun i => u i) (d.P₂ b)+offset
  have hc : Continuous center :=
    ((d.P₂ b).continuous_eval.comp (continuous_pi (fun i =>
      (EuclideanSpace.proj (𝕜 := ℝ) i).continuous))).add continuous_const
  have hchart := (hd.2.2.2.2.2.2.2.2.1 b).2.1
  have htest p (hp : p ∈ Source) :
      |eval (x p.1 p.2) (R (d.Χ b))-
        center (Submission.Lib.K4NativeNormalProjection.physicalBase p)| ≤ slack*a ∧
      B (γ (d.Χ b))/slack ≤ |eval (x p.1 p.2) (pderiv (3 : Fin 4) (R (d.Χ b)))| := by
    refine ⟨?_,?_⟩
    · simpa only [center,sub_add_eq_sub_sub] using hfit p hp
    · have hf := hchart.2.2.2.2.2.2.2.2.2.2.1 p (hSF hp)
      exact (div_le_div_of_nonneg_left hB.le hκ hslack).trans hf.2.2.2
  have hcap := PotentialWindowCaps.original_base_cap
    (originalLaw ν E (γ (d.Χ b))) (R (d.Χ b)) hchart.2.2.2.2.1 center hc
    ha hB hs g hg hmap Source M hcut htest
  have hq : (d.frameOf T j b).q ≠ 0 := by dsimp [AtlasData.frameOf]; positivity
  have hD : IsUnit (d.frameOf T j b).D.det := isUnit_iff_ne_zero.mpr hchart.1
  have hh := Submission.Lib.K4NativeNormalProjection.frame_base_cap
    (((originalLaw ν E (γ (d.Χ b))).restrict Source).map
      Submission.Lib.K4NativeNormalProjection.physicalBase)
    (M*ENNReal.ofReal (16*(1+slack^2))) hcap (d.frameOf T j b) hq hD
  rw [Measure.map_map (d.frameOf T j b).measurable_obsBase
    Submission.Lib.K4NativeNormalProjection.measurable_physicalBase,
    ← d.nativeBasePoint_eq_observed T j b,
    Submission.Lib.K4NativeNormalProjection.frame_jacobian] at hh
  simpa only [AtlasData.frameOf,abs_of_pos (by positivity : 0 < ((2 : ℝ)^T d.i)⁻¹)] using hh

end
end Submission.Obl.k4_profile_adapted_degree_reduction
