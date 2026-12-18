import Submission.Obl.Clifford__roundCompactness
import Submission.Obl.Clifford__triangleScaleInterpolation.Series

/-! Converting uniform derivative bounds into a smooth one-parameter family
on a subsequence. The interpolation parameter is independent of the size of
the step in the equation. -/

open Set Filter Metric
open scoped Topology ContDiff
open Submission.Lib.CliffordElliptic (UJ)
open Submission.Obl.Clifford__roundDescent
open Submission.Obl.Clifford__triangleScaleInterpolation
open Submission.Obl.Clifford__polynomialCompactness
noncomputable section
set_option autoImplicit false
namespace Submission.Obl.Clifford__stripDrivenStep.Trace

abbrev Box := ℝ × Triple

theorem interpolate {f : ℕ → Box → ℝ} (hf : ∀ i, ContDiff ℝ ∞ (f i))
    (hu : ∀ j, UJ (closedBall 0 3) j f)
    (hz : ∀ i x, 3 ≤ |x.1| → f i x = 0)
    (hout : ∀ i x, 3 < ‖x‖ → f i x = 0) :
    ∃ (g : Box → ℝ) (m : ℕ → ℕ), ContDiff ℝ ∞ g ∧ Tendsto m atTop atTop ∧
      ∀ i x, g (node i,x) = f (m i) (0,x) := by
  classical
  let K := closedBall (0 : Box) 3
  have hc : IsCompact K := isCompact_closedBall _ _
  choose C hC hB using fun j => (hu j).bound j le_rfl
  obtain ⟨φ,D,hφ,ht⟩ := extractJets hc (convex_closedBall _ _) hf (M := C)
    (fun j => Eventually.of_forall (hB j))
  let G : Box → FormalMultilinearSeries ℝ Box ℝ := K.indicator D
  have off (i j : ℕ) (x : Box) (hx : x ∉ K) : iteratedFDeriv ℝ j (f i) x = 0 := by
    have he : f i =ᶠ[𝓝 x] 0 := by
      filter_upwards [hc.isClosed.isOpen_compl.mem_nhds hx] with y hy
      apply hout
      simpa [K] using hy
    rw [(he.iteratedFDeriv ℝ j).self_of_nhds]
    simp
  have ht' (j : ℕ) : TendstoUniformlyOn (fun i => iteratedFDeriv ℝ j ((f ∘ φ) i))
      (G · j) atTop univ := by
    apply Metric.tendstoUniformlyOn_iff.mpr
    intro ε hε
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp (ht j) ε hε] with i hi x _
    by_cases hx : x ∈ K
    · simpa [G,hx] using hi x hx
    simp [G,hx,off _ _ _ hx,hε]
  obtain ⟨g,hg,he⟩ := smoothLimit isOpen_univ (P := f ∘ φ) (G := G) (fun _ => hf _) ht'
  rw [contDiffOn_univ] at hg
  have hr i : 0 < rate i := zero_lt_one.trans_le (rate_ge i)
  have sel (i : ℕ) : ∃ m ≥ i, ∀ j ∈ Finset.range (i+1), ∀ x ∈ (univ : Set Box),
      dist (iteratedFDeriv ℝ j g x) (iteratedFDeriv ℝ j (f (φ m)) x) <
        (1/2:ℝ)^i / rate i ^ j := by
    apply ((eventually_ge_atTop i).and ((eventually_all_finset _).mpr _)).exists
    intro j _
    exact Metric.tendstoUniformlyOn_iff.mp ((ht' j).congr_right (he j)) _
      (div_pos (by positivity) (pow_pos (hr i) j))
  choose m hm hm' using sel
  let d (i : ℕ) := f (φ (m i)) - g
  have hd (i) : ContDiff ℝ ∞ (d i) := (hf _).sub hg
  let L (i : ℕ) := Borel.timeScale (X := Triple) (rate i)
  let term (i : ℕ) (p : Box) := (d i ∘ L i) (p + (-node i,0))
  have hs i : ContDiff ℝ ∞ (term i) :=
    ((hd i).comp (L i).contDiff).comp (contDiff_id.add contDiff_const)
  let M (j i : ℕ) := if j ≤ i then (1/2:ℝ)^i else (C j + C j) * rate i ^ j
  have hM (j) : Summable (M j) := by
    apply (summable_geometric_of_lt_one (r := (1/2:ℝ)) (by norm_num) (by norm_num)).congr_atTop
    filter_upwards [eventually_ge_atTop j] with i hi using (ite_eq_left hi).symm
  have bd (i j : ℕ) (x : Box) : ‖iteratedFDeriv ℝ j (f i) x‖ ≤ C j := by
    by_cases hx : x ∈ K
    · exact hB j i x hx
    rw [off _ _ _ hx,norm_zero]
    exact hC j
  have htM (j i : ℕ) (p : Box) : ‖iteratedFDeriv ℝ j (term i) p‖ ≤ M j i := by
    let q := p + (-node i,0)
    let x := L i q
    unfold term
    rw [iteratedFDeriv_comp_add_right, (L i).iteratedFDeriv_comp_right (hd i) _ (by simp)]
    apply (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans
    change ‖iteratedFDeriv ℝ j (d i) x‖ * (∏ _ : Fin j, ‖L i‖) ≤ _
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    apply (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg (L i))
      (Borel.norm_timeScale_le (rate_ge i)) j) (norm_nonneg _)).trans
    unfold d M
    rw [iteratedFDeriv_sub_apply ((hf _).of_le (by simp)).contDiffAt
      (hg.of_le (by simp)).contDiffAt]
    split
    next h =>
      rw [← dist_eq_norm_sub,dist_comm]
      exact ((lt_div_iff₀ (pow_pos (hr i) j)).mp
        (hm' i j (Finset.mem_range.mpr (by omega)) x trivial)).le
    next =>
      have hb : ‖iteratedFDeriv ℝ j g x‖ ≤ C j :=
        le_of_tendsto (((ht' j).congr_right (he j)).tendsto_at (mem_univ x)).norm
          (Eventually.of_forall fun _ => bd _ _ _)
      exact mul_le_mul_of_nonneg_right ((norm_sub_le ..).trans (add_le_add (bd _ _ _) hb))
        (pow_pos (hr i) j).le
  have hu' := contDiff_tsum (N := ⊤) hs (fun j _ => hM j) (fun j i x _ => htM j i x)
  refine ⟨fun z => g (0,z.2) + ∑' i, term i z,φ ∘ m,
    (hg.comp (contDiff_const.prodMk contDiff_snd)).add hu',
    hφ.tendsto_atTop.comp (tendsto_atTop_mono hm tendsto_id),?_⟩
  intro i x
  have zero (j : ℕ) (hj : j ≠ i) : term j (node i,x) = 0 := by
    let y := L j ((node i,x) + (-node j,0))
    have hy : 3 ≤ |y.1| := by simpa [y,L,Borel.timeScale_apply,sub_eq_add_neg] using separated hj
    have hg' : g y = 0 := by
      have eq : iteratedFDeriv ℝ 0 g y = 0 :=
        tendsto_nhds_unique (((ht' 0).congr_right (he 0)).tendsto_at (mem_univ y))
          (tendsto_const_nhds.congr' (Eventually.of_forall fun a => by
            symm; apply norm_eq_zero.mp; simp [hz _ y hy]))
      simpa using congrArg norm eq
    exact sub_eq_zero.mpr ((hz _ y hy).trans hg'.symm)
  dsimp only
  rw [tsum_eq_single i zero]
  simp [term,d,L,Borel.timeScale_apply]

end Submission.Obl.Clifford__stripDrivenStep.Trace
