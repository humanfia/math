import Submission.Obl.SphereFlow__Ricci__short_time_classical_flow.RDF.SystemOpFrame

/-!
# The Ricci–DeTurck system as a quasilinear system with diagonal principal part

For a `FrameSetup` `D` and a smooth background metric `g₀`, a `Cutoff` consists of smooth
functions `θ k` on `Rn d` (values in `[0,1]`, `= 1` on the image of the support of `σ k`, compact
support in the chart target) and a radius `r > 0` such that the metric coefficients
`H = jH0 (T k z) U` are positive definite whenever `z ∈ tsupport (θ k)` and
`Σ_α (U_α − u0_α)² ≤ r²` (`exists_cutoff`, by compactness).

`Cutoff.op` is the quasilinear operator (a `Sys.QOp D.A D.N`) with chart coefficients

  `a_k(z, U) = χ H⁻¹ + (1 − χ) I`,   `b_k(z, U, P) = χ · jLow(z, U, P)`,

where `χ = χ_k(z, U) = θ_k(z) ψ(Σ_α (U_α − u0_α)² / r²)` (`ψ = 1` on `[0, 1/4]`, `0` on `[1, ∞)`):
smooth (`χ` vanishes near the points where `H` degenerates), symmetric, positive definite.
Where `θ_k = 1` and `Σ_α (U_α − u0_α)² ≤ r² / 4`, `χ = 1` and the quadratic form of the operator
against `T` is the quadratic form of the Ricci–DeTurck operator on the jets (`Cutoff.op_quad`).
-/

open Bundle Set Filter Metric
open scoped Manifold ContDiff Topology BigOperators

set_option linter.unusedSectionVars false

namespace Submission.Obl.SphereFlow__Ricci__short_time_classical_flow.RDF

open Submission.Obl.SphereFlow__quarter_pinched_pic2
open Submission.Obl.SphereFlow__ThreeD__positive_ricci_finite_lifetime
open Submission.Obl.SphereFlow__Ricci__short_time_classical_flow.SystemGeometry
open Submission.Obl.SphereFlow__Ricci__short_time_classical_flow.Sys

/-! ### Auxiliary analysis -/

/-- The profile of the cutoff in the unknown: `1` on `(-∞, 1/4]`, `0` on `[1, ∞)`. -/
noncomputable def cutψ (s : ℝ) : ℝ := Real.smoothTransition (4 * (1 - s) / 3)

lemma cutψ_contDiff : ContDiff ℝ ∞ cutψ :=
  (Real.smoothTransition.contDiff (n := ⊤)).comp (by fun_prop)

lemma cutψ_nonneg (s : ℝ) : 0 ≤ cutψ s := Real.smoothTransition.nonneg _

lemma cutψ_le_one (s : ℝ) : cutψ s ≤ 1 := Real.smoothTransition.le_one _

lemma cutψ_eq_one {s : ℝ} (hs : s ≤ 1 / 4) : cutψ s = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

lemma cutψ_eq_zero {s : ℝ} (hs : 1 ≤ s) : cutψ s = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

/-- A smooth function equal to `1` on a compact set, with compact support in an open set. -/
lemma exists_theta {d : ℕ} {K Ω : Set (Rn d)} (hK : IsCompact K) (hΩ : IsOpen Ω)
    (hKΩ : K ⊆ Ω) :
    ∃ θ : Rn d → ℝ, ContDiff ℝ ∞ θ ∧ (∀ z, θ z ∈ Icc (0 : ℝ) 1) ∧ (∀ z ∈ K, θ z = 1) ∧
      IsCompact (tsupport θ) ∧ tsupport θ ⊆ Ω := by
  obtain ⟨δ, hδ, hsub⟩ := hK.exists_cthickening_subset_open hΩ hKΩ
  obtain ⟨θ, hθs, hθr, hθsupp, hθone⟩ := exists_contDiff_support_eq_eq_one_iff (n := ⊤)
    (isOpen_thickening (δ := δ) (E := K)) hK.isClosed (self_subset_thickening hδ K)
  have htsupp : tsupport θ ⊆ cthickening δ K := by
    rw [tsupport, hθsupp]
    exact closure_thickening_subset_cthickening δ K
  exact ⟨θ, hθs, fun z => hθr ⟨z, rfl⟩, fun z hz => (hθone z).mp hz,
    hK.cthickening.of_isClosed_subset (isClosed_tsupport θ) htsupp, htsupp.trans hsub⟩

/-- Uniform positivity near a compact set of base points, by compactness. -/
lemma exists_radius {d N : ℕ} {K Ω : Set (Rn d)} (hK : IsCompact K) (hΩ : IsOpen Ω)
    (hKΩ : K ⊆ Ω) {Hf : Rn d → (Fin N → ℝ) → Fin d → Fin d → ℝ}
    (hHf : ∀ i j, ContinuousOn (fun p : Rn d × (Fin N → ℝ) => Hf p.1 p.2 i j) (Ω ×ˢ univ))
    {u : Rn d → Fin N → ℝ} (hu : ContinuousOn u Ω)
    (hpos : ∀ z ∈ K, ∀ ξ : Fin d → ℝ, ξ ≠ 0 → 0 < ∑ i, ∑ j, Hf z (u z) i j * ξ i * ξ j) :
    ∃ r > 0, ∀ z ∈ K, ∀ U : Fin N → ℝ, ‖U - u z‖ ≤ r → ∀ ξ : Fin d → ℝ, ξ ≠ 0 →
      0 < ∑ i, ∑ j, Hf z U i j * ξ i * ξ j := by
  set f : Rn d × (Fin N → ℝ) × (Fin d → ℝ) → ℝ :=
    fun p => ∑ i, ∑ j, Hf p.1 (u p.1 + p.2.1) i j * p.2.2 i * p.2.2 j with hfdef
  have hc : ContinuousOn (fun p : Rn d × (Fin N → ℝ) × (Fin d → ℝ) => (p.1, u p.1 + p.2.1))
      (Ω ×ˢ univ) :=
    continuousOn_fst.prodMk ((hu.comp continuousOn_fst Set.mapsTo_fst_prod).add
      continuous_snd.fst.continuousOn)
  have hm : MapsTo (fun p : Rn d × (Fin N → ℝ) × (Fin d → ℝ) => (p.1, u p.1 + p.2.1))
      (Ω ×ˢ univ) (Ω ×ˢ univ) := fun p hp => ⟨hp.1, mem_univ _⟩
  have hf : ContinuousOn f (Ω ×ˢ univ) := by
    refine continuousOn_finsetSum _ fun i _ => continuousOn_finsetSum _ fun j _ => ?_
    refine (((hHf i j).comp hc hm).mul ?_).mul ?_
    · exact ((continuous_apply i).comp continuous_snd.snd).continuousOn
    · exact ((continuous_apply j).comp continuous_snd.snd).continuousOn
  set O := (Ω ×ˢ (univ : Set ((Fin N → ℝ) × (Fin d → ℝ)))) ∩ f ⁻¹' Ioi 0
  have hO : IsOpen O := hf.isOpen_inter_preimage (hΩ.prod isOpen_univ) isOpen_Ioi
  set C : Set (Rn d × (Fin N → ℝ) × (Fin d → ℝ)) := K ×ˢ ({0} ×ˢ sphere 0 1)
  have hCc : IsCompact C := hK.prod (isCompact_singleton.prod (isCompact_sphere 0 1))
  have hCO : C ⊆ O := by
    rintro ⟨z, V, ξ⟩ ⟨hz, hV, hξ⟩
    simp only [mem_singleton_iff] at hV
    simp only [mem_sphere_iff_norm, sub_zero] at hξ
    refine ⟨⟨hKΩ hz, mem_univ _⟩, ?_⟩
    have hξ0 : ξ ≠ 0 := by
      intro h
      rw [h, norm_zero] at hξ
      exact zero_ne_one hξ
    simp only [mem_preimage, mem_Ioi, hfdef, hV, add_zero]
    exact hpos z hz ξ hξ0
  obtain ⟨δ, hδ, hsub⟩ := hCc.exists_cthickening_subset_open hO hCO
  refine ⟨δ, hδ, fun z hz U hU ξ hξ => ?_⟩
  have hn : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ
  set ξ' : Fin d → ℝ := ‖ξ‖⁻¹ • ξ with hξ'
  have hξ'1 : ξ' ∈ sphere (0 : Fin d → ℝ) 1 := by
    simp [hξ', norm_smul, inv_mul_cancel₀ hn.ne']
  have hmem : (z, U - u z, ξ') ∈ cthickening δ C := by
    refine mem_cthickening_of_dist_le _ (z, 0, ξ') δ C ⟨hz, rfl, hξ'1⟩ ?_
    simp only [Prod.dist_eq, dist_self, dist_zero_right]
    simpa [max_eq_left (norm_nonneg _)] using hU
  have hpos' := (hsub hmem).2
  simp only [mem_preimage, mem_Ioi, hfdef, add_sub_cancel] at hpos'
  have hscale : ∑ i, ∑ j, Hf z U i j * ξ i * ξ j =
      ‖ξ‖ ^ 2 * ∑ i, ∑ j, Hf z U i j * ξ' i * ξ' j := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [hξ', Pi.smul_apply, smul_eq_mul]
    field_simp
  rw [hscale]
  exact mul_pos (pow_pos hn 2) hpos'

/-- Products with a cutoff vanishing near the bad points are smooth. -/
lemma cutoff_mul_contDiffOn {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {Ω W : Set X} (hΩ : IsOpen Ω) (hW : IsOpen W) {χ f : X → ℝ}
    (hχ : ContDiffOn ℝ ∞ χ Ω) (hf : ContDiffOn ℝ ∞ f W)
    (hz : ∀ p ∈ Ω, p ∉ W → ∀ᶠ q in 𝓝 p, χ q = 0) :
    ContDiffOn ℝ ∞ (fun p => χ p * f p) Ω := by
  intro p hp
  apply ContDiffAt.contDiffWithinAt
  by_cases hpW : p ∈ W
  · exact (hχ.contDiffAt (hΩ.mem_nhds hp)).mul (hf.contDiffAt (hW.mem_nhds hpW))
  · apply (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
    filter_upwards [hz p hp hpW] with q hq
    simp [hq]

lemma norm_le_of_sum_sq_le {N : ℕ} {V : Fin N → ℝ} {r : ℝ} (hr : 0 ≤ r)
    (h : ∑ α, V α ^ 2 ≤ r ^ 2) : ‖V‖ ≤ r := by
  refine (pi_norm_le_iff_of_nonneg hr).mpr fun α => ?_
  rw [Real.norm_eq_abs]
  refine abs_le_of_sq_le_sq ?_ hr
  exact (Finset.single_le_sum (f := fun β => V β ^ 2) (fun β _ => sq_nonneg _)
    (Finset.mem_univ α)).trans h

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M] {d : ℕ}

namespace FrameSetup

variable (D : FrameSetup I M d) (g₀ : RiemannianMetric (TangentSpace I : M → Type _))

/-- The squared distance of a value of the unknown to the background encoding, in chart `k`. -/
noncomputable def dist2 (k : D.A.ι) (z : Rn d) (U : Fin D.N → ℝ) : ℝ :=
  ∑ α, (U α - D.u0 g₀ α ((D.A.ch k).symm z)) ^ 2

lemma dist2_contDiffOn (hg₀ : SmoothMetric g₀) (k : D.A.ι) :
    ContDiffOn ℝ ∞ (fun p : Rn d × (Fin D.N → ℝ) => D.dist2 g₀ k p.1 p.2)
      ((D.A.ch k).target ×ˢ univ) := by
  unfold dist2
  refine ContDiffOn.sum fun α _ => ?_
  refine ContDiffOn.pow (ContDiffOn.sub ?_ ?_) 2
  · exact ((contDiff_apply ℝ (fun _ => ℝ) α).comp contDiff_snd).contDiffOn
  · exact (D.u0_contDiffOn g₀ hg₀ k α).comp contDiffOn_fst Set.mapsTo_fst_prod

lemma jH0_contDiffOn' (k : D.A.ι) (i j : Fin d) :
    ContDiffOn ℝ ∞ (fun p : Rn d × (Fin D.N → ℝ) => jH0 (D.T k p.1) p.2 i j)
      ((D.A.ch k).target ×ˢ univ) :=
  jH0_contDiffOn (T := fun p : Rn d × (Fin D.N → ℝ) => D.T k p.1)
    (U := fun p : Rn d × (Fin D.N → ℝ) => p.2)
    (fun α i j => (D.T_contDiffOn k α i j).comp contDiffOn_fst Set.mapsTo_fst_prod)
    (fun α => ((contDiff_apply ℝ (fun _ => ℝ) α).comp contDiff_snd).contDiffOn) i j

/-- The set where the metric coefficients are nondegenerate, in chart `k`. -/
def goodSet (k : D.A.ι) : Set (Rn d × (Fin D.N → ℝ)) :=
  ((D.A.ch k).target ×ˢ univ) ∩ {p | (Matrix.of (jH0 (D.T k p.1) p.2)).det ≠ 0}

lemma isOpen_goodSet (k : D.A.ι) : IsOpen (D.goodSet k) := by
  have hdet : ContinuousOn (fun p : Rn d × (Fin D.N → ℝ) => (Matrix.of (jH0 (D.T k p.1) p.2)).det)
      ((D.A.ch k).target ×ˢ univ) :=
    (contDiffOn_det_of (A := fun p : Rn d × (Fin D.N → ℝ) => Matrix.of (jH0 (D.T k p.1) p.2))
      (fun a c => by simpa using D.jH0_contDiffOn' k a c)).continuousOn
  exact hdet.isOpen_inter_preimage ((D.A.ch k).open_target.prod isOpen_univ) isOpen_ne

/-- The cutoff data. -/
structure Cutoff (D : FrameSetup I M d) (g₀ : RiemannianMetric (TangentSpace I : M → Type _)) where
  θ : D.A.ι → Rn d → ℝ
  r : ℝ
  r_pos : 0 < r
  smooth : SmoothMetric g₀
  θ_smooth : ∀ k, ContDiff ℝ ∞ (θ k)
  θ_mem : ∀ k z, θ k z ∈ Icc (0 : ℝ) 1
  θ_one : ∀ k, ∀ x ∈ tsupport (D.A.σ k), θ k (D.A.ch k x) = 1
  θ_supp : ∀ k, tsupport (θ k) ⊆ (D.A.ch k).target
  pos : ∀ k, ∀ z ∈ tsupport (θ k), ∀ U : Fin D.N → ℝ, D.dist2 g₀ k z U ≤ r ^ 2 →
    (Matrix.of (jH0 (D.T k z) U)).PosDef

/-- **Existence of a cutoff**, by compactness. -/
theorem exists_cutoff [CompactSpace M] (hg₀ : SmoothMetric g₀) : Nonempty (Cutoff D g₀) := by
  classical
  have hθ : ∀ k, ∃ θ : Rn d → ℝ, ContDiff ℝ ∞ θ ∧ (∀ z, θ z ∈ Icc (0 : ℝ) 1) ∧
      (∀ z ∈ D.A.ch k '' tsupport (D.A.σ k), θ z = 1) ∧ IsCompact (tsupport θ) ∧
      tsupport θ ⊆ (D.A.ch k).target := fun k =>
    exists_theta (CoreB2.image_tsupport_compact D.A k) (D.A.ch k).open_target
      (CoreB2.image_tsupport_subset D.A k)
  choose θ hθs hθm hθ1 hθc hθt using hθ
  have hr : ∀ k, ∃ r > 0, ∀ z ∈ tsupport (θ k), ∀ U : Fin D.N → ℝ,
      ‖U - (fun α => D.u0 g₀ α ((D.A.ch k).symm z))‖ ≤ r → ∀ ξ : Fin d → ℝ, ξ ≠ 0 →
        0 < ∑ i, ∑ j, jH0 (D.T k z) U i j * ξ i * ξ j := by
    intro k
    refine exists_radius (hθc k) (D.A.ch k).open_target (hθt k)
      (fun i j => (D.jH0_contDiffOn' k i j).continuousOn) ?_ ?_
    · exact continuousOn_pi.mpr fun α => (D.u0_contDiffOn g₀ hg₀ k α).continuousOn
    · intro z hz ξ hξ
      have h := (D.B0_posDef g₀ (hθt k hz)).dotProduct_mulVec_pos hξ
      rw [quad_eq_dotProduct] at h
      rw [D.jH0_u0 g₀]
      simpa using h
  choose rk hrk_pos hrk using hr
  obtain ⟨r, hr_pos, hr_le⟩ : ∃ r > 0, ∀ k, r ≤ rk k := by
    rcases isEmpty_or_nonempty D.A.ι with h | h
    · exact ⟨1, one_pos, fun k => (IsEmpty.false k).elim⟩
    · obtain ⟨k₀, hk₀⟩ := Finite.exists_min rk
      exact ⟨rk k₀, hrk_pos k₀, hk₀⟩
  refine ⟨⟨θ, r, hr_pos, hg₀, hθs, hθm, fun k x hx => hθ1 k _ ⟨x, hx, rfl⟩, hθt, ?_⟩⟩
  intro k z hz U hU
  refine posDef_of_quad (jH0_symm (D.T_symm k z) U) fun ξ hξ => hrk k z hz U ?_ ξ hξ
  refine (norm_le_of_sum_sq_le hr_pos.le ?_).trans (hr_le k)
  simpa [dist2] using hU

namespace Cutoff

variable {D g₀} (C : Cutoff D g₀)

/-- The cutoff in chart `k`. -/
noncomputable def χ (k : D.A.ι) (z : Rn d) (U : Fin D.N → ℝ) : ℝ :=
  C.θ k z * cutψ (D.dist2 g₀ k z U / C.r ^ 2)

lemma χ_nonneg (k : D.A.ι) (z : Rn d) (U : Fin D.N → ℝ) : 0 ≤ C.χ k z U :=
  mul_nonneg (C.θ_mem k z).1 (cutψ_nonneg _)

lemma χ_le_one (k : D.A.ι) (z : Rn d) (U : Fin D.N → ℝ) : C.χ k z U ≤ 1 :=
  (mul_le_mul (C.θ_mem k z).2 (cutψ_le_one _) (cutψ_nonneg _) zero_le_one).trans_eq (one_mul 1)

lemma χ_eq_one {k : D.A.ι} {z : Rn d} (hθ : C.θ k z = 1) {U : Fin D.N → ℝ}
    (hU : D.dist2 g₀ k z U ≤ C.r ^ 2 / 4) : C.χ k z U = 1 := by
  have hr2 : 0 < C.r ^ 2 := pow_pos C.r_pos 2
  rw [χ, hθ, one_mul]
  apply cutψ_eq_one
  rw [div_le_iff₀ hr2]
  linarith

lemma good_of_χ_ne_zero {k : D.A.ι} {z : Rn d} {U : Fin D.N → ℝ} (h : C.χ k z U ≠ 0) :
    z ∈ tsupport (C.θ k) ∧ D.dist2 g₀ k z U ≤ C.r ^ 2 := by
  have hr2 : 0 < C.r ^ 2 := pow_pos C.r_pos 2
  refine ⟨subset_tsupport _ (left_ne_zero_of_mul h), ?_⟩
  by_contra hlt
  replace hlt := not_le.mp hlt
  apply h
  rw [χ, cutψ_eq_zero, mul_zero]
  rw [le_div_iff₀ hr2]
  linarith

lemma χ_contDiffOn (k : D.A.ι) :
    ContDiffOn ℝ ∞ (fun p : Rn d × (Fin D.N → ℝ) => C.χ k p.1 p.2)
      ((D.A.ch k).target ×ˢ univ) := by
  unfold χ
  refine ((C.θ_smooth k).comp contDiff_fst).contDiffOn.mul ?_
  exact cutψ_contDiff.comp_contDiffOn ((D.dist2_contDiffOn g₀ C.smooth k).div_const _)

/-- The cutoff vanishes near the points where the metric coefficients are not known to be
positive definite. -/
lemma χ_eventually_zero (k : D.A.ι) {p : Rn d × (Fin D.N → ℝ)}
    (hp : p ∈ (D.A.ch k).target ×ˢ (univ : Set (Fin D.N → ℝ)))
    (hbad : ¬ (p.1 ∈ tsupport (C.θ k) ∧ D.dist2 g₀ k p.1 p.2 ≤ C.r ^ 2)) :
    ∀ᶠ q in 𝓝 p, C.χ k q.1 q.2 = 0 := by
  have hr2 : 0 < C.r ^ 2 := pow_pos C.r_pos 2
  rw [not_and_or] at hbad
  rcases hbad with h | h
  · have h1 : ∀ᶠ z in 𝓝 p.1, C.θ k z = 0 := by
      have := notMem_tsupport_iff_eventuallyEq.mp h
      filter_upwards [this] with z hz
      simpa using hz
    filter_upwards [continuous_fst.continuousAt.eventually h1] with q hq
    simp [χ, hq]
  · replace h := not_le.mp h
    have hcont : ContinuousAt (fun p : Rn d × (Fin D.N → ℝ) => D.dist2 g₀ k p.1 p.2) p :=
      ((D.dist2_contDiffOn g₀ C.smooth k).continuousOn).continuousAt
        (((D.A.ch k).open_target.prod isOpen_univ).mem_nhds hp)
    filter_upwards [hcont.eventually (lt_mem_nhds h)] with q hq
    rw [χ, cutψ_eq_zero, mul_zero]
    rw [le_div_iff₀ hr2]
    linarith

lemma bad_of_not_goodSet (k : D.A.ι) {p : Rn d × (Fin D.N → ℝ)}
    (hp : p ∈ (D.A.ch k).target ×ˢ (univ : Set (Fin D.N → ℝ))) (hg : p ∉ D.goodSet k) :
    ¬ (p.1 ∈ tsupport (C.θ k) ∧ D.dist2 g₀ k p.1 p.2 ≤ C.r ^ 2) := by
  rintro ⟨h1, h2⟩
  exact hg ⟨hp, (C.pos k p.1 h1 p.2 h2).det_pos.ne'⟩

/-- The principal coefficient. -/
noncomputable def acoef (k : D.A.ι) (z : Rn d) (U : Fin D.N → ℝ) (c e : Fin d) : ℝ :=
  C.χ k z U * inv (jH0 (D.T k z) U) c e + (1 - C.χ k z U) * (if c = e then 1 else 0)

/-- The lower-order coefficient. -/
noncomputable def bcoef (k : D.A.ι) (z : Rn d) (U : Fin D.N → ℝ) (P : Fin D.N → Fin d → ℝ)
    (α : Fin D.N) : ℝ :=
  C.χ k z U * jLow (D.T k z) (D.dT k z) (D.ddT k z) (D.Rd k z) (D.B0 g₀ k z) (D.B1 g₀ k z)
    (D.B2 g₀ k z) U P α

lemma acoef_smooth (k : D.A.ι) (c e : Fin d) :
    ContDiffOn ℝ ∞ (fun p : Rn d × (Fin D.N → ℝ) => C.acoef k p.1 p.2 c e)
      ((D.A.ch k).target ×ˢ univ) := by
  unfold acoef
  refine ContDiffOn.add ?_ ((contDiffOn_const.sub (C.χ_contDiffOn k)).mul contDiffOn_const)
  refine cutoff_mul_contDiffOn ((D.A.ch k).open_target.prod isOpen_univ) (D.isOpen_goodSet k)
    (C.χ_contDiffOn k) ?_ fun p hp hg => C.χ_eventually_zero k hp (C.bad_of_not_goodSet k hp hg)
  exact inv_contDiffOn (H0 := fun p : Rn d × (Fin D.N → ℝ) => jH0 (D.T k p.1) p.2)
    (fun a c => (D.jH0_contDiffOn' k a c).mono inter_subset_left) (fun p hp => hp.2) c e

set_option maxHeartbeats 20000000 in
lemma bcoef_smooth (k : D.A.ι) (α : Fin D.N) :
    ContDiffOn ℝ ∞ (fun p : Rn d × (Fin D.N → ℝ) × (Fin D.N → Fin d → ℝ) =>
      C.bcoef k p.1 p.2.1 p.2.2 α) ((D.A.ch k).target ×ˢ univ) := by
  unfold bcoef
  have hΩ : IsOpen ((D.A.ch k).target ×ˢ (univ : Set ((Fin D.N → ℝ) × (Fin D.N → Fin d → ℝ)))) :=
    (D.A.ch k).open_target.prod isOpen_univ
  have hproj : Continuous (fun p : Rn d × (Fin D.N → ℝ) × (Fin D.N → Fin d → ℝ) =>
      ((p.1, p.2.1) : Rn d × (Fin D.N → ℝ))) := continuous_fst.prodMk continuous_snd.fst
  have hmaps : MapsTo (fun p : Rn d × (Fin D.N → ℝ) × (Fin D.N → Fin d → ℝ) =>
      ((p.1, p.2.1) : Rn d × (Fin D.N → ℝ))) ((D.A.ch k).target ×ˢ univ)
      ((D.A.ch k).target ×ˢ univ) := fun p hp => ⟨hp.1, mem_univ _⟩
  have hW : IsOpen (((D.A.ch k).target ×ˢ univ) ∩
      (fun p : Rn d × (Fin D.N → ℝ) × (Fin D.N → Fin d → ℝ) =>
        ((p.1, p.2.1) : Rn d × (Fin D.N → ℝ))) ⁻¹' (D.goodSet k)) :=
    hΩ.inter ((D.isOpen_goodSet k).preimage hproj)
  have hχ : ContDiffOn ℝ ∞ (fun p : Rn d × (Fin D.N → ℝ) × (Fin D.N → Fin d → ℝ) =>
      C.χ k p.1 p.2.1) ((D.A.ch k).target ×ˢ univ) :=
    by
      have h := (C.χ_contDiffOn k).comp (f := fun p : Rn d × (Fin D.N → ℝ) × (Fin D.N → Fin d → ℝ) =>
        (p.1, p.2.1)) (contDiffOn_fst.prodMk contDiffOn_snd.fst) hmaps
      exact h
  refine cutoff_mul_contDiffOn hΩ hW hχ ?_ ?_
  · set W := ((D.A.ch k).target ×ˢ univ) ∩
      (fun p : Rn d × (Fin D.N → ℝ) × (Fin D.N → Fin d → ℝ) =>
        ((p.1, p.2.1) : Rn d × (Fin D.N → ℝ))) ⁻¹' (D.goodSet k) with hWdef
    have hsub : ∀ p ∈ W, p.1 ∈ (D.A.ch k).target := fun p hp => hp.1.1
    have hT : ∀ β i j, ContDiffOn ℝ ∞
        (fun p : Rn d × (Fin D.N → ℝ) × (Fin D.N → Fin d → ℝ) => D.T k p.1 β i j) W :=
      fun β i j => (D.T_contDiffOn k β i j).comp contDiffOn_fst hsub
    have hdT : ∀ β a i j, ContDiffOn ℝ ∞
        (fun p : Rn d × (Fin D.N → ℝ) × (Fin D.N → Fin d → ℝ) => D.dT k p.1 β a i j) W :=
      fun β a i j => (D.dT_contDiffOn k β a i j).comp contDiffOn_fst hsub
    have hddT : ∀ β a a' i j, ContDiffOn ℝ ∞
        (fun p : Rn d × (Fin D.N → ℝ) × (Fin D.N → Fin d → ℝ) => D.ddT k p.1 β a a' i j) W :=
      fun β a a' i j => (D.ddT_contDiffOn k β a a' i j).comp contDiffOn_fst hsub
    have hR : ∀ β j l, ContDiffOn ℝ ∞
        (fun p : Rn d × (Fin D.N → ℝ) × (Fin D.N → Fin d → ℝ) => D.Rd k p.1 β j l) W :=
      fun β j l => (D.Rd_contDiffOn k β j l).comp contDiffOn_fst hsub
    have hB0 : ∀ a c, ContDiffOn ℝ ∞
        (fun p : Rn d × (Fin D.N → ℝ) × (Fin D.N → Fin d → ℝ) => D.B0 g₀ k p.1 a c) W :=
      fun a c => (D.B0_contDiffOn g₀ C.smooth k a c).comp contDiffOn_fst hsub
    have hB1 : ∀ a c e, ContDiffOn ℝ ∞
        (fun p : Rn d × (Fin D.N → ℝ) × (Fin D.N → Fin d → ℝ) => D.B1 g₀ k p.1 a c e) W :=
      fun a c e => (D.B1_contDiffOn g₀ C.smooth k a c e).comp contDiffOn_fst hsub
    have hB2 : ∀ a a' c e, ContDiffOn ℝ ∞
        (fun p : Rn d × (Fin D.N → ℝ) × (Fin D.N → Fin d → ℝ) => D.B2 g₀ k p.1 a a' c e) W :=
      fun a a' c e => (D.B2_contDiffOn g₀ C.smooth k a a' c e).comp contDiffOn_fst hsub
    have hU : ∀ β, ContDiffOn ℝ ∞
        (fun p : Rn d × (Fin D.N → ℝ) × (Fin D.N → Fin d → ℝ) => p.2.1 β) W :=
      fun β => ((contDiff_apply ℝ (fun _ => ℝ) β).comp contDiff_snd.fst).contDiffOn
    have hP : ∀ β c, ContDiffOn ℝ ∞
        (fun p : Rn d × (Fin D.N → ℝ) × (Fin D.N → Fin d → ℝ) => p.2.2 β c) W :=
      fun β c => ((contDiff_apply_apply ℝ β c).comp contDiff_snd.snd).contDiffOn
    have hdetH : ∀ p ∈ W, (Matrix.of (jH0 (D.T k p.1) p.2.1)).det ≠ 0 := fun p hp => hp.2.2
    have hdetB : ∀ p ∈ W, (Matrix.of (D.B0 g₀ k p.1)).det ≠ 0 :=
      fun p hp => D.B0_det_ne_zero g₀ hp.1.1
    exact jLow_contDiffOn hT hdT hddT hR hB0 hB1 hB2 hU hP hdetH hdetB α
  · intro p hp hpW
    have hpg : ((p.1, p.2.1) : Rn d × (Fin D.N → ℝ)) ∉ D.goodSet k := fun h => hpW ⟨hp, h⟩
    have h0 := C.χ_eventually_zero k (hmaps hp) (C.bad_of_not_goodSet k (hmaps hp) hpg)
    exact hproj.continuousAt.eventually h0

lemma acoef_symm (k : D.A.ι) (z : Rn d) (U : Fin D.N → ℝ) (c e : Fin d) :
    C.acoef k z U c e = C.acoef k z U e c := by
  unfold acoef
  rw [inv_symm (jH0_symm (D.T_symm k z) U) c e]
  by_cases h : c = e
  · subst h; rfl
  · simp only [h, Ne.symm h, ite_false]

lemma acoef_pos (k : D.A.ι) (z : Rn d) (U : Fin D.N → ℝ) (ξ : Fin d → ℝ) (hξ : ξ ≠ 0) :
    0 < ∑ c, ∑ e, C.acoef k z U c e * ξ c * ξ e := by
  unfold acoef
  refine cutoff_quad_pos (C.χ_nonneg k z U) (C.χ_le_one k z U) ?_ ξ hξ
  intro hχ ξ' hξ'
  obtain ⟨h1, h2⟩ := C.good_of_χ_ne_zero hχ.ne'
  exact inv_quad_pos (C.pos k z h1 U h2) ξ' hξ'

/-- **The Ricci–DeTurck system** as a quasilinear operator with diagonal principal part. -/
noncomputable def op : QOp D.A D.N where
  a := C.acoef
  b := C.bcoef
  a_smooth := C.acoef_smooth
  b_smooth := C.bcoef_smooth
  a_symm := C.acoef_symm
  a_pos := fun k _ _ U ξ hξ => C.acoef_pos k _ U ξ hξ

/-- **The key identity**: where `θ_k = 1` and the unknown is close to the background encoding,
the quadratic form against `T` of the system is the quadratic form of the Ricci–DeTurck
operator on the 2-jet `(jH0, jH1, jH2)`, for a symmetric 2-jet `Q`. -/
theorem op_quad {k : D.A.ι} {z : Rn d} (hz : z ∈ (D.A.ch k).target) (hθ : C.θ k z = 1)
    {U : Fin D.N → ℝ} (hU : D.dist2 g₀ k z U ≤ C.r ^ 2 / 4) (P : Fin D.N → Fin d → ℝ)
    (Q : Fin D.N → Fin d → Fin d → ℝ) (hQ : ∀ α a a', Q α a a' = Q α a' a) (v : Fin d → ℝ) :
    ∑ α, (∑ c, ∑ e, C.op.a k z U c e * Q α c e + C.op.b k z U P α) *
        (∑ i, ∑ i', v i * v i' * D.T k z α i i') =
      ∑ i, ∑ i', v i * v i' * rdfJ (jH0 (D.T k z) U) (jH1 (D.T k z) (D.dT k z) U P)
        (jH2 (D.T k z) (D.dT k z) (D.ddT k z) U P Q) (D.B0 g₀ k z) (D.B1 g₀ k z)
        (D.B2 g₀ k z) i i' := by
  have h1 := C.χ_eq_one hθ hU
  have ha : ∀ c e, C.op.a k z U c e = inv (jH0 (D.T k z) U) c e := fun c e => by
    simp only [op, acoef, h1]
    ring
  have hb : ∀ α, C.op.b k z U P α = jLow (D.T k z) (D.dT k z) (D.ddT k z) (D.Rd k z)
      (D.B0 g₀ k z) (D.B1 g₀ k z) (D.B2 g₀ k z) U P α := fun α => by
    simp only [op, bcoef, h1, one_mul]
  simp only [ha, hb]
  exact quad_identity (D.T_symm k z) (D.dT_symm k z) (D.ddT_symm k z) (D.ddT_comm hz)
    (D.Rd k z) v (D.Rd_T hz v) _ _ _ U P Q hQ

end Cutoff

end FrameSetup

end Submission.Obl.SphereFlow__Ricci__short_time_classical_flow.RDF
