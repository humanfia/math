import Submission.Obl.SphereFlow__Blowup__shi_controlled_slices.Flow
import Submission.Obl.SphereFlow__Blowup__shi_controlled_slices.Heat

set_option backward.isDefEq.respectTransparency false

open Bundle Set Filter
open scoped Manifold ContDiff Topology

namespace Submission.Obl.SphereFlow__Blowup__shi_controlled_slices

open Submission.Obl.SphereFlow__Ricci__bounded_curvature_coordinate_jets
open Submission.Obl.SphereFlow__ThreeD__positive_ricci_finite_lifetime
open Shi Shi.Intr LocAlg

/-- Coordinate-independent scalar evolution inequalities for the curvature norms. -/
def NormEvolutionAt {M : Type*} (u : ℕ → ℝ → M → ℝ) (C t : ℝ) (x : M) : Prop :=
  ∃ d l : ℕ → ℝ,
    (∀ j, HasDerivAt (fun s => u j s x) (d j) t) ∧
    (∀ α β γ : ℝ,
      (∀ y, α * u 0 t y + β * u 1 t y + γ * u 2 t y ≤
        α * u 0 t x + β * u 1 t x + γ * u 2 t x) →
      α * l 0 + β * l 1 + γ * l 2 ≤ 0) ∧
    d 0 - l 0 ≤ -2 * u 1 t x + C * (Real.sqrt (u 0 t x)) ^ 3 ∧
    d 1 - l 1 ≤ -2 * u 2 t x + C * Real.sqrt (u 0 t x) * u 1 t x ∧
    d 2 - l 2 ≤ C * Real.sqrt (u 0 t x) * u 2 t x + C * u 1 t x * Real.sqrt (u 2 t x)

section Geometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I (⊤ : ℕ∞) M]
  [I.Boundaryless] [T2Space M]
  {T : ℝ} {g : ℝ → Bundle.RiemannianMetric (TangentSpace I : M → Type _)}
  {c : ℝ → CovariantDerivative I E (TangentSpace I : M → Type _)}
  {R : ℝ → M → E →ₗ[ℝ] E →ₗ[ℝ] E →ₗ[ℝ] E}
  {n : ℕ} (b b' : Module.Basis (Fin n) ℝ E) (hF : Shi.Flow T g c R)

set_option synthInstance.maxHeartbeats 400000 in
/-- The Laplacian of any linear combination of the norm squares is nonpositive at a maximum. -/
theorem norm_combo_laplacian_nonpos {t : ℝ} (ht : t ∈ Ioo 0 T) (q : M)
    (α β γ : ℝ)
    (hmax : ∀ y, α * uI b hF 0 t y + β * uI b hF 1 t y + γ * uI b hF 2 t y ≤
      α * uI b hF 0 t q + β * uI b hF 1 t q + γ * uI b hF 2 t q) :
    α * sbEv (cpt q ht (mem_chart_source H q)) ((chartData b' hF q).lap0 (sbU b' hF q 0)) +
    β * sbEv (cpt q ht (mem_chart_source H q)) ((chartData b' hF q).lap0 (sbU b' hF q 1)) +
    γ * sbEv (cpt q ht (mem_chart_source H q)) ((chartData b' hF q).lap0 (sbU b' hF q 2)) ≤ 0 := by
  let W : smoothAlg (Vc I T q) := α • sbU b' hF q 0 + β • sbU b' hF q 1 + γ • sbU b' hF q 2
  have hrep (y : M) (hy : y ∈ (chartAt H q).source) (m : ℕ) :
      uI b hF m t y = (sbU b' hF q m).1 (cpt q ht hy) := by
    rw [norm_basis_independent b b' hF ht m y, uI_chart b' hF q y hy ht m]
  have hext (y : M) (hy : y ∈ (chartAt H q).source) :
      extU (Vc I T q) W.1 (t, extChartAt I q y) =
        α * uI b hF 0 t y + β * uI b hF 1 t y + γ * uI b hF 2 t y := by
    change extU (Vc I T q) W.1 (cpt q ht hy).1 = _
    rw [extU_coe, hrep y hy 0, hrep y hy 1, hrep y hy 2]
    rfl
  have hloc : IsLocalMax (fun z => extU (Vc I T q) W.1 (t, z)) (extChartAt I q q) := by
    unfold IsLocalMax IsMaxFilter
    filter_upwards [(isOpen_extChartAt_target q).mem_nhds (mem_extChartAt_target q)] with z hz
    have hy : (extChartAt I q).symm z ∈ (chartAt H q).source := mem_source_of_mem_target hz
    have he := hext ((extChartAt I q).symm z) hy
    rw [(extChartAt I q).right_inv hz] at he
    rw [he, hext q (mem_chart_source H q)]
    exact hmax _
  have hh := lap0_nonpos_of_isLocalMax b' hF q W (cpt q ht (mem_chart_source H q)) hloc
  change sbEv (cpt q ht (mem_chart_source H q)) ((chartData b' hF q).lap0 W) ≤ 0 at hh
  simpa only [W, lap0_add, lap0_smul, map_add, map_smul, smul_eq_mul] using hh

/-- The first three curvature norms satisfy heat inequalities with one constant for the whole flow. -/
theorem curvature_norm_evolution [CompactSpace M]
    (b : Module.Basis (Fin (Module.finrank ℝ E)) ℝ E) (hF : Shi.Flow T g c R) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Ioo (0 : ℝ) T, ∀ q : M,
      NormEvolutionAt (uI b hF) C t q := by
  obtain ⟨C, hC, hbound⟩ := curvature_three_estimates (Module.finrank ℝ E)
  refine ⟨C, hC, ?_⟩
  intro t ht q
  obtain ⟨b', hG⟩ := exists_normal_coordinates g t q
  let p : Vc I T q := cpt q ht (mem_chart_source H q)
  let A := chartData b' hF q
  let ev := sbEv p
  let s : ℕ → ℝ := fun j => Real.sqrt (uI b hF j t q)
  have hn (j : ℕ) : 0 ≤ uI b hF j t q := sb_uI_nonneg b hF q ht j
  have hsq (j : ℕ) : (s j) ^ 2 = uI b hF j t q := Real.sq_sqrt (hn j)
  have hmatrix : (Matrix.of fun i j => gco b' g q i j (t, extChartAt I q q)) = 1 := by
    ext i j
    simpa only [Matrix.of_apply, Matrix.one_apply] using hG i j
  have hP : ∀ i j, |ev (A.P i j)| ≤ 1 := by
    intro i j
    change |sbEv p ((chartData b' hF q).P i j)| ≤ 1
    rw [sbEv_apply, chartData_P_val]
    change |(Matrix.of fun a d => gco b' g q a d (t, extChartAt I q q))⁻¹ i j| ≤ 1
    rw [hmatrix, inv_one]
    simp only [Matrix.one_apply]
    split_ifs <;> norm_num
  have hN : ∀ j J, |ev (A.N j J)| ≤ s j := by
    intro j J
    have hh := sq_N_le_uI b' hF q q (mem_chart_source H q) ht j J
    rw [← norm_basis_independent b b' hF ht j q] at hh
    simp only [hG, eq_self_iff_true, ite_true, Finset.prod_const_one, mul_one] at hh
    change (((chartData b' hF q).N j J).1 p) ^ 2 ≤ uI b hF j t q at hh
    have hs := Real.sqrt_nonneg (uI b hF j t q)
    have hss := Real.sq_sqrt (hn j)
    change |((chartData b' hF q).N j J).1 p| ≤ Real.sqrt (uI b hF j t q)
    apply abs_le.mpr
    constructor <;> nlinarith only [hh, hs, hss]
  have hnorm (j : ℕ) : ev (inner A.P (A.N j) (A.N j)) = (s j) ^ 2 := by
    rw [hsq]
    exact ((norm_basis_independent b b' hF ht j q).trans
      (uI_chart b' hF q q (mem_chart_source H q) ht j)).symm
  have hb := hbound _ A ev s hP (fun j => Real.sqrt_nonneg _) hN hnorm
  refine ⟨fun j => ev (A.dt (inner A.P (A.N j) (A.N j))),
    fun j => ev (A.lap0 (inner A.P (A.N j) (A.N j))), ?_, ?_, ?_, ?_, ?_⟩
  · intro j
    apply (sb_hasDerivAt b' hF q q (mem_chart_source H q) ht j).congr_of_eventuallyEq
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with r hr
    exact norm_basis_independent b b' hF hr j q
  · intro α β γ hmax
    exact norm_combo_laplacian_nonpos b b' hF ht q α β γ hmax
  · simpa only [hsq] using hb.1
  · simpa only [hsq] using hb.2.1
  · simpa only [hsq] using hb.2.2

end Geometry

end Submission.Obl.SphereFlow__Blowup__shi_controlled_slices
