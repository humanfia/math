import Submission.P2M.Context_ea412aafe95445bbbd7d67a343a2c595
import Submission.Theorems.Thm_Topology_JordanBrouwer_fixedPointLabel_spec
import Submission.Theorems.Thm_Topology_JordanBrouwer_KuhnSimplex_vertex_point_dist_sq_le_div
import Submission.Theorems.Thm_Topology_JordanBrouwer_SpernerParity_exists_fullyLabeled
                                                               
                                                                                  
                                                                            

open Set

namespace Topology.JordanBrouwer

@[simp]
private theorem GridVertex.point_apply {d N : ℕ} (hN : 0 < N) (v : GridVertex d N) (i : Fin d) :
    v.point hN i = (v.coord i : ℝ) / N :=
  rfl

private theorem GridVertex.point_mem_unitCube {d N : ℕ} (hN : 0 < N) (v : GridVertex d N) :
    v.point hN ∈ unitCube d := by
  intro i
  constructor
  · simp only [GridVertex.point_apply]
    positivity
  · simp only [GridVertex.point_apply]
    rw [div_le_one (by positivity : (0 : ℝ) < N)]
    exact_mod_cast Nat.le_of_lt_succ (v.coord i).isLt

private theorem unitCube_compact (d : ℕ) : IsCompact (unitCube d) := by
  change IsCompact ((PiLp.homeomorph 2 (fun _ : Fin d => ℝ)) ⁻¹'
    {x : Fin d → ℝ | ∀ i, x i ∈ Icc (0 : ℝ) 1})
  rw [(PiLp.homeomorph 2 (fun _ : Fin d => ℝ)).isCompact_preimage]
  exact isCompact_pi_infinite fun _ => isCompact_Icc

private theorem abs_apply_le_norm {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    |x i| ≤ ‖x‖ := by
  have hi : x i ^ 2 ≤ ∑ j, x j ^ 2 :=
    Finset.single_le_sum (fun j _ => sq_nonneg (x j)) (Finset.mem_univ i)
  rw [← EuclideanSpace.real_norm_sq_eq] at hi
  nlinarith [abs_nonneg (x i), norm_nonneg x, sq_abs (x i)]

end Topology.JordanBrouwer

open Topology.JordanBrouwer

theorem _root_.P2M_Sol_5e10b46d45734f24bb50d1b2a97cd44e.solution {d : ℕ}
    (g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (hg_cont : ContinuousOn g (unitCube d))
    (hg_maps : MapsTo g (unitCube d) (unitCube d)) :
    ∃ x ∈ unitCube d, g x = x := by
  by_cases hd : d = 0
  · subst d
    refine ⟨0, by simp [unitCube], ?_⟩
    exact Subsingleton.elim _ _
  · have hdpos : 0 < d := Nat.pos_of_ne_zero hd
    by_contra hfixed
    push Not at hfixed
    let q : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) := fun x => x - g x
    have hq_cont : ContinuousOn q (unitCube d) := continuousOn_id.sub hg_cont
    have hcube_compact : IsCompact (unitCube d) := unitCube_compact d
    obtain ⟨xmin, hxmin, hmin⟩ := hcube_compact.exists_isMinOn
      ⟨0, by simp [unitCube]⟩ hq_cont.norm
    have hmu_pos : 0 < ‖q xmin‖ := by
      rw [norm_pos_iff]
      exact sub_ne_zero.mpr (hfixed xmin hxmin).symm
    let ε : ℝ := ‖q xmin‖ / ((d : ℝ) + 1)
    have hε : 0 < ε := div_pos hmu_pos (by positivity)
    have hq_uniform := hcube_compact.uniformContinuousOn_of_continuous hq_cont
    obtain ⟨δ, hδ, huniform⟩ :=
      (Metric.uniformContinuousOn_iff.1 hq_uniform) ε hε
    obtain ⟨N, hNlarge⟩ := exists_nat_gt ((d : ℝ) / δ ^ 2)
    have hNreal : (0 : ℝ) < N := by
      have hnonneg : 0 ≤ (d : ℝ) / δ ^ 2 := by positivity
      exact lt_of_le_of_lt hnonneg hNlarge
    have hN : 0 < N := by exact_mod_cast hNreal
    have hdiv : (d : ℝ) / N < δ ^ 2 := by
      rw [div_lt_iff₀ hNreal]
      have hδsq : 0 < δ ^ 2 := sq_pos_of_pos hδ
      have := (div_lt_iff₀ hδsq).1 hNlarge
      nlinarith
    let label := fixedPointLabel hN g
    obtain ⟨hadmissible, hnone, hsome⟩ := fixedPointLabel_spec hN g hg_maps
    obtain ⟨s, hs⟩ := SpernerParity.exists_fullyLabeled hN label
      hadmissible
    obtain ⟨knone, hknone⟩ := hs none
    let x := (s.vertex knone).point hN
    have hx : x ∈ unitCube d := GridVertex.point_mem_unitCube hN _
    have hx_nonpos (i : Fin d) : q x i ≤ 0 := by
      exact hnone _ hknone i
    have hx_abs_lt (i : Fin d) : |q x i| < ε := by
      obtain ⟨ki, hki⟩ := hs (some i)
      let y := (s.vertex ki).point hN
      have hy : y ∈ unitCube d := GridVertex.point_mem_unitCube hN _
      have hy_nonneg : 0 ≤ q y i := by
        exact hsome _ i hki
      have hxy_sq := s.vertex_point_dist_sq_le_div hN knone ki
      have hxy : dist x y < δ := by
        have hdist_nonneg : 0 ≤ dist x y := dist_nonneg
        dsimp [x, y] at hxy_sq ⊢
        nlinarith
      have hqxy : dist (q x) (q y) < ε := huniform x hx y hy hxy
      have hcoord : |q x i - q y i| < ε := by
        refine lt_of_le_of_lt ?_ (by simpa [dist_eq_norm] using hqxy)
        have hi := abs_apply_le_norm (q x - q y) i
        change |q x i - q y i| ≤ ‖q x - q y‖ at hi
        exact hi
      rw [abs_of_nonpos (sub_nonpos.mpr ((hx_nonpos i).trans hy_nonneg))] at hcoord
      rw [abs_of_nonpos (hx_nonpos i)]
      linarith
    have hsum_sq : ∑ i, (q x i) ^ 2 < ∑ _i : Fin d, ε ^ 2 := by
      apply Finset.sum_lt_sum_of_nonempty
      · exact ⟨⟨0, hdpos⟩, Finset.mem_univ _⟩
      · intro i _
        have hi := hx_abs_lt i
        nlinarith [sq_abs (q x i), abs_nonneg (q x i)]
    have hε_bound : (d : ℝ) * ε ^ 2 < ‖q xmin‖ ^ 2 := by
      dsimp [ε]
      have hden : 0 < (d : ℝ) + 1 := by positivity
      rw [div_pow]
      rw [show (d : ℝ) * (‖q xmin‖ ^ 2 / ((d : ℝ) + 1) ^ 2) =
        (d : ℝ) * ‖q xmin‖ ^ 2 / ((d : ℝ) + 1) ^ 2 by ring]
      rw [div_lt_iff₀ (sq_pos_of_pos hden)]
      have hmu_sq : 0 < ‖q xmin‖ ^ 2 := sq_pos_of_pos hmu_pos
      have hd_nonneg : (0 : ℝ) ≤ d := Nat.cast_nonneg d
      have hd_lt : (d : ℝ) < ((d : ℝ) + 1) ^ 2 := by nlinarith
      simpa [mul_comm] using mul_lt_mul_of_pos_right hd_lt hmu_sq
    have hnorm_lt : ‖q x‖ < ‖q xmin‖ := by
      have hsq : ‖q x‖ ^ 2 < ‖q xmin‖ ^ 2 := by
        calc
          ‖q x‖ ^ 2 = ∑ i, (q x i) ^ 2 := EuclideanSpace.real_norm_sq_eq _
          _ < ∑ _i : Fin d, ε ^ 2 := hsum_sq
          _ = (d : ℝ) * ε ^ 2 := by simp
          _ < ‖q xmin‖ ^ 2 := hε_bound
      nlinarith [norm_nonneg (q x), norm_nonneg (q xmin)]
    exact (not_lt_of_ge (hmin hx)) hnorm_lt

