import Submission.Port.RealIrreducible
import Submission.Obl.attachment_periodic_access_height.Shrink
import Submission.Obl.normalized_fatou_coordinates_five.Poly
import Submission.Seed.MandelbrotConnected.Topology

/-!
# Periodic rays land

For a Böttcher conjugacy `b` of `f_c` (`Bottcher c b`) and any angle `k / 1023`, the dynamic
ray `ray b k` converges, as the potential tends to `0` (`s → -∞`), to a fixed point of
`F = f_c^10`.

Its unit segments shrink (`segment_shrink`), so every limit point `p` satisfies
`F p = p` (`F (ray s) = ray (s + 1)`). The fixed points of the polynomial `F` are finitely many.
The limit set, a decreasing intersection of compact connected sets, is connected, hence a
single point, and the bounded ray converges to it.
-/

open Complex Filter Topology Set Function Metric
open scoped ComplexConjugate Real
open LeanEval.ComplexAnalysis

namespace Submission.Obl.attachment_periodic_access_height

namespace Bottcher

variable {c : ℂ} {b : OpenPartialHomeomorph ℂ ℂ}

/-- Unit segments of the ray far down are small. -/
theorem ray_small (h : Bottcher c b) (k : ℤ) {ε : ℝ} (hε : 0 < ε) :
    ∃ S : ℝ, ∀ s ≤ S, ∀ t ∈ Icc s (s + 1), ‖ray b k t - ray b k s‖ < ε := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp (h.segment_shrink k hε)
  refine ⟨-(N : ℝ), fun s hs t ht => ?_⟩
  set n : ℕ := ⌈-s⌉₊ with hn
  have hn1 : -s ≤ n := Nat.le_ceil _
  have hn2 : (n : ℝ) < -s + 1 := Nat.ceil_lt_add_one (by linarith)
  have hNn : N ≤ n := by
    have : (N : ℝ) ≤ n := by linarith
    exact_mod_cast this
  have hmem : ∀ v : ℝ, 0 ≤ v → v ≤ 2 → (1024 : ℝ) ^ v ∈ Icc (1 : ℝ) 1048576 := by
    intro v hv0 hv2
    refine ⟨Real.one_le_rpow (by norm_num) hv0, ?_⟩
    calc (1024 : ℝ) ^ v ≤ (1024 : ℝ) ^ (2 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) hv2
      _ = 1048576 := by norm_num
  have e1 : ray b k t = scaled b k n ((1024 : ℝ) ^ (t + n) : ℝ) := by
    rw [← ray_eq_scaled]; congr 1; ring
  have e2 : ray b k s = scaled b k n ((1024 : ℝ) ^ (s + n) : ℝ) := by
    rw [← ray_eq_scaled]; congr 1; ring
  rw [e1, e2]
  exact hN n hNn _ (hmem _ (by linarith [ht.1]) (by linarith [ht.2]))
    _ (hmem _ (by linarith) (by linarith))

/-- The ray is bounded as the potential tends to zero. -/
theorem ray_bounded (h : Bottcher c b) (k : ℤ) :
    ∃ C : ℝ, 0 < C ∧ ∀ s ≤ (0 : ℝ), ‖ray b k s‖ ≤ C := by
  obtain ⟨C, hC, hCb⟩ := h.symm_bounded (Real.exp 1)
  refine ⟨C, hC, fun s hs => hCb _ (h.rayPoint_mem_target k s) ?_⟩
  rw [norm_rayPoint, Real.exp_le_exp]
  exact Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) hs

/-- The fixed points of `f_c^10` are finitely many (given one escaping point). -/
theorem finite_fixed (h : Bottcher c b) :
    {w : ℂ | (Tantibar c)^[10] w = w}.Finite := by
  obtain ⟨Q, hQ⟩ := normalized_fatou_coordinates_five.exists_Q c
  set P : Polynomial ℂ := (Q.map (starRingEnd ℂ)).comp Q with hP
  have hF : (Tantibar c)^[10] = fun w => P.eval w :=
    normalized_fatou_coordinates_five.iterate_ten_eq hQ
  have hne : P - Polynomial.X ≠ 0 := by
    intro h0
    -- then every point is fixed, but ray points escape
    have hfix : (Tantibar c)^[10] (ray b 0 0) = ray b 0 0 := by
      have := congrArg (Polynomial.eval (ray b 0 0)) h0
      simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_zero, sub_eq_zero] at this
      rw [hF]
      exact this
    apply h.ray_mem 0 0
    refine ⟨∑ i ∈ Finset.range 10, ‖(Tantibar c)^[i] (ray b 0 0)‖, fun n => ?_⟩
    have hmod : (Tantibar c)^[n] (ray b 0 0) = (Tantibar c)^[n % 10] (ray b 0 0) := by
      conv_lhs => rw [← Nat.mod_add_div n 10]
      rw [iterate_add_apply]
      congr 1
      induction n / 10 with
      | zero => simp
      | succ m ih => rw [Nat.mul_succ, iterate_add_apply, hfix, ih]
    rw [hmod]
    exact Finset.single_le_sum (f := fun i => ‖(Tantibar c)^[i] (ray b 0 0)‖)
      (fun i _ => norm_nonneg _) (Finset.mem_range.mpr (Nat.mod_lt n (by norm_num)))
  refine (Polynomial.finite_setOf_isRoot hne).subset fun w hw => ?_
  simp only [mem_ofPred_eq, Polynomial.IsRoot, Polynomial.eval_sub, Polynomial.eval_X] at hw ⊢
  rw [hF] at hw
  rw [sub_eq_zero]
  exact hw

/-- A preconnected subset of `ℂ` contained in a finite set has at most one point. -/
theorem subsingleton_of_preconnected_finite {L S : Set ℂ} (hL : IsPreconnected L)
    (hS : S.Finite) (hLS : L ⊆ S) : L.Subsingleton := by
  intro p hp q hq
  by_contra hpq
  have hd : 0 < dist q p := dist_pos.mpr (fun he => hpq he.symm)
  have himg : IsPreconnected ((fun w => dist w p) '' L) :=
    hL.image _ (continuous_id.dist continuous_const).continuousOn
  have hsub : Icc (0 : ℝ) (dist q p) ⊆ (fun w => dist w p) '' L :=
    himg.Icc_subset ⟨p, hp, dist_self p⟩ ⟨q, hq, rfl⟩
  have hfin : ((fun w => dist w p) '' L).Finite := (hS.subset hLS).image _
  exact (Set.Icc_infinite hd) (hfin.subset hsub)

/-- **Landing of periodic rays.** Every ray of angle `k / 1023` lands at a fixed point of
`f_c^10`. -/
theorem ray_lands (h : Bottcher c b) (k : ℤ) :
    ∃ p : ℂ, (Tantibar c)^[10] p = p ∧ Tendsto (ray b k) atBot (𝓝 p) := by
  obtain ⟨C, hC, hCb⟩ := h.ray_bounded k
  have hcont := h.continuous_ray k
  set K : ℕ → Set ℂ := fun n => closure (ray b k '' Iic (-(n : ℝ))) with hK
  have hKsub : ∀ n, K n ⊆ closedBall 0 C := by
    intro n
    apply closure_minimal _ isClosed_closedBall
    rintro _ ⟨s, hs, rfl⟩
    rw [mem_closedBall, dist_zero_right]
    exact hCb s (le_trans hs (by simp))
  have hdecr : ∀ n, K (n + 1) ⊆ K n := by
    intro n
    apply closure_mono
    apply image_mono
    intro s hs
    simp only [mem_Iic] at hs ⊢
    push_cast at hs
    linarith
  have hconn : ∀ n, IsConnected (K n) := by
    intro n
    have : IsConnected (ray b k '' Iic (-(n : ℝ))) :=
      (isConnected_Iic).image _ hcont.continuousOn
    exact this.closure
  have hcomp : IsCompact (K 0) := (isCompact_closedBall 0 C).of_isClosed_subset isClosed_closure
    (hKsub 0)
  have hLconn : IsConnected (⋂ n, K n) :=
    Submission.Seed.MandelbrotConnected.Topology.isConnected_iInter_of_sequence K hdecr hconn
      hcomp (fun n => isClosed_closure)
  -- every limit point is fixed
  have hFc : Continuous ((Tantibar c)^[10]) := by
    obtain ⟨Q, hQ⟩ := normalized_fatou_coordinates_five.exists_Q c
    rw [normalized_fatou_coordinates_five.iterate_ten_eq hQ]
    exact Polynomial.continuous _
  have hfixL : ∀ p ∈ ⋂ n, K n, (Tantibar c)^[10] p = p := by
    intro p hp
    rw [mem_iInter] at hp
    apply eq_of_forall_dist_le
    intro ε hε
    obtain ⟨S, hS⟩ := h.ray_small k (show 0 < ε / 3 by positivity)
    obtain ⟨δ, hδ, hδF⟩ := Metric.continuous_iff.mp hFc p (ε / 3) (by positivity)
    obtain ⟨n, hn⟩ := exists_nat_gt (-S)
    have hpn := hp n
    rw [hK, _root_.mem_closure_iff] at hpn
    obtain ⟨_, hball, ⟨s, hs, rfl⟩⟩ := hpn (ball p (min δ (ε / 3))) isOpen_ball
      (mem_ball_self (lt_min hδ (by positivity)))
    have hsS : s ≤ S := by simp only [mem_Iic] at hs; linarith
    rw [mem_ball] at hball
    have h1 : dist (ray b k s) p < δ := lt_of_lt_of_le hball (min_le_left _ _)
    have h2 : dist (ray b k s) p < ε / 3 := lt_of_lt_of_le hball (min_le_right _ _)
    have h3 := hδF _ h1
    have h4 := hS s hsS (s + 1) ⟨by linarith, le_rfl⟩
    rw [← h.ray_ten k s, ← dist_eq_norm] at h4
    calc dist ((Tantibar c)^[10] p) p
        ≤ dist ((Tantibar c)^[10] p) ((Tantibar c)^[10] (ray b k s)) +
          dist ((Tantibar c)^[10] (ray b k s)) (ray b k s) + dist (ray b k s) p :=
          dist_triangle4 _ _ _ _
      _ ≤ ε := by rw [dist_comm] at h3; linarith
  -- the limit set is a single point
  obtain ⟨p, hp⟩ := hLconn.nonempty
  have hsing : (⋂ n, K n).Subsingleton :=
    subsingleton_of_preconnected_finite hLconn.isPreconnected h.finite_fixed hfixL
  refine ⟨p, hfixL p hp, ?_⟩
  apply (isCompact_closedBall (0 : ℂ) C).tendsto_nhds_of_unique_mapClusterPt
  · filter_upwards [Iic_mem_atBot (0 : ℝ)] with s hs
    rw [mem_closedBall, dist_zero_right]
    exact hCb s hs
  · intro y _ hy
    apply hsing _ hp
    rw [mem_iInter]
    intro n
    exact ClusterPt.mem_closure_of_mem hy _ (image_mem_map (Iic_mem_atBot _))

end Bottcher

end Submission.Obl.attachment_periodic_access_height
