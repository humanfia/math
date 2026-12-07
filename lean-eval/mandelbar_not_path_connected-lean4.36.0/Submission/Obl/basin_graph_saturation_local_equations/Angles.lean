import Submission.Port.RealIrreducible
import Submission.Obl.basin_graph_saturation_local_equations.AccessRigidity

-- v4.36 port: noncomputable section
noncomputable section


/-!
# Finitely many external angles land at a fixed point

The external angles whose rays land at a fixed point `p` of `F = T̄_c^10` with `F'(p) ≠ 0` form a
closed subset of the unit circle, invariant under `ξ ↦ ξ ^ 1024`, on which this map is injective
(`F` is injective near `p`). An expanding circle map restricted to a compact invariant set on
which it is injective has only finitely many points there: two points whose `k`-th images are
close are `2^k` times closer, so a finite net and the pigeonhole principle bound the cardinality.
Hence the angles landing at `p` are finitely many, and all of them are periodic.
-/

namespace Submission.Obl.basin_graph_saturation_local_equations

open Set Filter Topology Function Metric
open LeanEval.ComplexAnalysis
open scoped ComplexConjugate

/-- `ζ ↦ ζ ^ k` is `k`-Lipschitz on the closed unit disc. -/
lemma norm_pow_sub_pow_le_of_norm_le_one {ξ η : ℂ} (hξ : ‖ξ‖ ≤ 1) (hη : ‖η‖ ≤ 1) (k : ℕ) :
    ‖ξ ^ k - η ^ k‖ ≤ k * ‖ξ - η‖ := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h : ξ ^ (k + 1) - η ^ (k + 1) = ξ * (ξ ^ k - η ^ k) + η ^ k * (ξ - η) := by ring
    rw [h]
    calc ‖ξ * (ξ ^ k - η ^ k) + η ^ k * (ξ - η)‖
        ≤ ‖ξ * (ξ ^ k - η ^ k)‖ + ‖η ^ k * (ξ - η)‖ := norm_add_le _ _
      _ = ‖ξ‖ * ‖ξ ^ k - η ^ k‖ + ‖η‖ ^ k * ‖ξ - η‖ := by rw [norm_mul, norm_mul, norm_pow]
      _ ≤ 1 * (k * ‖ξ - η‖) + 1 * ‖ξ - η‖ :=
          add_le_add (mul_le_mul hξ ih (norm_nonneg _) zero_le_one)
            (mul_le_mul_of_nonneg_right (pow_le_one₀ (norm_nonneg _) hη) (norm_nonneg _))
      _ = ((k + 1 : ℕ) : ℝ) * ‖ξ - η‖ := by push_cast; ring

/-- `ζ ↦ ζ ^ n` expands by at least `n / 2` at scales below `1 / (2 n)` on the unit circle. -/
lemma expand_pow {n : ℕ} (hn : 0 < n) {ξ η : ℂ} (hξ : ‖ξ‖ = 1) (hη : ‖η‖ = 1)
    (hclose : ‖ξ - η‖ ≤ 1 / (2 * n)) : (n : ℝ) / 2 * ‖ξ - η‖ ≤ ‖ξ ^ n - η ^ n‖ := by
  set S := ∑ i ∈ Finset.range n, ξ ^ i * η ^ (n - 1 - i) with hS
  have hfac : ξ ^ n - η ^ n = S * (ξ - η) := (geom_sum₂_mul ξ η n).symm
  have hterm : ∀ i ∈ Finset.range n,
      ‖ξ ^ i * η ^ (n - 1 - i) - η ^ (n - 1)‖ ≤ i * ‖ξ - η‖ := by
    intro i hi
    have hi' : i ≤ n - 1 := by rw [Finset.mem_range] at hi; omega
    have he : η ^ (n - 1) = η ^ i * η ^ (n - 1 - i) := by
      rw [← pow_add]; congr 1; omega
    rw [he, ← sub_mul, norm_mul, norm_pow, hη, one_pow, mul_one]
    exact norm_pow_sub_pow_le_of_norm_le_one hξ.le hη.le i
  have hsum : ‖S - n * η ^ (n - 1)‖ ≤ n * n * ‖ξ - η‖ := by
    have he : S - n * η ^ (n - 1) =
        ∑ i ∈ Finset.range n, (ξ ^ i * η ^ (n - 1 - i) - η ^ (n - 1)) := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    rw [he]
    calc ‖∑ i ∈ Finset.range n, (ξ ^ i * η ^ (n - 1 - i) - η ^ (n - 1))‖
        ≤ ∑ i ∈ Finset.range n, ‖ξ ^ i * η ^ (n - 1 - i) - η ^ (n - 1)‖ := norm_sum_le _ _
      _ ≤ ∑ _i ∈ Finset.range n, (n : ℝ) * ‖ξ - η‖ := by
          apply Finset.sum_le_sum
          intro i hi
          refine (hterm i hi).trans ?_
          have : (i : ℝ) ≤ n := by
            rw [Finset.mem_range] at hi; exact_mod_cast hi.le
          exact mul_le_mul_of_nonneg_right this (norm_nonneg _)
      _ = n * n * ‖ξ - η‖ := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
  have hnS : (n : ℝ) / 2 ≤ ‖S‖ := by
    have h1 : ‖(n : ℂ) * η ^ (n - 1)‖ = n := by
      rw [norm_mul, norm_pow, hη, one_pow, mul_one, Complex.norm_natCast]
    have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
    have h2 : (n : ℝ) * n * ‖ξ - η‖ ≤ n / 2 := by
      calc (n : ℝ) * n * ‖ξ - η‖ ≤ n * n * (1 / (2 * n)) :=
            mul_le_mul_of_nonneg_left hclose (by positivity)
        _ = n / 2 := by field_simp
    have h3 := norm_sub_norm_le ((n : ℂ) * η ^ (n - 1)) S
    rw [h1, norm_sub_rev] at h3
    linarith
  rw [hfac, norm_mul]
  exact mul_le_mul_of_nonneg_right hnS (norm_nonneg _)

lemma iterate_pow_apply (n k : ℕ) (x : ℂ) : (fun ξ : ℂ => ξ ^ n)^[k] x = x ^ (n ^ k) := by
  induction k with
  | zero => simp
  | succ k ih => rw [iterate_succ_apply', ih, ← pow_mul, pow_succ]

/-- **Finiteness.** A compact subset of the unit circle, invariant under `ξ ↦ ξ ^ n` (`n ≥ 4`),
on which this map is injective, is finite. -/
theorem finite_of_injOn_pow {n : ℕ} (hn : 4 ≤ n) {Θ : Set ℂ} (hΘ : IsCompact Θ)
    (hunit : ∀ ξ ∈ Θ, ‖ξ‖ = 1) (hmap : MapsTo (fun ξ : ℂ => ξ ^ n) Θ Θ)
    (hinj : InjOn (fun ξ : ℂ => ξ ^ n) Θ) : Θ.Finite := by
  have hn0 : 0 < n := by omega
  set δ₀ : ℝ := 1 / (2 * n) with hδ₀
  have hδ₀pos : 0 < δ₀ := by positivity
  -- separation: close images come from close points
  obtain ⟨δ₁, hδ₁, hsep⟩ : ∃ δ₁ > (0 : ℝ), ∀ x ∈ Θ, ∀ y ∈ Θ,
      ‖x ^ n - y ^ n‖ < δ₁ → ‖x - y‖ < δ₀ := by
    set P : Set (ℂ × ℂ) := (Θ ×ˢ Θ) ∩ {p | δ₀ ≤ ‖p.1 - p.2‖} with hP
    have hPc : IsCompact P := (hΘ.prod hΘ).inter_right
      (isClosed_le continuous_const (continuous_fst.sub continuous_snd).norm)
    rcases P.eq_empty_or_nonempty with hPe | hPne
    · refine ⟨1, one_pos, fun x hx y hy _ => ?_⟩
      by_contra hxy
      have hmem : (x, y) ∈ P := ⟨⟨hx, hy⟩, le_of_not_gt hxy⟩
      rw [hPe] at hmem
      exact hmem
    · have hcont : Continuous (fun q : ℂ × ℂ => ‖q.1 ^ n - q.2 ^ n‖) := by fun_prop
      obtain ⟨p, hpP, hpmin⟩ := hPc.exists_isMinOn hPne hcont.continuousOn
      refine ⟨‖p.1 ^ n - p.2 ^ n‖, ?_, fun x hx y hy hxy => ?_⟩
      · rw [gt_iff_lt, norm_pos_iff, sub_ne_zero]
        intro heq
        have h1 := hinj hpP.1.1 hpP.1.2 heq
        have h2 : δ₀ ≤ ‖p.1 - p.2‖ := hpP.2
        rw [h1, sub_self, norm_zero] at h2
        linarith
      · by_contra hge
        have hmem : (x, y) ∈ P := ⟨⟨hx, hy⟩, le_of_not_gt hge⟩
        have h1 : ‖p.1 ^ n - p.2 ^ n‖ ≤ ‖x ^ n - y ^ n‖ := isMinOn_iff.mp hpmin _ hmem
        linarith
  -- one step contracts by `2`
  have hcontr : ∀ x ∈ Θ, ∀ y ∈ Θ, ‖x ^ n - y ^ n‖ < δ₁ → ‖x - y‖ ≤ ‖x ^ n - y ^ n‖ / 2 := by
    intro x hx y hy h
    have h1 := hsep x hx y hy h
    have h2 := expand_pow hn0 (hunit x hx) (hunit y hy) h1.le
    have h4 : (2 : ℝ) ≤ n / 2 := by
      have : (4 : ℝ) ≤ n := by exact_mod_cast hn
      linarith
    have h5 : 2 * ‖x - y‖ ≤ (n : ℝ) / 2 * ‖x - y‖ :=
      mul_le_mul_of_nonneg_right h4 (norm_nonneg _)
    linarith
  have hmapk : ∀ k : ℕ, ∀ x ∈ Θ, x ^ (n ^ k) ∈ Θ := by
    intro k x hx
    rw [← iterate_pow_apply]
    exact (hmap.iterate k) hx
  -- `k` steps contract by `2 ^ k`
  have hiter : ∀ k : ℕ, ∀ x ∈ Θ, ∀ y ∈ Θ, ‖x ^ (n ^ k) - y ^ (n ^ k)‖ < δ₁ →
      ‖x - y‖ ≤ ‖x ^ (n ^ k) - y ^ (n ^ k)‖ / 2 ^ k := by
    intro k
    induction k with
    | zero => intro x _ y _ _; simp
    | succ k ih =>
      intro x hx y hy h
      have heq : ∀ w : ℂ, w ^ (n ^ (k + 1)) = (w ^ (n ^ k)) ^ n := fun w => by
        rw [pow_succ, pow_mul]
      rw [heq x, heq y] at h ⊢
      have h1 := hcontr _ (hmapk k x hx) _ (hmapk k y hy) h
      have h2 : ‖x ^ (n ^ k) - y ^ (n ^ k)‖ < δ₁ := by
        have := norm_nonneg ((x ^ n ^ k) ^ n - (y ^ n ^ k) ^ n)
        linarith
      have h3 := ih x hx y hy h2
      calc ‖x - y‖ ≤ ‖x ^ (n ^ k) - y ^ (n ^ k)‖ / 2 ^ k := h3
        _ ≤ (‖(x ^ (n ^ k)) ^ n - (y ^ (n ^ k)) ^ n‖ / 2) / 2 ^ k := by gcongr
        _ = ‖(x ^ (n ^ k)) ^ n - (y ^ (n ^ k)) ^ n‖ / 2 ^ (k + 1) := by
            rw [pow_succ]; ring
  -- a finite net and the pigeonhole principle
  obtain ⟨t, htΘ, htfin, hcover⟩ := hΘ.finite_cover_balls (e := δ₁ / 2) (by positivity)
  by_contra hinf
  obtain ⟨s, hsΘ, hscard⟩ := Set.Infinite.exists_subset_card_eq hinf (htfin.toFinset.card + 1)
  have hs2 : 1 < s.card := by
    rw [hscard]
    have : 0 < htfin.toFinset.card := by
      obtain ⟨x, hx⟩ := Set.Infinite.nonempty hinf
      obtain ⟨y, hy, -⟩ := mem_iUnion₂.mp (hcover hx)
      exact Finset.card_pos.mpr ⟨y, htfin.mem_toFinset.mpr hy⟩
    omega
  have hoff : s.offDiag.Nonempty := by
    obtain ⟨a, ha, b', hb', hab⟩ := Finset.one_lt_card.mp hs2
    exact ⟨(a, b'), Finset.mem_offDiag.mpr ⟨ha, hb', hab⟩⟩
  obtain ⟨q₀, hq₀, hq₀min⟩ := s.offDiag.exists_min_image (fun q => ‖q.1 - q.2‖) hoff
  have hdpos : 0 < ‖q₀.1 - q₀.2‖ := by
    rw [norm_pos_iff, sub_ne_zero]
    exact (Finset.mem_offDiag.mp hq₀).2.2
  obtain ⟨k, hk⟩ : ∃ k : ℕ, δ₁ / ‖q₀.1 - q₀.2‖ < 2 ^ k :=
    pow_unbounded_of_one_lt _ (by norm_num)
  have hk' : δ₁ / 2 ^ k < ‖q₀.1 - q₀.2‖ := by
    rw [div_lt_iff₀ (by positivity)]
    rw [div_lt_iff₀ hdpos] at hk
    linarith
  -- assign to each point of `s` a net point near its `k`-th image
  have hchoose : ∀ x ∈ s, ∃ y ∈ htfin.toFinset, x ^ (n ^ k) ∈ ball y (δ₁ / 2) := by
    intro x hx
    obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.mp (hcover (hmapk k x (hsΘ hx)))
    exact ⟨y, htfin.mem_toFinset.mpr hy, hxy⟩
  choose! g hg hgball using hchoose
  obtain ⟨x, hx, y, hy, hxy, hgxy⟩ :=
    Finset.exists_ne_map_eq_of_card_lt_of_maps_to (s := s) (t := htfin.toFinset)
      (by rw [hscard]; omega) (f := g) (fun x hx => hg x hx)
  have hclose : ‖x ^ (n ^ k) - y ^ (n ^ k)‖ < δ₁ := by
    have h1 := mem_ball.mp (hgball x hx)
    have h2 := mem_ball.mp (hgball y hy)
    rw [hgxy] at h1
    rw [← dist_eq_norm]
    calc dist (x ^ (n ^ k)) (y ^ (n ^ k)) ≤ dist (x ^ (n ^ k)) (g y) + dist (g y) (y ^ (n ^ k)) :=
          dist_triangle _ _ _
      _ < δ₁ / 2 + δ₁ / 2 := by rw [dist_comm (g y)]; linarith
      _ = δ₁ := by ring
  have hle := hiter k x (hsΘ hx) y (hsΘ hy) hclose
  have hmin := hq₀min (x, y) (Finset.mem_offDiag.mpr ⟨hx, hy, hxy⟩)
  simp only at hmin
  have h1 : ‖x ^ (n ^ k) - y ^ (n ^ k)‖ / 2 ^ k < δ₁ / 2 ^ k := by gcongr
  linarith

/-- On a finite set, an injective self-map has all points periodic. -/
theorem exists_pow_period {n : ℕ} {Θ : Set ℂ} (hfin : Θ.Finite)
    (hmap : MapsTo (fun ξ : ℂ => ξ ^ n) Θ Θ) (hinj : InjOn (fun ξ : ℂ => ξ ^ n) Θ) :
    ∀ ξ ∈ Θ, ∃ p : ℕ, 0 < p ∧ ξ ^ (n ^ p) = ξ := by
  intro ξ hξ
  have : Finite Θ := hfin.to_subtype
  let orb : ℕ → Θ := fun k => ⟨ξ ^ (n ^ k), by
    rw [← iterate_pow_apply]; exact (hmap.iterate k) hξ⟩
  obtain ⟨i, j, hij, hval⟩ := Finite.exists_ne_map_eq_of_infinite orb
  have hval' : ξ ^ (n ^ i) = ξ ^ (n ^ j) := congrArg Subtype.val hval
  wlog hlt : i < j generalizing i j
  · exact this j i hij.symm hval.symm hval'.symm (lt_of_le_of_ne (not_lt.mp hlt) hij.symm)
  refine ⟨j - i, by omega, ?_⟩
  have hinjI := hinj.iterate hmap i
  have hmem : ξ ^ (n ^ (j - i)) ∈ Θ := by
    rw [← iterate_pow_apply]; exact (hmap.iterate (j - i)) hξ
  apply hinjI hmem hξ
  simp only [iterate_pow_apply]
  rw [← pow_mul, ← pow_add, show j - i + i = j by omega, hval']

/-- A holomorphic map with nonzero derivative is injective near the point. -/
lemma exists_injOn_ball_of_deriv_ne_zero {F : ℂ → ℂ} (hF : Differentiable ℂ F) {p : ℂ}
    (hd : deriv F p ≠ 0) : ∃ r > (0 : ℝ), InjOn F (ball p r) := by
  have hs : HasStrictDerivAt F (deriv F p) p :=
    (hF.contDiff (n := 1)).contDiffAt.hasStrictDerivAt (hF p).hasDerivAt one_ne_zero
  have hev := hs.eventually_left_inverse hd
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.mp hev
  refine ⟨r, hr, fun x hx y hy hxy => ?_⟩
  have h1 := hball x hx
  have h2 := hball y hy
  rw [← h1, ← h2]
  exact congrArg _ hxy

/-- External angles whose rays land at `p`. -/
def anglesAt (b : OpenPartialHomeomorph ℂ ℂ) (p : ℂ) : Set ℂ :=
  {ξ | ‖ξ‖ = 1 ∧ Tendsto (fun s : ℝ => b.symm ((s : ℂ) * ξ)) (𝓝[>] 1) (𝓝 p)}

lemma tendsto_pow_nhdsGT_one (k : ℕ) (hk : k ≠ 0) :
    Tendsto (fun s : ℝ => s ^ k) (𝓝[>] (1 : ℝ)) (𝓝[>] (1 : ℝ)) := by
  apply tendsto_nhdsWithin_iff.mpr
  refine ⟨?_, ?_⟩
  · have h := ((continuous_pow k).tendsto (1 : ℝ)).mono_left (nhdsWithin_le_nhds (s := Ioi 1))
    simpa using h
  · filter_upwards [self_mem_nhdsWithin] with s hs
    exact one_lt_pow₀ (mem_Ioi.mp hs) hk

lemma norm_real_mul_unit {s : ℝ} (hs : 0 < s) {ξ : ℂ} (hξ : ‖ξ‖ = 1) : ‖(s : ℂ) * ξ‖ = s := by
  rw [norm_mul, hξ, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs]

variable {c : ℂ} {b : OpenPartialHomeomorph ℂ ℂ}

section Angles

variable {z : ℂ}
  (hinj : Function.Injective (fun n : ℕ => (Tantibar c)^[n] 0))
  (hfix : (Tantibar c)^[5] z = z)
  (hper : ∀ n : ℕ, 0 < n → n < 5 → (Tantibar c)^[n] z ≠ z)
  (hd : deriv ((Tantibar c)^[10]) z = 1)
  (hd2 : deriv (deriv ((Tantibar c)^[10])) z ≠ 0)
  (ht : Tendsto (fun n : ℕ => (Tantibar c)^[5 * n] c) atTop (𝓝 z))
include hinj hfix hper hd hd2 ht

theorem IsBoettcher.isClosed_anglesAt (hb : IsBoettcher c b) (p : ℂ) :
    IsClosed (anglesAt b p) := by
  apply isClosed_of_closure_subset
  intro ξ hξ
  have hξ1 : ‖ξ‖ = 1 := by
    have hcl : closure (anglesAt b p) ⊆ sphere (0 : ℂ) 1 :=
      closure_minimal (fun x hx => mem_sphere_zero_iff_norm.mpr hx.1) isClosed_sphere
    exact mem_sphere_zero_iff_norm.mp (hcl hξ)
  obtain ⟨q, hq⟩ := hb.exists_landing hinj hfix hper hd hd2 ht hξ1
  suffices hqp : q = p by exact ⟨hξ1, hqp ▸ hq⟩
  apply eq_of_forall_dist_le
  intro ε hε
  obtain ⟨δ, hδ, hnear⟩ := hb.symm_near_landing hinj hfix hper hd hd2 ht hξ1 hq ε hε
  obtain ⟨ξ', hξ'Θ, hξ'd⟩ := Metric.mem_closure_iff.mp hξ (δ / 2) (by positivity)
  have hev : ∀ᶠ s : ℝ in 𝓝[>] (1 : ℝ), dist (b.symm ((s : ℂ) * ξ')) q < ε := by
    filter_upwards [Ioo_mem_nhdsGT (show (1 : ℝ) < 1 + δ / 2 by linarith)] with s hs
    have hs0 : 0 < s := by linarith [hs.1]
    apply hnear
    · rw [norm_real_mul_unit hs0 hξ'Θ.1]; exact hs.1
    · have h1 : ‖(s : ℂ) * ξ' - ξ'‖ = s - 1 := by
        have : (s : ℂ) * ξ' - ξ' = ((s - 1 : ℝ) : ℂ) * ξ' := by push_cast; ring
        rw [this, norm_real_mul_unit (by linarith [hs.1]) hξ'Θ.1]
      have h2 : ‖ξ' - ξ‖ < δ / 2 := by rw [← dist_eq_norm, dist_comm]; exact hξ'd
      calc ‖(s : ℂ) * ξ' - ξ‖ ≤ ‖(s : ℂ) * ξ' - ξ'‖ + ‖ξ' - ξ‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
        _ < δ := by rw [h1]; linarith [hs.2]
  have hlim : Tendsto (fun s : ℝ => dist (b.symm ((s : ℂ) * ξ')) q) (𝓝[>] (1 : ℝ))
      (𝓝 (dist p q)) := hξ'Θ.2.dist tendsto_const_nhds
  rw [dist_comm]
  exact le_of_tendsto hlim (hev.mono fun _ h => h.le)

theorem IsBoettcher.isCompact_anglesAt (hb : IsBoettcher c b) (p : ℂ) :
    IsCompact (anglesAt b p) :=
  (isCompact_sphere (0 : ℂ) 1).of_isClosed_subset (hb.isClosed_anglesAt hinj hfix hper hd hd2 ht p)
    (fun ξ hξ => mem_sphere_zero_iff_norm.mpr hξ.1)

/-- `F` maps rays landing at a fixed point `p` to rays landing at `p`. -/
theorem IsBoettcher.pow_mem_anglesAt (hb : IsBoettcher c b) {p : ℂ}
    (hFp : (Tantibar c)^[10] p = p) {ξ : ℂ} (hξ : ξ ∈ anglesAt b p) :
    ξ ^ 1024 ∈ anglesAt b p := by
  have hξ1 : ‖ξ ^ 1024‖ = 1 := by rw [norm_pow, hξ.1, one_pow]
  obtain ⟨q, hq⟩ := hb.exists_landing hinj hfix hper hd hd2 ht hξ1
  suffices hqp : q = p by exact ⟨hξ1, hqp ▸ hq⟩
  have h1 : Tendsto (fun s : ℝ => b.symm (((s ^ 1024 : ℝ) : ℂ) * ξ ^ 1024)) (𝓝[>] (1 : ℝ))
      (𝓝 q) := hq.comp (tendsto_pow_nhdsGT_one 1024 (by norm_num))
  have h2 : Tendsto (fun s : ℝ => (Tantibar c)^[10] (b.symm ((s : ℂ) * ξ))) (𝓝[>] (1 : ℝ))
      (𝓝 p) := by
    have := ((continuous_tantibar_iterate c 10).tendsto p).comp hξ.2
    rwa [hFp] at this
  have heq : ∀ᶠ s : ℝ in 𝓝[>] (1 : ℝ), (Tantibar c)^[10] (b.symm ((s : ℂ) * ξ)) =
      b.symm (((s ^ 1024 : ℝ) : ℂ) * ξ ^ 1024) := by
    filter_upwards [self_mem_nhdsWithin] with s hs
    have hs0 : (0 : ℝ) < s := by linarith [mem_Ioi.mp hs]
    rw [hb.ten_symm (by rw [norm_real_mul_unit hs0 hξ.1]; exact hs)]
    push_cast
    rw [mul_pow]
  exact tendsto_nhds_unique (h2.congr' heq) h1 |>.symm

/-- If `F` is injective near the fixed point `p`, then `ξ ↦ ξ ^ 1024` is injective on the
angles landing at `p`. -/
theorem IsBoettcher.injOn_pow_anglesAt (hb : IsBoettcher c b) {p : ℂ}
    {r : ℝ} (hr : 0 < r) (hFinj : InjOn ((Tantibar c)^[10]) (ball p r)) :
    InjOn (fun ξ : ℂ => ξ ^ 1024) (anglesAt b p) := by
  intro ξ₁ h₁ ξ₂ h₂ heq
  simp only at heq
  have hev₁ := h₁.2.eventually_mem (ball_mem_nhds p hr)
  have hev₂ := h₂.2.eventually_mem (ball_mem_nhds p hr)
  obtain ⟨s, ⟨hs₁, hs₂⟩, hs⟩ := ((hev₁.and hev₂).and self_mem_nhdsWithin).exists
  have hs0 : (0 : ℝ) < s := by linarith [show (1 : ℝ) < s from hs]
  have hn₁ : 1 < ‖(s : ℂ) * ξ₁‖ := by rw [norm_real_mul_unit hs0 h₁.1]; exact hs
  have hn₂ : 1 < ‖(s : ℂ) * ξ₂‖ := by rw [norm_real_mul_unit hs0 h₂.1]; exact hs
  have hF : (Tantibar c)^[10] (b.symm ((s : ℂ) * ξ₁)) =
      (Tantibar c)^[10] (b.symm ((s : ℂ) * ξ₂)) := by
    rw [hb.ten_symm hn₁, hb.ten_symm hn₂, mul_pow, mul_pow, heq]
  have hsym := hFinj hs₁ hs₂ hF
  have hb₁ := hb.apply_symm hn₁
  have hb₂ := hb.apply_symm hn₂
  rw [hsym] at hb₁
  have hmul : (s : ℂ) * ξ₁ = (s : ℂ) * ξ₂ := hb₁.symm.trans hb₂
  exact mul_left_cancel₀ (by exact_mod_cast hs0.ne') hmul

/-- **The angles landing at the parabolic point are finitely many, and all periodic.** -/
theorem IsBoettcher.anglesAt_finite_periodic (hb : IsBoettcher c b)
    (hF : Differentiable ℂ ((Tantibar c)^[10])) :
    (anglesAt b z).Finite ∧ ∀ ξ ∈ anglesAt b z, ∃ q : ℕ, 0 < q ∧ ξ ^ (1024 ^ q) = ξ := by
  have hFz : (Tantibar c)^[10] z = z := by
    rw [show (10 : ℕ) = 5 + 5 from rfl, Function.iterate_add_apply, hfix, hfix]
  obtain ⟨r, hr, hFinj⟩ := exists_injOn_ball_of_deriv_ne_zero hF (by rw [hd]; exact one_ne_zero)
  have hmap : MapsTo (fun ξ : ℂ => ξ ^ 1024) (anglesAt b z) (anglesAt b z) :=
    fun ξ hξ => hb.pow_mem_anglesAt hinj hfix hper hd hd2 ht hFz hξ
  have hinjm := hb.injOn_pow_anglesAt hinj hfix hper hd hd2 ht hr hFinj
  have hfin := finite_of_injOn_pow (by norm_num) (hb.isCompact_anglesAt hinj hfix hper hd hd2 ht z)
    (fun ξ hξ => hξ.1) hmap hinjm
  exact ⟨hfin, exists_pow_period hfin hmap hinjm⟩

end Angles

end Submission.Obl.basin_graph_saturation_local_equations
