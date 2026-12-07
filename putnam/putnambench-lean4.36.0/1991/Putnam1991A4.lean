import Mathlib

open Filter Metric Topology

noncomputable section

private abbrev Putnam1991A4Plane := EuclideanSpace ℝ (Fin 2)

private def putnam_1991_a4_grid (n : ℕ) : ℕ := 2 ^ (n + 1)

private lemma putnam_1991_a4_grid_pos (n : ℕ) : 0 < putnam_1991_a4_grid n := by
  simp [putnam_1991_a4_grid]

private abbrev putnam_1991_a4_base := Bool × Bool × ℕ

private abbrev putnam_1991_a4_idx :=
  Sigma (fun a : putnam_1991_a4_base => Fin (putnam_1991_a4_grid a.2.2 + 1))

private def putnam_1991_a4_left (side : Bool) (n : ℕ) : ℝ :=
  if side then -((n : ℝ) + 1) else (n : ℝ)

private def putnam_1991_a4_coord (j : putnam_1991_a4_idx) : ℝ :=
  putnam_1991_a4_left j.1.2.1 j.1.2.2 +
    ((j.2 : ℕ) : ℝ) / (putnam_1991_a4_grid j.1.2.2 : ℝ)

private def putnam_1991_a4_rad (j : putnam_1991_a4_idx) : ℝ :=
  ((putnam_1991_a4_grid j.1.2.2 : ℝ)⁻¹)

private def putnam_1991_a4_center (j : putnam_1991_a4_idx) : Putnam1991A4Plane :=
  if j.1.1 then !₂[(0 : ℝ), putnam_1991_a4_coord j]
  else !₂[putnam_1991_a4_coord j, (0 : ℝ)]

private def putnam_1991_a4_axisPoint (axis : Bool) (t : ℝ) : Putnam1991A4Plane :=
  if axis then !₂[(0 : ℝ), t] else !₂[t, (0 : ℝ)]

private lemma putnam_1991_a4_grid_approx (n : ℕ) {u : ℝ} (hu0 : 0 ≤ u)
    (hu1 : u ≤ 1) :
    ∃ k : Fin (putnam_1991_a4_grid n + 1),
      |u - ((k : ℕ) : ℝ) / (putnam_1991_a4_grid n : ℝ)| ≤
        ((putnam_1991_a4_grid n : ℝ)⁻¹) := by
  let N : ℕ := putnam_1991_a4_grid n
  have hNpos_nat : 0 < N := putnam_1991_a4_grid_pos n
  have hNpos : 0 < (N : ℝ) := by exact_mod_cast hNpos_nat
  let kNat : ℕ := Nat.floor (u * (N : ℝ))
  have huN_nonneg : 0 ≤ u * (N : ℝ) := mul_nonneg hu0 hNpos.le
  have hk_le_N : kNat ≤ N := by
    exact Nat.floor_le_of_le (by nlinarith)
  let k : Fin (putnam_1991_a4_grid n + 1) :=
    ⟨kNat, by simpa [N] using Nat.lt_succ_of_le hk_le_N⟩
  refine ⟨k, ?_⟩
  have hk_floor_le : (kNat : ℝ) ≤ u * (N : ℝ) := Nat.floor_le huN_nonneg
  have hk_floor_lt : u * (N : ℝ) < (kNat : ℝ) + 1 :=
    Nat.lt_floor_add_one (u * (N : ℝ))
  have hlow : ((kNat : ℝ) / (N : ℝ)) ≤ u := by
    rw [div_le_iff₀ hNpos]
    simpa [mul_comm] using hk_floor_le
  have hhigh : u - ((kNat : ℝ) / (N : ℝ)) ≤ ((N : ℝ)⁻¹) := by
    have hle : u * (N : ℝ) - (kNat : ℝ) ≤ 1 := by linarith
    have hNne : (N : ℝ) ≠ 0 := ne_of_gt hNpos
    rw [inv_eq_one_div]
    rw [le_div_iff₀ hNpos]
    field_simp [hNne]
    nlinarith
  have hlow' : -((N : ℝ)⁻¹) ≤ u - ((kNat : ℝ) / (N : ℝ)) := by
    rw [inv_eq_one_div]
    have : 0 ≤ u - ((kNat : ℝ) / (N : ℝ)) := sub_nonneg.mpr hlow
    have hnonneg : 0 ≤ (1 : ℝ) / (N : ℝ) := div_nonneg zero_le_one hNpos.le
    linarith
  simpa [k, N] using abs_le.mpr ⟨hlow', hhigh⟩

private lemma putnam_1991_a4_axis_cover (t : ℝ) :
    ∃ (side : Bool) (n : ℕ), ∃ k : Fin (putnam_1991_a4_grid n + 1),
      |t - (putnam_1991_a4_left side n +
          ((k : ℕ) : ℝ) / (putnam_1991_a4_grid n : ℝ))| ≤
        ((putnam_1991_a4_grid n : ℝ)⁻¹) := by
  by_cases ht : 0 ≤ t
  · let n : ℕ := Nat.floor t
    have hnle : (n : ℝ) ≤ t := by exact Nat.floor_le ht
    have hlt : t < (n : ℝ) + 1 := by simpa [n] using Nat.lt_floor_add_one t
    let u : ℝ := t - (n : ℝ)
    have hu0 : 0 ≤ u := by dsimp [u]; linarith
    have hu1 : u ≤ 1 := by dsimp [u]; linarith
    obtain ⟨k, hk⟩ := putnam_1991_a4_grid_approx n hu0 hu1
    refine ⟨false, n, k, ?_⟩
    dsimp [putnam_1991_a4_left, u] at hk ⊢
    convert hk using 1
    ring_nf
  · have htlt : t < 0 := lt_of_not_ge ht
    let u : ℝ := -t
    have hu0full : 0 ≤ u := by dsimp [u]; linarith
    let n : ℕ := Nat.floor u
    have hnle : (n : ℝ) ≤ u := by exact Nat.floor_le hu0full
    have hlt : u < (n : ℝ) + 1 := by simpa [n] using Nat.lt_floor_add_one u
    let v : ℝ := t + ((n : ℝ) + 1)
    have hv0 : 0 ≤ v := by dsimp [v, u] at *; linarith
    have hv1 : v ≤ 1 := by dsimp [v, u] at *; linarith
    obtain ⟨k, hk⟩ := putnam_1991_a4_grid_approx n hv0 hv1
    refine ⟨true, n, k, ?_⟩
    dsimp [putnam_1991_a4_left, v] at hk ⊢
    simp
    convert hk using 1
    ring_nf

private lemma putnam_1991_a4_axisPoint_mem_closedBall
    (axis side : Bool) (n : ℕ) (k : Fin (putnam_1991_a4_grid n + 1)) (t : ℝ)
    (h : |t - (putnam_1991_a4_left side n +
        ((k : ℕ) : ℝ) / (putnam_1991_a4_grid n : ℝ))| ≤
      ((putnam_1991_a4_grid n : ℝ)⁻¹)) :
    putnam_1991_a4_axisPoint axis t ∈
      closedBall (putnam_1991_a4_center (⟨(axis, side, n), k⟩ : putnam_1991_a4_idx))
        (putnam_1991_a4_rad (⟨(axis, side, n), k⟩ : putnam_1991_a4_idx)) := by
  rw [Metric.mem_closedBall]
  by_cases ha : axis <;>
    simp [putnam_1991_a4_axisPoint, putnam_1991_a4_center, putnam_1991_a4_coord,
      putnam_1991_a4_rad, ha, dist_eq_norm, EuclideanSpace.norm_eq, Fin.sum_univ_two,
      Real.sqrt_sq_eq_abs, h]

private lemma putnam_1991_a4_center_norm (j : putnam_1991_a4_idx) :
    ‖putnam_1991_a4_center j‖ = |putnam_1991_a4_coord j| := by
  by_cases h : j.1.1 <;>
    simp [putnam_1991_a4_center, h, EuclideanSpace.norm_eq, Fin.sum_univ_two,
      Real.sqrt_sq_eq_abs]

private lemma putnam_1991_a4_n_le_abs_coord_add_one (j : putnam_1991_a4_idx) :
    (j.1.2.2 : ℝ) ≤ |putnam_1991_a4_coord j| + 1 := by
  let n := j.1.2.2
  let N := putnam_1991_a4_grid n
  have hNpos_nat : 0 < N := putnam_1991_a4_grid_pos n
  have hNpos : 0 < (N : ℝ) := by exact_mod_cast hNpos_nat
  have hk_le : ((j.2 : ℕ) : ℝ) ≤ (N : ℝ) := by
    have : (j.2 : ℕ) < N + 1 := j.2.2
    have : (j.2 : ℕ) ≤ N := Nat.le_of_lt_succ this
    exact_mod_cast this
  have hk_div_le_one : (((j.2 : ℕ) : ℝ) / (N : ℝ)) ≤ 1 := by
    rw [div_le_iff₀ hNpos]
    simpa using hk_le
  by_cases hs : j.1.2.1
  · have hcoord_le : putnam_1991_a4_coord j ≤ -(n : ℝ) := by
      dsimp [putnam_1991_a4_coord, putnam_1991_a4_left, n, N]
      simp [hs]
      linarith
    have habs : (n : ℝ) ≤ |putnam_1991_a4_coord j| := by
      rw [le_abs]
      right
      linarith
    linarith
  · have hcoord_ge : (n : ℝ) ≤ putnam_1991_a4_coord j := by
      dsimp [putnam_1991_a4_coord, putnam_1991_a4_left, n, N]
      simp [hs]
      have hk_nonneg : 0 ≤ (((j.2 : ℕ) : ℝ) / (N : ℝ)) :=
        div_nonneg (by positivity) hNpos.le
      linarith
    have habs : (n : ℝ) ≤ |putnam_1991_a4_coord j| :=
      hcoord_ge.trans (le_abs_self _)
    linarith

private lemma putnam_1991_a4_finite_base_le (M : ℕ) :
    ({a : putnam_1991_a4_base | a.2.2 ≤ M} : Set putnam_1991_a4_base).Finite := by
  rw [show ({a : putnam_1991_a4_base | a.2.2 ≤ M} : Set putnam_1991_a4_base) =
      Set.univ ×ˢ (Set.univ ×ˢ {n : ℕ | n ≤ M}) by
    ext a
    simp]
  exact Set.finite_univ.prod (Set.finite_univ.prod (Set.finite_le_nat M))

private lemma putnam_1991_a4_finite_fiber (a : putnam_1991_a4_base) :
    ({j : putnam_1991_a4_idx | j.1 = a} : Set putnam_1991_a4_idx).Finite := by
  let f : Fin (putnam_1991_a4_grid a.2.2 + 1) → putnam_1991_a4_idx :=
    fun k => ⟨a, k⟩
  have hsub : ({j : putnam_1991_a4_idx | j.1 = a} : Set putnam_1991_a4_idx) ⊆
      Set.range f := by
    intro j hj
    cases j with
    | mk b k =>
      dsimp at hj
      subst hj
      exact ⟨k, rfl⟩
  exact (Set.finite_range f).subset hsub

private lemma putnam_1991_a4_finite_idx_n_le (M : ℕ) :
    ({j : putnam_1991_a4_idx | j.1.2.2 ≤ M} : Set putnam_1991_a4_idx).Finite := by
  have hU : (⋃ a ∈ ({a : putnam_1991_a4_base | a.2.2 ≤ M} : Set putnam_1991_a4_base),
      ({j : putnam_1991_a4_idx | j.1 = a} : Set putnam_1991_a4_idx)).Finite :=
    (putnam_1991_a4_finite_base_le M).biUnion (fun a _ => putnam_1991_a4_finite_fiber a)
  refine hU.subset ?_
  intro j hj
  simp only [Set.mem_iUnion, Set.mem_setOf_eq]
  exact ⟨j.1, hj, rfl⟩

private lemma putnam_1991_a4_finite_centers_in_closedBall (p : Putnam1991A4Plane) :
    ({j : putnam_1991_a4_idx | putnam_1991_a4_center j ∈ closedBall p 1} :
      Set putnam_1991_a4_idx).Finite := by
  let M : ℕ := Nat.ceil (‖p‖ + 2)
  refine (putnam_1991_a4_finite_idx_n_le M).subset ?_
  intro j hj
  have hdist : dist (putnam_1991_a4_center j) p ≤ 1 := by
    simpa [Metric.mem_closedBall] using hj
  have hnorm : ‖putnam_1991_a4_center j‖ ≤ ‖p‖ + 1 := by
    calc
      ‖putnam_1991_a4_center j‖ = dist (putnam_1991_a4_center j) 0 := by
        rw [dist_zero_right]
      _ ≤ dist (putnam_1991_a4_center j) p + dist p 0 := dist_triangle _ _ _
      _ ≤ 1 + ‖p‖ := add_le_add hdist (by rw [dist_zero_right])
      _ = ‖p‖ + 1 := by ring
  have hnreal : (j.1.2.2 : ℝ) ≤ ‖p‖ + 2 := by
    have hstep := putnam_1991_a4_n_le_abs_coord_add_one j
    have hc := putnam_1991_a4_center_norm j
    linarith
  have hceil : ‖p‖ + 2 ≤ (M : ℝ) := by
    exact Nat.le_ceil _
  exact_mod_cast hnreal.trans hceil

private instance putnam_1991_a4_idx_infinite : Infinite putnam_1991_a4_idx := by
  refine Infinite.of_injective
    (fun n : ℕ => (⟨(false, false, n), ⟨0, by simp⟩⟩ : putnam_1991_a4_idx)) ?_
  intro m n h
  injection h with hbase _
  simpa using congrArg (fun a : putnam_1991_a4_base => a.2.2) hbase

private noncomputable instance putnam_1991_a4_idx_denumerable :
    Denumerable putnam_1991_a4_idx :=
  Denumerable.ofEncodableOfInfinite putnam_1991_a4_idx

private noncomputable def putnam_1991_a4_enum : ℕ ≃ putnam_1991_a4_idx :=
  (Denumerable.eqv putnam_1991_a4_idx).symm

private def putnam_1991_a4_c (i : ℕ) : Putnam1991A4Plane :=
  putnam_1991_a4_center (putnam_1991_a4_enum i)

private def putnam_1991_a4_r (i : ℕ) : ℝ :=
  putnam_1991_a4_rad (putnam_1991_a4_enum i)

private lemma putnam_1991_a4_finite_nat_centers_in_closedBall (p : Putnam1991A4Plane) :
    ({i : ℕ | putnam_1991_a4_c i ∈ closedBall p 1} : Set ℕ).Finite := by
  let S : Set putnam_1991_a4_idx := {j | putnam_1991_a4_center j ∈ closedBall p 1}
  have hS : S.Finite := putnam_1991_a4_finite_centers_in_closedBall p
  change (putnam_1991_a4_enum ⁻¹' S).Finite
  exact hS.preimage (fun a _ b _ h => putnam_1991_a4_enum.injective h)

private lemma putnam_1991_a4_no_cluster :
    ¬ ∃ p : Putnam1991A4Plane, MapClusterPt p atTop putnam_1991_a4_c := by
  rintro ⟨p, hp⟩
  have hfreq : ∃ᶠ i in atTop, putnam_1991_a4_c i ∈ closedBall p 1 := by
    rw [mapClusterPt_iff_frequently] at hp
    exact hp (closedBall p 1) (Metric.closedBall_mem_nhds p zero_lt_one)
  have hinf : ({i : ℕ | putnam_1991_a4_c i ∈ closedBall p 1} : Set ℕ).Infinite :=
    Nat.frequently_atTop_iff_infinite.mp hfreq
  exact (putnam_1991_a4_finite_nat_centers_in_closedBall p).not_infinite hinf

private lemma putnam_1991_a4_grid_inv_eq (n : ℕ) :
    ((putnam_1991_a4_grid n : ℝ)⁻¹) = (1 / 2 : ℝ) ^ (n + 1) := by
  simp [putnam_1991_a4_grid, inv_pow]

private lemma putnam_1991_a4_summable_grid_bound :
    Summable (fun n : ℕ => (2 : ℝ) * ((putnam_1991_a4_grid n : ℝ)⁻¹)) := by
  have h := summable_geometric_of_lt_one
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
  have hgeo : Summable (fun n : ℕ => (2 : ℝ) * ((1 / 2 : ℝ) ^ (n + 1))) := by
    exact (summable_nat_add_iff 1).mpr (h.mul_left 2)
  convert hgeo using 1
  ext n
  rw [putnam_1991_a4_grid_inv_eq]

private lemma putnam_1991_a4_idx_inner_sum (a : putnam_1991_a4_base) :
    (∑' k : Fin (putnam_1991_a4_grid a.2.2 + 1),
        putnam_1991_a4_rad ⟨a, k⟩ ^ 2) =
      ((putnam_1991_a4_grid a.2.2 + 1 : ℝ) *
        ((putnam_1991_a4_grid a.2.2 : ℝ)⁻¹ ^ 2)) := by
  rw [tsum_fintype]
  simp [putnam_1991_a4_rad, Finset.sum_const, nsmul_eq_mul]

private lemma putnam_1991_a4_idx_inner_bound (a : putnam_1991_a4_base) :
    (∑' k : Fin (putnam_1991_a4_grid a.2.2 + 1),
        putnam_1991_a4_rad ⟨a, k⟩ ^ 2) ≤
      2 * ((putnam_1991_a4_grid a.2.2 : ℝ)⁻¹) := by
  rw [putnam_1991_a4_idx_inner_sum]
  have hpos_nat : 0 < putnam_1991_a4_grid a.2.2 := putnam_1991_a4_grid_pos _
  have hpos : 0 < (putnam_1991_a4_grid a.2.2 : ℝ) := by exact_mod_cast hpos_nat
  have hNne : (putnam_1991_a4_grid a.2.2 : ℝ) ≠ 0 := ne_of_gt hpos
  field_simp [hNne]
  have hge1 : (1 : ℝ) ≤ (putnam_1991_a4_grid a.2.2 : ℝ) := by exact_mod_cast hpos_nat
  nlinarith

private lemma putnam_1991_a4_summable_base_bound :
    Summable (fun a : putnam_1991_a4_base =>
      (2 : ℝ) * ((putnam_1991_a4_grid a.2.2 : ℝ)⁻¹)) := by
  rw [summable_prod_of_nonneg]
  · constructor
    · intro axis
      rw [summable_prod_of_nonneg]
      · constructor
        · intro side
          exact putnam_1991_a4_summable_grid_bound
        · exact (hasSum_fintype _).summable
      · intro x
        positivity
    · exact (hasSum_fintype _).summable
  · intro x
    positivity

private lemma putnam_1991_a4_summable_idx :
    Summable (fun j : putnam_1991_a4_idx => putnam_1991_a4_rad j ^ 2) := by
  rw [summable_sigma_of_nonneg]
  · constructor
    · intro a
      exact (hasSum_fintype _).summable
    · exact Summable.of_norm_bounded putnam_1991_a4_summable_base_bound (fun a => by
        rw [Real.norm_eq_abs]
        rw [abs_of_nonneg]
        · exact putnam_1991_a4_idx_inner_bound a
        · exact tsum_nonneg fun k => sq_nonneg _)
  · intro j
    exact sq_nonneg _

private lemma putnam_1991_a4_summable_r :
    Summable (fun i : ℕ => putnam_1991_a4_r i ^ 2) := by
  change Summable ((fun j : putnam_1991_a4_idx => putnam_1991_a4_rad j ^ 2) ∘
    putnam_1991_a4_enum)
  exact putnam_1991_a4_enum.summable_iff.mpr putnam_1991_a4_summable_idx

private lemma putnam_1991_a4_line_nonempty (L : AffineSubspace ℝ Putnam1991A4Plane)
    (h : Module.finrank ℝ L.direction = 1) : (L : Set Putnam1991A4Plane).Nonempty := by
  by_contra hempty
  have hdir : L.direction = ⊥ := by
    rw [AffineSubspace.direction_eq_vectorSpan]
    have : (L : Set Putnam1991A4Plane) = ∅ := Set.not_nonempty_iff_eq_empty.mp hempty
    simp [this]
  have hzero : Module.finrank ℝ L.direction = 0 := by simp [hdir]
  omega

private lemma putnam_1991_a4_line_meets_axes (L : AffineSubspace ℝ Putnam1991A4Plane)
    (h : Module.finrank ℝ L.direction = 1) :
    (∃ t : ℝ, (!₂[t, (0 : ℝ)] : Putnam1991A4Plane) ∈ L) ∨
      (∃ t : ℝ, (!₂[(0 : ℝ), t] : Putnam1991A4Plane) ∈ L) := by
  rcases putnam_1991_a4_line_nonempty L h with ⟨p, hp⟩
  have hpos : 0 < Module.finrank ℝ L.direction := by rw [h]; norm_num
  obtain ⟨v0, hv0_ne⟩ :=
    (Module.finrank_pos_iff_exists_ne_zero (R := ℝ) (M := L.direction)).mp hpos
  let v : Putnam1991A4Plane := v0
  have hv_mem : v ∈ L.direction := v0.property
  have hv_ne : v ≠ 0 := by
    intro hv
    apply hv0_ne
    ext i
    exact congr_fun (congr_arg WithLp.ofLp hv) i
  by_cases hx : v 0 = 0
  · have hy : v 1 ≠ 0 := by
      intro hy
      apply hv_ne
      ext i
      fin_cases i
      · exact hx
      · exact hy
    let q : Putnam1991A4Plane := (-(p 1) / (v 1)) • v +ᵥ p
    have hqmem : q ∈ L :=
      AffineSubspace.vadd_mem_of_mem_direction (L.direction.smul_mem _ hv_mem) hp
    have hq1 : q 1 = 0 := by
      change (-(p 1) / (v 1)) * v 1 + p 1 = 0
      field_simp [hy]
      ring
    left
    refine ⟨q 0, ?_⟩
    convert hqmem using 1
    ext i
    fin_cases i <;> simp [hq1]
  · let q : Putnam1991A4Plane := (-(p 0) / (v 0)) • v +ᵥ p
    have hqmem : q ∈ L :=
      AffineSubspace.vadd_mem_of_mem_direction (L.direction.smul_mem _ hv_mem) hp
    have hq0 : q 0 = 0 := by
      change (-(p 0) / (v 0)) * v 0 + p 0 = 0
      field_simp [hx]
      ring
    right
    refine ⟨q 1, ?_⟩
    convert hqmem using 1
    ext i
    fin_cases i <;> simp [hq0]

private lemma putnam_1991_a4_hits_line (L : AffineSubspace ℝ Putnam1991A4Plane)
    (h : Module.finrank ℝ L.direction = 1) :
    ∃ i, (↑L ∩ closedBall (putnam_1991_a4_c i) (putnam_1991_a4_r i)).Nonempty := by
  rcases putnam_1991_a4_line_meets_axes L h with ⟨t, htL⟩ | ⟨t, htL⟩
  · obtain ⟨side, n, k, hk⟩ := putnam_1991_a4_axis_cover t
    let j : putnam_1991_a4_idx := ⟨(false, side, n), k⟩
    let i : ℕ := putnam_1991_a4_enum.symm j
    refine ⟨i, ?_⟩
    refine ⟨(!₂[t, (0 : ℝ)] : Putnam1991A4Plane), htL, ?_⟩
    have hball := putnam_1991_a4_axisPoint_mem_closedBall false side n k t hk
    simpa [putnam_1991_a4_axisPoint, putnam_1991_a4_c, putnam_1991_a4_r, i, j] using hball
  · obtain ⟨side, n, k, hk⟩ := putnam_1991_a4_axis_cover t
    let j : putnam_1991_a4_idx := ⟨(true, side, n), k⟩
    let i : ℕ := putnam_1991_a4_enum.symm j
    refine ⟨i, ?_⟩
    refine ⟨(!₂[(0 : ℝ), t] : Putnam1991A4Plane), htL, ?_⟩
    have hball := putnam_1991_a4_axisPoint_mem_closedBall true side n k t hk
    simpa [putnam_1991_a4_axisPoint, putnam_1991_a4_c, putnam_1991_a4_r, i, j] using hball

abbrev putnam_1991_a4_solution : Prop := True
-- True
/--
Does there exist an infinite sequence of closed discs $D_1,D_2,D_3,\dots$ in the plane, with centers $c_1,c_2,c_3,\dots$, respectively, such that
\begin{enumerate}
\item the $c_i$ have no limit point in the finite plane,
\item the sum of the areas of the $D_i$ is finite, and
\item every line in the plane intersects at least one of the $D_i$?
\end{enumerate}
-/
theorem putnam_1991_a4 :
    (∃ (c : ℕ → EuclideanSpace ℝ (Fin 2)) (r : ℕ → ℝ),
      (¬ ∃ p, MapClusterPt p atTop c) ∧
      (Summable <| fun i ↦ r i ^ 2) ∧
      (∀ L : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2)),
        Module.finrank ℝ L.direction = 1 → ∃ i, (↑L ∩ closedBall (c i) (r i)).Nonempty)) ↔
    putnam_1991_a4_solution :=
by
  constructor
  · intro _
    trivial
  · intro _
    refine ⟨putnam_1991_a4_c, putnam_1991_a4_r, putnam_1991_a4_no_cluster,
      putnam_1991_a4_summable_r, ?_⟩
    intro L hL
    exact putnam_1991_a4_hits_line L hL
