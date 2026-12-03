-- Packaged from this workspace: origin/x0093-affine_lib, commit 24b3c6c64b85, Submission/Lib/BR3AffineFurstenberg/NormalChart.lean.
-- Adapted from this tree, o005 branches x0093/x0114.
import Submission.Lib.BR3Incidence

/-! Elementary chart geometry for transferring unit-normal bush estimates to
bounded slope/intercept coordinates. All proofs in this file were written for
this tree. -/

namespace Submission.Lib.BR3AffineGain.Affine.NormalChart

open Submission.Lib.BR3Incidence

noncomputable def rawNormal (a : ℝ) : Plane := !₂[-a, 1]

noncomputable def normal (a : ℝ) : Plane := ‖rawNormal a‖⁻¹ • rawNormal a

@[local simp] theorem rawNormal_zero (a : ℝ) : rawNormal a 0 = -a := by
  simp [rawNormal]

@[local simp] theorem rawNormal_one (a : ℝ) : rawNormal a 1 = 1 := by
  simp [rawNormal]

theorem rawNormal_norm_ge_one (a : ℝ) : 1 ≤ ‖rawNormal a‖ := by
  simpa using PiLp.norm_apply_le (rawNormal a) (1 : Fin 2)

theorem rawNormal_ne_zero (a : ℝ) : rawNormal a ≠ 0 := by
  intro h
  have := rawNormal_norm_ge_one a
  norm_num [h] at this

theorem rawNormal_norm_le {a : ℝ} (ha : |a| ≤ 1) : ‖rawNormal a‖ ≤ 2 := by
  have h := plane_dist_le (rawNormal a) 0
  simp only [dist_zero_right, rawNormal_zero, rawNormal_one, PiLp.zero_apply,
    sub_zero, abs_neg, abs_one] at h
  linarith

@[local simp] theorem norm_normal (a : ℝ) : ‖normal a‖ = 1 :=
  norm_smul_inv_norm (rawNormal_ne_zero a)

@[local simp] theorem normal_zero (a : ℝ) : normal a 0 = -a / ‖rawNormal a‖ := by
  simp [normal, div_eq_mul_inv, mul_comm]

@[local simp] theorem normal_one (a : ℝ) : normal a 1 = 1 / ‖rawNormal a‖ := by
  simp [normal, one_div]

theorem normal_one_pos (a : ℝ) : 0 < normal a 1 := by
  rw [normal_one]
  exact div_pos zero_lt_one (lt_of_lt_of_le zero_lt_one (rawNormal_norm_ge_one a))

theorem normal_one_ge_half {a : ℝ} (ha : |a| ≤ 1) : 1 / 2 ≤ normal a 1 := by
  rw [normal_one]
  exact one_div_le_one_div_of_le
    (lt_of_lt_of_le zero_lt_one (rawNormal_norm_ge_one a)) (rawNormal_norm_le ha)

theorem coord_sub_le_dist (x y : Plane) (i : Fin 2) : |x i - y i| ≤ dist x y := by
  simpa [dist_eq_norm] using PiLp.norm_apply_le (x - y) i

theorem rawNormal_dist (a b : ℝ) : dist (rawNormal a) (rawNormal b) = |a - b| := by
  have h := plane_dist_sq (rawNormal a) (rawNormal b)
  simp only [rawNormal_zero, rawNormal_one, sub_self, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, add_zero] at h
  have hsq : dist (rawNormal a) (rawNormal b) ^ 2 = |a - b| ^ 2 := by
    rw [sq_abs]
    nlinarith [h]
  nlinarith [dist_nonneg (x := rawNormal a) (y := rawNormal b), abs_nonneg (a - b)]

/-- The vertical affine residual is the normal offset times the chart factor. -/
theorem inner_normal (x : Plane) (a : ℝ) :
    inner ℝ x (normal a) = (x 1 - a * x 0) / ‖rawNormal a‖ := by
  simp only [PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply, conj_trivial,
    normal_zero, normal_one]
  ring

/-- Slopes can be recovered continuously on this fixed unit-normal chart. -/
theorem slope_identity (a : ℝ) : -normal a 0 = a * normal a 1 := by
  simp [div_eq_mul_inv]

theorem slope_sub_bound {a b : ℝ} (ha : |a| ≤ 1) (hb : |b| ≤ 1) :
    |a - b| ≤ 4 * dist (normal a) (normal b) := by
  have ha1 := normal_one_ge_half ha
  have hb0 : |b| ≤ 1 := hb
  have heq : (a - b) * normal a 1 =
      -(normal a 0 - normal b 0) - b * (normal a 1 - normal b 1) := by
    have h₁ := slope_identity a
    have h₂ := slope_identity b
    nlinarith
  have hbound : |a - b| * normal a 1 ≤
      |normal a 0 - normal b 0| + |normal a 1 - normal b 1| := by
    calc
      _ = |(a - b) * normal a 1| := by
        rw [abs_mul, abs_of_pos (normal_one_pos a)]
      _ = |-(normal a 0 - normal b 0) - b * (normal a 1 - normal b 1)| := by rw [heq]
      _ ≤ |normal a 0 - normal b 0| + |b| * |normal a 1 - normal b 1| := by
        simpa only [abs_neg, abs_mul] using
          abs_sub (-(normal a 0 - normal b 0)) (b * (normal a 1 - normal b 1))
      _ ≤ |normal a 0 - normal b 0| + |normal a 1 - normal b 1| :=
        add_le_add le_rfl (mul_le_of_le_one_left (abs_nonneg _) hb)
  have h₀ := coord_sub_le_dist (normal a) (normal b) 0
  have h₁ := coord_sub_le_dist (normal a) (normal b) 1
  nlinarith [mul_le_mul_of_nonneg_left ha1 (abs_nonneg (a - b))]

/-- Normalizing the slope vector changes distances by a fixed factor. -/
theorem normal_dist_le (a b : ℝ) :
    dist (normal a) (normal b) ≤ 2 * |a - b| := by
  have ha : 0 < ‖rawNormal a‖ := lt_of_lt_of_le zero_lt_one (rawNormal_norm_ge_one a)
  have hb : 0 < ‖rawNormal b‖ := lt_of_lt_of_le zero_lt_one (rawNormal_norm_ge_one b)
  have hinv : |‖rawNormal a‖⁻¹ - ‖rawNormal b‖⁻¹| * ‖rawNormal b‖ =
      |‖rawNormal b‖ - ‖rawNormal a‖| / ‖rawNormal a‖ := by
    rw [inv_sub_inv' ha.ne' hb.ne', abs_mul, abs_mul,
      abs_of_pos (inv_pos.mpr ha), abs_of_pos (inv_pos.mpr hb)]
    field_simp
  have hnorm : |‖rawNormal b‖ - ‖rawNormal a‖| ≤ |a - b| := by
    simpa only [← dist_eq_norm, rawNormal_dist, abs_sub_comm] using
      abs_norm_sub_norm_le (rawNormal b) (rawNormal a)
  calc
    dist (normal a) (normal b) =
        ‖‖rawNormal a‖⁻¹ • (rawNormal a - rawNormal b) +
          (‖rawNormal a‖⁻¹ - ‖rawNormal b‖⁻¹) • rawNormal b‖ := by
      rw [dist_eq_norm]
      congr 1
      simp only [normal, smul_sub, sub_smul]
      abel
    _ ≤ ‖‖rawNormal a‖⁻¹ • (rawNormal a - rawNormal b)‖ +
          ‖(‖rawNormal a‖⁻¹ - ‖rawNormal b‖⁻¹) • rawNormal b‖ := norm_add_le _ _
    _ = (|a - b| + |‖rawNormal b‖ - ‖rawNormal a‖|) / ‖rawNormal a‖ := by
      rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr ha), hinv, ← dist_eq_norm, rawNormal_dist]
      ring
    _ ≤ 2 * |a - b| := by
      apply (div_le_iff₀ ha).mpr
      nlinarith [mul_le_mul_of_nonneg_left (rawNormal_norm_ge_one a) (abs_nonneg (a - b))]

/-- The normals stay in a single fixed semicircle, away from its endpoints. -/
theorem normal_dist_neg_ge_one {a b : ℝ} (ha : |a| ≤ 1) (hb : |b| ≤ 1) :
    1 ≤ dist (normal a) (-normal b) := by
  have h := coord_sub_le_dist (normal a) (-normal b) 1
  have ha1 := normal_one_ge_half ha
  have hb1 := normal_one_ge_half hb
  have hpos : 0 ≤ normal a 1 + normal b 1 := by linarith
  simpa only [PiLp.neg_apply, sub_neg_eq_add, abs_of_nonneg hpos] using
    (show 1 ≤ |normal a 1 - (-normal b) 1| from by
      simp only [PiLp.neg_apply, sub_neg_eq_add, abs_of_nonneg hpos]
      linarith) |>.trans h

/-- Incidences to the same affine line give close normal offsets. -/
theorem common_line_offset {ρ : ℝ} {x y l : Plane}
    (hx : |residual x l| ≤ ρ) (hy : |residual y l| ≤ ρ) :
    |inner ℝ (x - y) (normal (l 0))| ≤ 2 * ρ := by
  rw [inner_normal, abs_div, abs_of_pos
    (lt_of_lt_of_le zero_lt_one (rawNormal_norm_ge_one (l 0)))]
  apply (div_le_iff₀ (lt_of_lt_of_le zero_lt_one (rawNormal_norm_ge_one (l 0)))).mpr
  have h := residual_diff_bound hx hy
  have hρ : 0 ≤ ρ := (abs_nonneg _).trans hx
  change |(x 1 - y 1) - l 0 * (x 0 - y 0)| ≤ _
  nlinarith [mul_le_mul_of_nonneg_left (rawNormal_norm_ge_one (l 0)) hρ]

/-- A separated normal line family injects into the original affine lines
whenever the normal separation scale is larger than twice the incidence error. -/
theorem line_assignment_injective {ρ r : ℝ} (hr : 2 * ρ < r)
    {J : Finset (Plane × Plane)} (L : Plane × Plane → Plane)
    (hdir : ∀ q ∈ J, q.2 = normal (L q 0))
    (hinc : ∀ q ∈ J, |residual q.1 (L q)| ≤ ρ)
    (hsep : ∀ q ∈ J, ∀ q' ∈ J, q ≠ q' →
      (r ≤ dist q.2 q'.2 ∧ r ≤ dist q.2 (-q'.2)) ∨
        r ≤ |inner ℝ (q.1 - q'.1) q.2|) :
    Set.InjOn L (J : Set (Plane × Plane)) := by
  intro q hq q' hq' heq
  by_contra hne
  have hρ : 0 ≤ ρ := (abs_nonneg _).trans (hinc q hq)
  obtain h | h := hsep q hq q' hq' hne
  · have hsame : q.2 = q'.2 := by rw [hdir q hq, hdir q' hq', heq]
    rw [hsame, dist_self] at h
    linarith [h.1]
  · have hbound := common_line_offset (hinc q hq) (by simpa only [heq] using hinc q' hq')
    rw [← hdir q hq] at hbound
    linarith

/-- In particular, separated bush lines give a lower bound on the affine union. -/
theorem card_le_line_union {ρ r : ℝ} (hr : 2 * ρ < r)
    {J : Finset (Plane × Plane)} {U : Finset Plane} (L : Plane × Plane → Plane)
    (hL : ∀ q ∈ J, L q ∈ U)
    (hdir : ∀ q ∈ J, q.2 = normal (L q 0))
    (hinc : ∀ q ∈ J, |residual q.1 (L q)| ≤ ρ)
    (hsep : ∀ q ∈ J, ∀ q' ∈ J, q ≠ q' →
      (r ≤ dist q.2 q'.2 ∧ r ≤ dist q.2 (-q'.2)) ∨
        r ≤ |inner ℝ (q.1 - q'.1) q.2|) :
    J.card ≤ U.card := by
  classical
  have hinj := line_assignment_injective hr L hdir hinc hsep
  calc
    J.card = (J.image L).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ U.card := Finset.card_le_card (Finset.image_subset_iff.mpr hL)

/-- Finite greedy thinning in the image of any map. The chosen original
objects have separated images, and every image is close to a chosen one. -/
theorem exists_separated_image_net {X Y : Type*} [PseudoMetricSpace Y]
    (T : Finset X) (f : X → Y) {r : ℝ} (hr : 0 < r) :
    ∃ U : Finset X, U ⊆ T ∧
      (∀ u ∈ U, ∀ v ∈ U, u ≠ v → r ≤ dist (f u) (f v)) ∧
      ∀ l ∈ T, ∃ u ∈ U, dist (f l) (f u) < r := by
  classical
  induction T using Finset.induction_on with
  | empty => exact ⟨∅, by simp⟩
  | @insert a T ha ih =>
    obtain ⟨U, hUT, hsep, hnet⟩ := ih
    by_cases hclose : ∃ u ∈ U, dist (f a) (f u) < r
    · refine ⟨U, hUT.trans (Finset.subset_insert _ _), hsep, ?_⟩
      intro l hl
      rcases Finset.mem_insert.mp hl with rfl | hl
      · exact hclose
      · exact hnet l hl
    · refine ⟨insert a U, Finset.insert_subset_insert _ hUT, ?_, ?_⟩
      · intro u hu v hv huv
        rcases Finset.mem_insert.mp hu with hua | hu
        · subst u
          rcases Finset.mem_insert.mp hv with hva | hv
          · exact (huv hva.symm).elim
          · exact le_of_not_gt fun hlt => hclose ⟨v, hv, hlt⟩
        · rcases Finset.mem_insert.mp hv with hva | hv
          · subst v
            rw [dist_comm]
            exact le_of_not_gt fun hlt => hclose ⟨u, hu, hlt⟩
          · exact hsep u hu v hv huv
      · intro l hl
        rcases Finset.mem_insert.mp hl with hla | hl
        · subst l
          exact ⟨a, Finset.mem_insert_self _ _, by simpa using hr⟩
        · obtain ⟨u, hu, hdist⟩ := hnet l hl
          exact ⟨u, Finset.mem_insert_of_mem hu, hdist⟩

/-- Normal coordinates control the original parameter distance within a bush. -/
theorem incident_line_dist_le {ρ t : ℝ} {x l l' : Plane}
    (hx : |x 0| ≤ 1) (hl : |l 0| ≤ 1) (hl' : |l' 0| ≤ 1)
    (hinc : |residual x l| ≤ ρ) (hinc' : |residual x l'| ≤ ρ)
    (hd : dist (normal (l 0)) (normal (l' 0)) ≤ t) :
    dist l l' ≤ 8 * t + 2 * ρ := by
  have ha := slope_sub_bound hl hl'
  have hb := incident_intercept_bound hx hinc hinc'
  have h := plane_dist_le l l'
  linarith

/-- A normal net covers the whole affine bush by parameter balls. -/
theorem normal_net_cover {ρ r : ℝ} {T U : Finset Plane} {x : Plane}
    (hx : |x 0| ≤ 1) (hUT : U ⊆ T)
    (hb : ∀ l ∈ T, |l 0| ≤ 1)
    (hinc : ∀ l ∈ T, |residual x l| ≤ ρ)
    (hnet : ∀ l ∈ T, ∃ u ∈ U, dist (normal (l 0)) (normal (u 0)) < r) :
    T ⊆ U.biUnion (fun u => T.filter (fun l => dist l u ≤ 8 * r + 2 * ρ)) := by
  classical
  intro l hl
  obtain ⟨u, hu, hdist⟩ := hnet l hl
  refine Finset.mem_biUnion.mpr ⟨u, hu, Finset.mem_filter.mpr ⟨hl, ?_⟩⟩
  exact incident_line_dist_le hx (hb l hl) (hb u (hUT hu))
    (hinc l hl) (hinc u (hUT hu)) hdist.le

/-- A nonconcentrated bush contains a normal net of the expected size. -/
theorem normal_net_card_lower {ρ r s C : ℝ} {T U : Finset Plane} {x : Plane}
    (hρ : 0 < ρ) (hr : ρ ≤ r) (hC : 1 ≤ C) (hs : 0 ≤ s)
    (hT : T.Nonempty) (hx : |x 0| ≤ 1) (hUT : U ⊆ T)
    (hb : ∀ l ∈ T, |l 0| ≤ 1)
    (hinc : ∀ l ∈ T, |residual x l| ≤ ρ)
    (hNC : Nonconcentrated ρ s C T)
    (hnet : ∀ l ∈ T, ∃ u ∈ U, dist (normal (l 0)) (normal (u 0)) < r) :
    (C * (8 * r + 2 * ρ) ^ s)⁻¹ ≤ (U.card : ℝ) := by
  classical
  have hR : ρ ≤ 8 * r + 2 * ρ := by linarith
  have hc : 0 < (T.card : ℝ) := Nat.cast_pos.mpr hT.card_pos
  have hcover := normal_net_cover hx hUT hb hinc hnet
  have hcount : (T.card : ℝ) ≤ ∑ u ∈ U,
      ((T.filter (fun l => dist l u ≤ 8 * r + 2 * ρ)).card : ℝ) := by
    exact_mod_cast (Finset.card_le_card hcover).trans (Finset.card_biUnion_le)
  have hsum : (T.card : ℝ) ≤ U.card * (C * (8 * r + 2 * ρ) ^ s * T.card) := by
    calc
      (T.card : ℝ) ≤ _ := hcount
      _ ≤ ∑ u ∈ U, C * (8 * r + 2 * ρ) ^ s * T.card :=
        Finset.sum_le_sum fun u hu => hNC.count_le hC hs u _ hR
      _ = _ := by simp
  have hRpos : 0 < 8 * r + 2 * ρ := hρ.trans_le hR
  have hpos : 0 < C * (8 * r + 2 * ρ) ^ s := by
    have : 0 < C := lt_of_lt_of_le zero_lt_one hC
    positivity
  rw [← one_div]
  apply (div_le_iff₀ hpos).mpr
  nlinarith

/-- Ball counts in the normal chart follow from parameter-space ball counts.
The normal center may be any vector, including one outside this chart. -/
theorem normal_preimage_count_le {ρ s C t : ℝ} {T : Finset Plane} {x : Plane}
    (hρ : 0 < ρ) (ht : ρ ≤ t) (hC : 1 ≤ C) (hs : 0 ≤ s)
    (hx : |x 0| ≤ 1) (hb : ∀ l ∈ T, |l 0| ≤ 1)
    (hinc : ∀ l ∈ T, |residual x l| ≤ ρ)
    (hNC : Nonconcentrated ρ s C T) (z : Plane) :
    ((T.filter (fun l => dist (normal (l 0)) z ≤ t)).card : ℝ) ≤
      C * (18 * t) ^ s * T.card := by
  classical
  let F := T.filter (fun l => dist (normal (l 0)) z ≤ t)
  by_cases hF : F.Nonempty
  · obtain ⟨l₀, hl₀⟩ := hF
    obtain ⟨hl₀T, hl₀d⟩ := Finset.mem_filter.mp hl₀
    have hsub : F ⊆ T.filter (fun l => dist l l₀ ≤ 18 * t) := by
      intro l hl
      obtain ⟨hlT, hld⟩ := Finset.mem_filter.mp hl
      have hn : dist (normal (l 0)) (normal (l₀ 0)) ≤ 2 * t := by
        calc
          _ ≤ dist (normal (l 0)) z + dist z (normal (l₀ 0)) := dist_triangle _ _ _
          _ ≤ 2 * t := by rw [dist_comm z]; linarith
      have h := incident_line_dist_le hx (hb l hlT) (hb l₀ hl₀T)
        (hinc l hlT) (hinc l₀ hl₀T) hn
      exact Finset.mem_filter.mpr ⟨hlT, by linarith⟩
    exact (show (F.card : ℝ) ≤ (T.filter (fun l => dist l l₀ ≤ 18 * t)).card by
      exact_mod_cast Finset.card_le_card hsub).trans
        (hNC.count_le hC hs l₀ _ (by linarith))
  · have : F = ∅ := Finset.not_nonempty_iff_eq_empty.mp hF
    change (F.card : ℝ) ≤ _
    rw [this, Finset.card_empty, Nat.cast_zero]
    have htpos : 0 < t := hρ.trans_le ht
    positivity

/-- Directions selected from a bush have no larger ball counts than the
corresponding original parameters. -/
theorem normal_image_count_le {ρ s C t : ℝ} {T U : Finset Plane} {x : Plane}
    (hρ : 0 < ρ) (ht : ρ ≤ t) (hC : 1 ≤ C) (hs : 0 ≤ s)
    (hx : |x 0| ≤ 1) (hUT : U ⊆ T) (hb : ∀ l ∈ T, |l 0| ≤ 1)
    (hinc : ∀ l ∈ T, |residual x l| ≤ ρ)
    (hNC : Nonconcentrated ρ s C T) (z : Plane) :
    (((U.image (fun l => normal (l 0))).filter (fun e => dist e z ≤ t)).card : ℝ) ≤
      C * (18 * t) ^ s * T.card := by
  classical
  have hsub : (U.image (fun l => normal (l 0))).filter (fun e => dist e z ≤ t) ⊆
      (T.filter (fun l => dist (normal (l 0)) z ≤ t)).image (fun l => normal (l 0)) := by
    intro e he
    obtain ⟨heU, hed⟩ := Finset.mem_filter.mp he
    obtain ⟨l, hl, rfl⟩ := Finset.mem_image.mp heU
    exact Finset.mem_image.mpr ⟨l, Finset.mem_filter.mpr ⟨hUT hl, hed⟩, rfl⟩
  calc
    _ ≤ (((T.filter (fun l => dist (normal (l 0)) z ≤ t)).image
          (fun l => normal (l 0))).card : ℝ) := by
      exact_mod_cast Finset.card_le_card hsub
    _ ≤ ((T.filter (fun l => dist (normal (l 0)) z ≤ t)).card : ℝ) := by
      exact_mod_cast Finset.card_image_le
    _ ≤ _ := normal_preimage_count_le hρ ht hC hs hx hb hinc hNC z

/-- Separated images are injective on the chosen original objects. -/
theorem image_injOn_of_separated {X Y : Type*} [PseudoMetricSpace Y]
    {U : Finset X} {f : X → Y} {r : ℝ} (hr : 0 < r)
    (hsep : ∀ u ∈ U, ∀ v ∈ U, u ≠ v → r ≤ dist (f u) (f v)) :
    Set.InjOn f (U : Set X) := by
  intro u hu v hv heq
  by_contra hne
  have h := hsep u hu v hv hne
  rw [heq, dist_self] at h
  linarith

/-- A bush has a quantitatively large, separated set of unit normals with
explicit ball-count control. Each selected normal still comes from a line in
the original bush. -/
theorem exists_normal_net {ρ r s C : ℝ} {T : Finset Plane} {x : Plane}
    (hρ : 0 < ρ) (hr : ρ ≤ r) (hC : 1 ≤ C) (hs : 0 ≤ s)
    (hT : T.Nonempty) (hx : |x 0| ≤ 1)
    (hb : ∀ l ∈ T, |l 0| ≤ 1)
    (hinc : ∀ l ∈ T, |residual x l| ≤ ρ)
    (hNC : Nonconcentrated ρ s C T) :
    ∃ U : Finset Plane, U ⊆ T ∧
      (∀ l ∈ U, ∀ l' ∈ U, l ≠ l' → r ≤ dist (normal (l 0)) (normal (l' 0))) ∧
      (C * (8 * r + 2 * ρ) ^ s)⁻¹ ≤
        ((U.image (fun l => normal (l 0))).card : ℝ) ∧
      (∀ e ∈ U.image (fun l => normal (l 0)), ‖e‖ = 1) ∧
      ∀ (z : Plane) (t : ℝ), ρ ≤ t →
        (((U.image (fun l => normal (l 0))).filter (fun e => dist e z ≤ t)).card : ℝ) ≤
          C * (18 * t) ^ s * T.card := by
  classical
  have hrpos : 0 < r := hρ.trans_le hr
  obtain ⟨U, hUT, hsep, hnet⟩ :=
    exists_separated_image_net T (fun l => normal (l 0)) hrpos
  refine ⟨U, hUT, hsep, ?_, ?_, ?_⟩
  · rw [Finset.card_image_of_injOn (image_injOn_of_separated hrpos hsep)]
    exact normal_net_card_lower hρ hr hC hs hT hx hUT hb hinc hNC hnet
  · intro e he
    obtain ⟨l, hl, rfl⟩ := Finset.mem_image.mp he
    exact norm_normal _
  · intro z t ht
    exact normal_image_count_le hρ ht hC hs hx hUT hb hinc hNC z

end Submission.Lib.BR3AffineGain.Affine.NormalChart
