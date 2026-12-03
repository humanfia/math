import Submission.Lib.BR3ScalarExpansion.Part2

/-! Allowed LOT-tree reuse. Each declaration below retains the attribution
returned by `lot search --global --use`; owned namespaces have been renamed. -/

set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false

-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_nonconcentrated_dot_products.sum_rpow_neg_le_of_count, obligation o142, Submission/Obl/wz_nonconcentrated_dot_products/DiscreteEnergy.lean:29-94, lib da2150fe199f.
namespace Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products
open scoped Classical
open scoped BigOperators

/-- A finite counting Frostman bound controls every energy exponent below
one. The argument sums geometric annuli and has no logarithmic remainder. -/
theorem sum_rpow_neg_le_of_count {X : Type*} [Fintype X] (f : X → ℝ)
    {A R γ : ℝ} (hA : 0 ≤ A) (hR : 0 < R) (hγ : 0 ≤ γ) (hγ1 : γ < 1)
    (hf : ∀ x, 0 < f x ∧ f x ≤ R)
    (hcount : ∀ r : ℝ, 0 < r →
      ((Finset.univ.filter (fun x => f x ≤ r)).card : ℝ) ≤ A * r) :
    ∑ x, (f x) ^ (-γ) ≤
      (A * R * (R / 2) ^ (-γ)) / (1 - (1 / 2 : ℝ) ^ (1 - γ)) := by
  classical
  have hchoose : ∀ x : X, ∃ n : ℕ,
      R * (1 / 2 : ℝ) ^ (n + 1) < f x ∧ f x ≤ R * (1 / 2 : ℝ) ^ n := by
    intro x
    obtain ⟨n, hn, hn'⟩ := exists_nat_pow_near_of_lt_one
      (div_pos (hf x).1 hR) ((div_le_one hR).mpr (hf x).2)
      (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
    refine ⟨n, ?_, ?_⟩
    · have ht := (lt_div_iff₀ hR).mp hn
      nlinarith
    · have ht := (div_le_iff₀ hR).mp hn'
      nlinarith
  choose k hk using hchoose
  let N : Finset ℕ := Finset.univ.image k
  let W : ℝ := A * R * (R / 2) ^ (-γ)
  let q : ℝ := (1 / 2 : ℝ) ^ (1 - γ)
  have hW : 0 ≤ W := by dsimp [W]; positivity
  have hq : 0 ≤ q := Real.rpow_nonneg (by norm_num) _
  have hq1 : q < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) (by linarith)
  have hsum : ∑ x, (f x) ^ (-γ) =
      ∑ n ∈ N, ∑ x ∈ Finset.univ.filter (fun x => k x = n), (f x) ^ (-γ) := by
    symm
    exact Finset.sum_fiberwise_of_maps_to (fun x _ => Finset.mem_image.mpr ⟨x, Finset.mem_univ _, rfl⟩) _
  have hshell (n : ℕ) :
      ∑ x ∈ Finset.univ.filter (fun x => k x = n), (f x) ^ (-γ) ≤ W * q ^ n := by
    let B : Finset X := Finset.univ.filter (fun x => k x = n)
    have hBn : (B.card : ℝ) ≤ A * (R * (1 / 2 : ℝ) ^ n) := by
      have hsub : B ⊆ Finset.univ.filter (fun x => f x ≤ R * (1 / 2 : ℝ) ^ n) := by
        intro x hx
        have hkn := (Finset.mem_filter.mp hx).2
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa only [hkn] using (hk x).2⟩
      have hcard : (B.card : ℝ) ≤
          ((Finset.univ.filter (fun x => f x ≤ R * (1 / 2 : ℝ) ^ n)).card : ℝ) := by
        exact_mod_cast Finset.card_le_card hsub
      exact hcard.trans (hcount _ (by positivity))
    calc ∑ x ∈ B, (f x) ^ (-γ) ≤
          ∑ _x ∈ B, (R * (1 / 2 : ℝ) ^ (n + 1)) ^ (-γ) := by
            apply Finset.sum_le_sum
            intro x hx
            have hkn := (Finset.mem_filter.mp hx).2
            have hlow : R * (1 / 2 : ℝ) ^ (n + 1) < f x := by
              simpa only [hkn] using (hk x).1
            exact Real.rpow_le_rpow_of_nonpos (by positivity) hlow.le (neg_nonpos.mpr hγ)
      _ = (B.card : ℝ) * (R * (1 / 2 : ℝ) ^ (n + 1)) ^ (-γ) := by simp
      _ ≤ (A * (R * (1 / 2 : ℝ) ^ n)) *
          (R * (1 / 2 : ℝ) ^ (n + 1)) ^ (-γ) :=
            mul_le_mul_of_nonneg_right hBn (by positivity)
      _ = W * q ^ n := dyadic_weight_identity hR n
  have hgeom : ∑ n ∈ N, q ^ n ≤ (1 - q)⁻¹ := by
    have ht := (summable_geometric_of_lt_one hq hq1).sum_le_tsum N (fun n _ => pow_nonneg hq n)
    simpa only [tsum_geometric_of_lt_one hq hq1] using ht
  calc ∑ x, (f x) ^ (-γ) =
        ∑ n ∈ N, ∑ x ∈ Finset.univ.filter (fun x => k x = n), (f x) ^ (-γ) := hsum
    _ ≤ ∑ n ∈ N, W * q ^ n := Finset.sum_le_sum (fun n _ => hshell n)
    _ = W * ∑ n ∈ N, q ^ n := (Finset.mul_sum _ _ _).symm
    _ ≤ W * (1 - q)⁻¹ := mul_le_mul_of_nonneg_left hgeom hW
    _ = _ := by rw [div_eq_mul_inv]

end Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_nonconcentrated_dot_products.truncatedDistance_bounds, obligation o142, Submission/Obl/wz_nonconcentrated_dot_products/TruncatedEnergy.lean:13-15, lib da2150fe199f.
namespace Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products
open scoped Classical
open Set Metric
open scoped BigOperators

theorem truncatedDistance_bounds {δ : ℝ} (hδ1 : δ ≤ 1) (x y : Plane) :
    δ ≤ truncatedDistance δ x y ∧ truncatedDistance δ x y ≤ 1 :=
  ⟨le_max_left _ _, max_le hδ1 (min_le_left _ _)⟩

end Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_nonconcentrated_dot_products.ClosedFiniteFrostman.truncated_energy, obligation o142, Submission/Obl/wz_nonconcentrated_dot_products/TruncatedEnergy.lean:73-85, lib da2150fe199f.
namespace Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products
open scoped Classical
open Set Metric
open scoped BigOperators

/-- The truncated energy bound applies even to finite sets that are neither
separated nor contained in a fixed ball. -/
theorem ClosedFiniteFrostman.truncated_energy {δ C γ : ℝ} {S : Finset Plane}
    (hF : ClosedFiniteFrostman δ C S) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hC : 1 ≤ C)
    (hγ : 0 ≤ γ) (hγ1 : γ < 1) (x : Plane) :
    ∑ y : S, (truncatedDistance δ x y) ^ (-γ) ≤
      C * (S.card : ℝ) * energyConstant γ := by
  have h := sum_rpow_neg_le_of_count (fun y : S => truncatedDistance δ x y)
    (A := C * (S.card : ℝ)) (R := 1) (by positivity) (by norm_num) hγ hγ1
    (fun y => ⟨hδ.trans_le (truncatedDistance_bounds hδ1 x y).1,
      (truncatedDistance_bounds hδ1 x y).2⟩)
    (hF.truncated_count hC x)
  simpa only [mul_one, energyConstant, mul_div_assoc] using h

end Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_nonconcentrated_dot_products.perp, obligation o142, Submission/Obl/wz_nonconcentrated_dot_products/CircleGeometry.lean:7-7, lib da2150fe199f.
namespace Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products
open scoped Classical
open Set Metric

noncomputable def perp (v : Plane) : Plane := WithLp.toLp 2 ![-v 1, v 0]

end Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_nonconcentrated_dot_products.perp_norm, obligation o142, Submission/Obl/wz_nonconcentrated_dot_products/CircleGeometry.lean:12-15, lib da2150fe199f.
namespace Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products
open scoped Classical
open Set Metric

theorem perp_norm (v : Plane) : ‖perp v‖ = ‖v‖ := by
  have hs : ‖perp v‖ ^ 2 = ‖v‖ ^ 2 := by
    simp [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, perp, add_comm]
  nlinarith [norm_nonneg (perp v), norm_nonneg v]

end Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_nonconcentrated_dot_products.inner_sq_add_perp_inner_sq, obligation o142, Submission/Obl/wz_nonconcentrated_dot_products/CircleGeometry.lean:22-26, lib da2150fe199f.
namespace Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products
open scoped Classical
open Set Metric

theorem inner_sq_add_perp_inner_sq (x v : Plane) :
    (inner ℝ x v) ^ 2 + (inner ℝ x (perp v)) ^ 2 = ‖x‖ ^ 2 * ‖v‖ ^ 2 := by
  simp only [plane_inner, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  simp [perp]
  ring

end Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_nonconcentrated_dot_products.unit_close_of_inner_decomposition, obligation o142, Submission/Obl/wz_nonconcentrated_dot_products/CircleGeometry.lean:28-37, lib da2150fe199f.
namespace Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products
open scoped Classical
open Set Metric

theorem unit_close_of_inner_decomposition {x w : Plane} {t : ℝ}
    (hx : ‖x‖ = 1) (hw : ‖w‖ = 1)
    (hdecomp : t ^ 2 + (inner ℝ x w) ^ 2 = 1) (hs : 0 ≤ inner ℝ x w) :
    dist x w ≤ 2 * |t| := by
  have hs1 : inner ℝ x w ≤ 1 := by simpa [hx, hw] using real_inner_le_norm x w
  have hs2 : (inner ℝ x w) ^ 2 ≤ inner ℝ x w := by
    nlinarith [mul_nonneg hs (sub_nonneg.mpr hs1)]
  apply (sq_le_sq₀ dist_nonneg (by positivity : 0 ≤ 2 * |t|)).mp
  rw [dist_eq_norm, norm_sub_sq_real, hx, hw]
  nlinarith [sq_nonneg t, sq_abs t]

end Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_nonconcentrated_dot_products.unit_circle_near_perpendicular, obligation o142, Submission/Obl/wz_nonconcentrated_dot_products/CircleGeometry.lean:39-52, lib da2150fe199f.
namespace Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products
open scoped Classical
open Set Metric

/-- A thin strip through the origin cuts the unit circle into two small
arcs, each lying in a ball about a perpendicular unit vector. -/
theorem unit_circle_near_perpendicular {x e : Plane} (hx : ‖x‖ = 1) (he : ‖e‖ = 1) :
    dist x (perp e) ≤ 2 * |inner ℝ x e| ∨
      dist x (-perp e) ≤ 2 * |inner ℝ x e| := by
  have hp : ‖perp e‖ = 1 := (perp_norm e).trans he
  have hid : (inner ℝ x e) ^ 2 + (inner ℝ x (perp e)) ^ 2 = 1 := by
    simpa [hx, he] using inner_sq_add_perp_inner_sq x e
  by_cases hs : 0 ≤ inner ℝ x (perp e)
  · exact Or.inl (unit_close_of_inner_decomposition hx hp hid hs)
  · right
    apply unit_close_of_inner_decomposition hx (by simpa using hp)
    · simpa only [inner_neg_right, neg_sq] using hid
    · simpa only [inner_neg_right] using neg_nonneg.mpr (le_of_not_ge hs)

end Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_nonconcentrated_dot_products.unit_circle_strip_two_balls, obligation o142, Submission/Obl/wz_nonconcentrated_dot_products/CircleGeometry.lean:54-70, lib da2150fe199f.
namespace Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products
open scoped Classical
open Set Metric

/-- The same arc bound for a non-normalized nonzero normal vector. -/
theorem unit_circle_strip_two_balls {v : Plane} (hv : v ≠ 0) {s : ℝ} :
    ∃ e : Plane, ‖e‖ = 1 ∧
      ∀ x : Plane, ‖x‖ = 1 → |inner ℝ x v| ≤ s →
        dist x e ≤ 2 * s / ‖v‖ ∨ dist x (-e) ≤ 2 * s / ‖v‖ := by
  let u : Plane := ‖v‖⁻¹ • v
  have hvp : 0 < ‖v‖ := norm_pos_iff.mpr hv
  have hu : ‖u‖ = 1 := by simp [u, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hvp.le), hvp.ne']
  refine ⟨perp u, (perp_norm u).trans hu, ?_⟩
  intro x hx hs
  have hi : |inner ℝ x u| = |inner ℝ x v| / ‖v‖ := by
    simp only [u, real_inner_smul_right, abs_mul, abs_inv, abs_of_pos hvp, div_eq_mul_inv]
    ring
  have hbound : 2 * |inner ℝ x u| ≤ 2 * s / ‖v‖ := by
    rw [hi, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hs (by norm_num)) hvp.le
  exact (unit_circle_near_perpendicular hx hu).imp (fun h => h.trans hbound) (fun h => h.trans hbound)

end Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_nonconcentrated_dot_products.IndexedFrostman.circle_strip_count, obligation o142, Submission/Obl/wz_nonconcentrated_dot_products/IndexedDirections.lean:14-32, lib da2150fe199f.
namespace Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products
open scoped Classical
open Set Metric

theorem IndexedFrostman.circle_strip_count {I : Type*} [Fintype I] {f : I → Plane}
    {δ C r s : ℝ} (hF : IndexedFrostman δ C f) (hunit : ∀ i, ‖f i‖ = 1)
    {v : Plane} (hv : v ≠ 0) (hδr : δ ≤ r) (hsr : 2 * s / ‖v‖ ≤ r) :
    ((Finset.univ.filter (fun i => |inner ℝ (f i) v| ≤ s)).card : ℝ) ≤
      2 * C * r * (Fintype.card I : ℝ) := by
  classical
  obtain ⟨e, he, hballs⟩ := unit_circle_strip_two_balls (s := s) hv
  have hsub : Finset.univ.filter (fun i => |inner ℝ (f i) v| ≤ s) ⊆
      Finset.univ.filter (fun i => dist (f i) e ≤ r) ∪
      Finset.univ.filter (fun i => dist (f i) (-e) ≤ r) := by
    intro i hi
    rcases hballs (f i) (hunit i) (Finset.mem_filter.mp hi).2 with h | h
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h.trans hsr⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h.trans hsr⟩)
  have hcard : ((Finset.univ.filter (fun i => |inner ℝ (f i) v| ≤ s)).card : ℝ) ≤
      ((Finset.univ.filter (fun i => dist (f i) e ≤ r)).card : ℝ) +
      ((Finset.univ.filter (fun i => dist (f i) (-e) ≤ r)).card : ℝ) := by
    exact_mod_cast (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  nlinarith [hF e r hδr, hF (-e) r hδr]

end Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_nonconcentrated_dot_products.IndexedFrostman.direction_collision_count, obligation o142, Submission/Obl/wz_nonconcentrated_dot_products/IndexedDirections.lean:34-61, lib da2150fe199f.
namespace Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products
open scoped Classical
open Set Metric

theorem IndexedFrostman.direction_collision_count {I : Type*} [Fintype I]
    {f : I → Plane} {δ C : ℝ} (hF : IndexedFrostman δ C f)
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hC : 1 ≤ C) (hunit : ∀ i, ‖f i‖ = 1) (x y : Plane) :
    ((Finset.univ.filter (fun i => |inner ℝ (f i) (x - y)| ≤ 2 * δ)).card : ℝ) ≤
      8 * C * (δ / truncatedDistance δ x y) * (Fintype.card I : ℝ) := by
  classical
  have hbounds := truncatedDistance_bounds hδ1 x y
  have ht : 0 < truncatedDistance δ x y := hδ.trans_le hbounds.1
  by_cases hnear : ‖x - y‖ ≤ δ
  · have htrunc : truncatedDistance δ x y = δ := by
      apply max_eq_left
      exact (min_le_right 1 (dist x y)).trans (by rwa [dist_eq_norm])
    rw [htrunc, div_self hδ.ne', mul_one]
    have hc : ((Finset.univ.filter (fun i => |inner ℝ (f i) (x - y)| ≤ 2 * δ)).card : ℝ) ≤
        (Fintype.card I : ℝ) := by
      exact_mod_cast (Finset.card_filter_le Finset.univ _).trans_eq Finset.card_univ
    nlinarith [Nat.cast_nonneg (α := ℝ) (Fintype.card I)]
  · have hvp : 0 < ‖x - y‖ := hδ.trans (lt_of_not_ge hnear)
    have htnorm : truncatedDistance δ x y ≤ ‖x - y‖ := by
      apply max_le (le_of_not_ge hnear)
      simpa only [dist_eq_norm] using min_le_right 1 (dist x y)
    have hδr : δ ≤ 4 * δ / truncatedDistance δ x y := by
      apply (le_div_iff₀ ht).mpr
      nlinarith [mul_le_mul_of_nonneg_left hbounds.2 hδ.le]
    have hsr : 2 * (2 * δ) / ‖x - y‖ ≤ 4 * δ / truncatedDistance δ x y := by
      calc 2 * (2 * δ) / ‖x - y‖ = 4 * δ / ‖x - y‖ := by ring
        _ ≤ 4 * δ / truncatedDistance δ x y := div_le_div_of_nonneg_left (by positivity) ht htnorm
    exact (hF.circle_strip_count hunit (norm_pos_iff.mp hvp) hδr hsr).trans_eq (by ring)

end Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_nonconcentrated_dot_products.IndexedFrostman.direction_collision_power, obligation o142, Submission/Obl/wz_nonconcentrated_dot_products/IndexedDirections.lean:63-82, lib da2150fe199f.
namespace Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products
open scoped Classical
open Set Metric

theorem IndexedFrostman.direction_collision_power {I : Type*} [Fintype I]
    {f : I → Plane} {δ C γ : ℝ} (hF : IndexedFrostman δ C f)
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hC : 1 ≤ C) (hunit : ∀ i, ‖f i‖ = 1)
    (hγ : γ ≤ 1) (x y : Plane) :
    ((Finset.univ.filter (fun i => |inner ℝ (f i) (x - y)| ≤ 2 * δ)).card : ℝ) ≤
      8 * C * δ ^ γ * (truncatedDistance δ x y) ^ (-γ) * (Fintype.card I : ℝ) := by
  have hbounds := truncatedDistance_bounds hδ1 x y
  have ht : 0 < truncatedDistance δ x y := hδ.trans_le hbounds.1
  have hratio : δ / truncatedDistance δ x y ≤ 1 := (div_le_one ht).mpr hbounds.1
  have hpow : δ / truncatedDistance δ x y ≤ (δ / truncatedDistance δ x y) ^ γ := by
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_ge (div_pos hδ ht) hratio hγ
  have hid : (δ / truncatedDistance δ x y) ^ γ =
      δ ^ γ * (truncatedDistance δ x y) ^ (-γ) := by
    rw [Real.div_rpow hδ.le ht.le, Real.rpow_neg ht.le, div_eq_mul_inv]
  calc ((Finset.univ.filter (fun i => |inner ℝ (f i) (x - y)| ≤ 2 * δ)).card : ℝ) ≤
        8 * C * (δ / truncatedDistance δ x y) * (Fintype.card I : ℝ) :=
          hF.direction_collision_count hδ hδ1 hC hunit x y
    _ ≤ 8 * C * (δ / truncatedDistance δ x y) ^ γ * (Fintype.card I : ℝ) := by gcongr
    _ = _ := by rw [hid]; ring

end Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_nonconcentrated_dot_products.sum_indexed_projectionEnergy_le, obligation o142, Submission/Obl/wz_nonconcentrated_dot_products/IndexedMoment.lean:10-52, lib da2150fe199f.
namespace Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products
open scoped Classical
open scoped BigOperators

theorem sum_indexed_projectionEnergy_le {I : Type*} [Fintype I] {f : I → Plane}
    {δ C γ : ℝ} {F : Finset Plane}
    (hF : ClosedFiniteFrostman δ C F) (hf : IndexedFrostman δ C f)
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hC : 1 ≤ C)
    (hunit : ∀ i, ‖f i‖ = 1) (hγ : 0 ≤ γ) (hγ1 : γ < 1) :
    ∑ i, projectionEnergy F (f i) δ ≤
      8 * C ^ 2 * energyConstant γ * δ ^ γ * (Fintype.card I : ℝ) * (F.card : ℝ) ^ 2 := by
  have heq : ∑ i, projectionEnergy F (f i) δ =
      ∑ x : F, ∑ y : F,
        ((Finset.univ.filter (fun i => |inner ℝ (f i) ((x : Plane) - y)| ≤ 2 * δ)).card : ℝ) := by
    unfold projectionEnergy
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro x hx
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro y hy
    simp only [Finset.card_eq_sum_ones, Finset.sum_filter, Nat.cast_sum,
      apply_ite, Nat.cast_one, Nat.cast_zero]
  rw [heq]
  calc ∑ x : F, ∑ y : F,
        ((Finset.univ.filter (fun i => |inner ℝ (f i) ((x : Plane) - y)| ≤ 2 * δ)).card : ℝ) ≤
        ∑ x : F, ∑ y : F,
          8 * C * δ ^ γ * (truncatedDistance δ x y) ^ (-γ) * (Fintype.card I : ℝ) := by
            apply Finset.sum_le_sum
            intro x hx
            apply Finset.sum_le_sum
            intro y hy
            exact hf.direction_collision_power hδ hδ1 hC hunit hγ1.le x y
    _ = ∑ x : F, (8 * C * δ ^ γ * (Fintype.card I : ℝ)) *
        ∑ y : F, (truncatedDistance δ x y) ^ (-γ) := by
          simp only [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro x hx
          apply Finset.sum_congr rfl
          intro y hy
          ring
    _ ≤ ∑ _x : F, (8 * C * δ ^ γ * (Fintype.card I : ℝ)) *
        (C * (F.card : ℝ) * energyConstant γ) := by
          apply Finset.sum_le_sum
          intro x hx
          exact mul_le_mul_of_nonneg_left (hF.truncated_energy hδ hδ1 hC hγ hγ1 x) (by positivity)
    _ = _ := by simp; ring

end Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_nonconcentrated_dot_products.indexed_kaufman_energy_gain, obligation o142, Submission/Obl/wz_nonconcentrated_dot_products/FamilyGain.lean:63-74, lib da2150fe199f.
namespace Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products
open scoped Classical
open Set Metric
open scoped BigOperators

theorem indexed_kaufman_energy_gain {I : Type*} [Fintype I] {f : I → Plane}
    {δ C d γ : ℝ} {F : Finset Plane} (T : I → Finset Plane)
    (hF : ClosedFiniteFrostman δ C F) (hf : IndexedFrostman δ C f)
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hC : 1 ≤ C) (hd : 0 < d)
    (hunit : ∀ i, ‖f i‖ = 1) (hγ : 0 ≤ γ) (hγ1 : γ < 1)
    (hT : ∀ i, T i ⊆ F) (hne : ∃ i, (T i).Nonempty)
    (hdensity : d * (Fintype.card I : ℝ) * (F.card : ℝ) ≤ ∑ i, ((T i).card : ℝ)) :
    ∃ i, ∀ (m : ℕ) (cc : Fin m → ℝ),
      Covers δ ((fun x => inner ℝ (f i) x) '' (↑(T i) : Set Plane)) cc →
      d ^ 2 ≤ (8 * C ^ 2 * energyConstant γ * δ ^ γ) * (m : ℝ) :=
  fiber_gain_of_moment F T f hd hT hne hdensity
    (sum_indexed_projectionEnergy_le hF hf hδ hδ1 hC hunit hγ hγ1)

end Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_square_frostman_graph_projection.SP.indexed_kaufman_projection_count, obligation o223, Submission/Obl/wz_square_frostman_graph_projection/SP/IndexedKaufmanCount.lean:20-54, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Adapted from workspace o157/x0572, commit 9dec67f2c5b299a992cba3feba903e42a6e4275b.
--     Ported from session x0272 (o103 repository, branch x0272, commit 05f6197); namespace renamed to `SP`.
namespace Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP
open scoped Classical
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products
open scoped BigOperators

theorem indexed_kaufman_projection_count (ε : ℝ) (hε : 0 < ε) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ C d : ℝ, 0 < δ → δ ≤ δ₀ → 1 ≤ C → 0 < d →
      ∀ (I : Type) [Fintype I] (f : I → Plane) (F : Finset Plane) (T : I → Finset Plane),
        ClosedFiniteFrostman δ C F → IndexedFrostman δ C f →
        (∀ i, ‖f i‖ = 1) → (∀ i, T i ⊆ F) → (∃ i, (T i).Nonempty) →
        d * (Fintype.card I : ℝ) * (F.card : ℝ) ≤ ∑ i, ((T i).card : ℝ) →
        ∃ i, ∀ (m : ℕ) (cc : Fin m → ℝ),
          Covers δ ((fun x => inner ℝ (f i) x) '' (↑(T i) : Set Plane)) cc →
            d ^ 2 * δ ^ (ε - 1) ≤ C ^ 2 * (m : ℝ) := by
  let γ : ℝ := 1 - min (ε / 2) (1 / 2)
  have hγ : 0 ≤ γ := by dsimp [γ]; linarith [min_le_right (ε / 2) (1 / 2 : ℝ)]
  have hγ1 : γ < 1 := by
    dsimp [γ]
    have hp : 0 < min (ε / 2) (1 / 2 : ℝ) := by positivity
    linarith
  have hslack : 0 < ε + γ - 1 := by dsimp [γ]; linarith [min_le_left (ε / 2) (1 / 2 : ℝ)]
  obtain ⟨δ₀, hδ₀, hδ₀1, hbudget⟩ :=
    exists_monomial_bound (8 * energyConstant γ) (a := ε + γ - 1) (b := 0) hslack
  refine ⟨δ₀, hδ₀, ?_⟩
  intro δ C d hδ hsmall hC hd I _ f F T hF hf hunit hT hne hden
  obtain ⟨i, hi⟩ := indexed_kaufman_energy_gain T hF hf hδ (hsmall.trans hδ₀1) hC hd
    hunit hγ hγ1 hT hne hden
  refine ⟨i, ?_⟩
  intro m cc hcov
  have hg := hi m cc hcov
  have hb : 8 * energyConstant γ * δ ^ (ε + γ - 1) ≤ 1 := by
    simpa only [Real.rpow_zero] using hbudget δ hδ hsmall
  calc d ^ 2 * δ ^ (ε - 1) ≤
      ((8 * C ^ 2 * energyConstant γ * δ ^ γ) * (m : ℝ)) * δ ^ (ε - 1) :=
        mul_le_mul_of_nonneg_right hg (by positivity)
    _ = (C ^ 2 * (m : ℝ)) * (8 * energyConstant γ * δ ^ (ε + γ - 1)) := by
      rw [show ε + γ - 1 = γ + (ε - 1) by ring, Real.rpow_add hδ]
      ring
    _ ≤ (C ^ 2 * (m : ℝ)) * 1 := mul_le_mul_of_nonneg_left hb (by positivity)
    _ = _ := mul_one _

end Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_square_frostman_graph_projection.SP.cartesian_projection_count, obligation o223, Submission/Obl/wz_square_frostman_graph_projection/SP/CartesianProjection.lean:13-46, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Adapted from workspace o157/x0572, commit 9dec67f2c5b299a992cba3feba903e42a6e4275b.
--     Ported from session x0272 (o103 repository, branch x0272, commit 05f6197); namespace renamed to `SP`.
namespace Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP
open scoped Classical
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products
open scoped BigOperators

/-- A Cartesian product with total Frostman exponent at least one has a
large projection in every one-dimensional Frostman family of directions. -/
theorem cartesian_projection_count (ε : ℝ) (hε : 0 < ε) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ C D E σ τ : ℝ,
      0 < δ → δ ≤ δ₀ → 1 ≤ C → 1 ≤ D → 1 ≤ E → 1 ≤ σ + τ →
      ∀ (A B : Finset ℝ), A.Nonempty → B.Nonempty →
        RealFiniteFrostman δ C σ A → RealFiniteFrostman δ D τ B →
        ∀ (I : Type) [Fintype I] [Nonempty I] (f : I → Plane),
          IndexedFrostman δ E f → (∀ i, ‖f i‖ = 1) →
          ∃ i, ∀ (m : ℕ) (cc : Fin m → ℝ),
            Covers δ ((fun p : ℝ × ℝ => f i 0 * p.1 + f i 1 * p.2) ''
              (↑(A ×ˢ B) : Set (ℝ × ℝ))) cc →
            δ ^ (ε - 1) ≤ (max (C * D) E) ^ 2 * (m : ℝ) := by
  classical
  obtain ⟨δ₀, hδ₀, hcount⟩ := indexed_kaufman_projection_count ε hε
  refine ⟨δ₀, hδ₀, ?_⟩
  intro δ C D E σ τ hδ hsmall hC hD hE hs A B hA hB hAF hBF I _ _ f hf hunit
  let F := (A ×ˢ B).image cartesianPoint
  have hFp : F.Nonempty := (hA.product hB).image _
  have hFr : ClosedFiniteFrostman δ (max (C * D) E) F :=
    (cartesian_frostman hδ hC hD hs hAF hBF).mono_constant hδ.le (le_max_left _ _)
  have hf' := IndexedFrostman.mono_constant hf hδ.le (le_max_right (C * D) E)
  obtain ⟨i, hi⟩ := hcount δ (max (C * D) E) 1 hδ hsmall (hE.trans (le_max_right _ _))
    zero_lt_one I f F (fun _ => F) hFr hf' hunit (fun _ => Finset.Subset.refl _)
    ⟨Classical.arbitrary I, hFp⟩ (by simp)
  refine ⟨i, ?_⟩
  intro m cc hcov
  have hcov' : Covers δ ((fun x => inner ℝ (f i) x) '' (↑F : Set Plane)) cc := by
    rintro t ⟨x, hx, rfl⟩
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hx
    apply hcov
    refine ⟨p, hp, ?_⟩
    simp [plane_inner, cartesianPoint]
  simpa only [one_pow, one_mul] using hi m cc hcov'

end Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_nonconcentrated_dot_products.perp_inner, obligation o142, Submission/Obl/wz_nonconcentrated_dot_products/CircleGeometry.lean:17-20, lib da2150fe199f.
namespace Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products
open scoped Classical
open Set Metric

theorem perp_inner (v : Plane) : inner ℝ v (perp v) = 0 := by
  rw [plane_inner]
  simp [perp]
  ring

end Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_square_frostman_graph_projection.SP.slope_vector_norm_upper, obligation o223, Submission/Obl/wz_square_frostman_graph_projection/SP/SlopeDirections.lean:20-25, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Adapted from workspace o157/x0572, commit 9dec67f2c5b299a992cba3feba903e42a6e4275b.
--     Ported from session x0272 (o103 repository, branch x0272, commit 05f6197); namespace renamed to `SP`.
namespace Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP
open scoped Classical
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products

theorem slope_vector_norm_upper {t : ℝ} (ht : |t| ≤ 1) :
    ‖cartesianPoint (1, t)‖ ≤ 2 := by
  have hs : ‖cartesianPoint (1, t)‖ ^ 2 = 1 + t ^ 2 := by
    simp [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, cartesianPoint]
  have hsq : t ^ 2 ≤ 1 := by nlinarith [sq_abs t, abs_nonneg t]
  nlinarith [norm_nonneg (cartesianPoint (1, t))]

end Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_square_frostman_graph_projection.SP.unitSlope_norm, obligation o223, Submission/Obl/wz_square_frostman_graph_projection/SP/SlopeDirections.lean:27-29, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Adapted from workspace o157/x0572, commit 9dec67f2c5b299a992cba3feba903e42a6e4275b.
--     Ported from session x0272 (o103 repository, branch x0272, commit 05f6197); namespace renamed to `SP`.
namespace Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP
open scoped Classical
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products

theorem unitSlope_norm (t : ℝ) : ‖unitSlope t‖ = 1 := by
  have hn : 0 < ‖cartesianPoint (1, t)‖ := zero_lt_one.trans_le (slope_vector_norm t)
  simp [unitSlope, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hn.le), hn.ne']

end Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_square_frostman_graph_projection.SP.slope_dist_le, obligation o223, Submission/Obl/wz_square_frostman_graph_projection/SP/SlopeDirections.lean:37-60, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Adapted from workspace o157/x0572, commit 9dec67f2c5b299a992cba3feba903e42a6e4275b.
--     Ported from session x0272 (o103 repository, branch x0272, commit 05f6197); namespace renamed to `SP`.
namespace Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP
open scoped Classical
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products

theorem slope_dist_le {s t : ℝ} (hs : |s| ≤ 1) (ht : |t| ≤ 1) :
    dist s t ≤ 4 * dist (unitSlope s) (unitSlope t) := by
  have hsn : 0 < ‖cartesianPoint (1, s)‖ := zero_lt_one.trans_le (slope_vector_norm s)
  have htn : 0 < ‖cartesianPoint (1, t)‖ := zero_lt_one.trans_le (slope_vector_norm t)
  have hid : (‖cartesianPoint (1, s)‖ * ‖cartesianPoint (1, t)‖) *
      inner ℝ (unitSlope s) (perp (unitSlope t)) = s - t := by
    rw [plane_inner]
    simp only [perp, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, unitSlope_zero, unitSlope_one]
    field_simp
    <;> ring
  have hi : |inner ℝ (unitSlope s) (perp (unitSlope t))| ≤
      dist (unitSlope s) (unitSlope t) := by
    have heq : inner ℝ (unitSlope s) (perp (unitSlope t)) =
        inner ℝ (unitSlope s - unitSlope t) (perp (unitSlope t)) := by
      rw [inner_sub_left, perp_inner, sub_zero]
    rw [heq]
    simpa only [perp_norm, unitSlope_norm, mul_one, dist_eq_norm] using
      abs_real_inner_le_norm (unitSlope s - unitSlope t) (perp (unitSlope t))
  have hnprod : ‖cartesianPoint (1, s)‖ * ‖cartesianPoint (1, t)‖ ≤ 4 := by
    nlinarith [slope_vector_norm_upper hs, slope_vector_norm_upper ht]
  rw [Real.dist_eq, ← hid, abs_mul, abs_of_nonneg (by positivity)]
  exact (mul_le_mul_of_nonneg_left hi (by positivity)).trans
    (mul_le_mul_of_nonneg_right hnprod dist_nonneg)

end Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_square_frostman_graph_projection.SP.indexedFrostman_unitSlope, obligation o223, Submission/Obl/wz_square_frostman_graph_projection/SP/SlopeDirections.lean:67-93, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Adapted from workspace o157/x0572, commit 9dec67f2c5b299a992cba3feba903e42a6e4275b.
--     Ported from session x0272 (o103 repository, branch x0272, commit 05f6197); namespace renamed to `SP`.
namespace Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP
open scoped Classical
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products

theorem indexedFrostman_unitSlope {I : Type*} [Fintype I] {δ C : ℝ} {t : I → ℝ}
    (hδ : 0 < δ) (hC : 0 ≤ C) (ht : ∀ i, |t i| ≤ 1)
    (hf : IndexedRealFrostman δ C t) :
    IndexedFrostman δ (8 * C) (fun i => unitSlope (t i)) := by
  classical
  intro z r hr
  have hrp : 0 < r := hδ.trans_le hr
  let S := Finset.univ.filter (fun i => dist (unitSlope (t i)) z ≤ r)
  by_cases hS : S.Nonempty
  · obtain ⟨i₀, hi₀⟩ := hS
    have hsub : S ⊆ Finset.univ.filter (fun i => dist (t i) (t i₀) ≤ 8 * r) := by
      intro i hi
      have hdi := (Finset.mem_filter.mp hi).2
      have hdi₀ := (Finset.mem_filter.mp hi₀).2
      have hdist : dist (unitSlope (t i)) (unitSlope (t i₀)) ≤ 2 * r := by
        have hh := dist_triangle (unitSlope (t i)) z (unitSlope (t i₀))
        rw [dist_comm z (unitSlope (t i₀))] at hh
        linarith
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (slope_dist_le (ht i) (ht i₀)).trans (by linarith)⟩
    have hc : (S.card : ℝ) ≤
        ((Finset.univ.filter (fun i => dist (t i) (t i₀) ≤ 8 * r)).card : ℝ) := by
      exact_mod_cast Finset.card_le_card hsub
    exact (hc.trans (hf (t i₀) (8 * r) (by linarith))).trans_eq (by ring)
  · change (S.card : ℝ) ≤ _
    rw [Finset.not_nonempty_iff_eq_empty.mp hS, Finset.card_empty, Nat.cast_zero]
    positivity

end Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_square_frostman_graph_projection.SP.slope_projection_count, obligation o223, Submission/Obl/wz_square_frostman_graph_projection/SP/SlopeProjection.lean:33-50, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Adapted from workspace o157/x0572, commit 9dec67f2c5b299a992cba3feba903e42a6e4275b.
--     Ported from session x0272 (o103 repository, branch x0272, commit 05f6197); namespace renamed to `SP`.
namespace Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP
open scoped Classical
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products

theorem slope_projection_count (ε : ℝ) (hε : 0 < ε) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ C D E σ τ : ℝ,
      0 < δ → δ ≤ δ₀ → 1 ≤ C → 1 ≤ D → 1 ≤ E → 1 ≤ σ + τ →
      ∀ (A B : Finset ℝ), A.Nonempty → B.Nonempty →
        RealFiniteFrostman δ C σ A → RealFiniteFrostman δ D τ B →
        ∀ (I : Type) [Fintype I] [Nonempty I] (t : I → ℝ),
          IndexedRealFrostman δ E t → (∀ i, |t i| ≤ 1) →
          ∃ i, ∀ (m : ℕ) (cc : Fin m → ℝ),
            Covers δ ((fun p : ℝ × ℝ => p.1 + t i * p.2) ''
              (↑(A ×ˢ B) : Set (ℝ × ℝ))) cc →
            δ ^ (ε - 1) ≤ (max (C * D) (8 * E)) ^ 2 * (m : ℝ) := by
  obtain ⟨δ₀, hδ₀, hcount⟩ := cartesian_projection_count ε hε
  refine ⟨δ₀, hδ₀, ?_⟩
  intro δ C D E σ τ hδ hsmall hC hD hE hs A B hA hB hAF hBF I _ _ t ht htrange
  obtain ⟨i, hi⟩ := hcount δ C D (8 * E) σ τ hδ hsmall hC hD (by linarith) hs
    A B hA hB hAF hBF I (fun i => unitSlope (t i))
    (indexedFrostman_unitSlope hδ (by linarith) htrange ht) (fun i => unitSlope_norm (t i))
  exact ⟨i, fun m cc hcov => hi m _ (Covers.unitSlope_linear hδ.le hcov)⟩

end Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_square_frostman_graph_projection.SP.dense_slope_projection_count, obligation o223, Submission/Obl/wz_square_frostman_graph_projection/SP/DenseSlopeProjection.lean:11-33, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Adapted from workspace o157/x0572, commit 9dec67f2c5b299a992cba3feba903e42a6e4275b.
--     Ported from session x0272 (o103 repository, branch x0272, commit 05f6197); namespace renamed to `SP`.
namespace Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP
open scoped Classical
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products

/-- A sufficiently dense family of slopes contains one giving a nearly
one-dimensional projection of a Cartesian product. -/
theorem dense_slope_projection_count (ε : ℝ) (hε : 0 < ε) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ C D σ τ : ℝ,
      0 < δ → δ ≤ δ₀ → 1 ≤ C → 1 ≤ D → 1 ≤ σ + τ →
      ∀ (A B : Finset ℝ), A.Nonempty → B.Nonempty →
        RealFiniteFrostman δ C σ A → RealFiniteFrostman δ D τ B →
        ∀ T : Set ℝ,
          (∀ x ∈ Set.Icc (0 : ℝ) 1, ∃ t ∈ T, t ∈ Set.Icc (0 : ℝ) 1 ∧ dist t x ≤ δ) →
          ∃ t ∈ T, t ∈ Set.Icc (0 : ℝ) 1 ∧ ∀ (m : ℕ) (cc : Fin m → ℝ),
            Covers δ ((fun p : ℝ × ℝ => p.1 + t * p.2) ''
              (↑(A ×ˢ B) : Set (ℝ × ℝ))) cc →
            δ ^ (ε - 1) ≤ (max (C * D) 40) ^ 2 * (m : ℝ) := by
  obtain ⟨δ₀, hδ₀, hcount⟩ := slope_projection_count ε hε
  refine ⟨δ₀, hδ₀, ?_⟩
  intro δ C D σ τ hδ hsmall hC hD hs A B hA hB hAF hBF T hdense
  obtain ⟨N, t, hN, ht, hf⟩ := exists_frostman_slopes_of_dense hδ T hdense
  let : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  obtain ⟨i, hi⟩ := hcount δ C D 5 σ τ hδ hsmall hC hD (by norm_num) hs
    A B hA hB hAF hBF (Fin N) t hf
    (fun i => by rw [abs_of_nonneg (ht i).2.1]; exact (ht i).2.2)
  refine ⟨t i, (ht i).1, (ht i).2, ?_⟩
  simpa only [show (8 : ℝ) * 5 = 40 by norm_num] using hi

end Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_square_frostman_graph_projection.SP.product_difference_mem, obligation o223, Submission/Obl/wz_square_frostman_graph_projection/SP/HalfRatioProjection.lean:15-18, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Adapted from workspace o157/x0572, commit 9dec67f2c5b299a992cba3feba903e42a6e4275b.
--     Ported from session x0272 (o103 repository, branch x0272, commit 05f6197); namespace renamed to `SP`.
namespace Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP
open scoped Classical
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products
open scoped Pointwise

theorem product_difference_mem {A : Finset ℝ} {a b x : ℝ}
    (ha : a ∈ A) (hb : b ∈ A) (hx : x ∈ A) : (a - b) * x ∈ A * A - A * A := by
  rw [sub_mul]
  exact Finset.sub_mem_sub (Finset.mul_mem_mul ha hx) (Finset.mul_mem_mul hb hx)

end Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_square_frostman_graph_projection.SP.half_ratio_numerator, obligation o223, Submission/Obl/wz_square_frostman_graph_projection/SP/HalfRatioNumerator.lean:12-58, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Adapted from workspace o157/x0572, commit 9dec67f2c5b299a992cba3feba903e42a6e4275b.
--     Ported from session x0272 (o103 repository, branch x0272, commit 05f6197); namespace renamed to `SP`.
namespace Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP
open scoped Classical
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products
open scoped Pointwise

/-- Bounded escaping ratios have numerator projections in a short interval
inside the four-product sum-difference set. -/
theorem half_ratio_numerator {q r e : ℝ} (hq : 0 < q) (A : Finset ℝ)
    (hA : ∀ a ∈ A, a ∈ Set.Icc (0 : ℝ) 1)
    (hr : r ∈ LargeDenominatorRatios q A) (hrI : r ∈ Set.Icc (0 : ℝ) 1)
    (he : e = 0 ∨ e = 1) :
    ∃ c ∈ A, ∃ d ∈ A, q ≤ |c - d| ∧ ∃ T : Finset ℝ,
      T ⊆ fourProductDifference A ∧ (∀ x ∈ T, |x| ≤ 4 * |c - d|) ∧
      ∀ a ∈ A, ∀ b ∈ A, 2 * (c - d) * (a + ((r + e) / 2) * b) ∈ T := by
  classical
  have ht : (r + e) / 2 ∈ Set.Icc (0 : ℝ) 1 := by
    rcases he with rfl | rfl <;> constructor <;> linarith [hrI.1, hrI.2]
  obtain ⟨a, ha, b, hb, c, hc, d, hd, hden, heq⟩ := hr
  have hne : c - d ≠ 0 := abs_pos.mp (hq.trans_le hden)
  let T := (A ×ˢ A).image (fun p : ℝ × ℝ => 2 * (c - d) * (p.1 + ((r + e) / 2) * p.2))
  refine ⟨c, hc, d, hd, hden, T, ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hx
    have hp' := Finset.mem_product.mp hp
    have h1 := product_difference_mem hc hd hp'.1
    have h2 := product_difference_mem ha hb hp'.2
    have h3 := product_difference_mem hc hd hp'.2
    have h0 : (0 : ℝ) ∈ A * A - A * A := by
      simpa only [sub_self, zero_mul] using product_difference_mem ha ha ha
    rw [heq]
    rcases he with rfl | rfl
    · have hid : 2 * (c - d) * (p.1 + (((a - b) / (c - d) + 0) / 2) * p.2) =
          ((c - d) * p.1 + (c - d) * p.1) + ((a - b) * p.2 + 0) := by
        field_simp <;> ring
      rw [hid]
      exact Finset.add_mem_add (Finset.add_mem_add h1 h1) (Finset.add_mem_add h2 h0)
    · have hid : 2 * (c - d) * (p.1 + (((a - b) / (c - d) + 1) / 2) * p.2) =
          ((c - d) * p.1 + (c - d) * p.1) + ((a - b) * p.2 + (c - d) * p.2) := by
        field_simp <;> ring
      rw [hid]
      exact Finset.add_mem_add (Finset.add_mem_add h1 h1) (Finset.add_mem_add h2 h3)
  · intro x hx
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hx
    have ha' := hA p.1 (Finset.mem_product.mp hp).1
    have hb' := hA p.2 (Finset.mem_product.mp hp).2
    have hnonneg : 0 ≤ p.1 + ((r + e) / 2) * p.2 :=
      add_nonneg ha'.1 (mul_nonneg ht.1 hb'.1)
    have hbound : p.1 + ((r + e) / 2) * p.2 ≤ 2 := by nlinarith [ha'.2, mul_le_mul ht.2 hb'.2 hb'.1 (by norm_num : (0 : ℝ) ≤ 1)]
    rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), abs_of_nonneg hnonneg]
    nlinarith [abs_nonneg (c - d)]
  · intro x hx y hy
    exact Finset.mem_image.mpr ⟨(x, y), Finset.mem_product.mpr ⟨hx, hy⟩, rfl⟩

end Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_square_frostman_graph_projection.SP.local_cover_of_sum_cover, obligation o223, Submission/Obl/wz_square_frostman_graph_projection/SP/LocalSumCover.lean:35-83, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Adapted from workspace o157/x0572, commit 9dec67f2c5b299a992cba3feba903e42a6e4275b.
--     Ported from session x0272 (o103 repository, branch x0272, commit 05f6197); namespace renamed to `SP`.
namespace Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP
open scoped Classical
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products
open scoped Pointwise

/-- A global cover of `A + S`, combined with Frostman control of `A`,
controls covers of every small part of `S`. The scale loss is absolute. -/
theorem local_cover_of_sum_cover (A S : Finset ℝ) {δ C σ R z : ℝ}
    (hδ : 0 < δ) (hδR : δ ≤ R) (hC : 0 ≤ C) (hA : A.Nonempty)
    (hAF : RealFiniteFrostman δ C σ A)
    (hS : ∀ s ∈ S, dist s z ≤ R)
    {m : ℕ} (cc : Fin m → ℝ)
    (hcov : Covers δ (↑(A + S) : Set ℝ) cc) :
    ∃ (n : ℕ) (centers : Fin n → ℝ), Covers (4 * δ) (↑S : Set ℝ) centers ∧
      (n : ℝ) ≤ C * (8 * R) ^ σ * (m : ℝ) := by
  classical
  have hR : 0 < R := hδ.trans_le hδR
  obtain ⟨k, a, haA, hasep, hacov⟩ :=
    exists_separated_cover A.finite_toSet.totallyBounded (by positivity : 0 < 8 * R)
  obtain ⟨n, s, hsS, hssep, hscov⟩ :=
    exists_separated_cover S.finite_toSet.totallyBounded (by positivity : 0 < 4 * δ)
  have hAk : 1 ≤ (k : ℝ) * (C * (8 * R) ^ σ) := by
    have hcount := Submission.Lib.BR3ScalarExpansion.wz_separated_projection_dichotomy.card_le_cover_mul_fiber_bound A id
      (show Covers (8 * R) (id '' (↑A : Set ℝ)) a by simpa only [Set.image_id] using hacov)
      (fun i => hAF (a i) (8 * R) (by linarith))
    have hAp : (0 : ℝ) < A.card := by exact_mod_cast Finset.card_pos.mpr hA
    apply (mul_le_mul_iff_right₀ hAp).mp
    convert hcount using 1 <;> ring
  have hsdist (i j : Fin n) : dist (s i) (s j) ≤ 2 * R := by
    have hh := dist_triangle (s i) z (s j)
    rw [dist_comm z (s j)] at hh
    linarith [hS (s i) (hsS i), hS (s j) (hsS j)]
  let f (p : Fin k × Fin n) := a p.1 + s p.2
  have hsep (p q : Fin k × Fin n) (hpq : p ≠ q) : 2 * δ < dist (f p) (f q) := by
    by_cases hfirst : p.1 = q.1
    · have hsecond : p.2 ≠ q.2 := fun h => hpq (Prod.ext hfirst h)
      have hh := hssep p.2 q.2 hsecond
      simpa only [f, hfirst, dist_add_left] using (by linarith : 2 * δ < dist (s p.2) (s q.2))
    · have hh := dist_triangle (a p.1 + s p.2) (a q.1 + s q.2) (a q.1 + s p.2)
      rw [dist_add_right, dist_add_left] at hh
      have ha := hasep p.1 q.1 hfirst
      have hs := hsdist q.2 p.2
      dsimp [f]
      linarith
  have hcov' : Covers δ (Set.range f) cc := by
    rintro x ⟨p, rfl⟩
    exact hcov (Finset.add_mem_add (haA p.1) (hsS p.2))
  have hkn := separated_indexed_card_le_cover f hsep cc hcov'
  simp only [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul] at hkn
  refine ⟨n, s, hscov, ?_⟩
  have h1 := mul_le_mul_of_nonneg_right hAk (Nat.cast_nonneg (α := ℝ) n)
  have h2 := mul_le_mul_of_nonneg_left hkn
    (mul_nonneg hC (Real.rpow_nonneg (by positivity : 0 ≤ 8 * R) σ))
  nlinarith only [h1, h2]

end Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_square_frostman_graph_projection.SP.finset_subtype_filter_card, obligation o223, Submission/Obl/wz_square_frostman_graph_projection/SP/RatioGapFrostman.lean:13-16, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Adapted from workspace o157/x0572, commit 9dec67f2c5b299a992cba3feba903e42a6e4275b.
--     Ported from session x0272 (o103 repository, branch x0272, commit 05f6197); namespace renamed to `SP`.
namespace Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP
open scoped Classical
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products

theorem finset_subtype_filter_card {X : Type*} (A : Finset X) (P : X → Prop) :
    (Finset.univ.filter (fun x : A => P x)).card = (A.filter P).card := by
  simp only [Finset.card_eq_sum_ones, Finset.sum_filter]
  exact Finset.sum_coe_sort A (fun x => if P x then (1 : ℕ) else 0)

end Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_square_frostman_graph_projection.SP.ratio_gap_forces_small_difference, obligation o223, Submission/Obl/wz_square_frostman_graph_projection/SP/RatioExpansion.lean:15-30, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Adapted from workspace o157/x0572, commit 9dec67f2c5b299a992cba3feba903e42a6e4275b.
--     Ported from session x0272 (o103 repository, branch x0272, commit 05f6197); namespace renamed to `SP`.
namespace Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP
open scoped Classical
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products
open scoped BigOperators

theorem ratio_gap_forces_small_difference {a a' b b' t ρ q : ℝ}
    (hρ : 0 ≤ ρ) (hq : 0 < q)
    (hgap : q ≤ |b - b'| → 2 * ρ / q < |t - (a - a') / (b' - b)|)
    (hclose : |(a + t * b) - (a' + t * b')| ≤ 2 * ρ) : |b - b'| < q := by
  by_contra h
  have hb : q ≤ |b - b'| := le_of_not_gt h
  have hbb : 0 < |b - b'| := hq.trans_le hb
  have hne : b - b' ≠ 0 := abs_pos.mp hbb
  have heq : t - (a - a') / (b' - b) = ((a + t * b) - (a' + t * b')) / (b - b') := by
    rw [show b' - b = -(b - b') by ring, div_neg]
    field_simp
    <;> ring
  have hh : |t - (a - a') / (b' - b)| ≤ 2 * ρ / q := by
    rw [heq, abs_div]
    exact div_le_div₀ (by positivity) hclose hq hb
  exact (not_lt_of_ge hh) (hgap hb)

end Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_nonconcentrated_dot_products.sum_relation_degree, obligation o142, Submission/Obl/wz_nonconcentrated_dot_products/CommonNeighbors.lean:25-32, lib da2150fe199f.
namespace Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products
open scoped Classical
open scoped BigOperators

theorem sum_relation_degree {I J : Type*} [Fintype I] [Fintype J]
    (R : I → J → Prop) :
    (∑ j : J, ((Finset.univ.filter (fun i : I => R i j)).card : ℝ)) =
      ((Finset.univ.filter (fun p : I × J => R p.1 p.2)).card : ℝ) := by
  classical
  simp only [Finset.card_eq_sum_ones, Finset.sum_filter, Nat.cast_sum,
    Nat.cast_ite, Nat.cast_one, Nat.cast_zero, Fintype.sum_prod_type]
  rw [Finset.sum_comm]

end Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_square_frostman_graph_projection.SP.relation_card_le_supported_columns, obligation o223, Submission/Obl/wz_square_frostman_graph_projection/SP/RatioExpansion.lean:32-51, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Adapted from workspace o157/x0572, commit 9dec67f2c5b299a992cba3feba903e42a6e4275b.
--     Ported from session x0272 (o103 repository, branch x0272, commit 05f6197); namespace renamed to `SP`.
namespace Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP
open scoped Classical
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products
open scoped BigOperators

theorem relation_card_le_supported_columns {I J : Type*} [Fintype I] [Fintype J]
    (R : I → J → Prop) (D : Finset J) {A : ℝ}
    (hA : 0 ≤ A) (hsupport : ∀ i j, R i j → j ∈ D)
    (hrows : ∀ j, ((Finset.univ.filter (fun i => R i j)).card : ℝ) ≤ A) :
    ((Finset.univ.filter (fun p : I × J => R p.1 p.2)).card : ℝ) ≤ A * (D.card : ℝ) := by
  classical
  rw [← sum_relation_degree R]
  calc (∑ j : J, ((Finset.univ.filter (fun i => R i j)).card : ℝ)) ≤
      ∑ j : J, if j ∈ D then A else 0 := by
        apply Finset.sum_le_sum
        intro j hj
        by_cases hD : j ∈ D
        · simpa only [if_pos hD] using hrows j
        · rw [if_neg hD]
          have he : Finset.univ.filter (fun i => R i j) = ∅ := by
            apply Finset.eq_empty_iff_forall_notMem.mpr
            intro i hi
            exact hD (hsupport i j (Finset.mem_filter.mp hi).2)
          simp only [he, Finset.card_empty, Nat.cast_zero, le_refl]
    _ = A * (D.card : ℝ) := by simp [← Finset.sum_filter, mul_comm]

end Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_square_frostman_graph_projection.SP.ratio_gap_cover_bound, obligation o223, Submission/Obl/wz_square_frostman_graph_projection/SP/RatioExpansion.lean:53-102, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Adapted from workspace o157/x0572, commit 9dec67f2c5b299a992cba3feba903e42a6e4275b.
--     Ported from session x0272 (o103 repository, branch x0272, commit 05f6197); namespace renamed to `SP`.
namespace Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP
open scoped Classical
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products
open scoped BigOperators

/-- A slope separated from all ratios with a large denominator expands a
Cartesian product. The bound records the local counting losses explicitly. -/
theorem ratio_gap_cover_bound {I J : Type*} [Fintype I] [Fintype J]
    (f : I → ℝ) (g : J → ℝ) {t ρ q A B : ℝ}
    (hρ : 0 ≤ ρ) (hq : 0 < q) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hfirst : ∀ z : ℝ, ((Finset.univ.filter (fun i => |f i - z| ≤ ρ)).card : ℝ) ≤ A)
    (hsecond : ∀ z : ℝ, ((Finset.univ.filter (fun j => |g j - z| ≤ q)).card : ℝ) ≤ B)
    (hgap : ∀ i i' j j', q ≤ |g j - g j'| →
      2 * ρ / q < |t - (f i - f i') / (g j' - g j)|) :
    ∀ (m : ℕ) (cc : Fin m → ℝ),
      Covers ρ (Set.range (fun p : I × J => f p.1 + t * g p.2)) cc →
        (Fintype.card I : ℝ) * (Fintype.card J : ℝ) ≤ (m : ℝ) * (A * B) := by
  classical
  intro m cc hcover
  have hcover' : Covers ρ ((fun p : I × J => f p.1 + t * g p.2) ''
      (↑(Finset.univ : Finset (I × J)) : Set (I × J))) cc := by
    simpa only [Finset.coe_univ, Set.image_univ] using hcover
  have hbound (k : Fin m) : ((Finset.univ.filter (fun p : I × J =>
      dist (f p.1 + t * g p.2) (cc k) ≤ ρ)).card : ℝ) ≤ A * B := by
    let R (i : I) (j : J) : Prop := dist (f i + t * g j) (cc k) ≤ ρ
    let E := Finset.univ.filter (fun p : I × J => R p.1 p.2)
    change (E.card : ℝ) ≤ A * B
    by_cases hE : E.Nonempty
    · obtain ⟨p, hp⟩ := hE
      have hp' := (Finset.mem_filter.mp hp).2
      let D := Finset.univ.filter (fun j => |g j - g p.2| ≤ q)
      have hs (i : I) (j : J) (hij : R i j) : j ∈ D := by
        have hd : |(f i + t * g j) - (f p.1 + t * g p.2)| ≤ 2 * ρ := by
          have ht := dist_triangle (f i + t * g j) (cc k) (f p.1 + t * g p.2)
          rw [dist_comm (cc k) (f p.1 + t * g p.2)] at ht
          rw [Real.dist_eq] at ht
          linarith
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          (ratio_gap_forces_small_difference hρ hq (hgap i p.1 j p.2) hd).le⟩
      have hr (j : J) : ((Finset.univ.filter (fun i => R i j)).card : ℝ) ≤ A := by
        have he : Finset.univ.filter (fun i => R i j) =
            Finset.univ.filter (fun i => |f i - (cc k - t * g j)| ≤ ρ) := by
          ext i
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, R, Real.dist_eq]
          congr 2
          ring
        rw [he]
        exact hfirst _
      have hc := relation_card_le_supported_columns R D hA hs hr
      exact hc.trans (mul_le_mul_of_nonneg_left (hsecond (g p.2)) hA)
    · rw [Finset.not_nonempty_iff_eq_empty.mp hE, Finset.card_empty, Nat.cast_zero]
      positivity
  have hc := Submission.Lib.BR3ScalarExpansion.wz_separated_projection_dichotomy.card_le_cover_mul_fiber_bound (Finset.univ : Finset (I × J))
    (fun p => f p.1 + t * g p.2) hcover' hbound
  simpa only [Finset.card_univ, Fintype.card_prod, Nat.cast_mul] using hc

end Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP
