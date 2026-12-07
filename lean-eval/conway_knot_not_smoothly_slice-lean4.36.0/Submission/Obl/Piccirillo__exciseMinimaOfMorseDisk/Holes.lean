import Submission.Lib.RibbonSurface
import Submission.Obl.Piccirillo__exciseMinimaOfMorseDisk.Parameters
import Submission.Obl.Piccirillo__exciseMinimaOfMorseDisk.CapCollar

namespace Submission.Obl.Piccirillo__exciseMinimaOfMorseDisk

open Submission.Lib.KnotTrace LeanEval.KnotTheory
open Submission.Lib.RibbonSurface (hole domain rim)
open Set Function Filter Metric
open scoped Topology ContDiff

noncomputable section

/-- One quarter of a hole radius, used as the unit for the nested cap collars. -/
def unitLen (d : ℕ) : ℝ := 1 / (16 * ((d : ℝ) + 1))
def center {d : ℕ} (i : Fin d) : Plane := (16 * unitLen d * (i.val + 1), 0)

theorem unitLen_pos (d : ℕ) : 0 < unitLen d := by unfold unitLen; positivity

def planeDist (x y : Plane) := dist (Complex.equivRealProdCLM.symm x) (Complex.equivRealProdCLM.symm y)

theorem planeDist_sq (x y : Plane) : planeDist x y ^ 2 = capSquaredDist y x := by
  rw [planeDist, dist_eq_norm, Complex.sq_norm, Complex.normSq_apply]
  change (x.1 - y.1) * _ + (x.2-y.2) * _ = _
  simp [capSquaredDist, sq]

theorem planeDist_cont (y : Plane) : Continuous (fun x => planeDist x y) :=
  Complex.equivRealProdCLM.symm.continuous.dist continuous_const

theorem planeDist_nonneg (x y : Plane) : 0 ≤ planeDist x y := dist_nonneg
theorem planeDist_self (x : Plane) : planeDist x x = 0 := dist_self _
theorem planeDist_tri (x y z : Plane) : planeDist x z ≤ planeDist x y + planeDist y z :=
  dist_triangle _ _ _
theorem planeDist_comm (x y : Plane) : planeDist x y = planeDist y x := dist_comm _ _

theorem planeDist_scaled (c x : Plane) (a : ℝ) :
    planeDist (c + a • (x-c)) c = |a| * planeDist x c := by
  simp [planeDist, dist_eq_norm, Real.norm_eq_abs]

theorem openDisk_iff_dist {x : Plane} : x ∈ openDisk ↔ planeDist x 0 < 1 := by
  have he := planeDist_sq x 0
  simp [capSquaredDist] at he
  change x.1^2 + x.2^2 < 1 ↔ _
  constructor <;> intro h <;> nlinarith [planeDist_nonneg x 0]

theorem disk_iff_dist {x : Plane} : x ∈ disk2 ↔ planeDist x 0 ≤ 1 := by
  have he := planeDist_sq x 0
  simp [capSquaredDist] at he
  change x.1^2 + x.2^2 ≤ 1 ↔ _
  constructor <;> intro h <;> nlinarith [planeDist_nonneg x 0]

theorem circle_iff_dist {x : Plane} : x ∈ circle1 ↔ planeDist x 0 = 1 := by
  have he := planeDist_sq x 0
  simp [capSquaredDist] at he
  change x.1^2 + x.2^2 = 1 ↔ _
  constructor <;> intro h <;> nlinarith [planeDist_nonneg x 0]

/-- Closed round disks, with radii measured in units of one quarter-hole-radius. -/
def patchDisk {d : ℕ} (i : Fin d) (n : ℝ) := {x | planeDist x (center i) ≤ n * unitLen d}

theorem patchDisk_closed {d : ℕ} (i : Fin d) (n : ℝ) : IsClosed (patchDisk i n) :=
  isClosed_le (planeDist_cont _) continuous_const

theorem patchDisk_mono {d : ℕ} {a b : ℝ} (i : Fin d) (h : a ≤ b) : patchDisk i a ⊆ patchDisk i b :=
  fun _ hx => hx.trans (mul_le_mul_of_nonneg_right h (unitLen_pos d).le)

theorem patchDisk_nhds {d : ℕ} {a b : ℝ} (i : Fin d) (hab : a < b) {x : Plane}
    (hx : x ∈ patchDisk i a) : patchDisk i b ∈ 𝓝 x := by
  apply Filter.mem_of_superset ((isOpen_lt (planeDist_cont (center i)) continuous_const).mem_nhds
    (hx.trans_lt (mul_lt_mul_of_pos_right hab (unitLen_pos d))))
  exact fun y h => show planeDist y (center i) ≤ _ from le_of_lt h

theorem patchDisk_interior {d : ℕ} (i : Fin d) : patchDisk i 7 ⊆ openDisk := by
  have hc : planeDist (center i) 0 = 16 * unitLen d * (i.val + 1) := by
    have he := planeDist_sq (center i) 0
    simp [center, capSquaredDist] at he
    exact (sq_eq_sq₀ (planeDist_nonneg _ _) (by positivity [unitLen_pos d])).mp he
  have hlen : 16 * unitLen d * ((d:ℝ)+1) = 1 := by
    unfold unitLen; field_simp
  have hi : (i.val:ℝ) + 1 ≤ (d:ℝ) := by exact_mod_cast i.isLt
  have hle := mul_le_mul_of_nonneg_left hi (show 0 ≤ 16 * unitLen d by positivity [unitLen_pos d])
  intro x hx
  apply openDisk_iff_dist.mpr
  have ht := planeDist_tri x (center i) 0
  rw [hc] at ht
  change planeDist x (center i) ≤ _ at hx
  linarith [unitLen_pos d]

theorem center_mem {d : ℕ} (i : Fin d) : center i ∈ patchDisk i 0 := by
  change planeDist _ _ ≤ _
  simp [planeDist_self]

theorem center_interior {d : ℕ} (i : Fin d) : center i ∈ openDisk :=
  patchDisk_interior i (patchDisk_mono i (by norm_num : (0:ℝ) ≤ 7) (center_mem i))

theorem patchDisk_compact {d : ℕ} (i : Fin d) :
    IsCompact (patchDisk i 7) :=
  Submission.Lib.SliceHandle.disk2_compact.of_isClosed_subset (patchDisk_closed i 7)
    ((patchDisk_interior i).trans openDisk_sub)

theorem center_injective (d : ℕ) : Injective (@center d) := by
  intro i j e
  have h := congrArg Prod.fst e
  have hu := unitLen_pos d
  change 16 * unitLen d * ((i.val:ℝ)+1) = 16 * unitLen d * ((j.val:ℝ)+1) at h
  apply Fin.ext
  exact_mod_cast (show (i.val:ℝ) = j.val by
    have := (mul_left_cancel₀ (show (16:ℝ)*unitLen d ≠ 0 by positivity) h)
    linarith)

private theorem center_separation {d : ℕ} {i j : Fin d} (hij : i < j) :
    16 * unitLen d ≤ planeDist (center i) (center j) := by
  have h : (i.val:ℝ)+1 ≤ j.val := by exact_mod_cast hij
  have hu := unitLen_pos d
  have he := planeDist_sq (center i) (center j)
  simp [capSquaredDist, center] at he
  have nonneg : 0 ≤ 16*unitLen d*((j.val:ℝ)+1) - 16*unitLen d*((i.val:ℝ)+1) := by
    nlinarith [mul_nonneg hu.le (sub_nonneg.mpr h)]
  have eq := (sq_eq_sq₀ (planeDist_nonneg (center i) (center j)) nonneg).mp
    (he.trans (by ring))
  rw [eq]
  nlinarith [mul_nonneg hu.le (sub_nonneg.mpr h)]

theorem patchDisk_disjoint {d : ℕ} {i j : Fin d} (hij : i ≠ j) :
    Disjoint (patchDisk i 7) (patchDisk j 7) := by
  have hs : 16 * unitLen d ≤ planeDist (center i) (center j) := by
    rcases lt_or_gt_of_ne hij with h | h
    · exact center_separation h
    · rw [planeDist_comm]; exact center_separation h
  apply Set.disjoint_left.mpr
  intro x hi hj
  have ht := planeDist_tri (center i) x (center j)
  rw [planeDist_comm (center i) x] at ht
  change planeDist x (center i) ≤ _ at hi
  change planeDist x (center j) ≤ _ at hj
  linarith [unitLen_pos d]

theorem hole_affine {d : ℕ} (i : Fin d) (x : Plane) :
    hole i x = center i + (4*unitLen d) • x := by
  ext <;> simp [hole, center, unitLen, div_eq_mul_inv] <;> ring

theorem hole_injective {d : ℕ} (i : Fin d) : Injective (hole i) := by
  intro x y he
  rw [hole_affine, hole_affine] at he
  exact (smul_right_injective _ (by positivity [unitLen_pos d] : 4 * unitLen d ≠ 0)) (add_left_cancel he)

theorem hole_surjective {d : ℕ} (i : Fin d) : Surjective (hole i) := by
  intro x
  use (4*unitLen d)⁻¹ • (x-center i)
  rw [hole_affine, smul_smul, mul_inv_cancel₀ (by positivity [unitLen_pos d] : 4 * unitLen d ≠ 0), one_smul, add_sub_cancel]

theorem hole_smooth {d : ℕ} (i : Fin d) : ContDiff ℝ ∞ (hole i) := by
  simp_rw [funext (hole_affine i)]
  fun_prop

theorem hole_reg {d : ℕ} (i : Fin d) (x : Plane) : Injective (fderiv ℝ (hole i) x) := by
  have hd := (hasFDerivAt_const (center i) x).add ((hasFDerivAt_id x (𝕜 := ℝ)).const_smul (4*unitLen d))
  rw [funext (hole_affine i), show fderiv ℝ (fun y : Plane => center i + (4*unitLen d) • y) x = _ from hd.fderiv, zero_add]
  exact smul_right_injective Plane (show 4 * unitLen d ≠ 0 by positivity [unitLen_pos d])

theorem hole_dist {d : ℕ} (i : Fin d) (x : Plane) :
    planeDist (hole i x) (center i) = (4 * unitLen d) * planeDist x 0 := by
  simp [hole_affine, planeDist, dist_eq_norm, Real.norm_eq_abs, abs_of_pos (unitLen_pos d)]

theorem hole_disk {d : ℕ} (i : Fin d) : hole i '' disk2 = patchDisk i 4 := by
  ext x
  obtain ⟨a, rfl⟩ := hole_surjective i x
  rw [(hole_injective i).injOn.mem_image_iff (subset_univ _) (mem_univ _), disk_iff_dist]
  change _ ↔ planeDist (hole i a) (center i) ≤ _
  rw [hole_dist]
  have := unitLen_pos d
  constructor <;> intro h <;> nlinarith

theorem hole_rim {d : ℕ} (i : Fin d) (x : Plane) :
    x ∈ hole i '' circle1 ↔ planeDist x (center i) = 4 * unitLen d := by
  obtain ⟨a,rfl⟩ := hole_surjective i x
  rw [(hole_injective i).injOn.mem_image_iff (subset_univ _) (mem_univ _), circle_iff_dist, hole_dist]
  have := unitLen_pos d
  constructor <;> intro h <;> nlinarith

theorem domain_iff {d : ℕ} {x : Plane} :
    x ∈ domain d ↔ x ∈ disk2 ∧ ∀ i : Fin d, 4 * unitLen d ≤ planeDist x (center i) := by
  change (_ ∧ _ ) ↔ _
  refine and_congr_right fun _ => ?_
  simp only [mem_iUnion, not_exists]
  apply forall_congr'
  intro i
  obtain ⟨a,rfl⟩ := hole_surjective i x
  rw [(hole_injective i).injOn.mem_image_iff (subset_univ _) (mem_univ _), Set.mem_sdiff, disk_iff_dist,
    circle_iff_dist, hole_dist]
  have := unitLen_pos d
  constructor
  · intro h
    have ht : 1 ≤ planeDist a 0 := by grind
    nlinarith
  · intro h ⟨hle,hne⟩
    have ht : 1 ≤ planeDist a 0 := by nlinarith
    exact hne (hle.antisymm ht)

theorem rim_iff {d : ℕ} {x : Plane} :
    x ∈ rim d ↔ x ∈ circle1 ∨ ∃ i : Fin d, planeDist x (center i) = 4 * unitLen d := by
  change (_ ∨ _ ) ↔ _
  simp only [mem_iUnion, hole_rim]

end
end Submission.Obl.Piccirillo__exciseMinimaOfMorseDisk
