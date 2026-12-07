import Submission.Lib.RibbonFloorTransport
import Submission.Lib.BandedUnlink
import Submission.Lib.PolyhedralRegions.Cells
import Submission.Lib.BranchedCoverSheets.SheetCharts
import Submission.Obl.Piccirillo__exciseMinimaOfMorseDisk.Holes

namespace Submission.Obl.Piccirillo__transportRibbonImmersionOnSlab

open Function Set Filter Topology Metric LeanEval.KnotTheory
open Lib.RibbonSurface Lib.BandedUnlink
open Piccirillo__exciseMinimaOfMorseDisk
open scoped ContDiff Topology

private theorem interior_disk_union {ι : Type*} [Fintype ι] (A : ι → Set Plane)
    (sep : Pairwise fun i j => Disjoint (A i) (A j)) (cl : ∀ i, IsClosed (A i)) :
    interior (⋃ i, A i) = ⋃ i, interior (A i) := by
  classical
  have all (T : Finset ι) : interior (⋃ i ∈ (T : Set ι), A i) = ⋃ i ∈ (T : Set ι), interior (A i) := by
    induction T using Finset.induction_on with
    | empty => simp
    | @insert i T hi ih =>
      rw [Finset.coe_insert,biUnion_insert,biUnion_insert,interior_union_of_disjoint_closure,ih]
      rw [(cl i).closure_eq,(T.finite_toSet.isClosed_biUnion (fun j _ => cl j)).closure_eq]
      exact disjoint_iUnion_right.mpr fun j => disjoint_iUnion_right.mpr fun hj =>
        sep (fun he => hi (he ▸ hj))
  simpa using all Finset.univ

/-- The closed punctured parameter disk is the closure of its interior. -/
theorem domain_regular_closed (d : ℕ) : closure (interior (domain d)) = domain d := by
  let e := Complex.equivRealProdCLM.symm.toHomeomorph
  let A (i : Fin d) := patchDisk i 4
  let holes := ⋃ i, A i
  have distE (x y : Plane) : dist (e x) (e y) = planeDist x y := rfl
  have disk : disk2 = e ⁻¹' closedBall (e 0) 1 := by ext x; exact disk_iff_dist
  have intdisk : interior disk2 = e ⁻¹' ball (e 0) 1 := by
    rw [disk,← e.preimage_interior,interior_closedBall' _ _]
  have ho : IsClosed holes := isClosed_iUnion_of_finite (fun i => patchDisk_closed i 4)
  have into : holes ⊆ interior disk2 := by
    intro x hx
    obtain ⟨i,hi⟩ := mem_iUnion.mp hx
    rw [intdisk]
    exact openDisk_iff_dist.mp (patchDisk_interior i (patchDisk_mono i (by norm_num) hi))
  have sep : Pairwise fun i j : Fin d => Disjoint (A i) (A j) := fun i j ne =>
    (patchDisk_disjoint ne).mono (patchDisk_mono i (by norm_num)) (patchDisk_mono j (by norm_num))
  have intA (i : Fin d) : interior (A i) = e ⁻¹' ball (e (center i)) (4*unitLen d) := by
    have eq : A i = e ⁻¹' closedBall (e (center i)) (4*unitLen d) := rfl
    rw [eq,← e.preimage_interior,interior_closedBall' _ _]
  have dom : domain d = disk2 \ interior holes := by
    ext x
    rw [domain_iff]
    simp only [Set.mem_sdiff,holes,interior_disk_union A sep (fun i => patchDisk_closed i 4),mem_iUnion,
      intA,mem_preimage,mem_ball,distE,not_exists,not_lt]
  rw [dom]
  apply Lib.PolyhedralRegions.exterior_regular _ ho into
  rw [intdisk,← e.preimage_closure,closure_ball _ one_ne_zero,← disk]

/-- Near the parameter region, every sufficiently high point stays on its
domain side. Only the zero endpoint requires the regular floor chart. -/
theorem domain_slab_side {d : ℕ} {h : Plane → ℝ} (sh : ContDiff ℝ ∞ h)
    (floor : ∀ x ∈ domain d, 0 ≤ h x ∧ (h x = 0 ↔ x ∈ rim d)) {a b : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b)
    (reg : ∀ x ∈ domain d, h x ∈ Icc a b → fderiv ℝ h x ≠ 0) :
    ∀ x ∈ domain d, ∀ᶠ y in 𝓝 x, a ≤ h y → y ∈ domain d := by
  intro x hx
  by_cases hr : x ∈ rim d
  · have hx0 := (floor x hx).2.mpr hr
    obtain rfl | pos := ha.eq_or_lt
    · have hD := (Lib.BranchedCoverSheets.domain_compact d).isClosed
      have boundary (y : Plane) (hy : y ∈ frontier (domain d)) : h y = 0 := by
        have yd := hD.frontier_subset hy
        apply (floor y yd).2.mpr
        by_contra n
        exact hy.2 (mem_interior_iff_mem_nhds.mpr (Lib.BranchedCoverSheets.interior_nhds yd n))
      exact (Lib.RibbonFloorTransport.domain_near_regular_floor hD (domain_regular_closed d).ge sh
        (fun y hy => (floor y hy).1) boundary hx (reg x hx (by rw [hx0]; exact left_mem_Icc.mpr hab))).mono
        fun _ he => he.mpr
    · filter_upwards [(isOpen_lt sh.continuous continuous_const).mem_nhds (hx0 ▸ pos : h x < a)]
        with y hy using fun ge => (hy.not_ge ge).elim
  · filter_upwards [Lib.BranchedCoverSheets.interior_nhds hx hr] with y hy using fun _ => hy

end Submission.Obl.Piccirillo__transportRibbonImmersionOnSlab
