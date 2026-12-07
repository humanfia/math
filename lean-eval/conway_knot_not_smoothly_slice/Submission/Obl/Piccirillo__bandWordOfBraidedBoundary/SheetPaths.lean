-- Adapted from o011, x0085 on x0019 at 5d39451, SheetPaths.lean.
import Submission.Lib.BranchedCoverSheets
import Submission.Obl.Piccirillo__exciseMinimaOfMorseDisk.Holes

namespace Submission.Obl.Piccirillo__bandWordOfBraidedBoundary.Sheets

open LeanEval.KnotTheory Submission.Lib.RibbonSurface Submission.Lib.BraidedSurface
open Submission.Obl.Piccirillo__exciseMinimaOfMorseDisk
open Submission.Lib.BranchedCoverSheets
open Set Filter Function Metric
open scoped Topology

private noncomputable def outerPush (x : Plane) : Plane := (max 1 (planeDist x 0))⁻¹ • x

private theorem outerPush_cont : Continuous outerPush :=
  ((continuous_const.max (planeDist_cont 0)).inv₀ (fun x => (lt_of_lt_of_le zero_lt_one (le_max_left (1 : ℝ) (planeDist x 0))).ne')).smul continuous_id

private theorem outerPush_fix {x : Plane} (hx : x ∈ disk2) : outerPush x = x := by
  simp [outerPush, max_eq_left (disk_iff_dist.mp hx)]

private theorem outerPush_circle {x : Plane} (hx : x ∉ disk2) : outerPush x ∈ circle1 := by
  have h : 1 < planeDist x 0 := not_le.mp (mt disk_iff_dist.mpr hx)
  let v := (planeDist x 0)⁻¹
  have d := planeDist_scaled 0 x v
  simp only [sub_zero,zero_add] at d
  apply circle_iff_dist.mpr
  rw [outerPush, max_eq_right h.le, show planeDist ((planeDist x 0)⁻¹ • x) 0 = _ from d]
  rw [abs_of_pos (inv_pos.mpr (zero_lt_one.trans h)), inv_mul_cancel₀ (zero_lt_one.trans h).ne']

private noncomputable def holePush {d : ℕ} (i : Fin d) (x : Plane) : Plane :=
  center i + (max 1 (4 * unitLen d / planeDist x (center i))) • (x - center i)

private theorem holePush_cont {d : ℕ} (i : Fin d) :
    ContinuousOn (holePush i) ({center i}ᶜ : Set Plane) := by
  apply continuousOn_const.add
  have h : ContinuousOn (fun x => 4 * unitLen d / planeDist x (center i)) {center i}ᶜ :=
    continuousOn_const.div (planeDist_cont _).continuousOn (fun x hx e =>
      hx (Complex.equivRealProdCLM.symm.injective (dist_eq_zero.mp e)))
  exact ((continuous_const (y := (1 : ℝ))).continuousOn.sup h).smul ((continuous_id.sub (continuous_const (y := center i))).continuousOn)

private theorem holePush_fix {d : ℕ} (i : Fin d) {x : Plane}
    (h : 4 * unitLen d ≤ planeDist x (center i)) : holePush i x = x := by
  have pos : 0 < 4 * unitLen d := by positivity [unitLen_pos d]
  have he : 4 * unitLen d / planeDist x (center i) ≤ 1 := (div_le_one (pos.trans_le h)).mpr h
  simp [holePush, max_eq_left he]

private theorem holePush_rim {d : ℕ} (i : Fin d) {x : Plane} (hn : x ≠ center i)
    (h : planeDist x (center i) < 4 * unitLen d) :
    planeDist (holePush i x) (center i) = 4 * unitLen d := by
  have hp : 0 < planeDist x (center i) := dist_pos.mpr (fun he => hn (Complex.equivRealProdCLM.symm.injective he))
  have hr : 1 < 4 * unitLen d / planeDist x (center i) := (one_lt_div hp).mpr h
  rw [holePush,max_eq_right hr.le,planeDist_scaled,abs_of_pos (zero_lt_one.trans hr),div_mul_cancel₀ _ hp.ne']

private theorem hole_rim_in_domain {d : ℕ} {i : Fin d} {y : Plane}
    (he : planeDist y (center i) = 4 * unitLen d) : y ∈ domain d := by
  have hy : y ∈ patchDisk i 7 := patchDisk_mono i (by norm_num : (4:ℝ) ≤ 7) he.le
  refine domain_iff.mpr ⟨openDisk_sub (patchDisk_interior i hy),fun j => ?_⟩
  by_cases h : i = j
  · exact h ▸ he.ge
  · by_contra! hle
    exact Set.disjoint_left.mp (patchDisk_disjoint h) hy
      (patchDisk_mono j (by norm_num : (4:ℝ) ≤ 7) hle.le)

theorem outer_rim_in_domain {d : ℕ} {x : Plane} (hx : x ∈ circle1) : x ∈ domain d := by
  refine domain_iff.mpr ⟨disk_iff_dist.mpr (circle_iff_dist.mp hx).le,fun i => ?_⟩
  by_contra! h
  have hp := patchDisk_interior i (patchDisk_mono i (by norm_num : (4:ℝ) ≤ 7) h.le)
  exact (openDisk_iff_dist.mp hp).ne (circle_iff_dist.mp hx)

private theorem domain_not_center {d : ℕ} {x : Plane} (hx : x ∈ domain d) (i : Fin d) : x ≠ center i := by
  rintro rfl
  have h := (domain_iff.mp hx).2 i
  rw [planeDist_self] at h
  linarith [unitLen_pos d]

/-- Two points of the planar surface can be joined avoiding any prescribed
countable collection disjoint from the rims. -/
theorem joined_avoiding {d : ℕ} {F : Set Plane} (hf : F.Countable) (hfR : Disjoint F (rim d))
    {x y : Plane} (hx : x ∈ domain d \ F) (hy : y ∈ domain d \ F) :
    JoinedIn (domain d \ F) x y := by
  classical
  let E := F ∪ range (@center d)
  let A (t : Finset (Fin d)) := {p ∈ disk2 | p ∉ E ∧ ∀ i ∈ t, 4 * unitLen d ≤ planeDist p (center i)}
  have not_E {p : Plane} (h : p ∈ domain d) (hn : p ∉ F) : p ∉ E := by
    rintro (hp | ⟨i,hi⟩)
    · exact hn hp
    · exact domain_not_center h i hi.symm
  have orig : IsPathConnected Eᶜ :=
    (hf.union (finite_range _).countable).isPathConnected_compl_of_one_lt_rank
      (Module.one_lt_rank_of_one_lt_finrank (by simp [Module.finrank_prod]))
  have path : JoinedIn Eᶜ x y := orig.joinedIn _ (not_E hx.1 hx.2) _ (not_E hy.1 hy.2)
  have start : JoinedIn (A ∅) x y := by
    have h := path.map outerPush_cont.continuousOn
    rw [outerPush_fix (domain_iff.mp hx.1).1, outerPush_fix (domain_iff.mp hy.1).1] at h
    apply h.mono
    rintro _ ⟨p,hp,rfl⟩
    by_cases hD : p ∈ disk2
    · simpa [A,outerPush_fix hD] using And.intro hD hp
    · have hc := outerPush_circle hD
      have qd : outerPush p ∈ domain d := outer_rim_in_domain hc
      have qf : outerPush p ∉ F := fun q => Set.disjoint_left.mp hfR q (Or.inl hc)
      simpa [A] using And.intro (domain_iff.mp qd).1 (not_E qd qf)
  have steps (t : Finset (Fin d)) : JoinedIn (A t) x y := by
    induction t using Finset.induction_on with
    | empty => exact start
    | @insert i t _ ih =>
      have h := ih.map ((holePush_cont i).mono (show A t ⊆ {center i}ᶜ from fun p hp he =>
        hp.2.1 (Or.inr ⟨i,he.symm⟩)))
      rw [holePush_fix i ((domain_iff.mp hx.1).2 i), holePush_fix i ((domain_iff.mp hy.1).2 i)] at h
      apply h.mono
      rintro _ ⟨p,hp,rfl⟩
      by_cases hq : 4 * unitLen d ≤ planeDist p (center i)
      · rw [holePush_fix i hq]
        exact ⟨hp.1,hp.2.1,fun j hj => (Finset.mem_insert.mp hj).elim (fun e => e ▸ hq) (hp.2.2 j)⟩
      · have he := holePush_rim i (fun h => hp.2.1 (Or.inr ⟨i,h.symm⟩)) (lt_of_not_ge hq)
        have qd := hole_rim_in_domain he
        have qf : holePush i p ∉ F := fun q => Set.disjoint_left.mp hfR q (rim_iff.mpr (Or.inr ⟨i,he⟩))
        exact ⟨(domain_iff.mp qd).1,not_E qd qf,fun j _ => (domain_iff.mp qd).2 j⟩
  exact (steps Finset.univ).mono fun p hp =>
    ⟨domain_iff.mpr ⟨hp.1,fun i => hp.2.2 i (Finset.mem_univ _)⟩,fun h => hp.2.1 (Or.inl h)⟩

theorem pathConnected_avoiding {d : ℕ} {F : Set Plane} (hf : F.Countable) (hfR : Disjoint F (rim d)) :
    IsPathConnected (domain d \ F) := by
  let a : Plane := (-1,0)
  have hc : a ∈ circle1 := by change (-1 : ℝ)^2 + 0^2 = 1; norm_num
  have h : a ∈ domain d \ F := ⟨outer_rim_in_domain hc,fun h => Set.disjoint_left.mp hfR h (Or.inl hc)⟩
  exact ⟨a,h,fun _ hq => joined_avoiding hf hfR h hq⟩

theorem exceptional_disjoint_rim {d n : ℕ} (P : Projection d n) :
    Disjoint {p ∈ domain d | P.base p ∈ P.base '' (P.ramification : Set Plane)} (rim d) := by
  apply Set.disjoint_left.mpr
  rintro p ⟨hp,a,ha,he⟩ hR
  have e := (P.boundary _ hp).mpr hR
  rw [← he] at e
  exact (P.interiorPoints _ ha).2 ((P.boundary _ (P.interiorPoints _ ha).1).mp e)

theorem pathConnected_regular {d n : ℕ} (P : Projection d n) :
    IsPathConnected (baseMap P ⁻¹' regularBase P) := by
  let F := {p ∈ domain d | P.base p ∈ P.base '' (P.ramification : Set Plane)}
  have he : F = ⋃ a : P.ramification, {p ∈ domain d | P.base p = P.base a} := by
    ext p
    constructor
    · rintro ⟨hp,a,ha,e⟩
      exact mem_iUnion_of_mem (⟨a,ha⟩ : P.ramification) ⟨hp,e.symm⟩
    · intro h
      obtain ⟨a,hp,e⟩ := mem_iUnion.mp h
      exact ⟨hp,a,a.property,e.symm⟩
  have hF : F.Finite := he ▸ finite_iUnion fun a => fiber_finite P (P.base a)
  apply Topology.IsInducing.subtypeVal.isPathConnected_iff.mpr
  have image : Subtype.val '' (baseMap P ⁻¹' regularBase P) = domain d \ F := by
    ext p
    constructor
    · rintro ⟨p,hr,rfl⟩
      exact ⟨p.property,fun h => hr h.2⟩
    · rintro ⟨hp,hn⟩
      exact ⟨⟨p,hp⟩,fun h => hn ⟨hp,h⟩,rfl⟩
  rw [image]
  exact pathConnected_avoiding hF.countable (exceptional_disjoint_rim P)

/-- Each pair of sheets over the same regular value is related by
monodromy of a based loop in the complement of the critical values. -/
theorem transitive_monodromy {d n : ℕ} (P : Projection d n) (z : regularBase P)
    (e e' : ((regularBase P).restrictPreimage (baseMap P)) ⁻¹' {z}) :
    ∃ γ : Path z z, (covering_regular P).isCoveringMap_restrictPreimage.monodromy (.mk γ) e = e' := by
  have cov := (covering_regular P).isCoveringMap_restrictPreimage
  let _ := isPathConnected_iff_pathConnectedSpace.mp (pathConnected_regular P)
  let δ := PathConnectedSpace.somePath e.val e'.val
  let γ : Path z z := (δ.map cov.continuous).cast e.property.symm e'.property.symm
  refine ⟨γ,Subtype.ext ?_⟩
  exact (cov.monodromy_eq_apply_one (Γ := δ.toContinuousMap) (γ := γ) (e := e) rfl δ.source).trans δ.target

end Submission.Obl.Piccirillo__bandWordOfBraidedBoundary.Sheets
