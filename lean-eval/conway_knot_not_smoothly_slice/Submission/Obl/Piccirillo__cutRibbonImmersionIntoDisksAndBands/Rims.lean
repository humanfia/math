import Submission.Obl.Piccirillo__exciseMinimaOfMorseDisk.Holes
import Submission.Obl.Piccirillo__matchSplitRims.Parameters
import Submission.Lib.BranchedCoverSheets.SheetCharts

namespace Submission.Obl.Piccirillo__cutRibbonImmersionIntoDisksAndBands

open Set Function Filter Topology Metric LeanEval.KnotTheory
open Submission.Lib.RibbonSurface Submission.Lib.RibbonBoundary
open Submission.Obl.Piccirillo__exciseMinimaOfMorseDisk
open scoped ContDiff Manifold

noncomputable section

def DefiningAt (K R : Set Plane) (p : Plane) : Prop :=
  ∃ f : Plane → ℝ, ContDiff ℝ ∞ f ∧ f p = 0 ∧ fderiv ℝ f p ≠ 0 ∧
    ∀ᶠ x in 𝓝 p, (x ∈ K ↔ 0 ≤ f x) ∧ (x ∈ R ↔ f x = 0)

theorem DefiningAt.frontier {K R : Set Plane} {p : Plane} (h : DefiningAt K R p) :
    p ∈ frontier K := by
  obtain ⟨f,sf,fp,reg,germ⟩ := h
  refine ⟨subset_closure (germ.self_of_nhds.1.mpr fp.ge),fun hi => reg ?_⟩
  have loc : IsLocalMin f p := by
    filter_upwards [germ,mem_interior_iff_mem_nhds.mp hi] with x hx hx'
    exact fp ▸ hx.1.mp hx'
  exact loc.fderiv_eq_zero

theorem DefiningAt.map {K R : Set Plane} {p : Plane} (h : DefiningAt K R p)
    (e : Plane ≃ₘ[ℝ] Plane) : DefiningAt (e '' K) (e '' R) (e p) := by
  obtain ⟨f,sf,fp,reg,go⟩ := h
  have se := e.symm.contMDiff.contDiff
  refine ⟨f ∘ e.symm,sf.comp se,by simpa using fp,?_,?_⟩
  · intro hz
    have eq : (f ∘ e.symm) ∘ e = f := funext fun x => by simp
    apply reg
    have dd := fderiv_comp p ((sf.comp se).differentiable (by decide) (e p)) (e.contMDiff.contDiff.differentiable (by decide) p)
    rw [eq,hz] at dd; simpa using dd
  · have ev : Tendsto e.symm (𝓝 (e p)) (𝓝 (e.symm (e p))) := e.symm.continuous.continuousAt
    rw [e.symm_apply_apply] at ev
    filter_upwards [ev.eventually go] with x hx
    change (_ ↔ 0 ≤ f (e.symm x)) ∧ (_ ↔ f (e.symm x) = 0)
    have im (S : Set Plane) : x ∈ e '' S ↔ e.symm x ∈ S := by
      constructor
      · rintro ⟨v,hv,rfl⟩; simpa using hv
      · exact fun h => ⟨_,h,e.apply_symm_apply x⟩
    exact ⟨(im K).trans hx.1,(im R).trans hx.2⟩

private def radiusH (d : ℕ) : ℝ := 4*unitLen d

private theorem radiusH_pos (d : ℕ) : 0 < radiusH d := mul_pos (by norm_num) (unitLen_pos d)

private theorem margin_regular (c p : Plane) (r : ℝ) (hr : 0 < r)
    (he : planeDist p c = r) : fderiv ℝ (capSquaredDist c) p ≠ 0 := by
  intro hz
  have v := capSquaredDist_radial c p
  rw [hz,zero_apply,← planeDist_sq,he] at v
  nlinarith

private theorem sep_hole {d : ℕ} {i j : Fin d} {p : Plane}
    (hp : planeDist p (center i) ≤ radiusH d) (hij : i ≠ j) :
    radiusH d < planeDist p (center j) := by
  by_contra! hj
  exact Set.disjoint_left.mp (patchDisk_disjoint hij)
    (patchDisk_mono i (by norm_num : (4:ℝ)≤7) hp)
    (patchDisk_mono j (by norm_num : (4:ℝ)≤7) hj)

theorem defined_rim {d : ℕ} {p : Plane} (h : p ∈ rim d) :
    DefiningAt (domain d) (rim d) p := by
  rcases rim_iff.mp h with outer | ⟨i,inner⟩
  · have ho := circle_iff_dist.mp outer
    have far (i : Fin d) : radiusH d < planeDist p (center i) := by
      by_contra! hx
      have ht := openDisk_iff_dist.mp (patchDisk_interior i (patchDisk_mono i (by norm_num : (4:ℝ) ≤ 7) hx))
      linarith
    have ev : ∀ᶠ x in 𝓝 p, ∀ i : Fin d, radiusH d < planeDist x (center i) := Filter.eventually_all.mpr fun i => (isOpen_lt continuous_const
      (planeDist_cont (center i))).mem_nhds (far i)
    let f (x : Plane) := 1 - capSquaredDist 0 x
    have sf : ContDiff ℝ ∞ f := contDiff_const.sub (capSquaredDist_smooth 0)
    refine ⟨f,sf,?_,?_,?_⟩
    · dsimp [f]; rw [← planeDist_sq,ho]; norm_num
    · have der := ((hasFDerivAt_const (1:ℝ) p).sub
        ((capSquaredDist_smooth 0).differentiable (by decide) p).hasFDerivAt).fderiv
      change fderiv ℝ ((fun _ : Plane => (1:ℝ)) - capSquaredDist 0) p ≠ 0
      rw [der,zero_sub,neg_ne_zero]
      exact margin_regular _ _ _ zero_lt_one ho
    · filter_upwards [ev] with x hx
      rw [domain_iff,rim_iff,disk_iff_dist,circle_iff_dist]
      have ge (i) := (hx i).le
      have n (i) := (hx i).ne'
      dsimp only [f]
      rw [← planeDist_sq]
      constructor
      · constructor
        · intro ⟨h0,_⟩
          nlinarith [planeDist_nonneg x 0]
        · intro hh; exact ⟨by nlinarith [planeDist_nonneg x 0],ge⟩
      · constructor
        · rintro (h0 | ⟨i,eq⟩)
          · rw [h0]; norm_num
          · exact (n i eq).elim
        · intro hh; left; nlinarith [planeDist_nonneg x 0]
  · have hi : planeDist p (center i) = radiusH d := inner
    have inside := openDisk_iff_dist.mp (patchDisk_interior i (patchDisk_mono i
      (by norm_num : (4:ℝ) ≤ 7) hi.le))
    have other : ∀ᶠ x in 𝓝 p, ∀ j : Fin d, j ≠ i → radiusH d < planeDist x (center j) := by
      apply Filter.eventually_all.mpr
      intro j
      by_cases hji : j = i
      · exact .of_forall fun _ n => (n hji).elim
      · have ev : ∀ᶠ x in 𝓝 p, radiusH d < planeDist x (center j) :=
          (isOpen_lt continuous_const (planeDist_cont _)).mem_nhds (sep_hole hi.le (Ne.symm hji))
        exact ev.mono fun _ h _ => h
    let f (x : Plane) := capSquaredDist (center i) x - radiusH d ^ 2
    refine ⟨f,(capSquaredDist_smooth _).sub contDiff_const,?_,?_,?_⟩
    · dsimp [f]; rw [← planeDist_sq,hi,sub_self]
    · change fderiv ℝ (fun x => capSquaredDist (center i) x - _) p ≠ 0
      rw [fderiv_sub_const]
      exact margin_regular _ _ _ (radiusH_pos _) hi
    · filter_upwards [other, (isOpen_lt (planeDist_cont 0) continuous_const).mem_nhds inside] with x hx h0
      rw [domain_iff,rim_iff,disk_iff_dist,circle_iff_dist]
      dsimp only [f]; rw [← planeDist_sq]
      have nonneg := planeDist_nonneg x (center i)
      have pos := radiusH_pos d
      constructor
      · constructor
        · intro ⟨_,all⟩
          have h1 : radiusH d ≤ _ := all i
          nlinarith
        · intro h1
          refine ⟨h0.le,fun j => ?_⟩
          by_cases ji : j = i
          · subst j
            change radiusH d ≤ _
            nlinarith
          · exact (hx _ ji).le
      · constructor
        · rintro (eq | ⟨j,eq⟩)
          · exact (h0.ne eq).elim
          · by_cases ji : j = i
            · subst j; simp [eq,radiusH]
            · exact ((hx j ji).ne' eq).elim
        · intro h1; right; exact ⟨i,by change _ = radiusH d; nlinarith⟩

theorem frontier_rim (d : ℕ) : frontier (domain d) = rim d := by
  refine Subset.antisymm (fun x hx => ?_) (fun _ hx => (defined_rim hx).frontier)
  by_contra n
  exact hx.2 (mem_interior_iff_mem_nhds.mpr (Lib.BranchedCoverSheets.interior_nhds
    ((Lib.BranchedCoverSheets.domain_compact d).isClosed.frontier_subset hx) n))

def clock {d : ℕ} : Option (Fin d) → ℝ → Plane
  | none => unitCircle
  | some i => hole i ∘ unitCircle

theorem clock_smooth {d : ℕ} (i : Option (Fin d)) : ContDiff ℝ ∞ (clock i) := by
  have s : ContDiff ℝ ∞ unitCircle := by unfold unitCircle; fun_prop
  cases i with
  | none => exact s
  | some i => exact (hole_smooth i).comp s

theorem clock_reg {d : ℕ} (i : Option (Fin d)) (t : ℝ) :
    Injective (fderiv ℝ (clock i) t) := by
  have v : HasDerivAt unitCircle
      (-Real.sin (2*Real.pi*t)*(2*Real.pi), Real.cos (2*Real.pi*t)*(2*Real.pi)) t := by
    have a := (hasDerivAt_id t).const_mul (2*Real.pi)
    unfold unitCircle
    simpa using a.cos.prodMk a.sin
  have ne : deriv unitCircle t ≠ 0 := by
    rw [v.deriv]; intro eq
    obtain ⟨s,c⟩ := Prod.mk.inj eq
    have z : 2*Real.pi ≠ 0 := by positivity
    have s0 := (mul_eq_zero.mp s).resolve_right z
    have c0 := (mul_eq_zero.mp c).resolve_right z
    have := Real.sin_sq_add_cos_sq (2*Real.pi*t)
    rw [neg_eq_zero.mp s0,c0] at this
    norm_num at this
  have inj : Injective (fderiv ℝ unitCircle t) := by
    rw [v.hasFDerivAt.fderiv]
    exact fun x y e => smul_left_injective ℝ (v.deriv ▸ ne) e
  cases i with
  | none => exact inj
  | some i =>
    change Injective (fderiv ℝ (hole i ∘ unitCircle) t)
    rw [fderiv_comp t ((hole_smooth i).differentiable (by decide) _) (v.differentiableAt)]
    exact (hole_reg i _).comp inj

theorem clock_cover (d : ℕ) :
    (⋃ i : Option (Fin d), clock i '' Icc (0 : ℝ) 1) = rim d := by
  have base : unitCircle '' Icc (0 : ℝ) 1 = circle1 := by
    simpa [Piccirillo__matchSplitRims.unitCircle_range] using
      Piccirillo__matchSplitRims.unitCircle_simpleLoop.per.image_Icc zero_lt_one 0
  rw [iUnion_option]
  simp only [clock,image_comp,base,rim]

theorem clock_mem {d : ℕ} (i : Option (Fin d)) (t : ℝ) : clock i t ∈ rim d := by
  have ht : unitCircle t ∈ circle1 :=
    Piccirillo__matchSplitRims.unitCircle_range ▸ mem_range_self t
  cases i with
  | none => exact Or.inl ht
  | some i => exact Or.inr (mem_iUnion_of_mem i (mem_image_of_mem _ ht))

end
end Submission.Obl.Piccirillo__cutRibbonImmersionIntoDisksAndBands
