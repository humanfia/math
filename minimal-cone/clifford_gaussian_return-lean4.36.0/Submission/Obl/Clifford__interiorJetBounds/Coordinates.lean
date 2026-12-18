import Mathlib
import Submission.Lib.CliffordInterior
import Submission.Obl.Clifford__interiorJetBounds.Frame
import Submission.Obl.Clifford__radialParametrizations.Inverse

/-! Base coordinates on the interior zero section. -/

open CliffordGaussianReturn Filter Set
open scoped ContDiff Topology
open Submission.Lib.CliffordProfile Submission.Lib.CliffordGauge
  Submission.Lib.CliffordReturn Submission.Lib.CliffordInterior
  Submission.Obl.Clifford__interiorJetBounds.Frame
set_option autoImplicit false
noncomputable section
namespace Submission.Obl.Clifford__interiorJetBounds.Coordinates

variable {H : Profile} {p : Point}

def pair (H : Profile) (p : Point) : ℝ × ℝ := (H p, level p)

theorem pair_deriv (h : Admissible H) (hp : p ∈ base H) :
    fderiv ℝ (pair H) p = (fderiv ℝ H p).prod (fderiv ℝ level p) :=
  (((h.smooth.contDiffAt (isOpen_compl_singleton.mem_nhds (section_ne hp.1))).differentiableAt
    (by simp)).hasFDerivAt.prodMk (smooth_level.differentiable (by simp) p).hasFDerivAt).fderiv

theorem pair_surj (h : Admissible H) (ht : Transverse H) (hp : p ∈ base H) :
    Function.Surjective (fderiv ℝ (pair H) p) := by
  rintro ⟨a,b⟩
  let v : Point := (normal H p,0)
  let t := a / fderiv ℝ H p v
  refine ⟨t • v + ((b - t * fderiv ℝ level p v)/2) • radial p,?_⟩
  rw [pair_deriv h hp, ContinuousLinearMap.prod_apply]
  apply Prod.ext
  · change fderiv ℝ H p _ = a
    rw [map_add, map_smul, map_smul, radial_ker h hp, smul_zero, add_zero, smul_eq_mul]
    exact div_mul_cancel₀ _ (transverse h ht hp).ne'
  · change fderiv ℝ level p _ = b
    rw [map_add,map_smul,map_smul,level_deriv hp.1, smul_eq_mul, smul_eq_mul]
    ring

open Module in
theorem plus_coords (L : Point →L[ℝ] ℝ × ℝ) (hs : Function.Surjective L) :
    ∃ A : Point →L[ℝ] Y, Function.Injective (A.prod L) := by
  let K := LinearMap.ker L.toLinearMap
  have hd : finrank ℝ K = finrank ℝ Y := by
    have h := LinearMap.finrank_range_add_finrank_ker L.toLinearMap
    rw [LinearMap.range_eq_top.mpr hs, finrank_top, finrank_prod, finrank_prod] at h
    change _ + finrank ℝ K = _ at h
    simp [X,E,Y] at h ⊢
    omega
  let e := LinearEquiv.ofFinrankEq K Y hd
  obtain ⟨f,hf⟩ := K.subtype.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr K.subtype_injective)
  refine ⟨LinearMap.toContinuousLinearMap (e.toLinearMap.comp f),?_⟩
  intro x y h
  have hl := congrArg Prod.snd h
  have he : e (f x) = e (f y) := congrArg Prod.fst h
  have hk : x-y ∈ K := by
    change L (x-y) = 0
    exact (map_sub L x y).trans (sub_eq_zero.mpr hl)
  have hv := DFunLike.congr_fun hf (⟨x-y,hk⟩ : K)
  change f (x-y) = ⟨x-y,hk⟩ at hv
  rw [map_sub, sub_eq_zero.mpr (e.injective he)] at hv
  exact sub_eq_zero.mp (congrArg Subtype.val hv.symm)

abbrev Params := Y × ℝ × ℝ

structure Patch (H : Profile) (p : Point) where
  A : Point →L[ℝ] Y
  q : Y → Point
  U : Set Y
  op : IsOpen U
  mem : A p ∈ U
  sm : ∀ y ∈ U, ContDiffAt ℝ ∞ q y
  pos : ∀ y ∈ U, 0 < (q y).2
  base_mem : ∀ y ∈ U, q y ∈ base H
  left : ∀ y ∈ U, A (q y) = y
  right : ∀ y ∈ U, ∀ᶠ z in 𝓝 (q y), z ∈ base H → q (A z) = z
  at_center : q (A p) = p

open Submission.Obl.Clifford__radialParametrizations (inverseCompact invertible)
open Module in
theorem exists_patch (h : Admissible H) (ht : Transverse H)
    (hp : p ∈ base H) (hp0 : 0 < p.2) : Nonempty (Patch H p) := by
  obtain ⟨A,hA⟩ := plus_coords _ (pair_surj h ht hp)
  let e : Params ≃L[ℝ] Point := ContinuousLinearEquiv.ofFinrankEq (by
    simp [Params, Point, X, Y, E,finrank_prod])
  let f := fun q => e (A q,pair H q)
  have hd : (fderiv ℝ f p).IsInvertible := by
    have hs : ContDiffAt ℝ ∞ (pair H) p :=
      (h.smooth.contDiffAt (isOpen_compl_singleton.mem_nhds (section_ne hp.1))).prodMk
        smooth_level.contDiffAt
    have hd := e.hasFDerivAt (x := (A p,pair H p)) |>.comp p
      (A.hasFDerivAt.prodMk (hs.differentiableAt (by simp)).hasFDerivAt)
    change (fderiv ℝ (e ∘ fun x => (A x, pair H x)) p).IsInvertible
    rw [hd.fderiv]
    exact invertible (e.injective.comp hA)
  have hs : ∀ᶠ z in 𝓝 p, ContDiffAt ℝ ∞ f z := by
    filter_upwards [isOpen_compl_singleton.mem_nhds (section_ne hp.1)] with z hz
    have hp' : ContDiffAt ℝ ∞ (pair H) z :=
      (h.smooth.contDiffAt (isOpen_compl_singleton.mem_nhds hz)).prodMk smooth_level.contDiffAt
    exact e.contDiff.contDiffAt.comp z (A.contDiff.contDiffAt.prodMk hp')
  obtain ⟨g,hl,hr⟩ := inverseCompact (f := f) (isCompact_singleton (x := p))
    (Set.injOn_singleton _ _) (by simpa using hs) (by simpa using hd)
  rw [nhdsSet_singleton] at hl
  rw [image_singleton,nhdsSet_singleton] at hr
  let l := fun y : Y => e (y,pair H p)
  let q := g ∘ l
  have he : q (A p) = p := hl.self_of_nhds
  have hl' : ContDiff ℝ ∞ l := e.contDiff.comp (contDiff_id.prodMk contDiff_const)
  have hq : ContinuousAt q (A p) := hr.self_of_nhds.2.continuousAt.comp
    (f := l) hl'.continuous.continuousAt
  have hp' : 0 < (q (A p)).2 := he.symm ▸ hp0
  obtain ⟨U,hU,ho,hm⟩ := mem_nhds_iff.mp
    ((((hl'.continuous.tendsto (A p)).eventually hr).and
      ((show Tendsto q (𝓝 (A p)) (𝓝 p) by simpa only [he] using hq.tendsto).eventually hl.eventually_nhds)).and
      (hq.snd.eventually (lt_mem_nhds hp')))
  have hu (y) (hy : y ∈ U) : (A (q y), pair H (q y)) = (y,pair H p) :=
    e.injective (hU hy).1.1.1
  have hb (z) (hz : z ∈ base H) : pair H z = ((0,1):ℝ × ℝ) := Prod.ext hz.2 hz.1.2
  refine ⟨⟨A,q,U,ho,hm,fun y hy => (hU hy).1.1.2.comp (f := l) y hl'.contDiffAt,
    fun _ hy => (hU hy).2,?_,fun y hy => ?_,?_,he⟩⟩
  · intro y hy
    have he' : pair H (q y) = (0,1) := (congrArg Prod.snd (hu y hy)).trans (hb p hp)
    exact ⟨⟨(hU hy).2.le,congrArg Prod.snd he'⟩,congrArg Prod.fst he'⟩
  · exact congrArg Prod.fst (hu y hy)
  · intro y hy
    filter_upwards [(hU hy).1.2] with z hz hz'
    change g (e (A z,pair H p)) = z
    rw [hb p hp,← hb z hz']
    exact hz

end Submission.Obl.Clifford__interiorJetBounds.Coordinates
