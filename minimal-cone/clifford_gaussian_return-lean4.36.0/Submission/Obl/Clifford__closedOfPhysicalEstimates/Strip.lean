import Submission.Obl.Clifford__closedOfPhysicalEstimates.Simplex
import Submission.Obl.Clifford__closedOfPhysicalEstimates.Patch

/-! # Straightening a strip down to its tip -/
open Set Filter
open scoped ContDiff Topology
open Submission.Lib.CliffordGraph
open Submission.Lib.CliffordEven.Seeley (divide_axis)
set_option autoImplicit false
noncomputable section
namespace Submission.Obl.Clifford__closedOfPhysicalEstimates.Patch
open Cap (arc radius)

variable {c a : ℝ → ℝ}

structure RegularCap (c : ℝ → ℝ) : Prop where
  smooth : ContDiffOn ℝ ∞ c (Icc 0 1)
  zero : c 0 = 0
  lower : ∃ δ : ℝ, 0 < δ ∧ ∀ r ∈ Icc (0:ℝ) 1, δ*r ≤ c r

structure Scale (c a : ℝ → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ a
  pos : ∀ r, 0 < a r
  mult : ∀ r ∈ Icc (0:ℝ) 1, r * a r = c r

theorem RegularCap.scale (hc : RegularCap c) : ∃ a, Scale c a := by
  obtain ⟨C,hC,he⟩ := Simplex.interval hc.smooth
  have h₀ : C 0 = 0 := (he (left_mem_Icc.mpr zero_le_one)).trans hc.zero
  obtain ⟨A,hA,ha⟩ := divide_axis (f := fun z => C z.1)
    (hC.comp contDiff_fst) (fun _ => h₀)
  let a := fun x : ℝ => 2 * A (x,0)
  have hs : ContDiff ℝ ∞ a := contDiff_const.mul (hA.comp₂ contDiff_id contDiff_const)
  have hm (x : ℝ) (hx : x ∈ Icc (0:ℝ) 1) : x * a x = c x := by
    rw [← he hx,← show (2*x) * A (x,0) = C x from ha (x,0)]
    dsimp [a]
    ring
  obtain ⟨δ,hδ,hl⟩ := hc.lower
  have hp (x : ℝ) (hx : x ∈ Icc (0:ℝ) 1) : 0 < a x := by
    have hI : Icc (0:ℝ) 1 = closure (Ioc (0:ℝ) 1) := (closure_Ioc zero_lt_one.ne).symm
    apply hδ.trans_le
    rw [hI] at hx
    refine closure_minimal (s := Ioc (0:ℝ) 1) ?_
      (isClosed_le (continuous_const (y := δ)) hs.continuous) hx
    intro y hy
    have hh := hl y ⟨hy.1.le,hy.2⟩
    rw [← hm y ⟨hy.1.le,hy.2⟩,mul_comm δ] at hh
    exact (mul_le_mul_iff_right₀ hy.1).mp hh
  obtain ⟨b,hb,hd,_⟩ := (isClosed_Icc (a := (0:ℝ)) (b := 1)).isOpen_compl.exists_contDiff_support_eq
    (n := ⊤)
  have hn (x : ℝ) : 0 < a x ^ 2 + b x ^ 2 := by
    by_cases hx : x ∈ Icc (0:ℝ) 1
    · exact add_pos_of_pos_of_nonneg (sq_pos_of_pos (hp _ hx)) (sq_nonneg _)
    have ht : b x ≠ 0 := show x ∈ Function.support b by rw [hb]; exact hx
    exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero ht)
  refine ⟨fun x => √(a x^2 + b x^2),
    ((hs.pow 2).add (hd.pow 2)).sqrt (fun x => (hn x).ne'),
    fun x => Real.sqrt_pos.mpr (hn x),?_⟩
  intro r hr
  have ht : b r = 0 := Function.notMem_support.mp (by rw [hb]; exact not_not.mpr hr)
  simp [ht,Real.sqrt_sq (hp _ hr).le,hm r hr]

def inflate (a : ℝ → ℝ) (x : Base) := arc x.1 (x.2 * a x.1)
def shrink (a : ℝ → ℝ) (z : Base) : Base := (radius z,z.2 / a (radius z))

theorem Scale.inflate_smooth (h : Scale c a) : ContDiff ℝ ∞ (inflate a) := by
  unfold inflate arc
  have ha := h.smooth
  fun_prop

theorem Scale.shrink_smooth (h : Scale c a) : ContDiff ℝ ∞ (shrink a) := by
  have hr : ContDiff ℝ ∞ radius := contDiff_fst.add (contDiff_snd.pow 2)
  exact hr.prodMk (contDiff_snd.div (h.smooth.comp hr) fun _ => (h.pos _).ne')

theorem Scale.roundtrip (h : Scale c a) (z : Base) : inflate a (shrink a z) = z := by
  simp only [inflate,shrink,arc,div_mul_cancel₀ _ (h.pos _).ne']
  simp [radius]

theorem Scale.region_iff (h : Scale c a) (z : Base) :
    z ∈ region c ↔ shrink a z ∈ Simplex.triangle := by
  change _ ↔ |z.2 / a (radius z)| ≤ radius z ∧ radius z ≤ 1
  rw [abs_div,abs_of_pos (h.pos _)]
  constructor
  · intro hz
    exact ⟨(div_le_iff₀ (h.pos _)).mpr ((h.mult _ hz.1).symm ▸ hz.2),hz.1.2⟩
  rintro ⟨hh,hz⟩
  have hr : radius z ∈ Icc (0:ℝ) 1 := ⟨(div_nonneg (abs_nonneg _) (h.pos _).le).trans hh,hz⟩
  exact ⟨hr,by rw [← h.mult _ hr]; exact (div_le_iff₀ (h.pos _)).mp hh⟩

theorem Scale.maps (h : Scale c a) : MapsTo (inflate a) Simplex.triangle (region c) := by
  intro x hx
  have he : radius (inflate a x) = x.1 := sub_add_cancel _ _
  have hr : x.1 ∈ Icc (0:ℝ) 1 := ⟨(abs_nonneg _).trans hx.1,hx.2⟩
  refine ⟨he.symm ▸ hr,?_⟩
  rw [he,← h.mult _ hr]
  change |x.2 * a x.1| ≤ _
  rw [abs_mul,abs_of_pos (h.pos _)]
  exact mul_le_mul_of_nonneg_right hx.1 (h.pos _).le

theorem RegularCap.extend (h : RegularCap c) {g : Scalar} (hg : ContDiffOn ℝ ∞ g (region c)) :
    ∃ G : Scalar, ContDiff ℝ ∞ G ∧ EqOn G g (region c) := by
  obtain ⟨a,ha⟩ := h.scale
  obtain ⟨F,hF,hf⟩ := Simplex.extend (hg.comp ha.inflate_smooth.contDiffOn ha.maps)
  refine ⟨F ∘ shrink a,hF.comp ha.shrink_smooth,fun z hz => ?_⟩
  rw [Function.comp_apply,hf ((ha.region_iff _).mp hz),Function.comp_apply,ha.roundtrip]

theorem triangle_unique : UniqueDiffOn ℝ Simplex.triangle := by
  apply uniqueDiffOn_convex
  · intro x hx y hy a b ha hb hab
    change |a*x.2 + b*y.2| ≤ a*x.1 + b*y.1 ∧ a*x.1 + b*y.1 ≤ 1
    constructor
    · apply le_trans (abs_add_le _ _)
      rw [abs_mul,abs_mul,abs_of_nonneg ha,abs_of_nonneg hb]
      exact add_le_add (mul_le_mul_of_nonneg_left hx.1 ha) (mul_le_mul_of_nonneg_left hy.1 hb)
    · nlinarith [mul_le_mul_of_nonneg_left hx.2 ha,mul_le_mul_of_nonneg_left hy.2 hb]
  · have ho : IsOpen {z : Base | |z.2| < z.1 ∧ z.1 < 1} :=
      (isOpen_lt continuous_snd.abs continuous_fst).inter (isOpen_lt continuous_fst continuous_const)
    exact ⟨(1/2,0),mem_interior_iff_mem_nhds.mpr
      (mem_of_superset (ho.mem_nhds (show ((1/2,0) : Base) ∈ _ from by norm_num))
        (fun _ h => ⟨h.1.le,h.2.le⟩))⟩

theorem Scale.inverse (h : Scale c a) (z : Base) : shrink a (inflate a z) = z := by
  have he : radius (inflate a z) = z.1 := sub_add_cancel _ _
  rw [shrink,he]
  exact Prod.ext rfl (mul_div_cancel_right₀ _ (h.pos _).ne')

theorem RegularCap.unique (h : RegularCap c) : UniqueDiffOn ℝ (region c) := by
  obtain ⟨a,ha⟩ := h.scale
  have he : inflate a '' Simplex.triangle = region c := by
    refine Set.Subset.antisymm ha.maps.image_subset ?_
    exact fun z hz => ⟨_,(ha.region_iff _).mp hz,ha.roundtrip _⟩
  rw [← he]
  have hf := ha.inflate_smooth.differentiable (by simp)
  have hg := ha.shrink_smooth.differentiable (by simp)
  apply triangle_unique.image (f' := fderiv ℝ (inflate a)) (fun x _ => (hf x).hasFDerivAt.hasFDerivWithinAt)
  intro x _
  have hd := ((hf (shrink a (inflate a x))).hasFDerivAt.comp (inflate a x)
    (hg _).hasFDerivAt).fderiv
  rw [show inflate a ∘ shrink a = id from funext ha.roundtrip,fderiv_id,ha.inverse] at hd
  apply Function.Surjective.denseRange
  exact fun v => ⟨_,DFunLike.congr_fun hd.symm v⟩

end Submission.Obl.Clifford__closedOfPhysicalEstimates.Patch
