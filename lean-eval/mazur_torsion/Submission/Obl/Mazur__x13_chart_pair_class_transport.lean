import Submission.Lib.LevelThirteenDescent
import Submission.Lib.LevelThirteenChartPairs
import Submission.Obl.Mazur__x13_chart_pair_class_transport.IntegralChart
import Submission.Obl.Mazur__x13_chart_pair_class_transport.Colength
namespace Submission.Obl.Mazur__x13_chart_pair_class_transport
open Polynomial Submission.Lib.LevelThirteenDescent Submission.Lib.LevelThirteenChartPairs
attribute [local instance] affine_isDomain chart_int_domain
private abbrev B := Chart ℤ
private theorem affine_int_unit {d : ℤ} (hd : d ≠ 0) : IsUnit (d : AffineRing) := by
  simpa using (isUnit_iff_ne_zero.mpr (Int.cast_ne_zero.mpr hd : (d:ℚ) ≠ 0)).map
    (algebraMap ℚ AffineRing)
/-- Changing the ideal representative costs no precision. Clear a common denominator
of the two sections and remove the largest power of two from their first coordinate. -/
theorem chartPair_of_same {I J : Ideal AffineRing} (hI : I ≠ ⊥) (hJ : J ≠ ⊥)
    (hclass : SameIdealClass I J) {u w : B} {k m : ℕ} (hpair : ChartPair J k u w m) :
    ∃ U W : B, ChartPair I k U W m := by
  obtain ⟨a,b,hab⟩ := hclass
  have ha := mem_nonZeroDivisors_iff_ne_zero.mp a.prop
  have hb := mem_nonZeroDivisors_iff_ne_zero.mp b.prop
  obtain ⟨huJ,hwJ,hprim,hcon,hbound⟩ := hpair
  have move (t : AffineRing) (ht : t ∈ J) : ∃ z ∈ I, (a:AffineRing)*z = (b:AffineRing)*t := by
    apply Ideal.mem_span_singleton_mul.mp
    rw [hab]
    exact Ideal.mem_span_singleton_mul.mpr ⟨t,ht,rfl⟩
  obtain ⟨p,hp,hpe⟩ := move _ huJ
  obtain ⟨q,hq,hqe⟩ := move _ hwJ
  obtain ⟨d,U,W,hd,hU,hW⟩ := clear_chart_pair p q
  have hdu := affine_int_unit hd
  have hUne : U ≠ 0 := by
    intro he
    rw [he, map_zero, eq_comm, mul_eq_zero] at hU
    obtain rfl := hU.resolve_left hdu.ne_zero
    rw [mul_zero,eq_comm,mul_eq_zero] at hpe
    exact hprim ((integral_toAffine_injective ((hpe.resolve_left hb).trans (map_zero _).symm)) ▸ dvd_zero _)
  have hcross : u*W = U*w := by
    apply integral_toAffine_injective
    rw [map_mul,map_mul,hW,hU]
    apply mul_left_cancel₀ ha
    linear_combination (d:AffineRing) * toAffine u * hqe - (d:AffineRing) * toAffine w * hpe
  obtain ⟨s,U₀,W₀,hs,ht,hpr,hc⟩ := normalize_chart_pair hprim hUne hcross hcon
  have hus : (2:AffineRing)^s * toAffine U₀ = (d:AffineRing)*p := by
    simpa only [hs, map_mul,map_pow,map_ofNat] using hU
  have hws : (2:AffineRing)^s * toAffine W₀ = (d:AffineRing)*q := by
    simpa only [ht, map_mul,map_pow,map_ofNat] using hW
  have h2 : IsUnit ((2:AffineRing)^s) := (affine_int_unit (d := 2) (by decide)).pow s
  refine ⟨U₀,W₀,?_,?_,hpr,hc,?_⟩
  · apply (I.unit_mul_mem_iff_mem h2).mp
    rw [hus]
    exact I.mul_mem_left _ hp
  · apply (I.unit_mul_mem_iff_mem h2).mp
    rw [hws]
    exact I.mul_mem_left _ hq
  by_cases hz : W₀ = 0
  · simp [hz]
  let L := (a:AffineRing)*2^s
  let R := (d:AffineRing)*(b:AffineRing)
  have hL : L ≠ 0 := mul_ne_zero ha h2.ne_zero
  have hR : R ≠ 0 := mul_ne_zero hdu.ne_zero hb
  have heq : L*toAffine W₀ = R*toAffine w := by
    dsimp [L,R]
    rw [mul_assoc,hws]
    linear_combination (d:AffineRing)*hqe
  have h₀ : toAffine W₀ ≠ 0 := integral_toAffine_injective.ne_iff' (map_zero _ ) |>.mpr hz
  have hw₀ : toAffine w ≠ 0 := fun h ↦ (mul_ne_zero hL h₀) (by simpa [h] using heq)
  have hN := congrArg (fun t : AffineRing ↦ t.norm.natDegree) heq
  change (QuadraticAlgebra.norm (L * toAffine W₀)).natDegree = _ at hN
  rw [map_mul QuadraticAlgebra.norm L (toAffine W₀),natDegree_mul (affine_norm_ne_zero hL) (affine_norm_ne_zero h₀)] at hN
  change _ = (QuadraticAlgebra.norm (R * toAffine w)).natDegree at hN
  rw [map_mul QuadraticAlgebra.norm R (toAffine w),natDegree_mul (affine_norm_ne_zero hR) (affine_norm_ne_zero hw₀),
    degree_toAffine_norm,degree_toAffine_norm] at hN
  have hclass' : Ideal.span {L} * I = Ideal.span {R} * J := by
    dsimp only [L,R]
    rw [Ideal.span_singleton_mul_right_unit h2,Ideal.span_singleton_mul_left_unit hdu,hab]
  have he := congrArg colength hclass'
  rw [colength_span_mul hL hI,colength_span_mul hR hJ] at he
  omega
end Submission.Obl.Mazur__x13_chart_pair_class_transport
open Submission.Lib.LevelThirteenDescent Submission.Lib.LevelThirteenChartPairs
open Submission.Obl.Mazur__x13_chart_pair_class_transport
theorem Submission.Mazur.x13_chart_pair_class_transport : ∀ I J : Ideal AffineRing, I ≠ ⊥ →
    SameIdealClass I J → ∀ (k : ℕ) (u w : Chart ℤ) (m : ℕ), ChartPair J (k + 1) u w m →
    ∃ a b : Chart ℤ, ChartPair I (k + 1) a b m := by
  intro I J hI h k u w m hp
  have := affine_isDomain
  have hJ : J ≠ ⊥ := by
    rintro rfl
    obtain ⟨c,d,he⟩ := h
    exact (mul_ne_zero (Ideal.span_singleton_eq_bot.not.mpr (nonZeroDivisors.ne_zero c.prop)) hI)
      (by simpa using he)
  exact chartPair_of_same hI hJ h hp
