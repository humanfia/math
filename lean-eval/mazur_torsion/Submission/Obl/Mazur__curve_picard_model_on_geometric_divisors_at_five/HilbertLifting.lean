import Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five.HilbertBaseChange
namespace Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five.HilbertChart
open Module
open scoped TensorProduct
noncomputable section
variable {R A T : Type*} [CommRing R] [CommRing A] [CommRing T] [Algebra R A] [Algebra R T]
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {b : ι → A}
namespace Point
variable (p : Point R b T)
abbrev Quot := (T ⊗[R] A) ⧸ p.ideal
def quotientMap : A →ₐ[R] p.Quot := (Ideal.Quotient.mkₐ R p.ideal).comp Algebra.TensorProduct.includeRight
theorem coordinates_fromA (a : A) : p.coordinates (p.quotientMap a) = p.coeff a :=
  p.coordinates_mk _ |>.trans (p.coeff.liftBaseChange_one_tmul T a)
theorem reconstruct (x : p.Quot) : ∑ i, p.coordinates x i • p.quotientMap (b i) = x := by
  apply p.coordinates.injective
  ext j
  simp [Finset.sum_apply, p.coordinates_fromA, p.basis]
variable {p}
variable {B : Type*} [CommRing B] [Algebra T B] [Algebra R B] [IsScalarTower R T B]
/-- Quotient coefficients supplied by a map into a based finite algebra. -/
def ofBasis (f : A →ₐ[R] B) (e : Basis ι T B) (hb : ∀ j, e j = f (b j)) : Point R b T where
  coeff := (e.equivFun.toLinearMap.restrictScalars R).comp f.toLinearMap
  basis j i := by
    change e.repr (f (b j)) i = _
    rw [← hb, e.repr_self]
    simp [Finsupp.single_apply]
  product a d i := by
    change e.repr (f (a*d)) i = ∑ j, e.repr (f d) j * e.repr (f (a * b j)) i
    conv_lhs => rw [map_mul, ← e.sum_repr (f d), Finset.mul_sum, map_sum, Finsupp.finsetSum_apply]
    exact Finset.sum_congr rfl fun j _ => by simp [hb]
end Point
variable {B : Type*} [CommRing B] [Algebra T B] [Algebra R B]
variable {I : Ideal T} (p : Point R b (T ⧸ I))
variable (e : Basis ι T B) (g : B →ₐ[R] p.Quot)
variable (hs : ∀ t, g (algebraMap T B t) = algebraMap (T ⧸ I) p.Quot (Ideal.Quotient.mk I t))
variable (he : ∀ i, g (e i) = p.quotientMap (b i))
include hs he in
theorem coordinates_map (x : B) (i : ι) :
    p.coordinates (g x) i = Ideal.Quotient.mk I (e.repr x i) := by
  conv_lhs => rw [← e.sum_repr x, map_sum, map_sum, Finset.sum_apply]
  simp_rw [Algebra.smul_def, map_mul g, hs, ← Algebra.smul_def, he, map_smul,
    p.coordinates_fromA, Pi.smul_apply, smul_eq_mul, p.basis]
  simp
include hs he in
theorem cover_surjective : Function.Surjective g := by
  intro y
  choose v hv using fun i => Ideal.Quotient.mk_surjective (p.coordinates y i)
  refine ⟨∑ i, v i • e i, ?_⟩
  rw [map_sum]
  simp_rw [Algebra.smul_def, map_mul, hs, he, hv, ← Algebra.smul_def]
  exact p.reconstruct y
include hs he in
theorem cover_kernel_le : RingHom.ker g.toRingHom ≤ I.map (algebraMap T B) := by
  intro x hx
  have hg : g x = 0 := hx
  rw [← e.sum_repr x]
  apply Ideal.sum_mem
  intro i _
  have hm : e.repr x i ∈ I := Ideal.Quotient.eq_zero_iff_mem.mp (by
    rw [← coordinates_map p e g hs he, hg, map_zero, Pi.zero_apply])
  rw [Algebra.smul_def, mul_comm]
  exact Ideal.mul_mem_left _ _ (Ideal.mem_map_of_mem _ hm)
variable {V : Type*} [AddCommGroup V] [Module T V]
/-- A list of vectors reducing to a basis across a nilpotent ideal is again
a basis when the ambient module has the same rank. -/
theorem basis_of_congr (d : Basis ι T V) (w : ι → V) (hn : IsNilpotent I)
    (hw : ∀ j i, Ideal.Quotient.mk I (d.repr (w j) i) = if j = i then 1 else 0) :
    ∃ f : Basis ι T V, ∀ j, f j = w j := by
  let L := d.constr T w
  have h : (Ideal.Quotient.mk I).mapMatrix (LinearMap.toMatrix d d L) = 1 := by
    ext i j
    simp [L, LinearMap.toMatrix_apply, hw, Matrix.one_apply, eq_comm]
  have hu : IsUnit (LinearMap.toMatrix d d L).det := hn.isUnit_quotient_mk_iff.mp (by
    rw [RingHom.map_det, h, Matrix.det_one]
    exact isUnit_one)
  exact ⟨d.map (LinearEquiv.ofIsUnitDet hu), fun j => by
    rw [Basis.map_apply, LinearEquiv.ofIsUnitDet_apply]
    exact d.constr_basis T w j⟩
include hs he in
theorem lift_of_algebra [IsScalarTower R T B] [Algebra.FormallySmooth R A] (hn : IsNilpotent I) :
    ∃ q : Point R b T, q.map b (Ideal.Quotient.mkₐ R I) = p := by
  have hnil : IsNilpotent (RingHom.ker g.toRingHom) := by
    obtain ⟨n, hn⟩ := hn
    refine ⟨n, le_bot_iff.mp ((Ideal.pow_right_mono (cover_kernel_le p e g hs he) n).trans ?_)⟩
    rw [← Ideal.map_pow, show I ^ n = ⊥ from hn, Ideal.map_bot]
  let L := Algebra.FormallySmooth.liftOfSurjective p.quotientMap g (cover_surjective p e g hs he) hnil
  have hL (a : A) : g (L a) = p.quotientMap a :=
    Algebra.FormallySmooth.liftOfSurjective_apply ..
  obtain ⟨d, hd⟩ := basis_of_congr e (fun j => L (b j)) hn fun j i => by
    rw [← coordinates_map p e g hs he, hL, p.coordinates_fromA, p.basis]
  refine ⟨Point.ofBasis L d hd, ?_⟩
  ext a i
  change Ideal.Quotient.mk I (d.repr (L a) i) = p.coeff a i
  rw [← coordinates_map p d g hs (fun j => (congrArg g (hd j)).trans (hL _)), hL, p.coordinates_fromA]
end
end Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five.HilbertChart
