import Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five.ChartComplex
import Mathlib.RingTheory.TensorProduct.IsBaseChangeRightExact
import Mathlib.RingTheory.Spectrum.Prime.FreeLocus
import Mathlib.RingTheory.LocalRing.Module
import Mathlib.RingTheory.Spectrum.Prime.Module
namespace Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five.ChartComplex
open scoped TensorProduct
noncomputable section
variable {R : Type*} [CommRing R]
variable {V W : Type*} [AddCommGroup V] [AddCommGroup W] [Module R V] [Module R W]
theorem exact_retract (d : V →ₗ[R] W) (s : W →ₗ[R] V) (hs : d.comp s = .id) :
    Function.Exact s (retract d s hs) := by
  intro v
  constructor
  · intro hv
    have eq : v - s (d v) = 0 := congrArg Subtype.val hv
    exact ⟨d v, (sub_eq_zero.mp eq).symm⟩
  · rintro ⟨w,rfl⟩
    apply Subtype.ext
    change s w - s (d (s w)) = 0
    rw [show d (s w) = w from DFunLike.congr_fun hs w, sub_self]
variable {S : Type*} [CommRing S] [Algebra R S]
  {V' W' : Type*} [AddCommGroup V'] [AddCommGroup W'] [Module R V'] [Module R W']
  [Module S V'] [Module S W'] [IsScalarTower R S V'] [IsScalarTower R S W']
  (d : V →ₗ[R] W) (d' : V' →ₗ[S] W') (u : V →ₗ[R] V') (v : W →ₗ[R] W')
  (h : ∀ x, d' (u x) = v (d x))
def kernelMap : d.ker →ₗ[R] d'.ker :=
  (u.comp d.ker.subtype).codRestrict (d'.ker.restrictScalars R) fun x => by
    change d' (u x) = 0
    rw [h, LinearMap.mem_ker.mp x.prop, map_zero]
theorem split_baseChange (hu : IsBaseChange S u) (hv : IsBaseChange S v)
    (s : W →ₗ[R] V) (hs : d.comp s = .id) :
    (∃ t : W' →ₗ[S] V', d'.comp t = .id) ∧ IsBaseChange S (kernelMap d d' u v h) := by
  let t := hv.lift (u.comp s)
  have ht (w : W) : t (v w) = u (s w) := hv.lift_eq _ _
  have hds (w : W) : d (s w) = w := DFunLike.congr_fun hs w
  have hts : d'.comp t = LinearMap.id := by
    apply hv.algHom_ext
    intro w
    change d' (t (v w)) = v w
    rw [ht,h,hds]
  refine ⟨⟨t,hts⟩,?_⟩
  apply IsBaseChange.of_right_exact S v u (kernelMap d d' u v h)
    (f := s) (g := retract d s hs) (f' := t) (g' := retract d' t hts)
  · ext w; exact (ht w).symm
  · ext x
    change u (x - s (d x)) = u x - t (d' (u x))
    rw [map_sub, h, ht]
  · exact hv
  · exact hu
  · exact exact_retract d s hs
  · exact fun x => ⟨x, retract_subtype d s hs x⟩
  · exact exact_retract d' t hts
  · exact fun x => ⟨x, retract_subtype d' t hts x⟩
def cokernelMap : (W ⧸ d.range) →ₗ[R] (W' ⧸ d'.range) :=
  d.range.liftQ ((d'.range.mkQ.restrictScalars R).comp v) (by
    rintro w ⟨x,rfl⟩
    apply (Submodule.Quotient.mk_eq_zero _).mpr
    exact ⟨u x,h x⟩)
theorem cokernel_baseChange (hu : IsBaseChange S u) (hv : IsBaseChange S v) :
    IsBaseChange S (cokernelMap d d' u v h) := by
  apply IsBaseChange.of_right_exact S u v (cokernelMap d d' u v h)
    (f := d) (g := d.range.mkQ) (f' := d') (g' := d'.range.mkQ)
  · ext x; exact (h x).symm
  · ext x; rfl
  · exact hu
  · exact hv
  · exact fun x => Submodule.Quotient.mk_eq_zero _
  · exact d.range.mkQ_surjective
  · exact fun x => Submodule.Quotient.mk_eq_zero _
  · exact d'.range.mkQ_surjective
theorem surjective_iff_cokernel (d : V →ₗ[R] W) :
    Function.Surjective d ↔ Subsingleton (W ⧸ d.range) := by
  rw [← LinearMap.range_eq_top, Submodule.Quotient.subsingleton_iff]
include h in
/-- This description uses the actual base-changed differential, even when
the test ring is a nonflat field extension or has nilpotents. -/
theorem surjective_iff (hu : IsBaseChange S u) (hv : IsBaseChange S v) :
    Function.Surjective d' ↔ Subsingleton (S ⊗[R] (W ⧸ d.range)) := by
  rw [surjective_iff_cokernel]
  exact (cokernel_baseChange d d' u v h hu hv).equiv.toEquiv.subsingleton_congr.symm
include h in
theorem equiv_commutes (hu : IsBaseChange S u) (hv : IsBaseChange S v) (x : S ⊗[R] V) :
    d' (hu.equiv x) = hv.equiv (d.baseChange S x) := by
  have eq : d'.comp hu.equiv.toLinearMap = hv.equiv.toLinearMap.comp (d.baseChange S) := by
    ext y
    simp [hu.equiv_tmul, hv.equiv_tmul, h]
  exact DFunLike.congr_fun eq x
include h in
theorem surjective_baseChange_iff (hu : IsBaseChange S u) (hv : IsBaseChange S v) :
    Function.Surjective (d.baseChange S) ↔ Function.Surjective d' := by
  have eq := equiv_commutes d d' u v h hu hv
  constructor
  · intro hs w
    obtain ⟨x,hx⟩ := hs (hv.equiv.symm w)
    exact ⟨hu.equiv x, by rw [eq, hx, LinearEquiv.apply_symm_apply]⟩
  · intro hs w
    obtain ⟨x,hx⟩ := hs (hv.equiv w)
    exact ⟨hu.equiv.symm x,hv.equiv.injective (by rwa [← eq,LinearEquiv.apply_symm_apply])⟩
/-- The actual base-changed kernel agrees with the kernel of the
base-changed differential, whether or not the cokernel vanishes. -/
def equivFiberKernel (hu : IsBaseChange S u) (hv : IsBaseChange S v) :
    (d.baseChange S).ker ≃ₗ[S] d'.ker := by
  let eq := equiv_commutes d d' u v h hu hv
  let m := (hu.equiv.toLinearMap.comp (d.baseChange S).ker.subtype).codRestrict d'.ker fun x => by
    change d' (hu.equiv x) = 0
    rw [eq,LinearMap.mem_ker.mp x.prop,map_zero]
  apply LinearEquiv.ofBijective m
  refine ⟨fun x y he => Subtype.ext (hu.equiv.injective (congrArg (fun z : d'.ker => (z : V')) he)),fun x => ?_⟩
  refine ⟨⟨hu.equiv.symm x,?_⟩,Subtype.ext (hu.equiv.apply_symm_apply x)⟩
  apply hv.equiv.injective
  rw [← eq, LinearEquiv.apply_symm_apply, map_zero]
  exact x.prop
/-- Surjectivity on the residue field is an open condition for a
differential with finite cokernel, even if its two terms are infinite. -/
theorem isOpen_fiber_surjective (d : V →ₗ[R] W) [Module.Finite R (W ⧸ d.range)] :
    IsOpen {p : PrimeSpectrum R | Function.Surjective (d.baseChange p.asIdeal.ResidueField)} := by
  convert! (Module.isClosed_support (R := R) (M := W ⧸ d.range)).isOpen_compl using 1
  ext p
  change Function.Surjective _ ↔ p ∉ Module.support R (W ⧸ d.range)
  rw [Module.mem_support_iff_nontrivial_residueField_tensorProduct, not_nontrivial_iff_subsingleton]
  let K := p.asIdeal.ResidueField
  exact surjective_iff d (d.baseChange K) (TensorProduct.mk R K V 1)
    (TensorProduct.mk R K W 1) (fun x => by simp)
    (TensorProduct.isBaseChange R V K) (TensorProduct.isBaseChange R W K)
end
end Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five.ChartComplex
