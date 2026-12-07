import Mathlib
namespace Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five
namespace LiftFlat
open Module Submodule
open scoped Pointwise TensorProduct
universe u v
noncomputable section
variable {A B M N : Type u} [CommRing A] [IsDomain A] [IsNoetherianRing A]
    [CommRing B] [Nontrivial B] [CommRing M] [Algebra A M] [Module.Finite A M]
    [CommRing N] [Algebra B N]
/-- A basis of the reduction lifts to independent vectors whose span contains
a scalar multiple of the entire module, with scalar congruent to one. -/
theorem split_of_free_reduction (π : A) (f : A →+* B) (d : M →+* N)
    (fs : Function.Surjective f) (ds : Function.Surjective d)
    (fk : RingHom.ker f = Ideal.span {π})
    (dk : ∀ m, d m = 0 → ∃ w : M, m = π • w)
    (reg : ∀ m : M, π • m = 0 → m = 0)
    (hd : ∀ a : A, d (algebraMap A M a) = algebraMap B N (f a))
    {ι : Type v} [Fintype ι] (b : Basis ι B N) :
    ∃ h : A, f h = 1 ∧ ∃ (g : (ι → A) →ₗ[A] M) (s : M →ₗ[A] (ι → A)),
      g.comp s = h • LinearMap.id := by
  classical
  choose v hv using fun i ↦ ds (b i)
  let g := Fintype.linearCombination A v
  have hg (x : ι → A) : d (g x) = ∑ i, f (x i) • b i := by
    simp only [g,Fintype.linearCombination_apply,Algebra.smul_def,map_sum,map_mul,hd,hv]
  let I : Ideal A := Ideal.span {π}
  have red_one (h : A) (hh : h - 1 ∈ I) : f h = 1 := by
    have he : h - 1 ∈ RingHom.ker f := fk ▸ hh
    exact sub_eq_zero.mp (by simpa only [RingHom.mem_ker,map_sub,map_one] using he)
  have hk : g.ker ≤ I • g.ker := by
    intro x hx
    have eq : ∑ i, f (x i) • b i = 0 := (hg x).symm.trans (by rw [show g x = 0 from hx,map_zero])
    have hf (i : ι) : f (x i) = 0 := by
      have e := congrArg (fun z ↦ b.repr z i) eq
      simpa [Finsupp.single_apply] using e
    have dv (i : ι) : π ∣ x i :=
      Ideal.mem_span_singleton.mp (fk ▸ (show x i ∈ RingHom.ker f from hf i))
    choose y hy using dv
    have he : x = π • y := funext hy
    have hym : y ∈ g.ker := reg _ (by rw [← map_smul,← he]; exact hx)
    exact he ▸ smul_mem_smul (Ideal.mem_span_singleton_self π) hym
  obtain ⟨r,hr,hrk⟩ := exists_sub_one_mem_and_smul_eq_zero_of_fg_of_le_smul I g.ker
    (IsNoetherian.noetherian _) hk
  have hne : r ≠ 0 := fun eq ↦ zero_ne_one ((map_zero f).symm.trans (eq ▸ red_one r hr))
  have inj : Function.Injective g := LinearMap.ker_eq_bot.mp (eq_bot_iff.mpr (by
    intro x hx
    have h := hrk x hx
    exact (smul_eq_zero.mp h).resolve_left hne))
  have htop : (⊤ : Submodule A M) ≤ g.range ⊔ I • ⊤ := by
    intro m _
    choose x hx using fun i ↦ fs (b.repr (d m) i)
    have he : d (g x) = d m := by simpa only [hg,hx] using b.sum_repr (d m)
    obtain ⟨w,hw⟩ := dk (m - g x) (by rw [map_sub,he,sub_self])
    exact Submodule.mem_sup.mpr ⟨g x,⟨x,rfl⟩,π • w,
      smul_mem_smul (Ideal.mem_span_singleton_self π) trivial,by rw [← hw]; abel⟩
  obtain ⟨h,hh,hrange⟩ := exists_sub_one_mem_and_smul_le_of_fg_of_le_sup
    (I := I) (N' := ⊤) Module.Finite.fg_top le_rfl htop
  let v' : M →ₗ[A] g.range := (h • (LinearMap.id : M →ₗ[A] M)).codRestrict g.range
    (fun m ↦ hrange (Submodule.smul_mem_pointwise_smul m h ⊤ trivial))
  refine ⟨h,red_one h hh,g,(LinearEquiv.ofInjective g inj).symm.toLinearMap.comp v',?_⟩
  ext m
  exact LinearEquiv.ofInjective_symm_apply g (h := inj) (v' m)
omit [IsDomain A] [IsNoetherianRing A] [Module.Finite A M] in
/-- After inverting a scalar that factors through a finite free module,
the base change of the module is flat. -/
theorem flat_of_split (L : Type*) [CommRing L] [Algebra A L] {ι : Type*} [Finite ι]
    {h : A} (hu : IsUnit (algebraMap A L h)) (g : (ι → A) →ₗ[A] M)
    (s : M →ₗ[A] (ι → A)) (e : g.comp s = h • LinearMap.id) : Flat L (L ⊗[A] M) := by
  obtain ⟨w,hw⟩ := hu
  apply Flat.of_retract ((↑w⁻¹ : L) • s.baseChange L) (g.baseChange L)
  rw [LinearMap.comp_smul,← LinearMap.baseChange_comp,e,LinearMap.baseChange_smul,
    LinearMap.baseChange_id,← algebraMap_smul L h,← smul_assoc,← hw]
  simp
end
end LiftFlat
end Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five
