-- Adapted from this LOT tree, o098/x0234 at 8636fda, Submission/Obl/Mazur__prime_level_jacobian_split_toric_reduction/ThickNodes/FiberIndex.lean.
import Submission.Obl.Mazur__prime_level_jacobian_neron_model.ThickNodes.NodalStalk
import Submission.Obl.Mazur__prime_level_jacobian_neron_model.ThickNodes.ExtendLine
namespace Submission.Obl.Mazur__prime_level_jacobian_neron_model.ThickNodes
open IsLocalRing
noncomputable section
variable {B C : Type*} [CommRing B] [IsNoetherianRing B] [IsLocalRing B]
    [CommRing C]
/-- A flat Noetherian local surface above a valuative special-fiber stalk is factorial. -/
theorem factorial_of_valuative_reduction (f : B →+* C) (hf : Function.Surjective f)
    {t : B} (ht : IsLeftRegular t) (hk : RingHom.ker f = Ideal.span {t})
    [IsDomain C] [PreValuationRing C] : IsDomain B ∧ UniqueFactorizationMonoid B := by
  have hP : (Ideal.span {t}).IsPrime := hk ▸ RingHom.ker_isPrime f
  have hD := domain_of_regular_parameter ht hP
  have : ValuationRing C := ⟨⟩
  have := isNoetherianRing_of_surjective B C f hf
  have : IsPrincipalIdealRing C := inferInstance
  let e := (Ideal.quotEquivOfEq hk.symm).trans (RingHom.quotientKerEquivOfSurjective hf)
  have : IsPrincipalIdealRing (B ⧸ Ideal.span {t}) :=
    IsPrincipalIdealRing.of_surjective e.symm e.symm.surjective
  refine ⟨hD,UniqueFactorizationMonoid.of_forall_isPrincipal_of_height_eq_one ?_⟩
  intro P hp h1
  by_cases h : t ∈ P
  · exact ⟨t,P.eq_span_singleton_of_height_eq_one h1 h ((Ideal.span_singleton_prime ht.ne_zero).mp hP)⟩
  · exact principal_of_parameter ((le_maximalIdeal hP.ne_top) (Ideal.mem_span_singleton_self t))
      P h inferInstance
/-- Use the crossing of the geometric special fiber directly, through its quotient map. -/
theorem index_of_nodal_reduction [IsLocalRing C] {R : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [Algebra R B] {π : R} (hp : Irreducible π) [IsPrecomplete (Ideal.span {π}) R]
    (f : B →+* C) (hf : Function.Surjective f)
    (ht : IsRegular (algebraMap R B π)) (hk : RingHom.ker f = Ideal.span {algebraMap R B π})
    [IsReduced C] {x y : C} (hx : x ≠ 0) (hy : y ≠ 0) (hxy : x*y=0)
    (hm : maximalIdeal C = Ideal.span {x,y})
    (res : ∀ b : B, ∃ r : R, b - algebraMap R B r ∈ maximalIdeal B)
    (smooth : ∀ (P : Ideal B) [P.IsPrime], algebraMap R B π ∉ P → PreValuationRing (Localization.AtPrime P)) :
    ∃ n : ℕ, 0 < n ∧ ∀ I : Ideal B, (divHull (I^n)).IsPrincipal := by
  let t := algebraMap R B π
  let e := (Ideal.quotEquivOfEq hk.symm).trans (RingHom.quotientKerEquivOfSurjective hf)
  have : IsReduced (B ⧸ Ideal.span {t}) :=
    ⟨fun z hz ↦ e.injective ((hz.map e).eq_zero.trans (map_zero e).symm)⟩
  obtain ⟨X,rfl⟩ := hf x
  obtain ⟨Y,rfl⟩ := hf y
  have ker_mem (z : B) : f z = 0 ↔ t ∣ z := by rw [← RingHom.mem_ker,hk,Ideal.mem_span_singleton]
  have hXY : Ideal.span {f X,f Y} = (Ideal.span {X,Y}).map f := by
    rw [Ideal.map_span,Set.image_insert_eq,Set.image_singleton]
  have km : RingHom.ker f ≤ maximalIdeal B := le_maximalIdeal (RingHom.ker_ne_top f)
  have lift : maximalIdeal B = Ideal.span {X,Y,t} := calc
    _ = ((maximalIdeal B).map f).comap f := by
      rw [Ideal.comap_map_of_surjective f hf]
      exact (sup_eq_left.mpr km).symm
    _ = (Ideal.span ({X,Y} : Set B)) ⊔ Ideal.span {t} := by
      rw [map_maximalIdeal_of_surjective f hf,hm,hXY,Ideal.comap_map_of_surjective f hf,← hk]
      rfl
    _ = _ := by rw [← Ideal.span_union]; congr 1; ext z; simp; tauto
  exact ordinary_node_index hp ht lift ((ker_mem _).mp ((map_mul f X Y).trans hxy))
    (fun h ↦ hx ((ker_mem _).mpr h)) (fun h ↦ hy ((ker_mem _).mpr h)) res smooth
/-- Finitely many exceptional stalks with individual indices admit one exponent
for every ideal at every stalk. -/
theorem common_cartier_index {ι : Type*} (A : ι → Type*) [∀ i, CommRing (A i)] (S : Set ι)
    (hs : S.Finite) (off : ∀ i ∉ S, ∀ I : Ideal (A i), (divHull I).IsPrincipal)
    (on : ∀ i ∈ S, ∃ n : ℕ, 0 < n ∧ ∀ I : Ideal (A i), (divHull (I^n)).IsPrincipal) :
    ∃ n : ℕ, 0 < n ∧ ∀ i (I : Ideal (A i)), (divHull (I^n)).IsPrincipal := by
  classical
  let := hs.fintype
  let e (i : S) := (on i.val i.prop).choose
  refine ⟨∏ i : S, e i,Finset.prod_pos (fun i _ ↦ (on i.val i.prop).choose_spec.1),?_⟩
  intro i I
  by_cases h : i ∈ S
  · let z : S := ⟨i,h⟩
    obtain ⟨c,hc⟩ := Finset.dvd_prod_of_mem e (Finset.mem_univ z)
    rw [hc,Nat.mul_comm,pow_mul]
    exact (on i h).choose_spec.2 _
  · exact off i h _
end
end Submission.Obl.Mazur__prime_level_jacobian_neron_model.ThickNodes
