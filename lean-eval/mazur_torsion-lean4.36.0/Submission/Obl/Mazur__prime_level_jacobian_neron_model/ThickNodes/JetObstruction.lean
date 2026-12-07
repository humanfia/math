-- Adapted from this LOT tree, o098/x0234 at 8636fda, Submission/Obl/Mazur__prime_level_jacobian_split_toric_reduction/ThickNodes/JetObstruction.lean.
import Submission.Obl.Mazur__prime_level_jacobian_neron_model.ThickNodes.NodeJets
namespace Submission.Obl.Mazur__prime_level_jacobian_neron_model.ThickNodes
open IsLocalRing
noncomputable section
variable {R B : Type*} [CommRing R] [CommRing B]
private theorem clear_divisor (P : Ideal B) [P.IsPrime] {a b : B}
    (h : algebraMap B (Localization.AtPrime P) a ∣ algebraMap B (Localization.AtPrime P) b) :
    ∃ s t : B, s ∉ P ∧ s*b = t*a := by
  let S := Localization.AtPrime P
  let g := algebraMap B S
  obtain ⟨z,hz⟩ := h
  obtain ⟨⟨t,s⟩,ht⟩ := IsLocalization.surj P.primeCompl z
  have eq : g (s.val*b) = g (t*a) := by
    rw [map_mul,map_mul,mul_comm (g s.val),hz,mul_assoc,ht,mul_comm]
  obtain ⟨u,hu⟩ := IsLocalization.exists_of_eq (M := P.primeCompl) eq
  exact ⟨u*s,u*t,P.primeCompl.mul_mem u.prop s.prop,by simpa only [mul_assoc] using hu⟩
/-- A scheme with valuation local rings away from the closed fiber cannot have
a quotient that maps onto the full two-direction square-zero thickening of a trait. -/
theorem no_jet_quotient [IsDomain R] (f : B →+* JetPlane R) (onto : Function.Surjective f)
    {bπ : B} (nonzero : (f bπ).fst ≠ 0)
    (smooth : ∀ (P : Ideal B) [P.IsPrime], bπ ∉ P → PreValuationRing (Localization.AtPrime P)) : False := by
  let g := ((TrivSqZeroExt.fstHom R R (R × R)).toRingHom).comp f
  let P := RingHom.ker g
  have pP : P.IsPrime := RingHom.ker_isPrime g
  have : PreValuationRing (Localization.AtPrime P) := smooth P nonzero
  let e : JetPlane R := TrivSqZeroExt.inr (1,0)
  let v : JetPlane R := TrivSqZeroExt.inr (0,1)
  obtain ⟨a,ha⟩ := onto e
  obtain ⟨b,hb⟩ := onto v
  let q := algebraMap B (Localization.AtPrime P)
  rcases ValuationRing.dvd_total (q a) (q b) with h | h
  · obtain ⟨s,t,hs,he⟩ := clear_divisor P h
    apply hs
    change (f s).fst = 0
    have he' := congrArg (fun w : JetPlane R ↦ w.snd.2) (congrArg f he)
    simpa [ha,hb,e,v] using he'
  · obtain ⟨s,t,hs,he⟩ := clear_divisor P h
    apply hs
    change (f s).fst = 0
    have he' := congrArg (fun w : JetPlane R ↦ w.snd.1) (congrArg f he)
    simpa [ha,hb,e,v] using he'
variable {A : Type*} [CommRing A] [IsLocalRing A]
private theorem square_in_jets {x y k : A} (hxy : x*y=0)
    (hm : maximalIdeal A = Ideal.span {x,y,k}) :
    (maximalIdeal A)^2 ≤ Ideal.span {x^2,y^2} ⊔ Ideal.span {k} := by
  let J : Ideal A := Ideal.span {x^2,y^2} ⊔ Ideal.span {k}
  have l : Ideal.span {x^2,y^2} ≤ J := le_sup_left
  have r : Ideal.span {k} ≤ J := le_sup_right
  have hz : x*y ∈ J := by rw [hxy]; exact J.zero_mem
  have h' : y*x ∈ J := (mul_comm x y) ▸ hz
  have hxx : x*x ∈ J := l (pow_two x ▸ Ideal.subset_span (Set.mem_insert _ _))
  have hyy : y*y ∈ J := l (pow_two y ▸ Ideal.subset_span (Set.mem_insert_of_mem _ rfl))
  have hk : k ∈ J := r (Ideal.mem_span_singleton_self _)
  rw [hm,pow_two,Ideal.span_mul_span,Ideal.span_le]
  rintro _ ⟨a,ha,b,hb,rfl⟩
  rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
  exacts [hxx,hz,J.mul_mem_left _ hk,h',hyy,
    J.mul_mem_left _ hk,J.mul_mem_right _ hk,J.mul_mem_right _ hk,J.mul_mem_left _ hk]
/-- If the original algebra supplies all first-order germs, then it maps onto
any finite trait quotient on which the square of the closed ideal vanishes modulo π. -/
theorem finite_jet_surjection [Algebra R B] [Algebra R A] [Algebra B A] [IsScalarTower R B A]
    [IsLocalRing R] (π : R) (hπ : π ∈ maximalIdeal R)
    (dense : ∀ a : A, ∃ b : B, a - algebraMap B A b ∈ (maximalIdeal A)^2)
    (J : Ideal A) [Module.Finite R (A ⧸ J)]
    (jet : (maximalIdeal A)^2 ≤ J ⊔ Ideal.span {algebraMap R A π}) :
    Function.Surjective ((Ideal.Quotient.mk J).comp (algebraMap B A)) := by
  let Q := A ⧸ J
  let q := Ideal.Quotient.mk J
  let f := IsScalarTower.toAlgHom R B Q
  suffices hf : LinearMap.range f.toLinearMap = ⊤ from LinearMap.range_eq_top.mp hf
  apply top_unique
  apply Submodule.le_of_le_smul_of_le_jacobson (I := Ideal.span {π}) (Module.Finite.fg_top)
    ((Ideal.span_singleton_le_iff_mem _).mpr (ringJacobson_eq_maximalIdeal R ▸ hπ))
  intro z _
  obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective (I := J) z
  obtain ⟨b,hb⟩ := dense a
  obtain ⟨c,hc,d,hd,hcd⟩ := Submodule.mem_sup.mp (jet hb)
  obtain ⟨t,ht⟩ := Ideal.mem_span_singleton.mp hd
  refine Submodule.mem_sup.mpr ⟨f b,⟨b,rfl⟩,π • q t,Submodule.smul_mem_smul
    (Ideal.mem_span_singleton_self _) Submodule.mem_top,?_⟩
  change q (algebraMap B A b) + π • q t = q a
  rw [Algebra.smul_def,show algebraMap R Q π = q (algebraMap R A π) from rfl,← map_mul,← map_add]
  apply Ideal.Quotient.eq.mpr
  have eq : algebraMap B A b + algebraMap R A π*t - a = -c := by linear_combination hcd - ht
  exact eq ▸ J.neg_mem hc
/-- When the underlying algebra is a curve with valuation stalks in characteristic
zero, a deformation of the two branches cannot retain an exact zero product. -/
theorem product_ne_zero [IsDomain R] [IsLocalRing R] [IsNoetherianRing R] [IsNoetherianRing A]
    [Algebra R B] [Algebra R A] [Algebra B A] [IsScalarTower R B A]
    {π : R} (hmR : maximalIdeal R = Ideal.span {π}) (nz : π ≠ 0) [IsPrecomplete (Ideal.span {π}) R]
    (hπ : IsLeftRegular (algebraMap R A π)) {x y : A}
    (hm : maximalIdeal A = Ideal.span {x,y,algebraMap R A π})
    (hx : ¬ algebraMap R A π ∣ x) (hy : ¬ algebraMap R A π ∣ y)
    [IsReduced (A ⧸ Ideal.span {algebraMap R A π})]
    (res : ∀ a : A, ∃ r : R, a-algebraMap R A r ∈ maximalIdeal A)
    (dense : ∀ a : A, ∃ b : B, a-algebraMap B A b ∈ (maximalIdeal A)^2)
    (smooth : ∀ (P : Ideal B) [P.IsPrime], algebraMap R B π ∉ P →
      PreValuationRing (Localization.AtPrime P)) : x*y ≠ 0 := by
  intro hxy
  let J := Ideal.span {x^2,y^2}
  obtain ⟨e⟩ := split_jet R hmR hπ hxy hm hx hy res
  have : Module.Finite R (JetPlane R) := inferInstanceAs (Module.Finite R (R × (R × R)))
  have : Module.Finite R (A ⧸ J) := Module.Finite.of_surjective e.toLinearMap e.surjective
  let f : B →ₐ[R] JetPlane R := e.symm.toAlgHom.comp (IsScalarTower.toAlgHom R B (A ⧸ J))
  have onto := finite_jet_surjection π (hmR ▸ Ideal.mem_span_singleton_self _) dense J (square_in_jets hxy hm)
  exact no_jet_quotient f.toRingHom (e.symm.surjective.comp onto) (bπ := algebraMap R B π)
    (by change (f (algebraMap R B π)).fst ≠ 0; rw [f.commutes]; exact nz) smooth
/-- All jets to any order on a completed Noetherian local ring come from its
algebraic local ring. -/
theorem completion_dense [IsLocalRing B] [IsNoetherianRing B] (n : ℕ)
    (a : AdicCompletion (maximalIdeal B) B) :
    ∃ b : B, a-algebraMap B _ b ∈ (maximalIdeal (AdicCompletion (maximalIdeal B) B))^n := by
  let m := maximalIdeal B
  obtain ⟨b,hb⟩ := Submodule.Quotient.mk_surjective _ (a.val n)
  refine ⟨b,?_⟩
  rw [AdicCompletion.maximalIdeal_eq_map,← Ideal.map_pow,← Submodule.restrictScalars_mem B,← Ideal.smul_top_eq_map]
  rw [AdicCompletion.pow_smul_top_eq_ker_eval m.fg_of_isNoetherianRing]
  simpa [AdicCompletion.eval,sub_eq_zero,AdicCompletion.algebraMap_apply] using hb.symm
end
end Submission.Obl.Mazur__prime_level_jacobian_neron_model.ThickNodes
