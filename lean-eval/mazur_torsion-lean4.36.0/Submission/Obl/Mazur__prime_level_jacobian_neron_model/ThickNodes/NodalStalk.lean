-- Adapted from this LOT tree, o098/x0234 at 8636fda, Submission/Obl/Mazur__prime_level_jacobian_split_toric_reduction/ThickNodes/NodalStalk.lean.
import LeanPool.AndersonConjecture.AdicNoetherian
import Submission.Obl.Mazur__prime_level_jacobian_neron_model.ThickNodes.JetObstruction
import Submission.Obl.Mazur__prime_level_jacobian_neron_model.ThickNodes.NodeSmoothing
import Submission.Obl.Mazur__prime_level_jacobian_neron_model.ThickNodes.NormalNode
import Submission.Obl.Mazur__prime_level_jacobian_neron_model.ThickNodes.HullDescent
namespace Submission.Obl.Mazur__prime_level_jacobian_neron_model.ThickNodes
open IsLocalRing
noncomputable section
variable {A B R : Type*} [CommRing A] [CommRing B] [CommRing R]
private theorem shift_parameters (x y k l r : A) (u : Aˣ) :
    Ideal.span {u.val*(x+k*l), y+k*r, k} = Ideal.span {x,y,k} := by
  let I := Ideal.span {x,y,k}
  let J := Ideal.span {u.val*(x+k*l), y+k*r, k}
  have xI : x ∈ I := Ideal.subset_span (by simp)
  have yI : y ∈ I := Ideal.subset_span (by simp)
  have kI : k ∈ I := Ideal.subset_span (by simp)
  have aJ : u.val*(x+k*l) ∈ J := Ideal.subset_span (by simp)
  have bJ : y+k*r ∈ J := Ideal.subset_span (by simp)
  have kJ : k ∈ J := Ideal.subset_span (by simp)
  apply le_antisymm (Ideal.span_le.mpr ?_) (Ideal.span_le.mpr ?_)
  · rintro z (rfl | rfl | rfl)
    exacts [I.mul_mem_left _ (I.add_mem xI (I.mul_mem_right _ kI)),I.add_mem yI (I.mul_mem_right _ kI),kI]
  · rintro z (rfl | rfl | rfl)
    · have h := J.mul_mem_left (↑u⁻¹) aJ
      rw [← mul_assoc,Units.inv_mul,one_mul] at h
      simpa using J.sub_mem h (J.mul_mem_right l kJ)
    · simpa using J.sub_mem bJ (J.mul_mem_right r kJ)
    · exact kJ
private theorem two_branches [IsLocalRing A] [IsNoetherianRing A] {x y k : A}
    [IsReduced (A ⧸ Ideal.span {k})] (hm : maximalIdeal A = Ideal.span {x,y,k})
    (h : k ∣ x*y) (hy : ¬ k ∣ y) : ∃ P : Ideal A, P.IsPrime ∧ x ∈ P ∧ y ∉ P := by
  let f := Ideal.Quotient.mk (Ideal.span {k})
  have km : k ∈ maximalIdeal A := hm ▸ Ideal.subset_span (by simp)
  have : Nontrivial (A ⧸ Ideal.span {k}) := Ideal.Quotient.nontrivial_iff.mpr
    (ne_top_of_le_ne_top (maximalIdeal.isMaximal A).ne_top ((Ideal.span_singleton_le_iff_mem _).mpr km))
  have : IsLocalRing (A ⧸ Ideal.span {k}) := IsLocalRing.of_surjective' f Ideal.Quotient.mk_surjective
  have eqm : maximalIdeal (A ⧸ Ideal.span {k}) = Ideal.span {f x,f y} := by
    rw [← map_maximalIdeal_of_surjective f Ideal.Quotient.mk_surjective,hm,Ideal.map_span]
    simp [show f k = 0 from Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _),Ideal.span_insert]
  have zero : f x * f y = 0 := (map_mul f x y).symm.trans
    (Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr h))
  obtain ⟨p,ny⟩ := closed_branch eqm zero
    (fun e ↦ hy (Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp e)))
  exact ⟨(Ideal.span {f x}).comap f,Ideal.comap_isPrime _ _,Ideal.mem_span_singleton_self _,ny⟩
variable [IsLocalRing A] [IsNoetherianRing A] [IsDomain R] [IsDiscreteValuationRing R]
    [Algebra R A] [Algebra R B] [Algebra B A] [IsScalarTower R B A]
/-- A faithfully flat complete local chart with a reduced split node in its closed fiber
has a uniform local Cartier index. Its algebraic local ring inherits the same index.
The generic-fiber hypothesis is only the valuation property at primes missing π. -/
theorem nodal_stalk_index [IsNoetherianRing B] [Module.FaithfullyFlat B A]
    {π : R} (hp : Irreducible π) [IsPrecomplete (Ideal.span {π}) R]
    (hπ : IsRegular (algebraMap R A π)) [IsAdicComplete (maximalIdeal A) A]
    [IsReduced (A ⧸ Ideal.span {algebraMap R A π})]
    {x y : A} (hm : maximalIdeal A = Ideal.span {x,y,algebraMap R A π})
    (hxy : algebraMap R A π ∣ x*y) (hx : ¬ algebraMap R A π ∣ x) (hy : ¬ algebraMap R A π ∣ y)
    (res : ∀ a : A, ∃ r : R, a-algebraMap R A r ∈ maximalIdeal A)
    (dense : ∀ a : A, ∃ b : B, a-algebraMap B A b ∈ (maximalIdeal A)^2)
    (smooth : ∀ (P : Ideal B) [P.IsPrime], algebraMap R B π ∉ P →
      PreValuationRing (Localization.AtPrime P)) :
    ∃ n : ℕ, 0 < n ∧ ∀ I : Ideal B, (divHull (I^n)).IsPrincipal := by
  let f := algebraMap R A
  let k := f π
  have km : k ∈ maximalIdeal A := hm ▸ Ideal.subset_span (by simp [k,f])
  have expand (z : A) : ∃ c : R, ∃ a b d : A, z = f c + x*a+y*b+k*d := by
    obtain ⟨c,hc⟩ := res z
    rw [hm,Ideal.span_insert] at hc
    obtain ⟨v,hv,w,hw,hvw⟩ := Submodule.mem_sup.mp hc
    obtain ⟨v',rfl⟩ := Ideal.mem_span_singleton.mp hv
    obtain ⟨b,d,he⟩ := Ideal.mem_span_pair.mp hw
    exact ⟨c,v',b,d,by change x*v'+w=z-f c at hvw; change b*y+d*k=w at he; linear_combination -hvw-he⟩
  obtain ⟨l,r,c,hc⟩ := NodeSmoothing.lift_parameters f π x y _ km hxy expand
  let X := x+k*l
  let Y := y+k*r
  have hm' : maximalIdeal A = Ideal.span {X,Y,k} :=
    hm.trans (by simpa [X,Y] using (shift_parameters x y k l r 1).symm)
  have nx : ¬ k ∣ X := fun h ↦ hx ((dvd_add_left (dvd_mul_right k l)).mp h)
  have ny : ¬ k ∣ Y := fun h ↦ hy ((dvd_add_left (dvd_mul_right k r)).mp h)
  have nz : c ≠ 0 := by
    intro e
    have hmR : maximalIdeal R = Ideal.span {π} := hp.maximalIdeal_eq
    apply product_ne_zero hmR hp.ne_zero hπ.left hm' nx ny res dense smooth
    simpa [X,Y,k,e] using hc
  obtain ⟨n,u,hu⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible nz hp
  let U : Aˣ := Units.map f.toMonoidHom u
  let s := (↑U⁻¹ : A)*X
  have eq : s*Y = k^(n+1) := calc
    _ = (↑U⁻¹ : A) * f (π*c) := by dsimp only [s]; rw [mul_assoc]; exact congrArg _ hc
    _ = (↑U⁻¹ : A) * (U.val * k^(n+1)) := by rw [hu,map_mul,map_mul,map_pow,pow_succ]; change _ = ↑U⁻¹ * (f u * _); dsimp only [k]; ring
    _ = _ := by rw [← mul_assoc,Units.inv_mul,one_mul]
  have hms : maximalIdeal A = Ideal.span {s,Y,k} := hm.trans (shift_parameters x y k l r U⁻¹).symm
  obtain ⟨P,pP,hs,hyP⟩ := two_branches hms (eq ▸ dvd_pow_self k (Nat.succ_ne_zero n)) ny
  obtain ⟨hA,_,idx⟩ := node_thickness_index hπ (Nat.succ_pos n) eq hms P hs hyP
  have : IsDomain B := (FaithfulSMul.algebraMap_injective B A).isDomain _
  exact ⟨n+1,Nat.succ_pos n,descend_power (B := A) idx⟩
/-- An ordinary reduced crossing on the closed fiber of a flat algebraic curve over a
complete trait has finite local Cartier index on the original local surface. -/
theorem ordinary_node_index {R B : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [CommRing B] [IsLocalRing B] [IsNoetherianRing B] [Algebra R B]
    {π : R} (hp : Irreducible π) [IsPrecomplete (Ideal.span {π}) R]
    (hπ : IsRegular (algebraMap R B π)) [IsReduced (B ⧸ Ideal.span {algebraMap R B π})]
    {x y : B} (hm : maximalIdeal B = Ideal.span {x,y,algebraMap R B π})
    (hxy : algebraMap R B π ∣ x*y) (hx : ¬ algebraMap R B π ∣ x) (hy : ¬ algebraMap R B π ∣ y)
    (res : ∀ b : B, ∃ r : R, b-algebraMap R B r ∈ maximalIdeal B)
    (smooth : ∀ (P : Ideal B) [P.IsPrime], algebraMap R B π ∉ P →
      PreValuationRing (Localization.AtPrime P)) :
    ∃ n : ℕ, 0 < n ∧ ∀ I : Ideal B, (divHull (I^n)).IsPrincipal := by
  let A := AdicCompletion (maximalIdeal B) B
  let f := algebraMap B A
  let k := algebraMap R B π
  have hf : Module.FaithfullyFlat B A := Module.FaithfullyFlat.of_flat_of_isLocalHom
  have gk : algebraMap R A π = f k := IsScalarTower.algebraMap_apply R B A π
  have e : maximalIdeal A = (maximalIdeal B).map f := AdicCompletion.maximalIdeal_eq_map
  have hmA : maximalIdeal A = Ideal.span {f x,f y,algebraMap R A π} := by
    refine (e.trans (congrArg (Ideal.map f) hm)).trans ?_
    rw [Ideal.map_span]
    simp only [Set.image_insert_eq,Set.image_singleton,gk,k]
  have dv (b : B) : f k ∣ f b ↔ k ∣ b := by
    calc
      _ ↔ f b ∈ (Ideal.span {k}).map f := by rw [Ideal.map_span,Set.image_singleton,Ideal.mem_span_singleton]
      _ ↔ b ∈ Ideal.span {k} := by
        change b ∈ ((Ideal.span {k}).map (algebraMap B A)).comap (algebraMap B A) ↔ _
        rw [Ideal.comap_map_eq_self_of_faithfullyFlat]
      _ ↔ _ := Ideal.mem_span_singleton
  let q := Ideal.Quotient.mk (Ideal.span {algebraMap R A π})
  have ne_nil (b : B) (hb : ¬k ∣ b) : ¬IsNilpotent (q (f b)) := by
    rintro ⟨n,hn⟩
    have d := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp ((map_pow q _ n).trans hn))
    rw [gk,← map_pow] at d
    have hz : IsNilpotent (Ideal.Quotient.mk (Ideal.span {k}) b) :=
      ⟨n,(map_pow _ _ _).symm.trans (Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr ((dv _).mp d)))⟩
    exact hb (Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp hz.eq_zero))
  have fxy : algebraMap R A π ∣ f x*f y := by rw [gk,← map_mul]; exact map_dvd f hxy
  have km : algebraMap R A π ∈ maximalIdeal A := hmA ▸ Ideal.subset_span (by simp)
  have : Nontrivial (A ⧸ Ideal.span {algebraMap R A π}) := Ideal.Quotient.nontrivial_iff.mpr
    (ne_top_of_le_ne_top (maximalIdeal.isMaximal A).ne_top ((Ideal.span_singleton_le_iff_mem _).mpr km))
  have : IsLocalRing (A ⧸ Ideal.span {algebraMap R A π}) := IsLocalRing.of_surjective' q Ideal.Quotient.mk_surjective
  have qm : maximalIdeal (A ⧸ Ideal.span {algebraMap R A π}) = Ideal.span {q (f x),q (f y)} := by
    rw [← map_maximalIdeal_of_surjective q Ideal.Quotient.mk_surjective,hmA,Ideal.map_span]
    simp [show q (algebraMap R A π) = 0 from Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _),
      Ideal.span_insert]
  have : IsReduced (A ⧸ Ideal.span {algebraMap R A π}) := reduced_of_crossing qm
    (by rw [← map_mul]; exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr fxy))
    (ne_nil x hx) (ne_nil y hy)
  have hreg : IsRegular (algebraMap R A π) := by
    rw [gk,isRegular_iff_mem_nonZeroDivisors,mem_nonZeroDivisors_iff_left]
    intro a ha
    apply Module.Flat.isSMulRegular_of_nonZeroDivisors (M := A) hπ.mem_nonZeroDivisors
    simpa only [Algebra.smul_def,mul_zero] using ha
  apply nodal_stalk_index (A := A) hp hreg hmA fxy (gk ▸ (fun h ↦ hx ((dv x).mp h)))
    (gk ▸ (fun h ↦ hy ((dv y).mp h))) _ (completion_dense 2) smooth
  intro a
  obtain ⟨b,hb⟩ := completion_dense 1 a
  obtain ⟨r,hr⟩ := res b
  have hf' : f (b-algebraMap R B r) ∈ maximalIdeal A := e ▸ Ideal.mem_map_of_mem f hr
  rw [map_sub,← IsScalarTower.algebraMap_apply R B A r] at hf'
  have ha : a-f b ∈ maximalIdeal A := by simpa only [pow_one] using hb
  exact ⟨r,sub_add_sub_cancel a (f b) _ ▸ (maximalIdeal A).add_mem ha hf'⟩
end
end Submission.Obl.Mazur__prime_level_jacobian_neron_model.ThickNodes
