-- Adapted from this LOT tree, o098/x0234 at 8636fda, Submission/Obl/Mazur__prime_level_jacobian_split_toric_reduction/ThickNodes/NodeJets.lean.
import Submission.Obl.Mazur__prime_level_jacobian_neron_model.ThickNodes.Factorial
namespace Submission.Obl.Mazur__prime_level_jacobian_neron_model.ThickNodes
open IsLocalRing
noncomputable section
section ClosedFiber
variable {B : Type*} [CommRing B] [IsNoetherianRing B] [IsLocalRing B] [IsReduced B]
omit [IsReduced B] in
theorem closed_branch_of_non_nilpotent {x y : B} (hm : maximalIdeal B = Ideal.span {x,y})
    (hxy : x*y = 0) (hy : ¬IsNilpotent y) : (Ideal.span {x}).IsPrime ∧ y ∉ Ideal.span {x} := by
  have ex : ∃ Q : Ideal B, Q.IsPrime ∧ y ∉ Q := by
    by_contra! h
    have hnil : y ∈ nilradical B := by
      rw [nilradical_eq_sInf,Ideal.mem_sInf]
      exact fun Q hQ ↦ h _ hQ
    exact hy hnil
  obtain ⟨Q,hQ,hyQ⟩ := ex
  have hxQ : x ∈ Q := (hQ.mem_or_mem (hxy ▸ Q.zero_mem)).resolve_right hyQ
  exact ⟨(parameter_quotient hm Q hxQ hyQ).1, fun h ↦ hyQ ((Ideal.span_singleton_le_iff_mem _).mpr hxQ h)⟩
theorem closed_branch {x y : B} (hm : maximalIdeal B = Ideal.span {x,y})
    (hxy : x*y = 0) (hy : y ≠ 0) : (Ideal.span {x}).IsPrime ∧ y ∉ Ideal.span {x} :=
  closed_branch_of_non_nilpotent hm hxy (fun h ↦ hy h.eq_zero)
omit [IsReduced B] in
/-- No nilpotents appear at a two-parameter crossing when both branches survive. -/
theorem reduced_of_crossing {x y : B} (hm : maximalIdeal B = Ideal.span {x,y}) (hxy : x*y=0)
    (hx : ¬IsNilpotent x) (hy : ¬IsNilpotent y) : IsReduced B := by
  obtain ⟨px,_⟩ := closed_branch_of_non_nilpotent hm hxy hy
  obtain ⟨py,nx⟩ := closed_branch_of_non_nilpotent (by rwa [Set.pair_comm]) ((mul_comm y x).trans hxy) hx
  refine ⟨fun z ⟨n,hn⟩ ↦ ?_⟩
  have mx := px.mem_of_pow_mem n (hn ▸ (Ideal.span {x}).zero_mem)
  have my := py.mem_of_pow_mem n (hn ▸ (Ideal.span {y}).zero_mem)
  obtain ⟨a,ha⟩ := Ideal.mem_span_singleton.mp mx
  obtain ⟨b,hb⟩ := Ideal.mem_span_singleton.mp ((py.mem_or_mem (ha ▸ my)).resolve_left nx)
  rw [ha,hb,← mul_assoc,hxy,zero_mul]
theorem disjoint_quadratic_relations {x y : B} (hm : maximalIdeal B = Ideal.span {x,y})
    (hxy : x*y = 0) (hx : x ≠ 0) (hy : y ≠ 0) {a b : B}
    (h : a*x^2 + b*y^2 = 0) : a ∈ Ideal.span {y} ∧ b ∈ Ideal.span {x} := by
  have test {z w c d : B} (P : Ideal B) (pP : P.IsPrime) (hz : z ∉ P) (hw : w ∈ P)
      (e : c*z^2 + d*w^2 = 0) : c ∈ P := by
    have he : c*z^2 ∈ P := by
      rw [eq_neg_of_add_eq_zero_left e]
      exact P.neg_mem (P.mul_mem_left d (P.pow_mem_of_mem hw 2 (by decide)))
    exact (pP.mem_or_mem he).resolve_right (fun hz' ↦ hz (pP.mem_of_pow_mem _ hz'))
  have sx := closed_branch hm hxy hy
  have sy := closed_branch (by rwa [Set.pair_comm]) ((mul_comm y x).trans hxy) hx
  exact ⟨test _ sy.1 sy.2 (Ideal.mem_span_singleton_self y) h,
    test _ sx.1 sx.2 (Ideal.mem_span_singleton_self x) ((add_comm _ _).trans h)⟩
end ClosedFiber
variable {A : Type*} [CommRing A]
/-- If the total-space branch product is zero, quotienting by the squares of the
two parameters preserves regularity of the uniformizer. -/
theorem jet_regular {π x y : A} (hπ : IsLeftRegular π) (hxy : x*y = 0)
    (rel : ∀ a b : A, π ∣ a*x^2+b*y^2 →
      (Ideal.Quotient.mk (Ideal.span {π})) a ∈ Ideal.span {(Ideal.Quotient.mk (Ideal.span {π})) y} ∧
      (Ideal.Quotient.mk (Ideal.span {π})) b ∈ Ideal.span {(Ideal.Quotient.mk (Ideal.span {π})) x}) :
    IsRegular (Ideal.Quotient.mk (Ideal.span {x^2,y^2}) π) := by
  let J := Ideal.span {x^2,y^2}
  let f := Ideal.Quotient.mk (Ideal.span {π})
  have decompose (a y : A) (ha : f a ∈ Ideal.span {f y}) :
      ∃ c d : A, a = y*c + π*d := by
    obtain ⟨c,hc⟩ := Ideal.mem_span_singleton.mp ha
    obtain ⟨c,rfl⟩ := Ideal.Quotient.mk_surjective (I := Ideal.span {π}) c
    obtain ⟨d,hd⟩ := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq.mp (hc.trans (map_mul f y c).symm))
    exact ⟨c,d,by linear_combination hd⟩
  rw [isRegular_iff_mem_nonZeroDivisors,mem_nonZeroDivisors_iff_left]
  intro v hv
  obtain ⟨z,rfl⟩ := Ideal.Quotient.mk_surjective (I := J) v
  have eq := Ideal.Quotient.eq_zero_iff_mem.mp ((map_mul (Ideal.Quotient.mk J) π z).trans hv)
  obtain ⟨a,b,hab⟩ := Ideal.mem_span_pair.mp eq
  have hh := rel a b ⟨z,hab⟩
  obtain ⟨c,d,hd⟩ := decompose a y hh.1
  obtain ⟨e,f',hf⟩ := decompose b x hh.2
  apply Ideal.Quotient.eq_zero_iff_mem.mpr
  apply Ideal.mem_span_pair.mpr
  refine ⟨d,f',hπ ?_⟩
  change π*(d*x^2+f'*y^2) = π*z
  rw [hd,hf] at hab
  linear_combination hab - (c*x + e*y)*hxy
/-- Reduction to two distinct, reduced tangent branches gives the hypotheses of
the uniformizer regularity test on the length-three infinitesimal neighborhood. -/
theorem jet_regular_of_reduced [IsNoetherianRing A] [IsLocalRing A]
    {π x y : A} (hπ : IsLeftRegular π) (hxy : x*y = 0)
    (hπm : π ∈ maximalIdeal A) (hm : maximalIdeal A = Ideal.span {x,y,π})
    (hx : ¬ π ∣ x) (hy : ¬ π ∣ y) [IsReduced (A ⧸ Ideal.span {π})] :
    IsRegular (Ideal.Quotient.mk (Ideal.span {x^2,y^2}) π) := by
  let f := Ideal.Quotient.mk (Ideal.span {π})
  have nontop : Ideal.span {π} ≠ ⊤ := ne_top_of_le_ne_top (maximalIdeal.isMaximal A).ne_top
    ((Ideal.span_singleton_le_iff_mem _).mpr hπm)
  have : Nontrivial (A ⧸ Ideal.span {π}) := Ideal.Quotient.nontrivial_iff.mpr nontop
  have : IsLocalRing (A ⧸ Ideal.span {π}) := IsLocalRing.of_surjective' f Ideal.Quotient.mk_surjective
  have fπ : f π = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _)
  have hm' : maximalIdeal (A ⧸ Ideal.span {π}) = Ideal.span {f x,f y} := by
    rw [← map_maximalIdeal_of_surjective f Ideal.Quotient.mk_surjective,hm,Ideal.map_span]
    simp [fπ,Ideal.span_insert]
  apply jet_regular hπ hxy
  intro a b hab
  have fzero {z : A} : f z = 0 ↔ π ∣ z := Ideal.Quotient.eq_zero_iff_mem.trans Ideal.mem_span_singleton
  apply disjoint_quadratic_relations hm' (by rw [← map_mul,hxy,map_zero]) (fun h ↦ hx (fzero.mp h))
    (fun h ↦ hy (fzero.mp h))
  simpa only [map_add,map_mul,map_pow] using fzero.mpr hab
section Jets
variable (R : Type*) [CommRing R] [Algebra R A]
abbrev JetPlane := TrivSqZeroExt R (R × R)
private def jetMap {x y : A} (hxy : x*y = 0) :
    JetPlane R →ₐ[R] (A ⧸ Ideal.span {x^2,y^2}) := by
  let J := Ideal.span {x^2,y^2}
  let q := Ideal.Quotient.mk J
  let f := algebraMap R (A ⧸ J)
  let g : R × R →ₗ[R] (A ⧸ J) :=
    (LinearMap.id.smulRight (q x)).comp (LinearMap.fst R R R) +
    (LinearMap.id.smulRight (q y)).comp (LinearMap.snd R R R)
  have eq (a : R × R) : g a = f a.1*q x + f a.2*q y := by simp [g,f,Algebra.smul_def]
  refine TrivSqZeroExt.liftEquivOfComm ⟨g,fun a b ↦ ?_⟩
  have hx : q x ^ 2 = 0 := (map_pow q x 2).symm.trans (Ideal.Quotient.eq_zero_iff_mem.mpr
    (Ideal.subset_span (Set.mem_insert _ _)))
  have hy : q y ^ 2 = 0 := (map_pow q y 2).symm.trans (Ideal.Quotient.eq_zero_iff_mem.mpr
    (Ideal.subset_span (Set.mem_insert_of_mem _ rfl)))
  have he : q x*q y = 0 := by rw [← map_mul,hxy,map_zero]
  rw [eq,eq]
  linear_combination (f a.1*f b.1)*hx + (f a.1*f b.2+f a.2*f b.1)*he + (f a.2*f b.2)*hy
private theorem jetMap_apply {x y : A} (hxy : x*y = 0) (z : JetPlane R) :
    jetMap R hxy z = algebraMap R _ z.fst + algebraMap R _ z.snd.1 * Ideal.Quotient.mk _ x +
      algebraMap R _ z.snd.2 * Ideal.Quotient.mk _ y := by
  simp [jetMap,TrivSqZeroExt.liftEquivOfComm_apply,TrivSqZeroExt.lift_def,Algebra.smul_def,add_assoc]
variable [IsNoetherianRing A] [IsLocalRing A]
/-- A complete trait with the same residue field supplies every scalar on the intersection
of the branches. -/
theorem scalars_on_intersection {π : R} [IsPrecomplete (Ideal.span {π}) R]
    {x y : A} (hm : maximalIdeal A = Ideal.span {x,y,algebraMap R A π})
    (res : ∀ a : A, ∃ r : R, a - algebraMap R A r ∈ maximalIdeal A) :
    Function.Surjective (algebraMap R (A ⧸ Ideal.span {x,y})) := by
  let J := Ideal.span {x,y}
  let Q := A ⧸ J
  let q := Ideal.Quotient.mk J
  let f := algebraMap R Q
  have leM : J ≤ maximalIdeal A := by
    rw [hm]
    apply Ideal.span_mono
    rintro z (rfl | rfl) <;> simp
  have : Nontrivial Q := Ideal.Quotient.nontrivial_iff.mpr (ne_top_of_le_ne_top (maximalIdeal.isMaximal A).ne_top leM)
  have : IsLocalRing Q := IsLocalRing.of_surjective' q Ideal.Quotient.mk_surjective
  have qx : q x = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_insert _ _))
  have qy : q y = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_insert_of_mem _ rfl))
  have e : (Ideal.span {π}).map f = maximalIdeal Q := by
    rw [← map_maximalIdeal_of_surjective q Ideal.Quotient.mk_surjective,hm,Ideal.map_span,Ideal.map_span]
    simp [qx,qy,Ideal.span_insert]
    rfl
  have : IsHausdorff ((Ideal.span {π}).map f) Q := e ▸ IsHausdorff.of_isLocalRing (maximalIdeal Q) Q (maximalIdeal.isMaximal Q).ne_top
  apply surjective_of_mk_map_comp_surjective (I := Ideal.span {π}) f
  intro z
  obtain ⟨b,rfl⟩ := Ideal.Quotient.mk_surjective z
  obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective (I := J) b
  obtain ⟨r,hr⟩ := res a
  refine ⟨r,Ideal.Quotient.eq.mpr ?_⟩
  change q (algebraMap R A r) - q a ∈ (Ideal.span {π}).map f
  rw [← map_sub,e,← map_maximalIdeal_of_surjective q Ideal.Quotient.mk_surjective]
  exact Ideal.mem_map_of_mem q (by simpa using (maximalIdeal A).neg_mem hr)
omit [IsNoetherianRing A] [IsLocalRing A] in
private theorem jetMap_onto {x y : A} (hxy : x*y = 0)
    (hs : Function.Surjective (algebraMap R (A ⧸ Ideal.span {x,y}))) :
    Function.Surjective (jetMap R hxy) := by
  let g := algebraMap R A
  let J := Ideal.span {x^2,y^2}
  let q := Ideal.Quotient.mk J
  have dec (z : A) : ∃ r : R, ∃ a b : A, z = g r + a*x + b*y := by
    obtain ⟨r,hr⟩ := hs (Ideal.Quotient.mk _ z)
    obtain ⟨a,b,e⟩ := Ideal.mem_span_pair.mp (Ideal.Quotient.eq.mp hr.symm)
    exact ⟨r,a,b,by change a*x+b*y = z-g r at e; linear_combination -e⟩
  intro z
  obtain ⟨z,rfl⟩ := Ideal.Quotient.mk_surjective (I := J) z
  obtain ⟨r,a,b,hz⟩ := dec z
  obtain ⟨t,c,d,ha⟩ := dec a
  obtain ⟨u,c',d',hb⟩ := dec b
  refine ⟨⟨r,t,u⟩,(jetMap_apply R hxy (⟨r,t,u⟩ : JetPlane R)).trans ?_⟩
  change q (g r) + q (g t)*q x + q (g u)*q y = q z
  rw [← map_mul,← map_mul,← map_add,← map_add,eq_comm]
  apply Ideal.Quotient.eq.mpr
  apply Ideal.mem_span_pair.mpr
  exact ⟨c,d',by rw [hz,ha,hb]; linear_combination -(d+c')*hxy⟩
variable [IsLocalRing R] [IsNoetherianRing R]
omit [IsNoetherianRing R] in
private theorem ker_divisible {π : R} (hmR : maximalIdeal R = Ideal.span {π})
    {x y : A} (hxy : x*y = 0) (hm : maximalIdeal A = Ideal.span {x,y,algebraMap R A π})
    (hx : ¬ algebraMap R A π ∣ x) (hy : ¬ algebraMap R A π ∣ y)
    [IsReduced (A ⧸ Ideal.span {algebraMap R A π})] {z : JetPlane R}
    (hz : jetMap R hxy z = 0) : algebraMap R (JetPlane R) π ∣ z := by
  let g := algebraMap R A
  let k := g π
  let f := Ideal.Quotient.mk (Ideal.span {k})
  let J := Ideal.span {x^2,y^2}
  let q := Ideal.Quotient.mk J
  have xm : x ∈ maximalIdeal A := hm ▸ Ideal.subset_span (by simp)
  have ym : y ∈ maximalIdeal A := hm ▸ Ideal.subset_span (by simp)
  have km : k ∈ maximalIdeal A := hm ▸ Ideal.subset_span (by simp [k,g])
  have divu (r : R) (hr : g r ∈ maximalIdeal A) : π ∣ r := by
    apply Ideal.mem_span_singleton.mp
    rw [← hmR]
    exact fun u ↦ hr (u.map g)
  have eq := (jetMap_apply R hxy z).symm.trans hz
  change q (g z.fst) + q (g z.snd.1)*q x + q (g z.snd.2)*q y = 0 at eq
  simp only [← map_mul,← map_add] at eq
  obtain ⟨a,b,hab⟩ := Ideal.mem_span_pair.mp (Ideal.Quotient.eq_zero_iff_mem.mp eq)
  have h₀ : g z.fst ∈ maximalIdeal A := by
    have vac : g z.fst = a*x^2+b*y^2 - g z.snd.1*x - g z.snd.2*y := by linear_combination -hab
    rw [vac]
    exact ((maximalIdeal A).sub_mem ((maximalIdeal A).sub_mem ((maximalIdeal A).add_mem
      ((maximalIdeal A).mul_mem_left _ ((maximalIdeal A).pow_mem_of_mem xm 2 (by decide)))
      ((maximalIdeal A).mul_mem_left _ ((maximalIdeal A).pow_mem_of_mem ym 2 (by decide))))
      ((maximalIdeal A).mul_mem_left _ xm)) ((maximalIdeal A).mul_mem_left _ ym))
  obtain ⟨r,hr⟩ := divu _ h₀
  have : Nontrivial (A ⧸ Ideal.span {k}) := Ideal.Quotient.nontrivial_iff.mpr
    (ne_top_of_le_ne_top (maximalIdeal.isMaximal A).ne_top ((Ideal.span_singleton_le_iff_mem _).mpr km))
  have : IsLocalRing (A ⧸ Ideal.span {k}) := IsLocalRing.of_surjective' f Ideal.Quotient.mk_surjective
  have fk : f k = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _)
  have eqm : maximalIdeal (A ⧸ Ideal.span {k}) = Ideal.span {f x,f y} := by
    rw [← map_maximalIdeal_of_surjective f Ideal.Quotient.mk_surjective,hm,Ideal.map_span]
    change Ideal.span (f '' {x,y,k}) = _
    simp [fk,Ideal.span_insert]
  have fnz (w : A) (hw : ¬ k ∣ w) : f w ≠ 0 := fun h ↦ hw (Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp h))
  have fxy : f x * f y = 0 := by rw [← map_mul,hxy,map_zero]
  have sx := closed_branch eqm fxy (fnz y hy)
  have sy := closed_branch (by rwa [Set.pair_comm]) ((mul_comm (f y) (f x)).trans fxy) (fnz x hx)
  have identity : (f (g z.snd.1)-f a*f x)*f x + (f (g z.snd.2)-f b*f y)*f y = 0 := by
    have e := congrArg f hab
    rw [hr,map_mul,show g π = k from rfl] at e
    simp only [map_add,map_mul,map_pow,fk,zero_mul,zero_add] at e
    linear_combination -e
  have slope {u v c d e' : A ⧸ Ideal.span {k}} {t : R}
      (hP : (Ideal.span {v}).IsPrime) (hu : u ∉ Ideal.span {v})
      (um : u ∈ maximalIdeal _) (vm : v ∈ maximalIdeal _)
      (h : (f (g t) - c*u)*u+(d-e'*v)*v=0) : π ∣ t := by
    have h₁ : (f (g t)-c*u)*u ∈ Ideal.span {v} := by
      rw [eq_neg_of_add_eq_zero_left h]
      exact (Ideal.span {v}).neg_mem ((Ideal.span {v}).mul_mem_left _ (Ideal.mem_span_singleton_self _))
    have h₂ := (hP.mem_or_mem h₁).resolve_right hu
    have h₃ : f (g t) ∈ maximalIdeal (A ⧸ Ideal.span {k}) :=
      sub_add_cancel (f (g t)) (c*u) ▸ (maximalIdeal _).add_mem
        ((Ideal.span_singleton_le_iff_mem _).mpr vm h₂) ((maximalIdeal _).mul_mem_left _ um)
    exact divu _ (fun unt ↦ h₃ (unt.map f))
  have mx : f x ∈ maximalIdeal (A ⧸ Ideal.span {k}) := eqm ▸ Ideal.subset_span (by simp)
  have my : f y ∈ maximalIdeal (A ⧸ Ideal.span {k}) := eqm ▸ Ideal.subset_span (by simp)
  obtain ⟨v,hv⟩ := slope sy.1 sy.2 mx my identity
  obtain ⟨w,hw⟩ := slope sx.1 sx.2 my mx ((add_comm _ _).trans identity)
  let z' : JetPlane R := ⟨r,v,w⟩
  exact ⟨z', (show z = π • z' from TrivSqZeroExt.ext hr (Prod.ext hv hw)).trans (Algebra.smul_def π z')⟩
private theorem injective_of_regular {U C : Type*} [CommRing U] [CommRing C]
    [IsNoetherianRing U] [IsLocalRing U] (g : U →+* C) {p : U} (hp : ¬ IsUnit p)
    (reg : IsLeftRegular (g p)) (div : ∀ a, g a = 0 → p ∣ a) : Function.Injective g := by
  rw [injective_iff_map_eq_zero]
  intro a ha
  have recur (n : ℕ) (b : U) (hb : g b = 0) : p^n ∣ b := by
    induction n generalizing b with
    | zero => simp
    | succ n ih =>
      obtain ⟨c,rfl⟩ := div _ hb
      rw [map_mul] at hb
      rw [pow_succ']
      exact mul_dvd_mul_left p (ih _ ((isLeftRegular_iff_right_eq_zero_of_mul.mp reg) _ hb))
  have mem : a ∈ ⨅ n : ℕ, (Ideal.span {p})^n := Ideal.mem_iInf.mpr
    (fun n ↦ Ideal.span_singleton_pow p n ▸ (Ideal.mem_span_singleton.mpr (recur n a ha)))
  rwa [Ideal.iInf_pow_eq_bot_of_isLocalRing _ ((Ideal.span_singleton_eq_top.not).mpr hp)] at mem
/-- A crossing whose product is zero over the entire complete trait has a
length-three neighborhood isomorphic to the split rank-two square-zero extension. -/
theorem split_jet {π : R} (hmR : maximalIdeal R = Ideal.span {π}) [IsPrecomplete (Ideal.span {π}) R]
    {x y : A} (hπ : IsLeftRegular (algebraMap R A π)) (hxy : x*y = 0)
    (hm : maximalIdeal A = Ideal.span {x,y,algebraMap R A π})
    (hx : ¬ algebraMap R A π ∣ x) (hy : ¬ algebraMap R A π ∣ y)
    [IsReduced (A ⧸ Ideal.span {algebraMap R A π})]
    (res : ∀ a : A, ∃ r : R, a - algebraMap R A r ∈ maximalIdeal A) :
    Nonempty (JetPlane R ≃ₐ[R] A ⧸ Ideal.span {x^2,y^2}) := by
  have : IsLocalRing (JetPlane R) := IsLocalRing.of_isUnit_or_isUnit_one_sub_self (fun a ↦ by
    simpa only [TrivSqZeroExt.isUnit_iff_isUnit_fst,TrivSqZeroExt.fst_sub,TrivSqZeroExt.fst_one]
      using IsLocalRing.isUnit_or_isUnit_one_sub_self a.fst)
  have : Module.Finite R (JetPlane R) := inferInstanceAs (Module.Finite R (R × (R × R)))
  have : IsScalarTower R (JetPlane R) (JetPlane R) := IsScalarTower.right (R := R) (A := JetPlane R)
  have : IsNoetherianRing (JetPlane R) := IsNoetherianRing.of_finite R _
  have hp : ¬ IsUnit (algebraMap R (JetPlane R) π) := (TrivSqZeroExt.isUnit_iff_isUnit_fst.not).mpr
    (show π ∈ maximalIdeal R from hmR ▸ Ideal.mem_span_singleton_self _)
  refine ⟨AlgEquiv.ofBijective (jetMap R hxy) ⟨injective_of_regular (jetMap R hxy).toRingHom hp ?_
    (fun _ ↦ ker_divisible R hmR hxy hm hx hy),jetMap_onto R hxy (scalars_on_intersection R hm res)⟩⟩
  change IsLeftRegular (jetMap R hxy (algebraMap R (JetPlane R) π))
  rw [AlgHom.commutes]
  exact (jet_regular_of_reduced hπ hxy (hm ▸ Ideal.subset_span (by simp)) hm hx hy).left
end Jets
end
end Submission.Obl.Mazur__prime_level_jacobian_neron_model.ThickNodes
