import Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five.GeometricEuler
namespace Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five.FrameSections
open AlgebraicGeometry CategoryTheory TopologicalSpace Filter Topology
open Submission.Lib.CurvePicard CurveDivisors Submission.Lib.AbelFiberDegree
noncomputable section
set_option backward.isDefEq.respectTransparency false
universe u
variable {X : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X] [NoetherianSpace X]
  {k : Type u} [Field k] [IsAlgClosed k] {p : X ⟶ Spec (.of k)} [SmoothOfRelativeDimension 1 p]
  (hd : ∀ x : Point X, IsDiscreteValuationRing (X.presheaf.stalk x.val))
  (C : PencilCover p)
def principalOrders (z : X.functionFieldˣ) : Point X →₀ ℤ :=
  orders hd ⟨fun _ => z,fun _ => Eventually.of_forall fun _ => by simp⟩
theorem principalOrders_apply (z : X.functionFieldˣ) (x : Point X) :
    principalOrders hd z x = X.ord z.val x.val := orders_apply hd _ _
include p hd in
theorem exists_point_off_support (D : Point X →₀ ℤ) (z : X.functionFieldˣ) :
    ∃ x : Point X, D x = 0 ∧ X.ord z.val x.val = 0 := by
  classical
  let F := principalOrders hd z
  let S := D.support ∪ F.support
  let B := ⋃ x ∈ (S : Set (Point X)), ({x.val} : Set X)
  have hc : IsClosed B := S.finite_toSet.isClosed_biUnion fun x _ => closed_point hd x
  have hη : genericPoint X ∉ B := by
    rintro h
    obtain ⟨x,_,hx⟩ := Set.mem_iUnion₂.mp h
    exact x.prop hx.symm
  have : Smooth p := SmoothOfRelativeDimension.smooth 1 p
  have : JacobsonSpace X := LocallyOfFiniteType.jacobsonSpace p
  obtain ⟨y,hy,hcl⟩ := nonempty_inter_closedPoints (Z := Bᶜ) ⟨_,hη⟩ hc.isOpen_compl.isLocallyClosed
  let x : Point X := ⟨y,fun h => generic_not_closed p (h ▸ hcl)⟩
  have hx : x ∉ S := fun h => hy (Set.mem_iUnion₂.mpr ⟨x,h,rfl⟩)
  exact ⟨x,Finsupp.notMem_support_iff.mp (fun h => hx (Finset.mem_union_left _ h)),
    ((Finsupp.notMem_support_iff (f := F)).mp (fun h => hx (Finset.mem_union_right _ h)))⟩
theorem exists_good_predecessor (D : Point X →₀ ℤ) (m : ℕ)
    (hD : Good C (weilFrames hd D) (m+2)) :
    ∃ x : Point X, Good C (weilFrames hd (D + Finsupp.single x 1)) (m+1) := by
  classical
  obtain ⟨hR,hE⟩ := (good_iff_euler hd D C _).mp hD
  have hpos : 0 < Module.finrank k (weilSpace hd D p ⊤) := by omega
  have := Module.nontrivial_of_finrank_pos hpos
  obtain ⟨z,hz⟩ := exists_ne (0 : weilSpace hd D p ⊤)
  let t : X.functionField := z.val
  have ht : t ≠ 0 := fun h => hz (Subtype.ext h)
  obtain ⟨x,hx,hord⟩ := exists_point_off_support (p := p) hd D (Units.mk0 t ht)
  let E := D + Finsupp.single x 1
  have hlt : weilSpace hd E p ⊤ < weilSpace hd D p ⊤ := by
    apply lt_of_le_not_ge
    · exact le_weilSpace hd E p le_rfl (fun y _ => by
        change D y ≤ D y + Finsupp.single x 1 y
        simp [Finsupp.single_apply]
        split <;> omega)
    · intro h
      have H := ((mem_weilSpace hd E p ⊤ t).mp (h z.prop)).resolve_left ht x trivial
      have ho : X.ord t x.val = 0 := hord
      simp [E,hx,ho] at H
  have := finite_global_weil hd D C
  have hi := Submodule.finrank_lt_finrank_of_lt hlt
  have hE' : weilEuler hd E C = (m+1 : ℕ) := by
    rw [euler_add_point,hE]
    omega
  have hle := euler_le_sections hd E C
  exact ⟨x,(good_iff_euler hd E C _).mpr ⟨by omega,hE'⟩⟩
theorem exists_good_divisor : ∃ D : Point X →₀ ℤ, Good C (weilFrames hd D) 1 := by
  have descend (m : ℕ) (D : Point X →₀ ℤ) (hD : Good C (weilFrames hd D) (m+1)) :
      ∃ B : Point X →₀ ℤ, Good C (weilFrames hd B) 1 := by
    induction m generalizing D with
    | zero => exact ⟨D,hD⟩
    | succ m ih =>
      obtain ⟨x,hx⟩ := exists_good_predecessor hd C D m hD
      exact ih _ hx
  obtain ⟨n,hn⟩ := (eventually_surjective_pencilTwist C (1 : Frames X)).exists
  let e := pencilTwist C 1 n
  have := pencilTwist_nontrivial C n
  have := finite_global_sections C e
  have hpos := Module.finrank_pos (R := k) (M := overSections p e ⊤)
  obtain ⟨m,hm⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hpos)
  obtain ⟨D,hD⟩ := lineClass_surjective hd (QuotientGroup.mk e)
  have he := (weilFrames_class hd D.toAdd).trans hD
  exact descend m D.toAdd ((good_congr p C he _).mpr ⟨hn,hm⟩)
include C in
theorem degree_eq_of_lineClass_eq {D E : Point X →₀ ℤ}
    (h : lineClass hd (.ofAdd D) = lineClass hd (.ofAdd E)) :
    OrderedDivisor.degree D = OrderedDivisor.degree E := by
  obtain ⟨B,hB⟩ := exists_good_divisor hd C
  let F := B + D - E
  have hF : lineClass hd (.ofAdd F) = lineClass hd (.ofAdd B) := by
    change lineClass hd ((Multiplicative.ofAdd B) * .ofAdd D / .ofAdd E) = _
    rw [map_div,map_mul,h,mul_div_cancel_right]
  have he := (weilFrames_class hd F).trans (hF.trans (weilFrames_class hd B).symm)
  have hf := (good_iff_euler hd F C 1).mp ((good_congr p C he 1).mpr hB)
  have hb := (good_iff_euler hd B C 1).mp hB
  have eq := hf.2.trans hb.2.symm
  rw [euler_degree hd F,euler_degree hd B] at eq
  simp only [F,map_sub,map_add] at eq
  omega
omit [IsAlgClosed k] [SmoothOfRelativeDimension 1 p] in
theorem effective_of_nonzero_section (D : Point X →₀ ℤ) (z : weilSpace hd D p ⊤) (hz : z.val ≠ 0) :
    ∃ E : Point X →₀ ℤ, (∀ x, 0 ≤ E x) ∧ lineClass hd (.ofAdd (-E)) = lineClass hd (.ofAdd D) := by
  let t : X.functionFieldˣ := Units.mk0 z.val hz
  let F := principalOrders hd t
  let E := F-D
  have hD := ((mem_weilSpace hd D p ⊤ z.val).mp z.prop).resolve_left hz
  refine ⟨E,fun x => sub_nonneg.mpr (hD x trivial), (lineClass_eq_iff hd _ _).mpr ⟨t⁻¹,fun x => ?_⟩⟩
  change -(F x - D x) - D x = X.ord t⁻¹.val x.val
  rw [Units.val_inv_eq_inv_val,Scheme.ord_inv,← principalOrders_apply hd t]
  change -(F x - D x) - D x = - F x
  omega
omit [IsAlgClosed k] [SmoothOfRelativeDimension 1 p] in
theorem effective_of_positive_euler (D : Point X →₀ ℤ) (h : 0 < weilEuler hd D C) :
    ∃ E : Point X →₀ ℤ, (∀ x, 0 ≤ E x) ∧ lineClass hd (.ofAdd (-E)) = lineClass hd (.ofAdd D) := by
  have hle := euler_le_sections hd D C
  have hpos : 0 < Module.finrank k (weilSpace hd D p ⊤) := by omega
  have := Module.nontrivial_of_finrank_pos hpos
  obtain ⟨z,hz⟩ := exists_ne (0 : weilSpace hd D p ⊤)
  exact effective_of_nonzero_section hd D z (fun h => hz (Subtype.ext h))
/-- For a single degree on each geometric fiber, every degree-zero translate
has a nonspecial representative on a power of the curve. -/
theorem exists_nonspecial_tuples :
    ∃ g : ℕ, ∀ L : Point X →₀ ℤ, OrderedDivisor.degree L = 0 →
      ∃ v : Fin g → Point X, Good C (weilFrames hd (L - OrderedDivisor.ofTuple v)) 1 := by
  classical
  obtain ⟨B,hB⟩ := exists_good_divisor hd C
  have hχ := ((good_iff_euler hd B C 1).mp hB).2
  refine ⟨(-OrderedDivisor.degree B).toNat,fun L hL => ?_⟩
  have hE : weilEuler hd (B-L) C = 1 := by
    rw [euler_degree hd (B-L),map_sub,hL,sub_zero,← euler_degree]
    exact hχ
  obtain ⟨E,hpos,he⟩ := effective_of_positive_euler hd C (B-L) (by omega)
  have hdeg := degree_eq_of_lineClass_eq hd C he
  rw [map_neg,map_sub,hL,sub_zero] at hdeg
  have hnon : 0 ≤ OrderedDivisor.degree E := by
    change 0 ≤ ∑ x ∈ E.support, E x
    exact Finset.sum_nonneg fun x _ => hpos x
  obtain ⟨v, hv⟩ := OrderedDivisor.exists_tuple E hpos (n := (-OrderedDivisor.degree B).toNat) (by omega)
  have hb : lineClass hd (.ofAdd (L - OrderedDivisor.ofTuple v)) = lineClass hd (.ofAdd B) := by
    rw [hv,sub_eq_add_neg]
    change lineClass hd (Multiplicative.ofAdd L * .ofAdd (-E)) = _
    rw [map_mul,he]
    change _ * lineClass hd (Multiplicative.ofAdd B / .ofAdd L) = _
    rw [map_div]
    simp [div_eq_mul_inv]
  exact ⟨v,(good_congr p C ((weilFrames_class hd _).trans (hb.trans (weilFrames_class hd B).symm)) 1).mpr hB⟩
end
end Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five.FrameSections
