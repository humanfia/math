import Submission.Obl.Mazur__geometric_seven_torsion_card.Periodic
import Submission.Lib.RationalTwoIsogeny.Basic
namespace Submission.Obl.Mazur__geometric_seven_torsion_card
namespace Periodic
open WeierstrassCurve WeierstrassCurve.Affine WeierstrassCurve.Affine.Point
open Polynomial Submission.Lib.RationalTwoIsogeny
noncomputable section
variable {F : Type*} [Field F] [CharZero F] [DecidableEq F] (a b : F)
omit [CharZero F] [DecidableEq F] in
private theorem top_scale (u v c : F) : top b (c*u) (c*v) = c^4*top b u v := by unfold top; ring
omit [CharZero F] [DecidableEq F] in
private theorem bot_scale (u v c : F) : bot a b (c*u) (c*v) = c^4*bot a b u v := by unfold bot form; ring
private theorem double_pair (hb : b ≠ 0) (hd : a^2-4*b ≠ 0) (P : (twoModel a b).toAffine.Point) :
    ∃ c : F, c ≠ 0 ∧ top b (P.xRep 0) (P.xRep 1) = c*(P+P).xRep 0 ∧
      bot a b (P.xRep 0) (P.xRep 1) = c*(P+P).xRep 1 := by
  cases P with
  | zero =>
    change ∃ c : F, c ≠ 0 ∧ top b 1 0 = c*((0:(twoModel a b).toAffine.Point)+0).xRep 0 ∧ bot a b 1 0 = c*((0:(twoModel a b).toAffine.Point)+0).xRep 1
    exact ⟨1,one_ne_zero,by simp [top],by simp [bot,form]⟩
  | some x y h =>
    have hf : y^2=form a b x 1 := by
      have hxy := (twoModel_equation a b x y).mp h.1
      unfold form; linear_combination hxy
    by_cases hy : y = (twoModel a b).toAffine.negY x y
    · have hz : y = 0 := by simp [negY,twoModel] at hy; linear_combination hy/2
      have hD : bot a b x 1 = 0 := by rw [bot,← hf,hz]; ring
      have hN := (no_base_point a b hb hd (u := x) (v := 1) (Or.inr one_ne_zero)).resolve_right
        (not_not_intro hD)
      refine ⟨top b x 1,hN,?_,?_⟩ <;> rw [add_self_of_Y_eq hy] <;> simp [xRep,hD]
    · have hD : bot a b x 1 ≠ 0 := by
        rw [bot,← hf]
        apply mul_ne_zero (by norm_num)
        exact pow_ne_zero 2 (fun h => hy (by simp [h,negY,twoModel]))
      refine ⟨bot a b x 1,hD,?_,?_⟩
      · rw [xRep_add_self_of_Y_ne h hy]
        change top b x 1 = bot a b x 1 * (_ / _)
        have htop : x^4-(twoModel a b).b₄*x^2-2*(twoModel a b).b₆*x-(twoModel a b).b₈ = top b x 1 := by
          simp [WeierstrassCurve.b₄,WeierstrassCurve.b₆,WeierstrassCurve.b₈,twoModel,top]
          ring
        have hbot : 4*x^3+(twoModel a b).b₂*x^2+2*(twoModel a b).b₄*x+(twoModel a b).b₆ = bot a b x 1 := by
          simp [WeierstrassCurve.b₂,WeierstrassCurve.b₄,WeierstrassCurve.b₆,twoModel,bot,form]
          ring
        rw [htop,hbot]; field_simp
      · rw [xRep_add_self_of_Y_ne h hy]
        change bot a b x 1 = bot a b x 1*1
        simp
private theorem iter_pair (hb : b ≠ 0) (hd : a^2-4*b ≠ 0) {x y : F} (h : (twoModel a b).toAffine.Nonsingular x y) (n : ℕ) :
    ∃ c : F, c ≠ 0 ∧ (iter a b n).1.eval x = c*((2^n : ℕ) • (some x y h)).xRep 0 ∧
      (iter a b n).2.eval x = c*((2^n : ℕ) • (some x y h)).xRep 1 := by
  induction n with
  | zero => exact ⟨1,one_ne_zero,by simp [iter],by simp [iter]⟩
  | succ n ih =>
    obtain ⟨c,hc,hx,hy⟩ := ih
    obtain ⟨k,hk,hx',hy'⟩ := double_pair a b hb hd ((2^n : ℕ) • some x y h)
    refine ⟨c^4*k,mul_ne_zero (pow_ne_zero 4 hc) hk,?_,?_⟩
    · rw [iter_succ,pow_succ' (2:ℕ) n,mul_smul,two_nsmul]
      change eval x (top (C b) _ _) = _
      simp only [top,eval_sub,eval_mul,eval_C,eval_pow,hx,hy]
      change top b (_*_) (_*_) = _
      rw [top_scale,hx',mul_assoc]
    · rw [iter_succ,pow_succ' (2:ℕ) n,mul_smul,two_nsmul]
      change eval x (bot (C a) (C b) _ _) = _
      simp only [bot,form,eval_mul,eval_ofNat,eval_add,eval_pow,eval_C,hx,hy]
      change bot a b (_*_) (_*_) = _
      rw [bot_scale,hy',mul_assoc]
theorem fixed_iff (hb : b ≠ 0) (hd : a^2-4*b ≠ 0) {x y : F} (h : (twoModel a b).toAffine.Nonsingular x y) :
    (fixed a b 3).eval x = 0 ↔ (7 : ℕ) • some x y h = 0 ∨ (9 : ℕ) • some x y h = 0 := by
  let P := some x y h
  obtain ⟨c,hc,hu,hv⟩ := iter_pair a b hb hd h 3
  change _ = c*((8 : ℕ) • P).xRep 0 at hu
  change _ = c*((8 : ℕ) • P).xRep 1 at hv
  have he : (fixed a b 3).eval x = 0 ↔ ((8 : ℕ) • P).xRep = P.xRep := by
    simp only [fixed,eval_sub,eval_mul,eval_X,hu,hv,sub_eq_zero,
      show x*(c*(((8 : ℕ) • P).xRep 1)) = c*(x*(((8 : ℕ) • P).xRep 1)) by ring,
      mul_right_inj' hc]
    generalize ((8 : ℕ) • P) = Q
    cases Q with
    | zero => simp [P,xRep]
    | some u v hu => simp [P,xRep]
  rw [he,xRep_eq_xRep_iff]
  change (8 : ℕ) • P = P ∨ (8 : ℕ) • P = -P ↔ _
  have h7 : (8 : ℕ) • P = (7 : ℕ) • P+P := by rw [← succ_nsmul]
  have h9 : (9 : ℕ) • P = (8 : ℕ) • P+P := by rw [← succ_nsmul]
  change _ ↔ (7 : ℕ) • P = 0 ∨ (9 : ℕ) • P = 0
  rw [h9,← eq_neg_iff_add_eq_zero,h7,add_eq_right]
variable [IsAlgClosed F]
/-- The 64 fixed abscissas each have two distinct affine lifts. They account for
all nonzero seven- and nine-torsion points without overlap. -/
theorem seven_plus_nine (hb : b ≠ 0) (hd : a^2-4*b ≠ 0) :
    (Finite {P : (twoModel a b).toAffine.Point // (7 : ℕ) • P=0} ∧
      Finite {P : (twoModel a b).toAffine.Point // (9 : ℕ) • P=0}) ∧
    Nat.card {P : (twoModel a b).toAffine.Point // (7 : ℕ) • P=0}+
    Nat.card {P : (twoModel a b).toAffine.Point // (9 : ℕ) • P=0} = 130 := by
  classical
  let W := (twoModel a b).toAffine
  let := twoModel_isElliptic hb hd
  let roots := (fixed a b 3).roots.toFinset
  have hp : fixed a b 3 ≠ 0 := fun h => by simpa [h] using degree_fixed a b
  have hr (x : F) : x ∈ roots ↔ (fixed a b 3).eval x = 0 := by
    rw [show roots = _ from rfl,Multiset.mem_toFinset,mem_roots hp]; rfl
  choose g hg using fun r : roots ↦ IsAlgClosed.exists_pow_nat_eq (form a b r.val 1) zero_lt_two
  have hg0 (r : roots) : g r ≠ 0 := fun hz =>
    (regular_root a b hb hd ((hr r.val).mp r.prop)).2.1 (by simpa [hz] using (hg r).symm)
  let t (r : roots) (e : Bool) := if e then g r else -g r
  have hns (r : roots) (e : Bool) : W.Nonsingular (r:F) (t r e) := by
    apply equation_iff_nonsingular.mp
    apply (twoModel_equation ..).mpr
    have hs : (t r e)^2 = form a b (r:F) 1 := by cases e <;> simp [t,hg]
    unfold form at hs
    linear_combination hs
  let lift (z : roots × Bool) := some (W' := W) (z.1:F) (t z.1 z.2) (hns z.1 z.2)
  have hinj : Function.Injective lift := by
    rintro ⟨r,e⟩ ⟨s,d⟩ hh
    obtain ⟨hx,hy⟩ := some.inj hh
    have hs : r = s := Subtype.ext hx
    subst s
    have hn : g r ≠ -g r := fun h => hg0 r (by linear_combination h/2)
    cases e <;> cases d <;> simp_all [t]
  have hcount : (Set.range lift).ncard = 128 := by
    rw [Set.ncard_range_of_injective hinj,Nat.card_prod,Nat.card_eq_fintype_card,Nat.card_eq_fintype_card]
    simp only [Fintype.card_coe,Fintype.card_bool]
    dsimp only [roots]; rw [roots_card a b hb hd]
  let A := (nsmulAddMonoidHom (α := W.Point) 7).ker
  let B := (nsmulAddMonoidHom (α := W.Point) 9).ker
  have hunion : (A:Set W.Point) ∪ (B:Set W.Point) = insert 0 (Set.range lift) := by
    ext Q
    cases Q with
    | zero => change (((7:ℕ) • (0:W.Point) = 0 ∨ (9:ℕ) • (0:W.Point) = 0) ↔ _); simp; rfl
    | some x y h =>
      change ((7:ℕ) • some x y h = 0 ∨ (9:ℕ) • some x y h = 0) ↔ _
      rw [← fixed_iff a b hb hd h]
      simp only [Set.mem_insert_iff,some_ne_zero,false_or]
      constructor
      · intro hh
        let r : roots := ⟨x,(hr x).mpr hh⟩
        have hxy := (twoModel_equation a b x y).mp h.1
        have hs : y^2 = (g r)^2 := by rw [hg]; change _ = form a b x 1; unfold form; linear_combination hxy
        rcases sq_eq_sq_iff_eq_or_eq_neg.mp hs with hy | hy
        · exact ⟨(r,true),some.injEq .. |>.mpr ⟨rfl,hy.symm⟩⟩
        · exact ⟨(r,false),some.injEq .. |>.mpr ⟨rfl,hy.symm⟩⟩
      · rintro ⟨⟨r,e⟩,he⟩
        exact (some.inj he).1 ▸ (hr r.val).mp r.prop
  have hinter : (A:Set W.Point) ∩ (B:Set W.Point) = {0} := by
    ext P
    change ((7:ℕ) • P=0 ∧ (9:ℕ) • P=0) ↔ P=0
    constructor
    · rintro ⟨h7,h9⟩
      have hh : (4:ℕ) • ((7:ℕ) • P) = (3:ℕ) • ((9:ℕ) • P)+P := by abel
      simpa [h7,h9] using hh.symm
    · rintro rfl; simp
  have h0 : (0:W.Point) ∉ Set.range lift := by
    rintro ⟨z,h⟩
    exact some_ne_zero _ h
  have hfin := Set.finite_range lift
  have hu : ((A:Set W.Point) ∪ (B:Set W.Point)).Finite := hunion ▸ hfin.insert 0
  have hcards := Set.ncard_union_add_ncard_inter (A:Set W.Point) (B:Set W.Point)
    (hu.subset Set.subset_union_left) (hu.subset Set.subset_union_right)
  rw [hunion,hinter,Set.ncard_singleton,Set.ncard_insert_of_notMem h0 hfin,hcount] at hcards
  refine ⟨⟨(hu.subset Set.subset_union_left).to_subtype,(hu.subset Set.subset_union_right).to_subtype⟩,?_⟩
  change Nat.card (A:Set W.Point)+Nat.card (B:Set W.Point) = 130
  rw [Nat.card_coe_set_eq,Nat.card_coe_set_eq,← hcards]
theorem card_seven_model (hb : b ≠ 0) (hd : a^2-4*b ≠ 0) :
    Nat.card {P : (twoModel a b).toAffine.Point // (7:ℕ) • P = 0} = 49 := by
  let A := (nsmulAddMonoidHom (α := (twoModel a b).toAffine.Point) 7).ker
  let B := (nsmulAddMonoidHom (α := (twoModel a b).toAffine.Point) 9).ker
  obtain ⟨⟨hA,hB⟩,h⟩ := seven_plus_nine a b hb hd
  change Nat.card A+Nat.card B = 130 at h
  let : Finite A := hA
  let : Finite B := hB
  have hfin (S : AddSubgroup (twoModel a b).toAffine.Point) [Finite S] (n p : ℕ) (hp : p.Prime)
      (he : ∀ x : S, (p^n) • x = 0) : ∃ k, Nat.card S = p^k := by
    let : Fact p.Prime := ⟨hp⟩
    exact IsAddPGroup.iff_card.mp (fun x ↦ ⟨n,he x⟩)
  obtain ⟨i,hi⟩ := hfin A 1 7 (by decide) (fun x ↦ by apply Subtype.ext; exact x.property)
  obtain ⟨j,hj⟩ := hfin B 2 3 (by decide) (fun x ↦ by apply Subtype.ext; exact x.property)
  rw [hi,hj] at h
  have hi3 : i < 3 := (Nat.pow_lt_pow_iff_right (by decide : 1 < 7)).mp (by omega)
  have hj5 : j < 5 := (Nat.pow_lt_pow_iff_right (by decide : 1 < 3)).mp (by omega)
  change Nat.card A = 49
  rw [hi]
  interval_cases i <;> interval_cases j <;> norm_num at *
end
end Periodic
end Submission.Obl.Mazur__geometric_seven_torsion_card
