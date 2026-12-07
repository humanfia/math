import Submission.EquipotentialCover
import Submission.ExternalMonodromy
import Submission.OrbitPolynomial

namespace Submission.EquipotentialMonodromy

open Function Polynomial Set Topology
open scoped unitInterval
open EquipotentialCover ExternalMonodromy Winding
open Helpers OrbitPolynomial

noncomputable section

/-- The universal parametrization of the circle, normalized to have period
one rather than period `2π`. -/
def turnMap : C(ℝ, Circle) :=
  ⟨fun t ↦ Circle.exp (2 * Real.pi * t), by fun_prop⟩

@[simp]
theorem turnMap_apply (t : ℝ) :
    turnMap t = Circle.exp (2 * Real.pi * t) := rfl

theorem turnMap_add_nat (t : ℝ) (n : ℕ) :
    turnMap (t + n) = turnMap t := by
  apply Circle.exp_eq_exp.mpr
  refine ⟨(n : ℤ), ?_⟩
  push_cast
  ring

/-- A collision of two integer translates of a lift of the universal circle
produces a closed loop in the covering space. The normalized polynomial
value winds exactly as many times as the distance between the colliding
translates. -/
theorem exists_loop_of_lift_collision
    (p : ℂ[X]) (R : ℝ) (hR : 0 < R)
    (hcov : IsCoveringMap (normalizedLevelEval p R hR))
    (L : C(ℝ, LevelSpace p R))
    (hL : ∀ t, normalizedLevelEval p R hR (L t) = turnMap t)
    (i j : ℕ) (hij : i < j) (hcollision : L i = L j) :
    let q := j - i
    ∃ c : C(Circle, LevelSpace p R),
      (∀ z, normalizedLevelEval p R hR (c z) =
        (z : Circle) ^ q) ∧
      (∀ t : ℝ,
        c (AddCircle.homeomorphCircle
          (by exact_mod_cast (Nat.sub_pos_of_lt hij).ne') (t : AddCircle (q : ℝ))) =
          L (i + t)) := by
  let q := j - i
  have hq : 0 < q := Nat.sub_pos_of_lt hij
  have hj : j = i + q := by omega
  let A : C(ℝ, LevelSpace p R) :=
    ⟨fun t ↦ L (t + i), L.continuous.comp (by fun_prop)⟩
  let B : C(ℝ, LevelSpace p R) :=
    ⟨fun t ↦ L (t + j), L.continuous.comp (by fun_prop)⟩
  have hABcomp :
      normalizedLevelEval p R hR ∘ A =
        normalizedLevelEval p R hR ∘ B := by
    funext t
    simp only [Function.comp_apply, A, B, ContinuousMap.coe_mk]
    rw [hL, hL]
    exact (turnMap_add_nat t i).trans (turnMap_add_nat t j).symm
  have hABzero : A 0 = B 0 := by
    simpa only [A, B, ContinuousMap.coe_mk, zero_add] using hcollision
  have hAB : A = B := by
    apply DFunLike.ext A B
    intro t
    exact congrFun
      (hcov.eq_of_comp_eq A.continuous B.continuous
        hABcomp 0 hABzero) t
  let F : C(ℝ, LevelSpace p R) :=
    ⟨fun t ↦ L (i + t), L.continuous.comp (by fun_prop)⟩
  have hFperiod : Function.Periodic F (q : ℝ) := by
    intro t
    have ht := congrArg (fun G : C(ℝ, LevelSpace p R) ↦ G t) hAB
    have ht' : L (t + i) = L (t + j) := by
      simpa only [A, B, ContinuousMap.coe_mk] using ht
    change L (i + (t + q)) = L (i + t)
    rw [hj] at ht'
    simpa only [Nat.cast_add, add_assoc, add_comm, add_left_comm] using
      ht'.symm
  let Q : C(AddCircle (q : ℝ), LevelSpace p R) :=
    ⟨hFperiod.lift, by
      exact continuous_coinduced_dom.mpr (map_continuous F)⟩
  let e : AddCircle (q : ℝ) ≃ₜ Circle :=
    AddCircle.homeomorphCircle (by exact_mod_cast hq.ne')
  let c : C(Circle, LevelSpace p R) :=
    ⟨fun z ↦ Q (e.symm z), Q.continuous.comp e.symm.continuous⟩
  have hQnorm (x : AddCircle (q : ℝ)) :
      normalizedLevelEval p R hR (Q x) =
        AddCircle.toCircle x ^ q := by
    induction x using QuotientAddGroup.induction_on
    rename_i t
    change normalizedLevelEval p R hR (L (i + t)) =
      Circle.exp (2 * Real.pi / q * t) ^ q
    rw [hL]
    rw [← Circle.exp_natCast_mul]
    apply Circle.exp_eq_exp.mpr
    refine ⟨(i : ℤ), ?_⟩
    push_cast
    field_simp
    ring
  refine ⟨c, ?_, ?_⟩
  · intro z
    simp only [c, ContinuousMap.coe_mk]
    have he : AddCircle.toCircle (e.symm z) = z := by
      rw [← AddCircle.homeomorphCircle_apply]
      exact e.apply_symm_apply z
    exact
      (hQnorm (e.symm z)).trans
        (congrArg (fun w : Circle ↦ w ^ q) he)
  · intro t
    simp only [c, ContinuousMap.coe_mk, e,
      Homeomorph.symm_apply_apply, Q, Function.Periodic.lift_coe, F]

/-- The regular equipotentials of every positive-stage critical-orbit
polynomial are connected. The proof uses the full-degree winding
divisibility of escaping parameter loops to force the monodromy of the
polynomial covering to act transitively on its fiber. -/
theorem isConnected_orbitPolynomial_level
    (m : ℕ) (R : ℝ) (hR : 2 < R)
    (hregular : IsRegularRadius (orbitPolynomial (m + 1)) R) :
    IsConnected
      {z : ℂ | ‖(orbitPolynomial (m + 1)).eval z‖ = R} := by
  let p : ℂ[X] := orbitPolynomial (m + 1)
  let d : ℕ := 2 ^ m
  have hd : 0 < d := by positivity
  have hpdegree : p.natDegree = d := by
    simpa only [p, d] using natDegree_orbitPolynomial_succ m
  have hR0 : 0 < R := by linarith
  have hp : p.natDegree ≠ 0 := by
    rw [hpdegree]
    exact hd.ne'
  let cov : IsCoveringMap (normalizedLevelEval p R hR0) :=
    isCoveringMap_normalizedLevelEval p R hR0 hregular
  obtain ⟨z₀, hz₀⟩ :=
    (p.isOpenQuotientMap_eval hp).surjective (R : ℂ)
  change p.eval z₀ = (R : ℂ) at hz₀
  have hz₀level : ‖p.eval z₀‖ = R := by
    rw [hz₀, Complex.norm_real, Real.norm_of_nonneg hR0.le]
  let x₀ : LevelSpace p R := ⟨z₀, hz₀level⟩
  have hx₀ :
      normalizedLevelEval p R hR0 x₀ = (1 : Circle) := by
    apply Circle.ext
    rw [normalizedLevelEval_coe]
    change p.eval z₀ / (R : ℂ) = 1
    rw [hz₀, div_self]
    exact_mod_cast hR0.ne'
  obtain ⟨L, hLdata, -⟩ :=
    cov.existsUnique_continuousMap_lifts turnMap (0 : ℝ) x₀
      (by simpa [turnMap] using hx₀)
  have hL (t : ℝ) :
      normalizedLevelEval p R hR0 (L t) = turnMap t :=
    congrFun hLdata.2 t
  let rootPolynomial : ℂ[X] := p - C (R : ℂ)
  have hrootDegree : rootPolynomial.natDegree = d := by
    simpa only [rootPolynomial, natDegree_sub_C] using hpdegree
  have hrootNe : rootPolynomial ≠ 0 := by
    intro hz
    have := congrArg Polynomial.natDegree hz
    simp only [hrootDegree, natDegree_zero] at this
    omega
  have hLvalue (k : ℕ) :
      p.eval ((L k : LevelSpace p R) : ℂ) = (R : ℂ) := by
    have hkcircle : turnMap (k : ℝ) = 1 := by
      simpa using turnMap_add_nat 0 k
    have hk :=
      congrArg Subtype.val ((hL k).trans hkcircle)
    rw [normalizedLevelEval_coe] at hk
    simpa only [Circle.coe_one, div_eq_one_iff_eq
      (show (R : ℂ) ≠ 0 by exact_mod_cast hR0.ne')] using hk
  have hLroot (k : ℕ) :
      ((L k : LevelSpace p R) : ℂ) ∈ rootPolynomial.rootSet ℂ := by
    rw [mem_rootSet, coe_aeval_eq_eval]
    refine ⟨hrootNe, ?_⟩
    simp only [rootPolynomial, eval_sub, eval_C, hLvalue, sub_self]
  let sample (k : ℕ) : rootPolynomial.rootSet ℂ :=
    ⟨(L k : LevelSpace p R), hLroot k⟩
  have hrootCard :
      Fintype.card (rootPolynomial.rootSet ℂ) ≤ d := by
    rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
    exact
      (Polynomial.ncard_rootSet_le rootPolynomial ℂ).trans_eq
        hrootDegree
  have collision_forces_full_turns :
      ∀ i j : ℕ, i < j → j ≤ d → L i = L j → d ≤ j - i := by
    intro i j hij hjd hcollision
    obtain ⟨c, hcnorm, -⟩ :=
      exists_loop_of_lift_collision p R hR0 cov L hL i j hij
        hcollision
    let parameter : C(Circle, ℂ) :=
      ⟨fun z ↦ (c z : ℂ),
        continuous_subtype_val.comp c.continuous⟩
    have hparameter_escape (z : Circle) :
        2 < ‖orbit (parameter z) (m + 1)‖ := by
      rw [← eval_orbitPolynomial]
      simp only [parameter, ContinuousMap.coe_mk]
      change 2 < ‖p.eval (c z : ℂ)‖
      rw [(c z).2]
      exact hR
    obtain ⟨w, hw⟩ :=
      orbitLoop_winding_full_degree_of_escape parameter (m + 1)
        (by omega) hparameter_escape
    let q : ℕ := j - i
    have hq : 0 < q := Nat.sub_pos_of_lt hij
    have horbitLoop :
        orbitLoop parameter (m + 1) =
          constMulMap (R : ℂ)
            (zpowMap circleCoe circleCoe_ne_zero (q : ℤ)) := by
      ext z
      rw [orbitLoop_apply, ← eval_orbitPolynomial]
      simp only [parameter, ContinuousMap.coe_mk]
      change p.eval (c z : ℂ) =
        (R : ℂ) * (z : ℂ) ^ (q : ℤ)
      have hz :=
        congrArg Subtype.val (hcnorm z)
      rw [normalizedLevelEval_coe] at hz
      have hRne : (R : ℂ) ≠ 0 := by exact_mod_cast hR0.ne'
      rw [div_eq_iff hRne] at hz
      calc
        p.eval (c z : ℂ) = (z : ℂ) ^ q * (R : ℂ) := by
          simpa using hz
        _ = (R : ℂ) * (z : ℂ) ^ (q : ℤ) := by
          rw [zpow_natCast, mul_comm]
    have hwind :
        winding (orbitLoop parameter (m + 1))
            (orbitLoop_ne_zero_of_escape hparameter_escape) =
          (q : ℤ) := by
      calc
        winding (orbitLoop parameter (m + 1))
            (orbitLoop_ne_zero_of_escape hparameter_escape) =
            winding
              (constMulMap (R : ℂ)
                (zpowMap circleCoe circleCoe_ne_zero (q : ℤ)))
              (constMulMap_ne_zero
                (by exact_mod_cast hR0.ne') _
                (zpowMap_ne_zero circleCoe circleCoe_ne_zero (q : ℤ))) := by
                  apply winding_congr horbitLoop
        _ = winding
              (zpowMap circleCoe circleCoe_ne_zero (q : ℤ))
              (zpowMap_ne_zero circleCoe circleCoe_ne_zero (q : ℤ)) :=
          winding_constMulMap
            (by exact_mod_cast hR0.ne') _
            (zpowMap_ne_zero circleCoe circleCoe_ne_zero (q : ℤ))
        _ = (q : ℤ) * winding circleCoe circleCoe_ne_zero :=
          winding_zpow circleCoe circleCoe_ne_zero (q : ℤ)
        _ = (q : ℤ) := by rw [winding_circleCoe, mul_one]
    have hdiv :
        (q : ℤ) = (d : ℤ) * w := by
      simpa only [Nat.add_sub_cancel, d] using hwind.symm.trans hw
    have hwpos : 0 < w := by
      have hqz : (0 : ℤ) < q := by exact_mod_cast hq
      have hdz : (0 : ℤ) < d := by exact_mod_cast hd
      by_contra hn
      have hwle : w ≤ 0 := le_of_not_gt hn
      have := mul_nonpos_of_nonneg_of_nonpos hdz.le hwle
      rw [← hdiv] at this
      omega
    have hmul :
        (d : ℤ) ≤ (d : ℤ) * w :=
      calc
        (d : ℤ) = (d : ℤ) * 1 := by ring
        _ ≤ (d : ℤ) * w :=
          Int.mul_le_mul_of_nonneg_left
            (by omega : (1 : ℤ) ≤ w) (Int.natCast_nonneg d)
    rw [← hdiv] at hmul
    exact_mod_cast hmul
  let samples : Fin (d + 1) → rootPolynomial.rootSet ℂ :=
    fun k ↦ sample k
  have hsamples_not_injective : ¬Function.Injective samples := by
    intro hinjective
    have hcard :=
      Fintype.card_le_of_injective samples hinjective
    simp only [Fintype.card_fin] at hcard
    omega
  obtain ⟨a₀, b₀, habsample₀, hab₀⟩ :=
    Function.not_injective_iff.mp hsamples_not_injective
  have habval₀ : a₀.val ≠ b₀.val := fun h ↦ hab₀ (Fin.ext h)
  obtain ⟨a, b, habsample, hablt⟩ :
      ∃ a b : Fin (d + 1),
        sample a.val = sample b.val ∧ a.val < b.val := by
    by_cases hablt : a₀.val < b₀.val
    · exact ⟨a₀, b₀, habsample₀, hablt⟩
    · exact
        ⟨b₀, a₀, habsample₀.symm,
          lt_of_le_of_ne (le_of_not_gt hablt) habval₀.symm⟩
  have hcollision : L a.val = L b.val := by
    apply Subtype.ext
    have hs :=
      congrArg
        (fun x : rootPolynomial.rootSet ℂ ↦ (x : ℂ))
        habsample
    simpa only [sample] using hs
  have hfull :
      d ≤ b.val - a.val :=
    collision_forces_full_turns a.val b.val hablt
      (Nat.le_of_lt_succ b.isLt) hcollision
  have ha0 : a.val = 0 := by omega
  obtain ⟨c, hcnorm, hcsample⟩ :=
    exists_loop_of_lift_collision p R hR0 cov L hL a.val b.val
      hablt hcollision
  have hsampleInjective :
      Function.Injective
        (fun k : Fin d ↦ sample k.val) := by
    intro u v huv
    apply Fin.ext
    by_contra huvval
    by_cases huvlt : u.val < v.val
    · have hLuv : L u.val = L v.val := by
        apply Subtype.ext
        have hs :=
          congrArg
            (fun x : rootPolynomial.rootSet ℂ ↦ (x : ℂ))
            huv
        simpa only [sample] using hs
      have hlarge :=
        collision_forces_full_turns u.val v.val huvlt
          (Nat.le_of_lt v.isLt) hLuv
      omega
    · have hvult : v.val < u.val :=
        lt_of_le_of_ne (le_of_not_gt huvlt) (Ne.symm huvval)
      have hLvu : L v.val = L u.val := by
        apply Subtype.ext
        have hs :=
          congrArg
            (fun x : rootPolynomial.rootSet ℂ ↦ (x : ℂ))
            huv.symm
        simpa only [sample] using hs
      have hlarge :=
        collision_forces_full_turns v.val u.val hvult
          (Nat.le_of_lt u.isLt) hLvu
      omega
  have hsamplesSurjective :
      Function.Surjective
        (fun k : Fin d ↦ sample k.val) := by
    have hcardLower :
        d ≤ Fintype.card (rootPolynomial.rootSet ℂ) := by
      simpa only [Fintype.card_fin] using
        Fintype.card_le_of_injective
          (fun k : Fin d ↦ sample k.val) hsampleInjective
    have hcardEq :
        Fintype.card (Fin d) =
          Fintype.card (rootPolynomial.rootSet ℂ) := by
      simp only [Fintype.card_fin]
      omega
    exact
      ((Fintype.bijective_iff_injective_and_card
        (fun k : Fin d ↦ sample k.val)).2
          ⟨hsampleInjective, hcardEq⟩).2
  have hfiberInRange :
      ∀ y : LevelSpace p R,
        normalizedLevelEval p R hR0 y = 1 →
        y ∈ Set.range c := by
    intro y hy
    have hyvalue : p.eval (y : ℂ) = (R : ℂ) := by
      have hy' := congrArg Subtype.val hy
      rw [normalizedLevelEval_coe] at hy'
      simpa only [Circle.coe_one, div_eq_one_iff_eq
        (show (R : ℂ) ≠ 0 by exact_mod_cast hR0.ne')] using hy'
    have hyroot :
        (y : ℂ) ∈ rootPolynomial.rootSet ℂ := by
      rw [mem_rootSet, coe_aeval_eq_eval]
      refine ⟨hrootNe, ?_⟩
      simp only [rootPolynomial, eval_sub, eval_C, hyvalue, sub_self]
    obtain ⟨k, hk⟩ :=
      hsamplesSurjective ⟨(y : ℂ), hyroot⟩
    have hyL : y = L k.val := by
      apply Subtype.ext
      have hs :=
        congrArg
          (fun x : rootPolynomial.rootSet ℂ ↦ (x : ℂ))
          hk.symm
      simpa only [sample] using hs
    rw [hyL]
    let z : Circle :=
      AddCircle.homeomorphCircle
        (by
          exact_mod_cast (Nat.sub_pos_of_lt hablt).ne')
        ((k.val : ℝ) :
          AddCircle ((b.val - a.val : ℕ) : ℝ))
    refine ⟨z, ?_⟩
    simpa only [z, ha0, Nat.cast_zero, zero_add] using
      hcsample (k.val : ℝ)
  have hcConnected : IsConnected (Set.range c) :=
    isConnected_range c.continuous
  have hx₀range : x₀ ∈ Set.range c := by
    apply hfiberInRange
    exact hx₀
  have hrangeComponent :
      Set.range c ⊆ connectedComponent x₀ :=
    hcConnected.subset_connectedComponent hx₀range
  have hallComponent :
      ∀ y : LevelSpace p R, y ∈ connectedComponent x₀ := by
    intro y
    let γ : Path (normalizedLevelEval p R hR0 y) 1 :=
      PathConnectedSpace.somePath _ _
    let Γ : C(I, LevelSpace p R) :=
      cov.liftPath γ y γ.source
    have hΓzero : Γ 0 = y :=
      cov.liftPath_zero γ y γ.source
    have hΓoneFiber :
        normalizedLevelEval p R hR0 (Γ 1) = 1 := by
      have h :=
        congrFun (cov.liftPath_lifts γ y γ.source) 1
      exact h.trans γ.target
    have hΓoneRange : Γ 1 ∈ Set.range c :=
      hfiberInRange (Γ 1) hΓoneFiber
    have hΓrangeConnected : IsConnected (Set.range Γ) :=
      isConnected_range Γ.continuous
    have hΓoneComponent :
        Γ 1 ∈ connectedComponent x₀ :=
      hrangeComponent hΓoneRange
    have hΓrangeComponent :
        Set.range Γ ⊆ connectedComponent (Γ 1) :=
      hΓrangeConnected.subset_connectedComponent ⟨1, rfl⟩
    have hyComponentOne : y ∈ connectedComponent (Γ 1) := by
      rw [← hΓzero]
      exact hΓrangeComponent ⟨0, rfl⟩
    rw [connectedComponent_eq hΓoneComponent]
    exact hyComponentOne
  haveI : ConnectedSpace (LevelSpace p R) :=
    connectedSpace_iff_connectedComponent.mpr
      ⟨x₀, eq_univ_of_forall fun y ↦ hallComponent y⟩
  have hlevelConnected :
      IsConnected {z : ℂ | ‖p.eval z‖ = R} := by
    simpa only [LevelSpace, Set.image_univ, Subtype.range_coe_subtype,
      Set.preimage_setOf_eq, Set.setOf_mem_eq]
      using
        (isConnected_univ.image
          (fun z : LevelSpace p R ↦ (z : ℂ))
          continuous_subtype_val.continuousOn)
  simpa only [p] using hlevelConnected

end

end Submission.EquipotentialMonodromy
