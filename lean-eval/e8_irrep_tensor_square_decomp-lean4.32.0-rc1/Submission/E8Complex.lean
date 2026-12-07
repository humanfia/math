import Submission.E8RootSystem
import Submission.GeckE8

namespace Submission.E8Complex

open Function Set Submodule
open Submission.E8RootSystem

abbrev WeightSpace := Fin 8 → ℂ

def root : Index ↪ WeightSpace where
  toFun a i := latticeRoot a i
  inj' := by
    intro a b h
    apply latticeRoot.injective
    funext i
    exact Int.cast_injective (congrFun h i)

def dotEquiv : WeightSpace ≃ₗ[ℂ] Module.Dual ℂ WeightSpace :=
  dotProductEquiv ℂ (Fin 8)

theorem dot_cast (a b : RootLattice) :
    dotEquiv (fun i => (a i : ℂ)) (fun i => (b i : ℂ)) = (dotInt a b : ℂ) := by
  simp [dotEquiv, dotInt, dotProduct]

noncomputable def coroot : Index ↪ WeightSpace where
  toFun a := (1 / 4 : ℂ) • root a
  inj' := by
    intro a b h
    apply root.injective
    exact smul_right_injective WeightSpace (by norm_num : (1 / 4 : ℂ) ≠ 0) h

theorem root_coroot_two (a : Index) : dotEquiv (root a) (coroot a) = 2 := by
  rw [show coroot a = (1 / 4 : ℂ) • root a from rfl]
  simp only [map_smul, smul_eq_mul]
  rw [show dotEquiv (root a) (root a) =
      (dotInt (latticeRoot a) (latticeRoot a) : ℂ) by exact dot_cast _ _]
  rw [root_norm]
  norm_num

theorem pairing_eq_cast_ediv (a b : Index) :
    dotEquiv.flip (coroot a) (root b) =
      ((dotInt (latticeRoot b) (latticeRoot a) / 4 : ℤ) : ℂ) := by
  rw [show dotEquiv.flip (coroot a) (root b) = dotEquiv (root b) (coroot a) from rfl]
  rw [show coroot a = (1 / 4 : ℂ) • root a from rfl]
  simp only [map_smul, smul_eq_mul]
  rw [show dotEquiv (root b) (root a) =
      (dotInt (latticeRoot b) (latticeRoot a) : ℂ) by exact dot_cast _ _]
  rw [Int.cast_div (dotInt_dvd_four a b) (by norm_num : ((4 : ℤ) : ℂ) ≠ 0)]
  ring

theorem mapsTo_reflection (a : Index) :
    MapsTo (Module.preReflection (root a) (dotEquiv.flip (coroot a)))
      (range root) (range root) := by
  rintro _ ⟨b, rfl⟩
  obtain ⟨c, hc⟩ := exists_index_of_mem_lattice_of_norm
    (reflect (latticeRoot a) (latticeRoot b)) (reflect_mem_lattice a b)
      (dotInt_reflect_self a b)
  refine ⟨c, ?_⟩
  ext k
  rw [Module.preReflection_apply, pairing_eq_cast_ediv]
  change (latticeRoot c k : ℂ) =
    (latticeRoot b k : ℂ) - (dotInt (latticeRoot b) (latticeRoot a) / 4 : ℤ) *
      (latticeRoot a k : ℂ)
  have h := congrFun hc k
  simp only [reflect, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at h
  exact_mod_cast h

theorem simpleRoot_linearIndependent :
    LinearIndependent ℂ (fun i => root (simple i)) := by
  have h : LinearIndependent ℂ
      (fun i => algebraMap ℚ ℂ ∘ Submission.E8RootSystem.root (simple i)) :=
    linearIndependent_algebraMap_comp_iff.mpr
      Submission.E8RootSystem.simpleRoot_linearIndependent
  simpa [root, Submission.E8RootSystem.root, Function.comp_def] using h

theorem span_root : span ℂ (range root) = ⊤ := by
  have hs : span ℂ (range fun i => root (simple i)) = ⊤ :=
    simpleRoot_linearIndependent.span_eq_top_of_card_eq_finrank (by simp [WeightSpace])
  apply top_unique
  rw [← hs]
  apply Submodule.span_mono
  rintro _ ⟨i, rfl⟩
  exact ⟨simple i, rfl⟩

noncomputable def e8Pairing : RootPairing Index ℂ WeightSpace WeightSpace :=
  RootPairing.mk'' dotEquiv.toLinearMap root coroot root_coroot_two mapsTo_reflection span_root

instance : e8Pairing.IsRootSystem :=
  RootPairing.isRootSystem_mk'' (by
    intro i j
    refine ⟨dotInt (latticeRoot i) (latticeRoot j) / 4, ?_⟩
    exact (pairing_eq_cast_ediv j i).symm)

instance : e8Pairing.IsCrystallographic where
  exists_value i j :=
    ⟨dotInt (latticeRoot i) (latticeRoot j) / 4, by
      rw [show e8Pairing.pairing i j = dotEquiv (root i) (coroot j) by rfl]
      exact (pairing_eq_cast_ediv j i).symm⟩

instance : e8Pairing.IsReduced := by
  rw [RootPairing.isReduced_iff]
  intro i j hdep
  change ¬LinearIndependent ℂ ![root i, root j] at hdep
  change root i = root j ∨ root i = -root j
  have hi0 : root i ≠ 0 := e8Pairing.ne_zero i
  rw [LinearIndependent.pair_iff' hi0] at hdep
  push Not at hdep
  obtain ⟨c, hroot⟩ := hdep
  have hnorm (k : Index) : dotEquiv (root k) (root k) = 8 := by
    rw [show root k = fun i => (latticeRoot k i : ℂ) by rfl]
    rw [dot_cast, root_norm]
    norm_num
  have h := congrArg (fun v => dotEquiv v v) hroot
  have h' : c * (c * 8) = (8 : ℂ) := by
    simpa [map_smul, hnorm] using h
  have hc2 : c * c = 1 := by
    apply mul_right_cancel₀ (by norm_num : (8 : ℂ) ≠ 0)
    calc
      c * c * 8 = c * (c * 8) := by ring
      _ = 8 := h'
      _ = 1 * 8 := by ring
  rcases mul_self_eq_one_iff.mp hc2 with hc | hc
  · left
    simpa [hc] using hroot
  · right
    simpa [hc] using congrArg Neg.neg hroot

theorem root_eq_sum_nat_of_nonneg (a : Index)
    (h : ∀ i, 0 ≤ simpleCoeff a i) :
    root a = ∑ i, (simpleCoeff a i).toNat • root (simple i) := by
  have hq := Submission.E8RootSystem.root_eq_sum_nat_of_nonneg a h
  ext k
  have hk := congrFun hq k
  simpa [root, Submission.E8RootSystem.root] using congrArg (algebraMap ℚ ℂ) hk

theorem neg_root_eq_sum_nat_of_nonpos (a : Index)
    (h : ∀ i, simpleCoeff a i ≤ 0) :
    -root a = ∑ i, (-simpleCoeff a i).toNat • root (simple i) := by
  have hq := Submission.E8RootSystem.neg_root_eq_sum_nat_of_nonpos a h
  ext k
  have hk := congrFun hq k
  simpa [root, Submission.E8RootSystem.root] using congrArg (algebraMap ℚ ℂ) hk

theorem root_mem_or_neg_mem_simple_closure (a : Index) :
    root a ∈ AddSubmonoid.closure (root '' simpleSet) ∨
      -root a ∈ AddSubmonoid.closure (root '' simpleSet) := by
  rcases simpleCoeff_same_sign a with h | h
  · left
    rw [root_eq_sum_nat_of_nonneg a h]
    exact AddSubmonoid.sum_mem _ fun i _ =>
      AddSubmonoid.nsmul_mem _
        (AddSubmonoid.subset_closure
          (show root (simple i) ∈ root '' simpleSet from
            ⟨simple i, ⟨i, rfl⟩, rfl⟩)) _
  · right
    rw [neg_root_eq_sum_nat_of_nonpos a h]
    exact AddSubmonoid.sum_mem _ fun i _ =>
      AddSubmonoid.nsmul_mem _
        (AddSubmonoid.subset_closure
          (show root (simple i) ∈ root '' simpleSet from
            ⟨simple i, ⟨i, rfl⟩, rfl⟩)) _

noncomputable def simpleBase : e8Pairing.Base :=
  RootPairing.Base.mk' e8Pairing simpleSet
    ((linearIndepOn_range_iff
      (fun i j hij => simpleRoot_linearIndependent.injective (congrArg root hij)) root).2 (by
        simpa [Function.comp_def] using simpleRoot_linearIndependent))
    root_mem_or_neg_mem_simple_closure

theorem simple_mem_simpleBase (i : Fin 8) : simple i ∈ simpleBase.support := by
  simp [simpleBase, RootPairing.Base.mk', simpleSet]

noncomputable def simpleEquiv : Fin 8 ≃ simpleBase.support :=
  Equiv.ofBijective (fun i => (⟨simple i, simple_mem_simpleBase i⟩ : simpleBase.support))
    ⟨fun i j hij => Submission.E8RootSystem.simple_injective (Subtype.ext_iff.mp hij),
      fun x => by
        obtain ⟨a, ha⟩ := x
        have ha' : a ∈ simpleSet := by
          simpa [simpleBase, RootPairing.Base.mk'] using ha
        obtain ⟨i, rfl⟩ := ha'
        exact ⟨i, rfl⟩⟩

@[simp]
theorem simpleEquiv_apply (i : Fin 8) : (simpleEquiv i : Index) = simple i := rfl

theorem simpleBase_cartan (i j : Fin 8) :
    simpleBase.cartanMatrix (simpleEquiv j) (simpleEquiv i) = CartanMatrix.E₈ i j := by
  apply (Int.cast_injective : Function.Injective (fun z : ℤ => (z : ℂ)))
  calc
    (simpleBase.cartanMatrix (simpleEquiv j) (simpleEquiv i) : ℂ) =
        e8Pairing.pairing (simpleEquiv j) (simpleEquiv i) :=
      RootPairing.Base.algebraMap_cartanMatrixIn_apply ℤ simpleBase _ _
    _ = dotEquiv (root (simple j)) (coroot (simple i)) := by rfl
    _ = ((dotInt (latticeRoot (simple j)) (latticeRoot (simple i)) / 4 : ℤ) : ℂ) :=
      pairing_eq_cast_ediv (simple i) (simple j)
    _ = (CartanMatrix.E₈ i j : ℂ) := by
      norm_cast
      fin_cases i <;> fin_cases j <;> decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem root_mem_of_invariant {q : Submodule ℂ WeightSpace}
    (hq : ∀ k, q ∈ Module.End.invtSubmodule (e8Pairing.reflection k))
    {i j : Index} (hi : root i ∈ q) (hpair : e8Pairing.pairing i j ≠ 0) :
    root j ∈ q := by
  have hi' : e8Pairing.root i ∈ q := hi
  have href : e8Pairing.reflection j (e8Pairing.root i) ∈ q := by
    exact ((Module.End.mem_invtSubmodule (e8Pairing.reflection j)).mp (hq j)) hi'
  rw [RootPairing.reflection_apply] at href
  have hscaled' : e8Pairing.coroot' j (e8Pairing.root i) • e8Pairing.root j ∈ q := by
    simpa only [sub_sub_cancel] using q.sub_mem hi' href
  rw [RootPairing.coroot_root_eq_pairing] at hscaled'
  have hscaled : e8Pairing.pairing i j • root j ∈ q := hscaled'
  have hinv := q.smul_mem (e8Pairing.pairing i j)⁻¹ hscaled
  simpa [smul_smul, hpair] using hinv

theorem pairing_ne_zero_of_cartan {i j : simpleBase.support}
    (h : simpleBase.cartanMatrix i j ≠ 0) : e8Pairing.pairing i j ≠ 0 := by
  intro hp
  apply h
  apply (Int.cast_injective : Function.Injective (fun z : ℤ => (z : ℂ)))
  calc
    (simpleBase.cartanMatrix i j : ℂ) = e8Pairing.pairing i j :=
      RootPairing.Base.algebraMap_cartanMatrixIn_apply ℤ simpleBase i j
    _ = 0 := hp
    _ = (0 : ℤ) := by simp

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem e8Pairing_isIrreducible : e8Pairing.IsIrreducible := by
  apply RootPairing.IsIrreducible.mk'
  intro q hq hq0
  obtain ⟨x, hxq, hx0⟩ := q.ne_bot_iff.mp hq0
  have hex : ∃ k : Index, e8Pairing.coroot' k x ≠ 0 := by
    by_contra h
    push Not at h
    apply hx0
    exact e8Pairing.eq_zero_iff_forall_coroot'_eq_zero.mpr h
  obtain ⟨k, hk⟩ := hex
  have href : e8Pairing.reflection k x ∈ q := by
    have hx := ((Module.End.mem_invtSubmodule (e8Pairing.reflection k)).mp (hq k)) hxq
    change e8Pairing.reflection k x ∈ q at hx
    exact hx
  rw [RootPairing.reflection_apply] at href
  have hscaled : e8Pairing.coroot' k x • e8Pairing.root k ∈ q := by
    simpa only [sub_sub_cancel] using q.sub_mem hxq href
  have hrootk' := q.smul_mem (e8Pairing.coroot' k x)⁻¹ hscaled
  have hrootk : root k ∈ q := by
    rw [smul_smul, inv_mul_cancel₀ hk, one_smul] at hrootk'
    exact hrootk'
  let p : Index → Prop := fun i => root i ∈ q →
    ∃ j : simpleBase.support, root j ∈ q
  have hpk : p k := simpleBase.induction_reflect k
    (fun i hi hneg => hi (by
      have hrootneg : root (e8Pairing.reflectionPerm i i) = -root i := by
        change e8Pairing.root (e8Pairing.reflectionPerm i i) = -e8Pairing.root i
        rw [RootPairing.root_reflectionPerm, RootPairing.reflection_apply_self]
      rw [hrootneg] at hneg
      simpa using q.neg_mem hneg))
    (fun i hi hmem => ⟨⟨i, hi⟩, hmem⟩)
    (fun i j hi hj hmem => hi (by
      have href' : e8Pairing.reflection j (root (e8Pairing.reflectionPerm j i)) ∈ q := by
        have hx := ((Module.End.mem_invtSubmodule (e8Pairing.reflection j)).mp (hq j)) hmem
        change e8Pairing.reflection j (root (e8Pairing.reflectionPerm j i)) ∈ q at hx
        exact hx
      change e8Pairing.reflection j (e8Pairing.root (e8Pairing.reflectionPerm j i)) ∈ q at href'
      rw [← RootPairing.root_reflectionPerm, RootPairing.reflectionPerm_self] at href'
      exact href'))
  obtain ⟨t, ht⟩ := hpk hrootk
  let i0 : Fin 8 := simpleEquiv.symm t
  have hi0 : root (simpleEquiv i0) ∈ q := by
    simpa [i0] using ht
  have hall (j : Fin 8) : root (simpleEquiv j) ∈ q :=
    Submission.E8RootSystem.e8_connected_induction
      (fun i => root (simpleEquiv i) ∈ q) i0 j hi0
      (fun i j hi hcart => root_mem_of_invariant hq hi <|
        pairing_ne_zero_of_cartan <| by
          rw [simpleBase_cartan j i]
          exact hcart)
  have hspan : Submodule.span ℂ (Set.range fun i => root (simple i)) = ⊤ :=
    simpleRoot_linearIndependent.span_eq_top_of_card_eq_finrank (by simp [WeightSpace])
  apply top_unique
  rw [← hspan, Submodule.span_le]
  rintro _ ⟨i, rfl⟩
  simpa using hall i

instance : e8Pairing.IsIrreducible := e8Pairing_isIrreducible

instance : Nonempty Index :=
  ⟨.inl ⟨0, 1, by decide, true, true⟩⟩

abbrev AdjointSpace := Submission.GeckE8.MatrixSpace simpleBase

noncomputable def adjointCertificate : SerreAction.Certificate AdjointSpace :=
  Submission.GeckE8.certificate simpleBase simpleEquiv simpleBase_cartan

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem adjoint_isIrreducible :
    @LieModule.IsIrreducible ℂ (LieAlgebra.e₈ ℂ) AdjointSpace _ _ _ _
      adjointCertificate.lieRingModule := by
  exact Submission.GeckE8.isIrreducible simpleBase simpleEquiv simpleBase_cartan

theorem adjoint_finrank : Module.finrank ℂ AdjointSpace = 248 := by
  have hs : Fintype.card simpleBase.support = 8 := by
    rw [← Fintype.card_congr simpleEquiv]
    simp
  calc
    Module.finrank ℂ AdjointSpace =
        Fintype.card (simpleBase.support ⊕ Index) := by
      simp [AdjointSpace, Submission.GeckE8.MatrixSpace]
    _ = Fintype.card simpleBase.support + Fintype.card Index := Fintype.card_sum
    _ = 8 + 240 := by rw [hs, index_card]
    _ = 248 := by norm_num

end Submission.E8Complex
