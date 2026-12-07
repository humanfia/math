import Submission.Transitivity
import Mathlib.GroupTheory.Sylow

namespace Submission.M23.Design

open MulAction Subgroup
open scoped Pointwise

def generatorAElement : GroupType :=
  ⟨pairedGeneratorA, Subgroup.subset_closure (by simp)⟩

def generatorBElement : GroupType :=
  ⟨pairedGeneratorB, Subgroup.subset_closure (by simp)⟩

def conjugateGeneratorAElement : GroupType :=
  generatorBElement * generatorAElement * generatorBElement⁻¹

def normalLetter : Int → GroupType
  | 1 => generatorAElement
  | -1 => generatorAElement⁻¹
  | 2 => conjugateGeneratorAElement
  | -2 => conjugateGeneratorAElement⁻¹
  | _ => 1

def normalWord : List Int :=
  [-2, -2, -1, 2, 1, 2, 1, 1, -2, -2, 1, 2, 1, 1, -2, -2]

def evaluateNormalWord (w : List Int) : GroupType :=
  (w.map normalLetter).prod

theorem pointProjection_injective :
    Function.Injective (fun g : GroupType => g.1.1) := by
  intro g h hpoint
  have hquot : g * h⁻¹ = 1 := by
    apply fixes_six
    intro n
    change g.1.1 (h.1.1⁻¹ (pointOfNat n.val)) = pointOfNat n.val
    calc
      g.1.1 (h.1.1⁻¹ (pointOfNat n.val)) =
          h.1.1 (h.1.1⁻¹ (pointOfNat n.val)) :=
        congrArg
          (fun p : Equiv.Perm Point => p (h.1.1⁻¹ (pointOfNat n.val)))
          hpoint
      _ = pointOfNat n.val := by simp
  simpa only [mul_inv_eq_one] using hquot

instance faithfulPointAction : FaithfulSMul GroupType Point :=
  faithfulSMul_iff.mpr fun g hfix => fixes_six g fun n => hfix (pointOfNat n.val)

instance preprimitivePointAction : IsPreprimitive GroupType Point :=
  MulAction.isPreprimitive_of_is_two_pretransitive
    (isMultiplyPretransitive_of_le_four 2 (by decide))

theorem generatorAElement_pow : generatorAElement ^ 23 = 1 := by
  apply pointProjection_injective
  decide

theorem generatorAElement_ne_one : generatorAElement ≠ 1 := by
  intro h
  have hp := congrArg (fun g : GroupType => g.1.1 (0 : Point)) h
  norm_num [generatorAElement, pairedGeneratorA, generatorA] at hp

theorem generatorAElement_order : orderOf generatorAElement = 23 := by
  letI : Fact (Nat.Prime 23) := ⟨by norm_num⟩
  exact orderOf_eq_prime generatorAElement_pow generatorAElement_ne_one

set_option maxRecDepth 100000 in
theorem evaluateNormalWord_eq_generatorBElement :
    evaluateNormalWord normalWord = generatorBElement := by
  apply pointProjection_injective
  decide

theorem normalLetter_mem (N : Subgroup GroupType) (hN : N.Normal)
    (ha : generatorAElement ∈ N) (i : Int) : normalLetter i ∈ N := by
  have hc : conjugateGeneratorAElement ∈ N :=
    hN.conj_mem generatorAElement ha generatorBElement
  rcases i with n | n
  · rcases n with _ | n
    · exact N.one_mem
    · rcases n with _ | n
      · exact ha
      · rcases n with _ | n
        · exact hc
        · exact N.one_mem
  · rcases n with _ | n
    · exact N.inv_mem ha
    · rcases n with _ | n
      · exact N.inv_mem hc
      · exact N.one_mem

theorem evaluateNormalWord_mem (N : Subgroup GroupType) (hN : N.Normal)
    (ha : generatorAElement ∈ N) (w : List Int) : evaluateNormalWord w ∈ N := by
  induction w with
  | nil => exact N.one_mem
  | cons i w ih =>
      simpa [evaluateNormalWord] using N.mul_mem (normalLetter_mem N hN ha i) ih

theorem eq_top_of_generators_mem (N : Subgroup GroupType)
    (ha : generatorAElement ∈ N) (hb : generatorBElement ∈ N) : N = ⊤ := by
  apply top_unique
  intro g _
  have hle : designGroup ≤ N.map designGroup.subtype := by
    change Subgroup.closure {pairedGeneratorA, pairedGeneratorB} ≤
      N.map designGroup.subtype
    rw [Subgroup.closure_le]
    rw [Set.insert_subset_iff, Set.singleton_subset_iff]
    constructor
    · exact ⟨generatorAElement, ha, rfl⟩
    · exact ⟨generatorBElement, hb, rfl⟩
  obtain ⟨n, hn, hng⟩ := hle g.property
  have hng' : n = g := Subtype.ext hng
  subst g
  exact hn

noncomputable local instance simplicitySubgroupFintype {H : Type*} [Group H] [Finite H]
    (K : Subgroup H) : Fintype K := Fintype.ofFinite K

noncomputable local instance simplicityOrbitFintype {H X : Type*} [Group H]
    [MulAction H X] [Finite X] (x : X) : Fintype (orbit H x) := Fintype.ofFinite _

instance groupTypeIsSimple : IsSimpleGroup GroupType := by
  letI : Nontrivial GroupType :=
    ⟨⟨generatorAElement, 1, generatorAElement_ne_one⟩⟩
  apply IsSimpleGroup.mk
  intro N hN
  by_cases hbot : N = ⊥
  · exact Or.inl hbot
  right
  classical
  letI : N.Normal := hN
  have hnonfixed : fixedPoints N Point ≠ Set.univ := by
    rw [Set.ne_univ_iff_exists_notMem]
    obtain ⟨n, hn⟩ := Subgroup.ne_bot_iff_exists_ne_one.mp hbot
    have hnfix : ¬ ∀ x : Point, n.1 • x = x := by
      intro hfix
      apply hn
      apply Subtype.ext
      exact faithfulSMul_iff.mp (by infer_instance) n.1 hfix
    obtain ⟨x, hx⟩ := not_forall.mp hnfix
    refine ⟨x, ?_⟩
    simp only [mem_fixedPoints]
    intro hfixed
    exact hx (by simpa only [subgroup_smul_def] using hfixed n)
  letI : IsPretransitive N Point :=
    IsQuasiPreprimitive.isPretransitive_of_normal hnonfixed
  have horbit : orbit N (0 : Point) = Set.univ := by
    apply Set.eq_univ_of_forall
    intro y
    exact MulAction.exists_smul_eq N (0 : Point) y
  have horbitCard : Fintype.card (orbit N (0 : Point)) = 23 := by
    let e : orbit N (0 : Point) ≃ Point :=
      { toFun := fun x => x.1
        invFun := fun x => ⟨x, by rw [horbit]; trivial⟩
        left_inv := fun x => Subtype.ext rfl
        right_inv := fun _ => rfl }
    rw [Fintype.card_congr e]
    norm_num [Point]
  have hcard := card_orbit_mul_card_stabilizer_eq_card_group N (0 : Point)
  have h23dvd : 23 ∣ Fintype.card N := by
    refine ⟨Fintype.card (stabilizer N (0 : Point)), ?_⟩
    rw [← hcard, horbitCard]
  letI : Fact (Nat.Prime 23) := ⟨by norm_num⟩
  obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card 23 h23dvd
  let xG : GroupType := x.1
  have hxG : orderOf xG = 23 := (Subgroup.orderOf_coe x).trans hx
  have hgroupCard : Nat.card GroupType = 10200960 := by
    simpa only [Nat.card_eq_fintype_card] using card_groupType
  have hfactor : (Nat.card GroupType).factorization 23 = 1 := by
    rw [hgroupCard]
    have hp : Nat.Prime 23 := by decide
    rw [show 10200960 = 23 * 443520 by norm_num,
      Nat.factorization_mul (by norm_num) (by norm_num), Finsupp.add_apply,
      hp.factorization]
    simp [Nat.factorization_eq_zero_of_not_dvd (by norm_num : ¬ 23 ∣ 443520)]
  have hsylowCard (z : GroupType) (hz : orderOf z = 23) :
      Nat.card (Subgroup.zpowers z) = 23 ^ (Nat.card GroupType).factorization 23 := by
    rw [Nat.card_zpowers, hz, hfactor]
    norm_num
  let PA : Sylow 23 GroupType :=
    Sylow.ofCard (Subgroup.zpowers generatorAElement)
      (hsylowCard generatorAElement generatorAElement_order)
  let PX : Sylow 23 GroupType :=
    Sylow.ofCard (Subgroup.zpowers xG) (hsylowCard xG hxG)
  have hPXle : (PX : Subgroup GroupType) ≤ N := by
    change Subgroup.zpowers xG ≤ N
    exact Subgroup.zpowers_le.mpr x.property
  obtain ⟨g, hg⟩ := MulAction.exists_smul_eq GroupType PX PA
  have haPA : generatorAElement ∈ (PA : Subgroup GroupType) := by
    change generatorAElement ∈ Subgroup.zpowers generatorAElement
    exact Subgroup.mem_zpowers generatorAElement
  have haSmul : generatorAElement ∈ (g • PX : Sylow 23 GroupType) := by
    rw [hg]
    exact haPA
  have ha : generatorAElement ∈ N := by
    change generatorAElement ∈ MulAut.conj g • (PX : Set GroupType) at haSmul
    obtain ⟨z, hz, hzg⟩ := haSmul
    rw [← hzg]
    exact hN.conj_mem z (hPXle hz) g
  have hb : generatorBElement ∈ N := by
    rw [← evaluateNormalWord_eq_generatorBElement]
    exact evaluateNormalWord_mem N hN ha normalWord
  exact eq_top_of_generators_mem N ha hb

end Submission.M23.Design
