import Submission.OrdinaryCharacters

namespace Submission

open scoped BigOperators

noncomputable def conjugacyClassFinset
    {G : Type*} [Group G] [Fintype G] (a : G) : Finset G :=
  by
    classical
    exact Finset.univ.filter (fun h ↦ IsConj a h)

@[simp]
theorem mem_conjugacyClassFinset
    {G : Type*} [Group G] [Fintype G] (a h : G) :
    h ∈ conjugacyClassFinset a ↔ IsConj a h := by
  classical
  simp [conjugacyClassFinset]

noncomputable def classSumAction
    {G : Type*} [Group G] [Fintype G]
    (χ : OrdinaryIrrep G) (a : G) :
    Module.End ℂ χ.rep :=
  ∑ h ∈ conjugacyClassFinset a, χ.rawRep h

theorem classSumAction_commutes
    {G : Type*} [Group G] [Fintype G]
    (χ : OrdinaryIrrep G) (a g : G) :
    χ.rawRep g * classSumAction χ a =
      classSumAction χ a * χ.rawRep g := by
  classical
  rw [classSumAction, Finset.mul_sum, Finset.sum_mul]
  apply Finset.sum_equiv (MulAut.conj g).toEquiv
  · intro h
    rw [mem_conjugacyClassFinset, mem_conjugacyClassFinset]
    change IsConj a h ↔ IsConj a (g * h * g⁻¹)
    have hhconj : IsConj h (g * h * g⁻¹) := isConj_iff.mpr ⟨g, rfl⟩
    constructor
    · intro hah
      exact hah.trans hhconj
    · intro haconj
      exact haconj.trans hhconj.symm
  · intro h hh
    change χ.rawRep g * χ.rawRep h =
      χ.rawRep (g * h * g⁻¹) * χ.rawRep g
    rw [← map_mul, ← map_mul]
    congr 1
    group

theorem classSumAction_eq_smul_id
    {G : Type*} [Group G] [Fintype G]
    (χ : OrdinaryIrrep G) (a : G) :
    ∃ c : ℂ, classSumAction χ a = c • LinearMap.id := by
  letI : Representation.IsIrreducible χ.rawRep := χ.rawRep_isIrreducible
  let φ : Representation.IntertwiningMap χ.rawRep χ.rawRep :=
    { toLinearMap := classSumAction χ a
      isIntertwining' := fun g ↦ (classSumAction_commutes χ a g).symm }
  obtain ⟨c, hc⟩ :=
    (Representation.IsIrreducible.algebraMap_intertwiningMap_bijective_of_isAlgClosed
      (ρ := χ.rawRep)).surjective φ
  refine ⟨c, ?_⟩
  apply LinearMap.ext
  intro v
  have hv := congrArg
    (fun f : Representation.IntertwiningMap χ.rawRep χ.rawRep ↦ f v) hc
  change c • v = classSumAction χ a v at hv
  change classSumAction χ a v = c • v
  exact hv.symm

private theorem trace_classSumAction
    {G : Type*} [Group G] [Fintype G]
    (χ : OrdinaryIrrep G) (a : G) :
    LinearMap.trace ℂ χ.rep (classSumAction χ a) =
      ((conjugacyClassFinset a).card : ℂ) * χ.character a := by
  classical
  rw [classSumAction, map_sum]
  calc
    ∑ h ∈ conjugacyClassFinset a,
        (LinearMap.trace ℂ χ.rep) (χ.rawRep h) =
        ∑ h ∈ conjugacyClassFinset a, χ.character h := by rfl
    _ = ∑ _h ∈ conjugacyClassFinset a, χ.character a := by
      apply Finset.sum_congr rfl
      intro h hh
      have hah : IsConj a h := (mem_conjugacyClassFinset a h).mp hh
      obtain ⟨g, hg⟩ := isConj_iff.mp hah
      rw [← hg]
      exact Representation.char_conj χ.rawRep a g
    _ = ((conjugacyClassFinset a).card : ℂ) * χ.character a := by simp

private theorem trace_smul_id_eq_degree
    {G : Type*} [Group G] [Fintype G]
    (χ : OrdinaryIrrep G) (c : ℂ) :
    LinearMap.trace ℂ χ.rep (c • LinearMap.id) =
      c * χ.character 1 := by
  rw [map_smul]
  change c * (LinearMap.trace ℂ χ.rep) 1 =
    c * χ.character 1
  rw [LinearMap.trace_one]
  congr 1
  simp [OrdinaryIrrep.character]

private theorem trace_classSumAction_mul
    {G : Type*} [Group G] [Fintype G]
    (χ : OrdinaryIrrep G) (a b : G)
    (hconst : ∀ a' b' : G, IsConj a a' → IsConj b b' →
      χ.character (a' * b') = χ.character (a * b)) :
    LinearMap.trace ℂ χ.rep
        (classSumAction χ a * classSumAction χ b) =
      ((conjugacyClassFinset a).card : ℂ) *
        ((conjugacyClassFinset b).card : ℂ) * χ.character (a * b) := by
  classical
  rw [classSumAction, classSumAction, Finset.sum_mul]
  simp_rw [Finset.mul_sum, map_sum]
  calc
    ∑ a' ∈ conjugacyClassFinset a,
        ∑ b' ∈ conjugacyClassFinset b,
          (LinearMap.trace ℂ χ.rep)
            (χ.rawRep a' * χ.rawRep b') =
        ∑ a' ∈ conjugacyClassFinset a,
          ∑ b' ∈ conjugacyClassFinset b, χ.character (a' * b') := by
      apply Finset.sum_congr rfl
      intro a' ha'
      apply Finset.sum_congr rfl
      intro b' hb'
      rw [← map_mul]
      rfl
    _ = ∑ _a' ∈ conjugacyClassFinset a,
          ∑ _b' ∈ conjugacyClassFinset b, χ.character (a * b) := by
      apply Finset.sum_congr rfl
      intro a' ha'
      apply Finset.sum_congr rfl
      intro b' hb'
      exact hconst a' b'
        ((mem_conjugacyClassFinset a a').mp ha')
        ((mem_conjugacyClassFinset b b').mp hb')
    _ = ((conjugacyClassFinset a).card : ℂ) *
        ((conjugacyClassFinset b).card : ℂ) * χ.character (a * b) := by
      simp
      ring

theorem character_mul_eq_degree_mul_of_class_product_constant
    {G : Type*} [Group G] [Fintype G]
    (χ : OrdinaryIrrep G) (a b : G)
    (hconst : ∀ a' b' : G, IsConj a a' → IsConj b b' →
      χ.character (a' * b') = χ.character (a * b)) :
    χ.character a * χ.character b =
      χ.character 1 * χ.character (a * b) := by
  obtain ⟨ca, hca⟩ := classSumAction_eq_smul_id χ a
  obtain ⟨cb, hcb⟩ := classSumAction_eq_smul_id χ b
  let A : ℂ := (conjugacyClassFinset a).card
  let B : ℂ := (conjugacyClassFinset b).card
  have ha : A * χ.character a = ca * χ.character 1 := by
    calc
      A * χ.character a =
          LinearMap.trace ℂ χ.rep
            (classSumAction χ a) := by
              simpa only [A] using (trace_classSumAction χ a).symm
      _ = LinearMap.trace ℂ χ.rep
          (ca • LinearMap.id) := by rw [hca]
      _ = ca * χ.character 1 := trace_smul_id_eq_degree χ ca
  have hb : B * χ.character b = cb * χ.character 1 := by
    calc
      B * χ.character b =
          LinearMap.trace ℂ χ.rep
            (classSumAction χ b) := by
              simpa only [B] using (trace_classSumAction χ b).symm
      _ = LinearMap.trace ℂ χ.rep
          (cb • LinearMap.id) := by rw [hcb]
      _ = cb * χ.character 1 := trace_smul_id_eq_degree χ cb
  have hab : A * B * χ.character (a * b) =
      ca * cb * χ.character 1 := by
    calc
      A * B * χ.character (a * b) =
          LinearMap.trace ℂ χ.rep
            (classSumAction χ a * classSumAction χ b) := by
              simpa only [A, B] using
                (trace_classSumAction_mul χ a b hconst).symm
      _ = LinearMap.trace ℂ χ.rep
          ((ca * cb) • LinearMap.id) := by
            rw [hca, hcb]
            congr 1
            apply LinearMap.ext
            intro v
            change ca • (cb • v) = (ca * cb) • v
            rw [smul_smul]
      _ = ca * cb * χ.character 1 :=
        trace_smul_id_eq_degree χ (ca * cb)
  have hscaled : (A * B) * (χ.character a * χ.character b) =
      (A * B) * (χ.character 1 * χ.character (a * b)) := by
    calc
      (A * B) * (χ.character a * χ.character b) =
          (A * χ.character a) * (B * χ.character b) := by ring
      _ = (ca * χ.character 1) * (cb * χ.character 1) := by rw [ha, hb]
      _ = (ca * cb * χ.character 1) * χ.character 1 := by ring
      _ = (A * B * χ.character (a * b)) * χ.character 1 := by rw [hab]
      _ = (A * B) * (χ.character 1 * χ.character (a * b)) := by ring
  have hA : A ≠ 0 := by
    have ha_mem : a ∈ conjugacyClassFinset a :=
      (mem_conjugacyClassFinset a a).mpr (IsConj.refl a)
    have hpos : 0 < (conjugacyClassFinset a).card :=
      Finset.card_pos.mpr ⟨a, ha_mem⟩
    dsimp only [A]
    exact_mod_cast hpos.ne'
  have hB : B ≠ 0 := by
    have hb_mem : b ∈ conjugacyClassFinset b :=
      (mem_conjugacyClassFinset b b).mpr (IsConj.refl b)
    have hpos : 0 < (conjugacyClassFinset b).card :=
      Finset.card_pos.mpr ⟨b, hb_mem⟩
    dsimp only [B]
    exact_mod_cast hpos.ne'
  exact mul_left_cancel₀ (mul_ne_zero hA hB) hscaled

end Submission
