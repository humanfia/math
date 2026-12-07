/-
Adapted from: here:o002
Deployment helpers written in this workspace for obligation o002.
-/

import Mathlib.Algebra.Group.Action.Basic
import Mathlib.Algebra.Group.Subgroup.Basic
import Mathlib.Algebra.BigOperators.Group.List.Defs
import Mathlib.Data.List.Chain
import Mathlib.Data.Nat.Find
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Logic.Relation

set_option autoImplicit false

namespace Submission.Lib.DeploymentCore

/-- The pullback of a subgroup orbit relation, with displacement oriented backwards. -/
def SubOrbit {Γ X Z : Type*} [Group Γ] [MulAction Γ X]
    (K : Subgroup Γ) (P : Z → X) (x y : Z) : Prop :=
  ∃ g ∈ K, P x = g • P y

namespace SubOrbit

variable {Γ X Z : Type*} [Group Γ] [MulAction Γ X]
variable {K L : Subgroup Γ} {P : Z → X}

theorem equivalence (K : Subgroup Γ) (P : Z → X) : Equivalence (SubOrbit K P) where
  refl x := ⟨1, K.one_mem, by simp⟩
  symm := by
    rintro x y ⟨g, hg, he⟩
    exact ⟨g⁻¹, K.inv_mem hg, by rw [he, inv_smul_smul]⟩
  trans := by
    rintro x y z ⟨g, hg, he⟩ ⟨h, hh, he'⟩
    exact ⟨g * h, K.mul_mem hg hh, by rw [he, he', mul_smul]⟩

theorem mono (hKL : K ≤ L) {x y : Z} (hxy : SubOrbit K P x y) : SubOrbit L P x y := by
  obtain ⟨g, hg, he⟩ := hxy
  exact ⟨g, hKL hg, he⟩

/-- Reversing a displacement does not change a subgroup orbit relation. -/
theorem iff_forward (K : Subgroup Γ) (P : Z → X) (x y : Z) :
    SubOrbit K P x y ↔ ∃ g ∈ K, g • P x = P y := by
  constructor
  · rintro ⟨g, hg, he⟩
    exact ⟨g⁻¹, K.inv_mem hg, by rw [he, inv_smul_smul]⟩
  · rintro ⟨g, hg, he⟩
    exact ⟨g⁻¹, K.inv_mem hg, by rw [← he, inv_smul_smul]⟩

end SubOrbit

/-- The union of a sequence of relations. -/
def RelUnion {Z : Type*} (R : ℕ → Z → Z → Prop) (x y : Z) : Prop := ∃ n, R n x y

/-- An increasing union of equivalence relations is an equivalence relation. -/
theorem relUnion_equivalence {Z : Type*} {R : ℕ → Z → Z → Prop}
    (hmono : Monotone R) (heq : ∀ n, Equivalence (R n)) : Equivalence (RelUnion R) where
  refl x := ⟨0, (heq 0).refl x⟩
  symm := by
    rintro x y ⟨n, hn⟩
    exact ⟨n, (heq n).symm hn⟩
  trans := by
    rintro x y z ⟨n, hn⟩ ⟨m, hm⟩
    exact ⟨max n m, (heq _).trans
      (hmono (Nat.le_max_left n m) x y hn) (hmono (Nat.le_max_right n m) y z hm)⟩

section Relations

variable {Γ X Z : Type*} [Group Γ] [MulAction Γ X]
variable {L H B : Subgroup Γ} {P : Z → X} {QA QB : Z → Z → Prop}

/-- A path through the two factor relations, recording its backwards displacements. -/
inductive FactorPath (L B : Subgroup Γ) (P : Z → X) (QA QB : Z → Z → Prop) :
    Z → Z → List Γ → Prop where
  | nil (x : Z) : FactorPath L B P QA QB x x []
  | cons {x y z : Z} {g : Γ} {l : List Γ} :
      P x = g • P y → ((g ∈ L ∧ QA x y) ∨ (g ∈ B ∧ QB x y)) →
      FactorPath L B P QA QB y z l → FactorPath L B P QA QB x z (g :: l)

/-- Freeness identifies the group displacement of a pair of points. -/
theorem displacement_unique
    (hfree : ∀ z : Z, ∀ g : Γ, g • P z = P z → g = 1)
    {x y : Z} {g h : Γ} (hg : P x = g • P y) (hh : P x = h • P y) : g = h := by
  have he : (h⁻¹ * g) • P y = P y := by
    rw [mul_smul, ← hg, hh, inv_smul_smul]
  exact (inv_mul_eq_one.mp (hfree y (h⁻¹ * g) he)).symm

/-- A step inside a factor relation has its unique displacement in that factor. -/
theorem displacement_mem {K : Subgroup Γ} {Q : Z → Z → Prop}
    (hfree : ∀ z : Z, ∀ g : Γ, g • P z = P z → g = 1)
    (hsub : ∀ x y, Q x y → SubOrbit K P x y)
    {x y : Z} {g : Γ} (hd : P x = g • P y) (hq : Q x y) : g ∈ K := by
  obtain ⟨h, hh, he⟩ := hsub x y hq
  exact displacement_unique hfree hd he ▸ hh

/-- An infinite subgroup has infinite pullback classes whenever the projection covers
its translates and the action is free on the projected range. -/
theorem SubOrbit.infinite_class [Infinite H]
    (hfree : ∀ z : Z, ∀ g : Γ, g • P z = P z → g = 1)
    (hcover : ∀ z : Z, ∀ g ∈ H, ∃ w, P w = g • P z) (x : Z) :
    {y | SubOrbit H P x y}.Infinite := by
  classical
  choose f hf using (fun h : H => hcover x h h.property)
  have hmem : ∀ h : H, SubOrbit H P x (f h) := by
    intro h
    exact ⟨(h : Γ)⁻¹, H.inv_mem h.property, by rw [hf h, inv_smul_smul]⟩
  have hinj : Function.Injective f := by
    intro h k he
    apply Subtype.ext
    have hk : P (f h) = (k : Γ) • P x := by rw [he, hf k]
    exact displacement_unique hfree (hf h) hk
  exact (Set.infinite_range_of_injective hinj).mono (Set.range_subset_iff.mpr hmem)

namespace FactorPath

variable {x y z : Z} {l m : List Γ}

theorem append (hp : FactorPath L B P QA QB x y l)
    (hq : FactorPath L B P QA QB y z m) : FactorPath L B P QA QB x z (l ++ m) := by
  induction hp with
  | nil => exact hq
  | cons hd ht _ ih => exact .cons hd ht (ih hq)

theorem displacement (hp : FactorPath L B P QA QB x y l) : P x = l.prod • P y := by
  induction hp with
  | nil => simp
  | cons hd _ _ ih => simpa only [List.prod_cons, mul_smul] using hd.trans (congrArg _ ih)

theorem letters (hp : FactorPath L B P QA QB x y l) :
    ∀ g ∈ l, g ∈ L ∨ g ∈ B := by
  induction hp with
  | nil => simp
  | @cons x y z g l _ ht _ ih =>
    intro a ha
    rcases List.mem_cons.mp ha with rfl | ha
    · exact ht.elim (fun h => Or.inl h.1) (fun h => Or.inr h.1)
    · exact ih a ha

/-- A suffix of a path of minimum length again has minimum length. -/
theorem minimal_tail {g : Γ}
    (hd : P x = g • P y) (ht : (g ∈ L ∧ QA x y) ∨ (g ∈ B ∧ QB x y))
    (hmin : ∀ m, FactorPath L B P QA QB x z m → (g :: l).length ≤ m.length) :
    ∀ m, FactorPath L B P QA QB y z m → l.length ≤ m.length := by
  intro m hm
  have := hmin (g :: m) (.cons hd ht hm)
  simpa using this

/-- Consecutive steps of a shortest path cannot lie in the same factor relation. -/
theorem minimal_pair {w : Z} {g h : Γ}
    (hQA : Equivalence QA) (hQB : Equivalence QB)
    (hfree : ∀ z : Z, ∀ g : Γ, g • P z = P z → g = 1)
    (hsubA : ∀ x y, QA x y → SubOrbit L P x y)
    (hsubB : ∀ x y, QB x y → SubOrbit B P x y)
    (hdg : P x = g • P y) (hdh : P y = h • P z)
    (hp : FactorPath L B P QA QB z w l)
    (hmin : ∀ m, FactorPath L B P QA QB x w m → (g :: h :: l).length ≤ m.length) :
    ¬((QA x y ∧ QA y z) ∨ (QB x y ∧ QB y z)) := by
  intro hsame
  have hd : P x = (g * h) • P z := by rw [hdg, hdh, mul_smul]
  have ht : (g * h ∈ L ∧ QA x z) ∨ (g * h ∈ B ∧ QB x z) := by
    rcases hsame with hsame | hsame
    · exact Or.inl ⟨L.mul_mem (displacement_mem hfree hsubA hdg hsame.1)
          (displacement_mem hfree hsubA hdh hsame.2), hQA.trans hsame.1 hsame.2⟩
    · exact Or.inr ⟨B.mul_mem (displacement_mem hfree hsubB hdg hsame.1)
          (displacement_mem hfree hsubB hdh hsame.2), hQB.trans hsame.1 hsame.2⟩
  have := hmin ((g * h) :: l) (.cons hd ht hp)
  simp only [List.length_cons] at this
  omega

/-- A shortest path with at least two steps begins with two letters outside the amalgam,
of opposite factor types. -/
theorem minimal_first_pair {w : Z} {g h : Γ}
    (hQA : Equivalence QA) (hQB : Equivalence QB)
    (hfree : ∀ z : Z, ∀ g : Γ, g • P z = P z → g = 1)
    (hsubA : ∀ x y, QA x y → SubOrbit L P x y)
    (hsubB : ∀ x y, QB x y → SubOrbit B P x y)
    (hcompat : ∀ x y, SubOrbit H P x y → (QA x y ↔ QB x y))
    (hdg : P x = g • P y) (hdh : P y = h • P z)
    (htg : (g ∈ L ∧ QA x y) ∨ (g ∈ B ∧ QB x y))
    (hth : (h ∈ L ∧ QA y z) ∨ (h ∈ B ∧ QB y z))
    (hp : FactorPath L B P QA QB z w l)
    (hmin : ∀ m, FactorPath L B P QA QB x w m → (g :: h :: l).length ≤ m.length) :
    g ∉ H ∧ h ∉ H ∧ ((g ∈ L ∧ h ∈ B) ∨ (g ∈ B ∧ h ∈ L)) := by
  have hn := minimal_pair hQA hQB hfree hsubA hsubB hdg hdh hp hmin
  refine ⟨?_, ?_, ?_⟩
  · intro hg
    have he := hcompat x y ⟨g, hg, hdg⟩
    rcases htg with htg | htg <;> rcases hth with hth | hth
    · exact hn (Or.inl ⟨htg.2, hth.2⟩)
    · exact hn (Or.inr ⟨he.mp htg.2, hth.2⟩)
    · exact hn (Or.inl ⟨he.mpr htg.2, hth.2⟩)
    · exact hn (Or.inr ⟨htg.2, hth.2⟩)
  · intro hh
    have he := hcompat y z ⟨h, hh, hdh⟩
    rcases htg with htg | htg <;> rcases hth with hth | hth
    · exact hn (Or.inl ⟨htg.2, hth.2⟩)
    · exact hn (Or.inl ⟨htg.2, he.mpr hth.2⟩)
    · exact hn (Or.inr ⟨htg.2, he.mp hth.2⟩)
    · exact hn (Or.inr ⟨htg.2, hth.2⟩)
  · rcases htg with htg | htg <;> rcases hth with hth | hth
    · exact (hn (Or.inl ⟨htg.2, hth.2⟩)).elim
    · exact Or.inl ⟨htg.1, hth.1⟩
    · exact Or.inr ⟨htg.1, hth.1⟩
    · exact (hn (Or.inr ⟨htg.2, hth.2⟩)).elim

/-- Shortest factor paths have alternating displacement lists; if there are at least two
steps, every displacement lies outside the amalgamating subgroup. -/
theorem minimal_reduced
    (hQA : Equivalence QA) (hQB : Equivalence QB)
    (hfree : ∀ z : Z, ∀ g : Γ, g • P z = P z → g = 1)
    (hsubA : ∀ x y, QA x y → SubOrbit L P x y)
    (hsubB : ∀ x y, QB x y → SubOrbit B P x y)
    (hcompat : ∀ x y, SubOrbit H P x y → (QA x y ↔ QB x y))
    (hp : FactorPath L B P QA QB x y l)
    (hmin : ∀ m, FactorPath L B P QA QB x y m → l.length ≤ m.length) :
    l.IsChain (fun g h => (g ∈ L ∧ h ∈ B) ∨ (g ∈ B ∧ h ∈ L)) ∧
      (2 ≤ l.length → ∀ g ∈ l, g ∉ H) := by
  induction l generalizing x y with
  | nil => exact ⟨.nil, by simp⟩
  | cons g l ih =>
    cases hp with
    | @cons x z y g l hdg htg hp =>
      have hm := minimal_tail hdg htg hmin
      obtain ⟨hc, hn⟩ := ih hp hm
      cases l with
      | nil => exact ⟨.singleton _, by simp⟩
      | cons h l =>
        cases hp with
        | @cons z w y h l hdh hth hp =>
          obtain ⟨hg, hh, halt⟩ :=
            minimal_first_pair hQA hQB hfree hsubA hsubB hcompat hdg hdh htg hth hp hmin
          refine ⟨.cons_cons halt hc, ?_⟩
          intro _ a ha
          rcases List.mem_cons.mp ha with rfl | ha
          · exact hg
          · cases l with
            | nil =>
              simp only [List.mem_singleton] at ha
              exact ha ▸ hh
            | cons b l => exact hn (by simp) a ha

/-- A pair in the join of the factor relations admits a factor-labeled path. -/
theorem exists_of_join
    (hQA : Equivalence QA) (hQB : Equivalence QB)
    (hsubA : ∀ x y, QA x y → SubOrbit L P x y)
    (hsubB : ∀ x y, QB x y → SubOrbit B P x y)
    (hxy : Relation.EqvGen (fun x y => QA x y ∨ QB x y) x y) :
    ∃ l, FactorPath L B P QA QB x y l := by
  have : Std.Symm (fun x y => QA x y ∨ QB x y) :=
    ⟨fun _ _ h => h.elim (fun h => Or.inl (hQA.symm h)) (fun h => Or.inr (hQB.symm h))⟩
  rw [Relation.EqvGen.eqvGen_eq_reflTransGen] at hxy
  induction hxy with
  | refl => exact ⟨[], .nil _⟩
  | @tail y z _ hyz ih =>
    obtain ⟨l, hp⟩ := ih
    rcases hyz with ha | hb
    · obtain ⟨g, hg, he⟩ := hsubA y z ha
      exact ⟨l ++ [g], hp.append (.cons he (Or.inl ⟨hg, ha⟩) (.nil _))⟩
    · obtain ⟨g, hg, he⟩ := hsubB y z hb
      exact ⟨l ++ [g], hp.append (.cons he (Or.inr ⟨hg, hb⟩) (.nil _))⟩

/-- Choose a shortest path in the join of two factor relations. -/
theorem exists_minimal_of_join
    (hQA : Equivalence QA) (hQB : Equivalence QB)
    (hsubA : ∀ x y, QA x y → SubOrbit L P x y)
    (hsubB : ∀ x y, QB x y → SubOrbit B P x y)
    (hxy : Relation.EqvGen (fun x y => QA x y ∨ QB x y) x y) :
    ∃ l, FactorPath L B P QA QB x y l ∧
      ∀ m, FactorPath L B P QA QB x y m → l.length ≤ m.length := by
  classical
  obtain ⟨l, hp⟩ := exists_of_join hQA hQB hsubA hsubB hxy
  have he : ∃ n : ℕ, ∃ l, l.length = n ∧ FactorPath L B P QA QB x y l :=
    ⟨l.length, l, rfl, hp⟩
  obtain ⟨m, hm, hp⟩ := Nat.find_spec he
  refine ⟨m, hp, ?_⟩
  intro l hl
  rw [hm]
  exact Nat.find_min' he ⟨l, rfl, hl⟩

end FactorPath

/-- Normal form recovers the two factor relations from their join, provided their steps
inside the amalgamating relation agree. This applies to pullbacks as well as to the
original action space. -/
theorem recover_factor_relations
    (hQA : Equivalence QA) (hQB : Equivalence QB)
    (hfree : ∀ z : Z, ∀ g : Γ, g • P z = P z → g = 1)
    (hsubA : ∀ x y, QA x y → SubOrbit L P x y)
    (hsubB : ∀ x y, QB x y → SubOrbit B P x y)
    (hcompat : ∀ x y, SubOrbit H P x y → (QA x y ↔ QB x y))
    (hinter : L ⊓ B = H)
    (hnormal : ∀ l : List Γ, 2 ≤ l.length →
      (∀ g ∈ l, g ∉ H ∧ (g ∈ L ∨ g ∈ B)) →
      l.IsChain (fun g h => (g ∈ L ∧ h ∈ B) ∨ (g ∈ B ∧ h ∈ L)) →
      l.prod ∉ L ∧ l.prod ∉ B)
    {x y : Z} (hxy : Relation.EqvGen (fun x y => QA x y ∨ QB x y) x y) :
    (SubOrbit L P x y → QA x y) ∧ (SubOrbit B P x y → QB x y) := by
  obtain ⟨l, hp, hmin⟩ := FactorPath.exists_minimal_of_join hQA hQB hsubA hsubB hxy
  have hd := hp.displacement
  have hmL : SubOrbit L P x y → l.prod ∈ L :=
    displacement_mem hfree (fun _ _ h => h) hd
  have hmB : SubOrbit B P x y → l.prod ∈ B :=
    displacement_mem hfree (fun _ _ h => h) hd
  cases l with
  | nil =>
    cases hp
    exact ⟨fun _ => hQA.refl _, fun _ => hQB.refl _⟩
  | cons g l =>
    cases l with
    | nil =>
      cases hp with
      | cons hdg htg hp =>
        cases hp
        have htoH : g ∈ L → g ∈ B → SubOrbit H P x y := by
          intro hgL hgB
          exact ⟨g, hinter ▸ (show g ∈ L ⊓ B from ⟨hgL, hgB⟩), hdg⟩
        constructor
        · intro ha
          rcases htg with htg | htg
          · exact htg.2
          · exact (hcompat x y (htoH (by simpa using hmL ha) htg.1)).mpr htg.2
        · intro hb
          rcases htg with htg | htg
          · exact (hcompat x y (htoH htg.1 (by simpa using hmB hb))).mp htg.2
          · exact htg.2
    | cons h l =>
      have hlen : 2 ≤ (g :: h :: l).length := by simp
      obtain ⟨hc, hn⟩ := FactorPath.minimal_reduced hQA hQB hfree hsubA hsubB hcompat hp hmin
      have hmem := hp.letters
      have hn := hnormal _ hlen (fun a ha => ⟨hn hlen a ha, hmem a ha⟩) hc
      exact ⟨fun ha => (hn.1 (hmL ha)).elim, fun hb => (hn.2 (hmB hb)).elim⟩

/-- The amalgamating relation is exhausted by an increasing sequence of supplied
relations as soon as each factor intersection is eventually supplied. -/
theorem exhaust_amalgamating_relation
    {A C S : ℕ → Z → Z → Prop}
    (hmonoA : Monotone A) (hmonoC : Monotone C)
    (hA : ∀ n, Equivalence (A n)) (hC : ∀ n, Equivalence (C n))
    (hfree : ∀ z : Z, ∀ g : Γ, g • P z = P z → g = 1)
    (hsubA : ∀ n x y, A n x y → SubOrbit L P x y)
    (hsubC : ∀ n x y, C n x y → SubOrbit B P x y)
    (hsubS : ∀ n x y, S n x y → SubOrbit H P x y)
    (hSA : ∀ n x y, S n x y → A n x y)
    (hSC : ∀ n x y, S n x y → C n x y)
    (hcaptureA : ∀ n x y, A n x y → SubOrbit H P x y → RelUnion S x y)
    (hcaptureC : ∀ n x y, C n x y → SubOrbit H P x y → RelUnion S x y)
    (hinter : L ⊓ B = H)
    (hnormal : ∀ l : List Γ, 2 ≤ l.length →
      (∀ g ∈ l, g ∉ H ∧ (g ∈ L ∨ g ∈ B)) →
      l.IsChain (fun g h => (g ∈ L ∧ h ∈ B) ∨ (g ∈ B ∧ h ∈ L)) →
      l.prod ∉ L ∧ l.prod ∉ B)
    (hjoin : ∀ x y, SubOrbit H P x y →
      Relation.EqvGen (fun x y => RelUnion A x y ∨ RelUnion C x y) x y) :
    ∀ x y, RelUnion S x y ↔ SubOrbit H P x y := by
  have hcompat : ∀ x y, SubOrbit H P x y → (RelUnion A x y ↔ RelUnion C x y) := by
    intro x y hH
    constructor
    · rintro ⟨n, hn⟩
      obtain ⟨m, hm⟩ := hcaptureA n x y hn hH
      exact ⟨m, hSC m x y hm⟩
    · rintro ⟨n, hn⟩
      obtain ⟨m, hm⟩ := hcaptureC n x y hn hH
      exact ⟨m, hSA m x y hm⟩
  intro x y
  constructor
  · rintro ⟨n, hn⟩
    exact hsubS n x y hn
  · intro hH
    have hHL : H ≤ L := hinter ▸ inf_le_left
    have hrec := recover_factor_relations (relUnion_equivalence hmonoA hA)
      (relUnion_equivalence hmonoC hC) hfree
      (fun x y ⟨n, hn⟩ => hsubA n x y hn)
      (fun x y ⟨n, hn⟩ => hsubC n x y hn)
      hcompat hinter hnormal (hjoin x y hH)
    obtain ⟨n, hn⟩ := hrec.1 (hH.mono hHL)
    exact hcaptureA n x y hn hH

end Relations

end Submission.Lib.DeploymentCore
