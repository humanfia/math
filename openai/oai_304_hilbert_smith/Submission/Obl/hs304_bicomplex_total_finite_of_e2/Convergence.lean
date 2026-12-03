import Mathlib.RingTheory.Noetherian.Basic
import Submission.Lib.HS304BicomplexChains

namespace Submission.Obl.hs304_bicomplex_total_finite_of_e2.Convergence

open CategoryTheory Limits
open Submission.Lib.HS304BicomplexChains

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

noncomputable section

variable {R : Type} [CommRing R]

abbrev FilteredCycles (K : Bicomplex (R := R)) (n r : ℕ) :
    Submodule R ((total K).X n) := columnBound K n r ⊓ Cycle (total K) n

def filteredCycleClass (K : Bicomplex (R := R)) (n r : ℕ) :
    FilteredCycles K n r →ₗ[R] (total K).homology n :=
  (cycleClass (total K) n).comp (Submodule.inclusion inf_le_right)

abbrev homologyFiltration (K : Bicomplex (R := R)) (n r : ℕ) :
    Submodule R ((total K).homology n) := (filteredCycleClass K n r).range

lemma homologyFiltration_mono (K : Bicomplex (R := R)) (n : ℕ) :
    Monotone (homologyFiltration K n) := by
  intro r s hrs a ha
  obtain ⟨z, hz⟩ := ha
  refine ⟨⟨z.val, ⟨columnBound_mono K n hrs z.property.1, z.property.2⟩⟩, ?_⟩
  exact hz

lemma homologyFiltration_zero (K : Bicomplex (R := R)) (n : ℕ) :
    homologyFiltration K n 0 = ⊥ := by
  apply le_antisymm _ bot_le
  rintro a ⟨z, rfl⟩
  rw [Submodule.mem_bot]
  have hz : z.val = 0 := by
    have hz := z.property.1
    rw [columnBound_zero] at hz
    exact hz
  have hz' : z = 0 := Subtype.ext hz
  rw [hz', map_zero]

lemma homologyFiltration_top (K : Bicomplex (R := R)) (n : ℕ) :
    homologyFiltration K n (n + 1) = ⊤ := by
  apply top_unique
  intro a ha
  obtain ⟨z, hz⟩ := cycleClass_surjective (total K) n a
  refine ⟨⟨z.val, ⟨?_, z.property⟩⟩, hz⟩
  rw [columnBound_top]
  trivial

lemma leading_cycle_condition (K : Bicomplex (R := R)) (p q : ℕ)
    (z : FilteredCycles K (p + q) (p + 1)) :
    ((K.X p).d q (q - 1)).hom (coordinate K (p + q) p q z.val) = 0 := by
  cases q with
  | zero =>
      rw [(K.X p).shape 0 0 (by simp)]
      rfl
  | succ q =>
      have hz := cycle_condition (total K) (p + (q + 1)) ⟨z.val, z.property.2⟩
      have hn : p + (q + 1) - 1 = p + q := by omega
      rw [hn] at hz
      have hc := congrArg (coordinate K (p + q) p q) hz
      have hd := coordinate_d K (p + q) p q rfl
      have heq : p + q + 1 = p + (q + 1) := by omega
      rw [heq] at hd
      change coordinate K (p + q) p q
        (((total K).d (p + (q + 1)) (p + q)).hom z.val) = _ at hc
      rw [hd, z.property.1 (p + 1) q le_rfl, map_zero, zero_add, map_zero] at hc
      have hh := congrArg (fun a => (((-1 : ℤˣ) ^ p)⁻¹) • a) hc
      rw [smul_smul, inv_mul_cancel, one_smul, smul_zero] at hh
      simpa using hh

def leadingCycles (K : Bicomplex (R := R)) (p q : ℕ) :
    FilteredCycles K (p + q) (p + 1) →ₗ[R] Cycle (K.X p) q :=
  ((coordinate K (p + q) p q).comp (FilteredCycles K (p + q) (p + 1)).subtype).codRestrict _ (fun z => by
      change ((K.X p).d q ((ComplexShape.down ℕ).next q)).hom _ = 0
      have hn : (ComplexShape.down ℕ).next q = q - 1 := by cases q <;> simp
      rw [hn]
      exact leading_cycle_condition K p q z)

lemma leadingCycles_val (K : Bicomplex (R := R)) (p q : ℕ)
    (z : FilteredCycles K (p + q) (p + 1)) :
    (leadingCycles K p q z).val = coordinate K (p + q) p q z.val := rfl

lemma leading_horizontal_succ (K : Bicomplex (R := R)) (p q : ℕ)
    (z : FilteredCycles K ((p + 1) + q) ((p + 1) + 1)) :
    ((columnHomology K q).d (p + 1) p).hom
      (cycleClass (K.X (p + 1)) q (leadingCycles K (p + 1) q z)) = 0 := by
  change (HomologicalComplex.homologyMap (K.d (p + 1) p) q).hom _ = 0
  rw [homologyMap_cycleClass]
  apply (cycleClass_eq_zero_iff (K.X p) q _).mpr
  refine ⟨- (((-1 : ℤˣ) ^ p) •
    coordinate K ((p + 1) + q) p (q + 1) z.val), ?_⟩
  rw [mapCycles_val, leadingCycles_val]
  have hz := cycle_condition (total K) ((p + 1) + q) ⟨z.val, z.property.2⟩
  have hn : (p + 1) + q - 1 = p + q := by omega
  rw [hn] at hz
  have hc := congrArg (coordinate K (p + q) p q) hz
  have hd := coordinate_d K (p + q) p q rfl
  have heq : p + q + 1 = (p + 1) + q := by omega
  rw [heq] at hd
  change coordinate K (p + q) p q
    (((total K).d ((p + 1) + q) (p + q)).hom z.val) = _ at hc
  rw [hd, map_zero] at hc
  simp only [map_neg, Units.smul_def, map_zsmul]
  simpa only [Units.smul_def] using (eq_neg_of_add_eq_zero_left hc).symm

def leadingVerticalClass (K : Bicomplex (R := R)) (p q : ℕ) :
    FilteredCycles K (p + q) (p + 1) →ₗ[R] (columnHomology K q).X p :=
  (cycleClass (K.X p) q).comp (leadingCycles K p q)

def leadingHorizontalCycles (K : Bicomplex (R := R)) (p q : ℕ) :
    FilteredCycles K (p + q) (p + 1) →ₗ[R] Cycle (columnHomology K q) p :=
  (leadingVerticalClass K p q).codRestrict _ (fun z => by
    change ((columnHomology K q).d p ((ComplexShape.down ℕ).next p)).hom _ = 0
    have hn : (ComplexShape.down ℕ).next p = p - 1 := by cases p <;> simp
    rw [hn]
    cases p with
    | zero =>
        rw [(columnHomology K q).shape 0 0 (by simp)]
        rfl
    | succ p => simpa [leadingVerticalClass] using leading_horizontal_succ K p q z)

def leadingSecondClass (K : Bicomplex (R := R)) (p q : ℕ) :
    FilteredCycles K (p + q) (p + 1) →ₗ[R] secondPage K p q :=
  (cycleClass (columnHomology K q) p).comp (leadingHorizontalCycles K p q)

/-- Vanishing of the leading second-page class gives a horizontal cycle and a
vertical correction that remove the leading component. -/
lemma leadingSecond_zero_decomposition (K : Bicomplex (R := R)) (p q : ℕ)
    (z : FilteredCycles K (p + q) (p + 1)) (hz : leadingSecondClass K p q z = 0) :
    ∃ w : Cycle (K.X (p + 1)) q, ∃ v : (K.X p).X (q + 1),
      coordinate K (p + q) p q z.val =
        ((K.d (p + 1) p).f q).hom w.val + ((K.X p).d (q + 1) q).hom v := by
  change cycleClass (columnHomology K q) p (leadingHorizontalCycles K p q z) = 0 at hz
  obtain ⟨wH, hwH⟩ := (cycleClass_eq_zero_iff (columnHomology K q) p _).mp hz
  obtain ⟨w, hw⟩ := cycleClass_surjective (K.X (p + 1)) q wH
  rw [← hw] at hwH
  change (HomologicalComplex.homologyMap (K.d (p + 1) p) q).hom
      (cycleClass (K.X (p + 1)) q w) =
    cycleClass (K.X p) q (leadingCycles K p q z) at hwH
  rw [homologyMap_cycleClass] at hwH
  obtain ⟨v, hv⟩ := (cycleClass_eq_iff (K.X p) q
    (leadingCycles K p q z) (mapCycles (K.d (p + 1) p) q w)).mp hwH.symm
  rw [leadingCycles_val, mapCycles_val] at hv
  refine ⟨w, v, ?_⟩
  calc
    coordinate K (p + q) p q z.val =
        (coordinate K (p + q) p q z.val - ((K.d (p + 1) p).f q).hom w.val) +
          ((K.d (p + 1) p).f q).hom w.val := (sub_add_cancel _ _).symm
    _ = ((K.X p).d (q + 1) q).hom v + ((K.d (p + 1) p).f q).hom w.val := by rw [← hv]
    _ = _ := add_comm _ _

def correctionChain (K : Bicomplex (R := R)) (p q : ℕ)
    (w : Cycle (K.X (p + 1)) q) (v : (K.X p).X (q + 1)) :
    (total K).X (p + q + 1) :=
  (K.ιTotal (ComplexShape.down ℕ) (p + 1) q (p + q + 1)
    (by dsimp [ComplexShape.π]; omega)).hom w.val +
  (K.ιTotal (ComplexShape.down ℕ) p (q + 1) (p + q + 1)
    (by dsimp [ComplexShape.π]; omega)).hom (((-1 : ℤˣ) ^ p) • v)

lemma unit_smul_linear_cancel {M N : Type} [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] (s : ℤˣ) (f : M →ₗ[R] N) (v : M) :
    s • f (s • v) = f v := by
  rw [Units.smul_def, Units.smul_def, map_zsmul, smul_smul]
  have hs : (s.val : ℤ) * s.val = 1 := congrArg Units.val (Int.units_mul_self s)
  rw [hs, one_smul]

lemma correction_boundary_leading (K : Bicomplex (R := R)) (p q : ℕ)
    (w : Cycle (K.X (p + 1)) q) (v : (K.X p).X (q + 1)) :
    coordinate K (p + q) p q
      (((total K).d (p + q + 1) (p + q)).hom (correctionChain K p q w v)) =
    ((K.d (p + 1) p).f q).hom w.val + ((K.X p).d (q + 1) q).hom v := by
  rw [coordinate_d K (p + q) p q rfl]
  simp (disch := omega) only [correctionChain, map_add, coordinate_inclusion,
    coordinate_inclusion_ne, add_zero, zero_add]
  rw [unit_smul_linear_cancel]

lemma correction_boundary_bound (K : Bicomplex (R := R)) (p q : ℕ)
    (w : Cycle (K.X (p + 1)) q) (v : (K.X p).X (q + 1)) :
    ((total K).d (p + q + 1) (p + q)).hom (correctionChain K p q w v) ∈
      columnBound K (p + q) (p + 1) := by
  intro i j hi
  by_cases hij : i + j = p + q
  · rw [coordinate_d K (p + q) i j hij]
    by_cases hip : i = p + 1
    · subst i
      cases q with
      | zero => omega
      | succ q =>
          have hj : j = q := by omega
          subst j
          simp (disch := omega) only [correctionChain, map_add, coordinate_inclusion,
            coordinate_inclusion_ne, add_zero, zero_add, map_zero]
          have hw : ((K.X (p + 1)).d (q + 1) q).hom w.val = 0 := by
            simpa using cycle_condition (K.X (p + 1)) (q + 1) w
          rw [hw, smul_zero]
    · simp (disch := omega) only [correctionChain, map_add, coordinate_inclusion_ne,
        add_zero, map_zero, smul_zero]
  · rw [coordinate_eq_zero_of_degree K (p + q) i j hij]
    rfl

/-- A zero leading second-page class can be removed by an actual total boundary. -/
lemma lower_filtration (K : Bicomplex (R := R)) (p q : ℕ)
    (z : FilteredCycles K (p + q) (p + 1)) (hz : leadingSecondClass K p q z = 0) :
    ∃ low : FilteredCycles K (p + q) p, ∃ b : (total K).X (p + q + 1),
      ((total K).d (p + q + 1) (p + q)).hom b = z.val - low.val := by
  obtain ⟨w, v, hv⟩ := leadingSecond_zero_decomposition K p q z hz
  let b := correctionChain K p q w v
  let low : Cycle (total K) (p + q) :=
    (⟨z.val, z.property.2⟩ : Cycle (total K) (p + q)) - boundaryCycle (total K) (p + q) b
  have hlow : low.val ∈ columnBound K (p + q) p := by
    intro i j hi
    change coordinate K (p + q) i j
      (z.val - ((total K).d (p + q + 1) (p + q)).hom b) = 0
    rw [map_sub]
    by_cases hip : i = p
    · subst i
      by_cases hjq : j = q
      · subst j
        rw [correction_boundary_leading, hv, sub_self]
      · rw [coordinate_eq_zero_of_degree K (p + q) p j (by omega)]
        simp
    · have hi' : p + 1 ≤ i := by omega
      rw [z.property.1 i j hi', correction_boundary_bound K p q w v i j hi', sub_self]
  refine ⟨⟨low.val, ⟨hlow, low.property⟩⟩, b, ?_⟩
  change ((total K).d (p + q + 1) (p + q)).hom b =
    z.val - (z.val - ((total K).d (p + q + 1) (p + q)).hom b)
  abel

/-- An onto map whose kernel contains that of a map into a finite module has
finitely generated target. This packages the subquotient step. -/
lemma finite_of_ker_le [IsNoetherianRing R]
    {Z N P : Type} [AddCommGroup Z] [Module R Z] [AddCommGroup N] [Module R N]
    [AddCommGroup P] [Module R P] [Module.Finite R N]
    (c : Z →ₗ[R] N) (a : Z →ₗ[R] P) (ha : Function.Surjective a)
    (hker : c.ker ≤ a.ker) : Module.Finite R P := by
  have : Module.Finite R c.range :=
    Module.Finite.of_injective c.range.subtype c.range.injective_subtype
  have : Module.Finite R (Z ⧸ c.ker) := Module.Finite.equiv c.quotKerEquivRange.symm
  apply Module.Finite.of_surjective (c.ker.liftQ a hker)
  intro p
  obtain ⟨z, rfl⟩ := ha p
  exact ⟨Submodule.Quotient.mk z, rfl⟩

abbrev GradedPiece (K : Bicomplex (R := R)) (n p : ℕ) :=
  homologyFiltration K n (p + 1) ⧸
    (homologyFiltration K n p).comap (homologyFiltration K n (p + 1)).subtype

def gradedClass (K : Bicomplex (R := R)) (n p : ℕ) :
    FilteredCycles K n (p + 1) →ₗ[R] GradedPiece K n p :=
  ((homologyFiltration K n p).comap (homologyFiltration K n (p + 1)).subtype).mkQ.comp
    (filteredCycleClass K n (p + 1)).rangeRestrict

lemma gradedClass_surjective (K : Bicomplex (R := R)) (n p : ℕ) :
    Function.Surjective (gradedClass K n p) :=
  ((homologyFiltration K n p).comap (homologyFiltration K n (p + 1)).subtype).mkQ_surjective.comp
    (filteredCycleClass K n (p + 1)).surjective_rangeRestrict

lemma leadingSecond_ker_le_gradedClass_ker (K : Bicomplex (R := R)) (p q : ℕ) :
    (leadingSecondClass K p q).ker ≤ (gradedClass K (p + q) p).ker := by
  intro z hz
  obtain ⟨low, b, hb⟩ := lower_filtration K p q z hz
  have hclass : filteredCycleClass K (p + q) (p + 1) z =
      filteredCycleClass K (p + q) p low := by
    change cycleClass (total K) (p + q) ⟨z.val, z.property.2⟩ =
      cycleClass (total K) (p + q) ⟨low.val, low.property.2⟩
    apply (cycleClass_eq_iff (total K) (p + q) _ _).mpr
    exact ⟨b, hb⟩
  change (Submodule.Quotient.mk ((filteredCycleClass K (p + q) (p + 1)).rangeRestrict z) :
    GradedPiece K (p + q) p) = 0
  apply (Submodule.Quotient.mk_eq_zero _).mpr
  change filteredCycleClass K (p + q) (p + 1) z ∈ homologyFiltration K (p + q) p
  rw [hclass]
  exact ⟨low, rfl⟩

lemma gradedPiece_finite [IsNoetherianRing R] (K : Bicomplex (R := R)) (p q : ℕ)
    [Module.Finite R (secondPage K p q)] : Module.Finite R (GradedPiece K (p + q) p) :=
  finite_of_ker_le (leadingSecondClass K p q) (gradedClass K (p + q) p)
    (gradedClass_surjective K (p + q) p) (leadingSecond_ker_le_gradedClass_ker K p q)

/-- The finite-generation consequence of first-quadrant bicomplex convergence.
The proof uses a finite column filtration, with associated graded subquotients
of the iterated homology (the second page). -/
theorem total_homology_finite_of_secondPage [IsNoetherianRing R] (K : Bicomplex (R := R))
    (hE : ∀ p q : ℕ, Module.Finite R (secondPage K p q)) (n : ℕ) :
    Module.Finite R ((total K).homology n) := by
  let F := homologyFiltration K n
  have hstep : ∀ r ≤ n + 1, Module.Finite R (F r) := by
    intro r hr
    induction r with
    | zero =>
        change Module.Finite R (homologyFiltration K n 0)
        rw [homologyFiltration_zero]
        infer_instance
    | succ r ih =>
        have := ih (by omega)
        let N := (F r).comap (F (r + 1)).subtype
        have : Module.Finite R N := Module.Finite.equiv
          (Submodule.comapSubtypeEquivOfLe
            (homologyFiltration_mono K n (show r ≤ r + 1 by omega))).symm
        have hdegree : r + (n - r) = n := by omega
        have hg : Module.Finite R (GradedPiece K (r + (n - r)) r) := by
          have := hE r (n - r)
          exact gradedPiece_finite K r (n - r)
        have : Module.Finite R (F (r + 1) ⧸ N) := by
          change Module.Finite R (GradedPiece K n r)
          rw [hdegree] at hg
          exact hg
        exact Module.Finite.of_submodule_quotient N
  have htop : Module.Finite R (homologyFiltration K n (n + 1)) := hstep (n + 1) le_rfl
  rw [homologyFiltration_top] at htop
  have := htop
  exact Module.Finite.of_surjective (⊤ : Submodule R ((total K).homology n)).subtype
    (fun x => ⟨⟨x, Submodule.mem_top⟩, rfl⟩)

end

end Submission.Obl.hs304_bicomplex_total_finite_of_e2.Convergence
