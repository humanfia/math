import Submission.Lib.RelativeModTwoChains

-- Adapted from: here:o017
-- x0074, commit 01ce592, ReducedChains.lean

/-! # Reduced mod-two singular chains carried by subsets -/

namespace Submission.Lib.ModTwoRectangleHomology.ReducedChains

open Set Function CategoryTheory
open Submission.Lib.ModTwoSingularChains
open scoped SimplexSet

noncomputable section

universe u
variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]

/-- The chain inclusion used by the relative homology comparison. -/
abbrev incl (s : Set X) (n : ℕ) := inducedChain (Lib.RelativeModTwoChains.subtypeMap s) n

abbrev carried (s : Set X) (n : ℕ) := Lib.RelativeModTwoChains.carried s n

theorem incl_injective (s : Set X) (n : ℕ) : Injective (incl s n) :=
  Lib.RelativeModTwoChains.induced_subtype_injective s n

theorem range_incl (s : Set X) (n : ℕ) : (incl s n).range = carried s n :=
  Lib.RelativeModTwoChains.range_induced_subtype s n

theorem bd_incl (s : Set X) (n : ℕ) (z : Chains s (n+1)) :
    bd X n (incl s (n+1) z) = incl s n (bd s n z) := (inducedChain_boundary ..).symm

theorem bd_carried (s : Set X) (n : ℕ) {z : Chains X (n+1)} (hz : z ∈ carried s (n+1)) :
    bd X n z ∈ carried s n := Lib.RelativeModTwoChains.bd_carried hz

theorem carried_mono {s t : Set X} (h : s ⊆ t) (n : ℕ) : carried s n ≤ carried t n :=
  Lib.RelativeModTwoChains.carried_mono h n

theorem carried_inter (s t : Set X) (n : ℕ) :
    carried (s ∩ t) n = carried s n ⊓ carried t n := Lib.RelativeModTwoChains.carried_inter s t n

theorem carried_empty (n : ℕ) : carried (∅ : Set X) n = ⊥ := by
  apply Eq.trans _ (Finsupp.supported_empty (M := F) (R := F))
  apply congrArg (Finsupp.supported F F)
  exact eq_empty_iff_forall_notMem.mpr fun σ h => h (stdVertices n 0)

/-- The augmentation in every degree is convenient for constant simplices. -/
def weight (X : Type u) [TopologicalSpace X] (n : ℕ) : Chains X n →ₗ[F] F :=
  chainLift X n (fun _ => 1)

theorem weight_naturality (f : C(X,Y)) (n : ℕ) (z : Chains X n) :
    weight Y n (inducedChain f n z) = weight X n z := by
  apply LinearMap.congr_fun (f := (weight Y n).comp (inducedChain f n))
  apply chainMap_ext
  intro σ
  simp only [LinearMap.comp_apply, inducedChain_simplex, weight, chainLift_simplex]

theorem weight_bd (n : ℕ) (z : Chains X (n+1)) :
    weight X n (bd X n z) = ((n+2 : ℕ) : F) * weight X (n+1) z := by
  apply LinearMap.congr_fun (f := (weight X n).comp (bd X n))
    (g := ((n+2 : ℕ) : F) • weight X (n+1))
  apply chainMap_ext
  intro σ
  have h : (-1 : F) = 1 := by decide
  simp [LinearMap.comp_apply, boundary_simplex, weight, chainLift_simplex, h]

theorem induced_id (n : ℕ) (z : Chains X n) : inducedChain (.id X) n z = z := by
  apply LinearMap.congr_fun (g := LinearMap.id)
  apply chainMap_ext
  intro σ
  rw [inducedChain_simplex]
  rfl

theorem induced_const (a : Y) (n : ℕ) (z : Chains X n) :
    inducedChain (.const X a) n z = weight X n z • simplexChain Y n (.const _ a) := by
  apply LinearMap.congr_fun (g := (weight X n).smulRight (simplexChain Y n (.const _ a)))
  apply chainMap_ext
  intro σ
  simp only [LinearMap.smulRight_apply, weight, chainLift_simplex, one_smul, inducedChain_simplex]
  rfl

/-- The ordinary chain homotopy evaluated on a positive-dimensional cycle. -/
theorem homologous_of_homotopy {f g : C(X,Y)} (H : f.Homotopy g) (n : ℕ)
    (z : Chains X (n+1)) (hz : bd X n z = 0) :
    ∃ b : Chains Y (n+2), bd Y (n+1) b = inducedChain f (n+1) z - inducedChain g (n+1) z := by
  let H' : _root_.Homotopy (catMap f) (catMap g) :=
    TopCat.Homotopy.singularChainComplexFunctorObjMap
      (f := TopCat.ofHom f) (g := TopCat.ofHom g) H coeff
  let c := chainEquiv X (n+1) z
  refine ⟨(chainEquiv Y (n+2)).symm (H'.hom (n+1) (n+2) c), (chainEquiv Y (n+1)).injective ?_⟩
  rw [chainEquiv_bd, LinearEquiv.apply_symm_apply, map_sub, chainEquiv_map, chainEquiv_map]
  have he := H'.comm (n+1)
  rw [dNext_eq _ (show (ComplexShape.down ℕ).Rel (n+1) n from rfl),
      prevD_eq _ (show (ComplexShape.down ℕ).Rel (n+2) (n+1) from rfl)] at he
  have hd : (singularComplex X).d (n+1) n c = 0 := by rw [← chainEquiv_bd, hz, map_zero]
  have h := congrArg (fun φ : (singularComplex X).X (n+1) ⟶ (singularComplex Y).X (n+1) => φ.hom c) he
  simp only [ModuleCat.hom_add, LinearMap.add_apply, ModuleCat.hom_comp, LinearMap.comp_apply, hd,
    map_zero, zero_add] at h
  exact eq_sub_of_add_eq h.symm

/-- In degree zero, all chains are ordinary cycles. -/
theorem homologous_zero_of_homotopy {f g : C(X,Y)} (H : f.Homotopy g) (z : Chains X 0) :
    ∃ b : Chains Y 1, bd Y 0 b = inducedChain f 0 z - inducedChain g 0 z := by
  let H' : _root_.Homotopy (catMap f) (catMap g) :=
    TopCat.Homotopy.singularChainComplexFunctorObjMap
      (f := TopCat.ofHom f) (g := TopCat.ofHom g) H coeff
  let c := chainEquiv X 0 z
  refine ⟨(chainEquiv Y 1).symm (H'.hom 0 1 c), (chainEquiv Y 0).injective ?_⟩
  rw [chainEquiv_bd, LinearEquiv.apply_symm_apply, map_sub, chainEquiv_map, chainEquiv_map]
  have he := H'.comm 0
  rw [dNext_eq_zero _ _ (by decide), zero_add,
    prevD_eq _ (show (ComplexShape.down ℕ).Rel 1 0 from rfl)] at he
  exact eq_sub_of_add_eq (congrArg (fun φ : (singularComplex X).X 0 ⟶ (singularComplex Y).X 0 => φ.hom c) he).symm

theorem bd_const (a : X) (n : ℕ) :
    bd X n (simplexChain X (n+1) (.const _ a)) =
      ((n+2 : ℕ) : F) • simplexChain X n (.const _ a) := by
  have h : (-1 : F) = 1 := by decide
  simp only [boundary_simplex, h, one_pow, one_smul]
  change ∑ _ : Fin (n+2), simplexChain X n (.const _ a) = _
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, Nat.cast_smul_eq_nsmul]

theorem fill_contractible [ContractibleSpace X] (n : ℕ) (z : Chains X (n+1)) (hz : bd X n z = 0) :
    ∃ b : Chains X (n+2), bd X (n+1) b = z := by
  obtain ⟨a, ⟨H⟩⟩ := id_nullhomotopic X
  obtain ⟨b, hb⟩ := homologous_of_homotopy H n z hz
  rw [induced_id, induced_const] at hb
  have hw := weight_bd n z
  rw [hz, map_zero] at hw
  let w := weight X (n+1) z
  have hc : w * ((n+1+2 : ℕ) : F) = w := by
    have h : ((n+2 : ℕ) : F) * w = 0 := hw.symm
    have he : n+1+2 = n+2+1 := by omega
    rw [he, Nat.cast_add_one, mul_add, mul_comm w, h, zero_add, mul_one]
  refine ⟨b + w • simplexChain X (n+2) (.const _ a), ?_⟩
  rw [map_add, hb, map_smul, bd_const, smul_smul, hc]
  exact sub_add_cancel _ _

theorem fill_reduced_zero_contractible [ContractibleSpace X] (z : Chains X 0)
    (hz : weight X 0 z = 0) : ∃ b : Chains X 1, bd X 0 b = z := by
  obtain ⟨a, ⟨H⟩⟩ := id_nullhomotopic X
  obtain ⟨b, hb⟩ := homologous_zero_of_homotopy H z
  exact ⟨b, by simpa only [induced_id, induced_const, hz, zero_smul, sub_zero] using hb⟩

/-- Augmented indexing puts the scalar group in degree zero and points in degree one. -/
abbrev C (X : Type u) [TopologicalSpace X] : ℕ → Type u
  | 0 => ULift.{u} F
  | n+1 => Chains X n

local instance chainGroup (X : Type u) [TopologicalSpace X] (n : ℕ) : AddCommGroup (C X n) :=
  match n with
  | 0 => inferInstanceAs (AddCommGroup (ULift F))
  | _+1 => inferInstanceAs (AddCommGroup (Chains X _))

local instance chainModule (X : Type u) [TopologicalSpace X] (n : ℕ) : Module F (C X n) :=
  match n with
  | 0 => inferInstanceAs (Module F (ULift F))
  | _+1 => inferInstanceAs (Module F (Chains X _))

def d (X : Type u) [TopologicalSpace X] : (n : ℕ) → C X (n+1) →ₗ[F] C X n
  | 0 => ULift.moduleEquiv.symm.toLinearMap.comp (weight X 0)
  | n+1 => bd X n

theorem d_d (n : ℕ) (z : C X (n+2)) : d X n (d X (n+1) z) = 0 := by
  cases n with
  | zero =>
    apply ULift.ext
    change weight X 0 (bd X 0 z) = 0
    rw [weight_bd]
    rw [show ((0+2 : ℕ) : F) = 0 by decide, zero_mul]
  | succ n => exact bd_bd X n z

def carrier (s : Set X) : (n : ℕ) → Submodule F (C X n)
  | 0 => ⊤
  | n+1 => carried s n

theorem d_mem {s : Set X} (n : ℕ) {b : C X (n+1)} (hb : b ∈ carrier s (n+1)) :
    d X n b ∈ carrier s n := by
  cases n with
  | zero => trivial
  | succ n => exact bd_carried s n hb

theorem carrier_mono {s t : Set X} (hst : s ⊆ t) (n : ℕ) : carrier s n ≤ carrier t n := by
  cases n with
  | zero => exact le_rfl
  | succ n => exact carried_mono hst n

theorem carrier_inter (s t : Set X) (n : ℕ) : carrier (s ∩ t) n = carrier s n ⊓ carrier t n := by
  cases n with
  | zero => exact (inf_idem _).symm
  | succ n => exact carried_inter s t n

def cycles (s : Set X) : (n : ℕ) → Submodule F (C X n)
  | 0 => ⊤
  | n+1 => carrier s (n+1) ⊓ (d X n).ker

def boundaries (s : Set X) (n : ℕ) : Submodule F (C X n) := (carrier s (n+1)).map (d X n)

theorem boundaries_le (s : Set X) (n : ℕ) : boundaries s n ≤ cycles s n := by
  rintro _ ⟨b, hb, rfl⟩
  cases n with
  | zero => trivial
  | succ n => exact ⟨d_mem _ hb, d_d n b⟩

theorem cycles_carrier (s : Set X) (n : ℕ) : cycles s n ≤ carrier s n := by
  cases n with
  | zero => exact le_rfl
  | succ n => exact inf_le_left

theorem cycles_mono {s t : Set X} (h : s ⊆ t) (n : ℕ) : cycles s n ≤ cycles t n := by
  cases n with
  | zero => exact le_rfl
  | succ n => exact inf_le_inf_right _ (carrier_mono h _)

theorem boundaries_mono {s t : Set X} (h : s ⊆ t) (n : ℕ) : boundaries s n ≤ boundaries t n :=
  Submodule.map_mono (carrier_mono h _)

/-- A contraction fills every reduced cycle, including in degrees minus one and zero. -/
theorem exact_contractible (s : Set X) [ContractibleSpace s] (n : ℕ) :
    cycles s n ≤ boundaries s n := by
  intro z hz
  cases n with
  | zero =>
    obtain ⟨p⟩ := (inferInstance : Nonempty s)
    let b := simplexChain X 0 (.const _ p.val)
    refine ⟨z.down • b, (carried s 0).smul_mem _ ?_, ?_⟩
    · exact Finsupp.single_mem_supported _ _ (fun _ => p.property)
    · apply ULift.ext
      change weight X 0 (z.down • b) = z.down
      simp [b, weight, chainLift_simplex]
  | succ n =>
    have hc : z ∈ carried s n := hz.1
    rw [← range_incl] at hc
    obtain ⟨v, rfl⟩ := hc
    suffices ∃ b : Chains s (n+1), bd s n b = v by
      obtain ⟨b, hb⟩ := this
      refine ⟨incl s (n+1) b, ?_, ?_⟩
      · change _ ∈ carried s (n+1)
        rw [← range_incl]
        exact ⟨_, rfl⟩
      · exact (bd_incl ..).trans (congrArg _ hb)
    cases n with
    | zero =>
      apply fill_reduced_zero_contractible
      have hw := congrArg ULift.down hz.2
      change weight X 0 (incl s 0 v) = 0 at hw
      exact (weight_naturality _ 0 v).symm.trans hw
    | succ n =>
      apply fill_contractible
      apply incl_injective s n
      exact (bd_incl s n v).symm.trans (hz.2.trans (map_zero _).symm)

end
end Submission.Lib.ModTwoRectangleHomology.ReducedChains
