import Submission.Obl.Mazur__exists_primary_hecke_quotient_with_kernel_flag.ResidualFlag.EisensteinLines
import Submission.Obl.Mazur__exists_primary_hecke_quotient_with_kernel_flag.ResidualFlag.EisensteinFrobenius
namespace Submission.Obl.Mazur__exists_primary_hecke_quotient_with_kernel_flag.ResidualFlag
open NumberField IsDedekindDomain
noncomputable section
variable {ℓ : ℕ} [hℓ : Fact ℓ.Prime] {G : Type*} [Group G]
variable {V : Type*} [AddCommGroup V] [Module (ZMod ℓ) V]
variable {ρ : Representation (ZMod ℓ) G V} (χ : G →* (ZMod ℓ)ˣ)
/-- An inclusion of stable subspaces with one-dimensional quotient generated
by the class of v, on which G acts trivially or by χ. -/
def EisensteinStep (S T : Subrepresentation ρ) : Prop :=
  ∃ v : V, v ∉ S.toSubmodule ∧ T.toSubmodule = S.toSubmodule ⊔ Submodule.span (ZMod ℓ) {v} ∧
    ((∀ g, ρ g v - v ∈ S.toSubmodule) ∨ ∀ g, ρ g v - (χ g).val • v ∈ S.toSubmodule)
private theorem step_of_eigenvector (S : Subrepresentation ρ)
    (h : ∃ w : V ⧸ S.toSubmodule, w ≠ 0 ∧ ((∀ g, S.quotient g w = w) ∨
      ∀ g, S.quotient g w = (χ g).val • w)) :
    ∃ T, S.toSubmodule < T.toSubmodule ∧ EisensteinStep χ S T := by
  obtain ⟨w,hw,act⟩ := h
  obtain ⟨v,rfl⟩ := S.toSubmodule.mkQ_surjective w
  have hv : v ∉ S.toSubmodule := fun h ↦ hw ((Submodule.Quotient.mk_eq_zero _).mpr h)
  have hact : (∀ g, ρ g v - v ∈ S.toSubmodule) ∨ ∀ g, ρ g v - (χ g).val • v ∈ S.toSubmodule := by
    rcases act with h | h
    · exact Or.inl fun g ↦ (Submodule.Quotient.eq _).mp (h g)
    · exact Or.inr fun g ↦ (Submodule.Quotient.eq _).mp (h g)
  let U := S.toSubmodule ⊔ Submodule.span (ZMod ℓ) {v}
  have hS : S.toSubmodule ≤ U := le_sup_left
  have hV : Submodule.span (ZMod ℓ) {v} ≤ U := le_sup_right
  have hvU : v ∈ U := hV (Submodule.mem_span_singleton_self v)
  have hgU (g) : ρ g v ∈ U := by
    rcases hact with h | h
    · simpa using U.add_mem (hS (h g)) hvU
    · simpa using U.add_mem (hS (h g)) (U.smul_mem (χ g).val hvU)
  let T : Subrepresentation ρ :=
    ⟨U,fun g w hw ↦ by
      obtain ⟨u,hu,z,hz,rfl⟩ := Submodule.mem_sup.mp hw
      obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp hz
      rw [map_add,map_smul]
      exact U.add_mem (hS (S.apply_mem_toSubmodule g hu)) (U.smul_mem c (hgU g))⟩
  refine ⟨T,lt_of_le_of_ne le_sup_left (fun e ↦ hv ?_), v,hv,rfl,hact⟩
  exact e.symm ▸ hvU
private theorem filtration_from [Module.Finite (ZMod ℓ) V] (S : Subrepresentation ρ)
    (hp : IsPGroup ℓ χ.ker) (F : G) (gen : ∀ a, a ∈ Subgroup.zpowers (χ F))
    (hn : IsNilpotent ((ρ F-1)*(ρ F-(χ F).val • 1))) :
    Relation.ReflTransGen (EisensteinStep χ) S ⊤ := by
  by_cases hs : S = ⊤
  · exact hs ▸ Relation.ReflTransGen.refl
  have hnt : S.toSubmodule ≠ ⊤ := fun e ↦ hs (Subrepresentation.toSubmodule_injective e)
  let : Nontrivial (V ⧸ S.toSubmodule) := Submodule.Quotient.nontrivial_iff.mpr hnt
  obtain ⟨T,hlt,hstep⟩ := step_of_eigenvector χ S (exists_eisenstein_vector S.quotient χ hp F gen
    (nilpotent_eisenstein_quotient ρ S F (χ F).val hn))
  exact Relation.ReflTransGen.head hstep (filtration_from T hp F gen hn)
termination_by Module.finrank (ZMod ℓ) V - Module.finrank (ZMod ℓ) S.toSubmodule
decreasing_by
  have h := Submodule.finrank_lt_finrank_of_lt hlt
  have hh := T.toSubmodule.finrank_le
  omega
/-- The congruence for arithmetic Frobenius outside a finite set gives a full
flag with constant or cyclotomic factors on the joint field of definition. -/
theorem filtration_of_frobenius_character (E : Type*) [Field E] [NumberField E] [IsGalois ℚ E]
    [Module.Finite (ZMod ℓ) V] (ρ : Representation (ZMod ℓ) Gal(E/ℚ) V)
    (χ : Gal(E/ℚ) →* (ZMod ℓ)ˣ) (bad : Finset ℕ)
    (hfaith : ∀ g, χ g = 1 → ρ g = 1 → g = 1)
    (hχ : ∀ (Q : PrimeIdeal E), (rationalPrime E Q).val ∉ bad → ∀ g, IsArithFrobAt ℤ g Q.asIdeal →
      (χ g).val = ((rationalPrime E Q).val : ZMod ℓ))
    (hES : ∀ (Q : PrimeIdeal E), (rationalPrime E Q).val ∉ bad →
      ∀ g, IsArithFrobAt ℤ g Q.asIdeal →
        IsNilpotent ((ρ g-1)*(ρ g-((rationalPrime E Q).val : ZMod ℓ) • 1))) :
    Relation.ReflTransGen (EisensteinStep (ρ := ρ) χ) ⊥ ⊤ := by
  classical
  cases subsingleton_or_nontrivial V with
  | inl h =>
    have e : (⊥ : Subrepresentation ρ) = ⊤ := Subrepresentation.toSubmodule_injective (Subsingleton.elim ..)
    exact e ▸ Relation.ReflTransGen.refl
  | inr h =>
    have hf (Q : PrimeIdeal E) (hb : (rationalPrime E Q).val ∉ bad) (g) (hF : IsArithFrobAt ℤ g Q.asIdeal) :
        IsNilpotent ((ρ g-1)*(ρ g-(χ g).val • 1)) := by
      rw [show (χ g).val = _ from hχ Q hb g hF]
      exact hES Q hb g hF
    have hp := cyclotomic_kernel_isPGroup E ℓ ρ χ bad hfaith hf
    obtain ⟨a,ha⟩ := IsCyclic.exists_generator (α := (ZMod ℓ)ˣ)
    obtain ⟨Q,F,hb,he,hF⟩ := exists_frob_at_residue E ℓ bad a
    have hc : χ F = a := Units.ext ((hχ Q hb F hF).trans he)
    exact filtration_from χ ⊥ hp F (hc ▸ ha) (hf Q hb F hF)
end
end Submission.Obl.Mazur__exists_primary_hecke_quotient_with_kernel_flag.ResidualFlag
