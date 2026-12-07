-- Adapted from this LOT tree, o098/x0234 at 8636fda, Submission/Obl/Mazur__prime_level_jacobian_split_toric_reduction/ThickNodes/HullDescent.lean.
import Submission.Obl.Mazur__prime_level_jacobian_neron_model.ThickNodes.NormEquation
import Submission.Obl.Mazur__hecke_field_factor_rational_point_height.FactorialDescent
namespace Submission.Obl.Mazur__prime_level_jacobian_neron_model.ThickNodes
open IsLocalRing
noncomputable section
universe u v
variable {A : Type u} {B : Type v} [CommRing A] [CommRing B] [Algebra A B]
local notation "φ" => algebraMap A B
/-- The divisorial hull is computed by a double ideal quotient. -/
theorem double_colon [IsDomain A] (I : Ideal A) {a : A} (ha : a ∈ I) (ha0 : a ≠ 0) :
    divHull I = (Ideal.span {a}).colon ((Ideal.span {a}).colon I) := by
  ext z
  constructor
  · intro hz
    apply Submodule.mem_colon.mpr
    intro v hv
    rw [smul_eq_mul,mul_comm,Ideal.mem_span_singleton]
    exact hz a v (fun r hr ↦ Ideal.mem_span_singleton.mp (Submodule.mem_colon.mp hv r hr))
  · intro hz d w h
    by_cases h0 : d = 0
    · subst d
      have := zero_dvd_iff.mp (h a ha)
      rw [(mul_eq_zero.mp this).resolve_right ha0,zero_mul]
    obtain ⟨v,hv⟩ := h a ha
    have hc : v ∈ (Ideal.span {a}).colon I := by
      apply Submodule.mem_colon.mpr
      intro t ht
      obtain ⟨c,he⟩ := h t ht
      apply Ideal.mem_span_singleton.mpr
      refine ⟨c,mul_left_cancel₀ h0 ?_⟩
      change d*(v*t) = d*(a*c)
      linear_combination a * he - t * hv
    have hdz := Submodule.mem_colon.mp hz v hc
    obtain ⟨c,he⟩ := Ideal.mem_span_singleton.mp hdz
    refine ⟨c,mul_left_cancel₀ ha0 ?_⟩
    change z*v = a*c at he
    linear_combination z * hv + d * he
private theorem colon_criterion (a : A) (I : Ideal A) {b : B} :
    b ∈ (Ideal.span {φ a}).colon (I.map φ) ↔ ∀ r ∈ I, φ a ∣ b*φ r := by
  constructor
  · intro h r hr
    exact Ideal.mem_span_singleton.mp (Submodule.mem_colon.mp h _ (Ideal.mem_map_of_mem φ hr))
  · intro h
    rw [Ideal.map,Ideal.colon_span,Submodule.mem_colon]
    rintro _ ⟨r,hr,rfl⟩
    exact Ideal.mem_span_singleton.mpr (h r hr)
theorem map_colon [IsNoetherianRing A] [Module.Flat A B] (a : A) (I : Ideal A) :
    ((Ideal.span {a}).colon I).map φ = (Ideal.span {φ a}).colon (I.map φ) := by
  classical
  apply le_antisymm
  · apply Ideal.map_le_iff_le_comap.mpr
    exact fun r hr ↦ (colon_criterion a I).mpr fun t ht ↦ by
      simpa only [smul_eq_mul,map_mul] using map_dvd φ (Ideal.mem_span_singleton.mp (Submodule.mem_colon.mp hr t ht))
  · intro b hb
    obtain ⟨T,hT⟩ := IsNoetherian.noetherian I
    have ht (i : T) : i.val ∈ I := hT ▸ Ideal.subset_span i.prop
    choose c hc using fun i : T ↦ (colon_criterion a I).mp hb i.val (ht i)
    let V := Submodule.span A (insert b (Set.range c))
    have : Module.Finite A V := Module.Finite.of_fg (Submodule.fg_span ((Set.finite_range c).insert b))
    have : Module.FinitePresentation A V := Module.finitePresentation_of_finite A V
    let b' : V := ⟨b,Submodule.subset_span (Set.mem_insert _ _)⟩
    let c' (i : T) : V := ⟨c i,Submodule.subset_span (Set.mem_insert_of_mem _ ⟨i,rfl⟩)⟩
    have eq (i : T) : i.val • b' = a • c' i := by
      apply Subtype.ext
      change i.val • b = a • c i
      simpa only [Algebra.smul_def,mul_comm (φ i.val)] using hc i
    obtain ⟨k,F,G,he⟩ := Module.Flat.exists_factorization_of_finitePresentation V.subtype
    let m (j : Fin k) := F b' j
    have mem (j : Fin k) : m j ∈ (Ideal.span {a}).colon I := by
      rw [← hT,Ideal.colon_span,Submodule.mem_colon]
      intro r hr
      let i : T := ⟨r,hr⟩
      have h := congrArg (fun w : V ↦ F w j) (eq i)
      refine Ideal.mem_span_singleton.mpr ⟨F (c' i) j,?_⟩
      change F b' j * r = a * F (c' i) j
      simpa only [map_smul,Finsupp.smul_apply,smul_eq_mul,show i.val = r from rfl,mul_comm r] using h
    have repr : b = G (F b') := LinearMap.congr_fun he b'
    rw [repr,← Finsupp.sum_single (F b'),map_finsuppSum]
    apply Submodule.sum_mem
    intro j _
    have id : Finsupp.single j (F b' j) = (m j) • Finsupp.single j (1 : A) := by simp [m]
    change G (Finsupp.single j (F b' j)) ∈ _
    rw [id,map_smul,Algebra.smul_def]
    exact Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem φ (mem j))
theorem divHull_bot {R : Type*} [CommRing R] : divHull (⊥ : Ideal R) = ⊥ := by
  apply eq_bot_iff.mpr
  intro z hz
  simpa using hz 0 1 (by simp)
theorem hull_map [IsNoetherianRing A] [IsDomain A] [IsDomain B] [Module.Flat A B]
    [FaithfulSMul A B] (I : Ideal A) : (divHull I).map φ = divHull (I.map φ) := by
  by_cases hI : I = ⊥
  · subst I
    rw [divHull_bot,Ideal.map_bot,divHull_bot]
  obtain ⟨a,ha,ha0⟩ := I.ne_bot_iff.mp hI
  have ha' : φ a ≠ 0 := (map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective A B)).mpr ha0
  rw [double_colon I ha ha0,double_colon _ (Ideal.mem_map_of_mem φ ha) ha',map_colon,map_colon]
/-- A uniform exponent on a faithfully flat local extension works already downstairs. -/
theorem descend_power [IsDomain A] [IsNoetherianRing A] [IsDomain B] [IsLocalRing B]
    [Module.FaithfullyFlat A B] {n : ℕ} (h : ∀ J : Ideal B, (divHull (J^n)).IsPrincipal)
    (I : Ideal A) : (divHull (I^n)).IsPrincipal := by
  apply Mazur__hecke_field_factor_rational_point_height.FactorialDescent.principal_of_map (S := B)
  rw [hull_map,Ideal.map_pow]
  exact h _
end
end Submission.Obl.Mazur__prime_level_jacobian_neron_model.ThickNodes
