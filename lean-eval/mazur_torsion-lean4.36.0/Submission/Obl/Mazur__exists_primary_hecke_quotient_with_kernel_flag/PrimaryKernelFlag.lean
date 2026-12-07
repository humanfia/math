import Submission.Lib.PrimaryHeckeDescent
namespace Submission.Obl.Mazur__exists_primary_hecke_quotient_with_kernel_flag.PrimaryKernelFlag
open CategoryTheory AlgebraicGeometry MonObj
open Submission.Lib.PointedAlbanese Submission.Lib.PrimeEisensteinQuotient
open Submission.Lib.PrimaryHeckeDescent
open Relation
noncomputable section
variable {A : AbelianScheme baseQ} {ℓ : ℕ}
abbrev Chain (ℓ : ℕ) (H K : AddSubgroup (geometricGroup A)) :=
  ReflTransGen (IsLayer ℓ) H K
/-- The chain relation and the finite list of geometric subgroups in the
shared definition of a kernel flag are equivalent. -/
theorem chain_iff (H K : AddSubgroup (geometricGroup A)) :
    Chain ℓ H K ↔ ∃ n : ℕ, ∃ V : ℕ → AddSubgroup (geometricGroup A),
      V 0 = H ∧ V n = K ∧ ∀ i < n, IsLayer ℓ (V i) (V (i+1)) := by
  constructor
  · intro h
    induction h with
    | refl => exact ⟨0,fun _ ↦ H,rfl,rfl,by omega⟩
    | @tail J K _ hs ih =>
      obtain ⟨n,V,h0,hn,hV⟩ := ih
      let T (i : ℕ) := if i ≤ n then V i else K
      refine ⟨n+1,T,by simpa only [T, Nat.zero_le, ↓reduceIte] using h0, by simp [T],?_⟩
      intro i hi
      by_cases hin : i = n
      · subst i
        simpa [T,hn] using hs
      · have hlt : i < n := by omega
        simpa [T,hlt.le,Nat.succ_le_of_lt hlt] using hV i hlt
  · rintro ⟨n,V,rfl,rfl,hV⟩
    induction n with
    | zero => exact .refl
    | succ n ih => exact (ih (fun i hi ↦ hV i (by omega))).tail (hV n (by omega))
abbrev Stable (H : AddSubgroup (geometricGroup A)) :=
  ∀ σ : Galois, ∀ x ∈ H, galois A σ x ∈ H
private abbrev mult (n : ℕ) := nsmulAddMonoidHom (α := ↥(geometricGroup A)) n
/-- The inverse image of one layer under multiplication on a stable
geometric subgroup is again a layer with precisely the same character. -/
private theorem pull_layer (H : AddSubgroup (geometricGroup A)) (n : ℕ) (hH : Stable H)
    {L U : AddSubgroup (geometricGroup A)} (hU : U ≤ H.map (mult n))
    (step : IsLayer ℓ L U) :
    IsLayer ℓ (H ⊓ L.comap (mult n)) (H ⊓ U.comap (mult n)) := by
  let V := H ⊓ U.comap (mult n)
  let f : V →+ U := ((mult n).comp V.subtype).codRestrict _ (fun x ↦ x.property.2)
  have surj : Function.Surjective f := by
    intro y
    obtain ⟨x,hx,he⟩ := hU y.property
    exact ⟨⟨x,hx,show mult n x ∈ U from he.symm ▸ y.property⟩,Subtype.ext he⟩
  have mem (x : V) : (f x).val ∈ L ↔ x.val ∈ H ⊓ L.comap (mult n) :=
    ⟨fun h ↦ ⟨x.property.1,h⟩,fun h ↦ h.2⟩
  have commute (σ : Galois) (x y : V) (he : y.val = galois A σ x.val) :
      (f y).val = galois A σ (f x).val := by
    change n • y.val = galois A σ (n • x.val)
    rw [he, map_nsmul]
  refine ⟨inf_le_inf_left _ (AddSubgroup.comap_mono step.1),?_,?_⟩
  · intro σ x hx
    refine ⟨hH σ x hx.1,?_⟩
    change n • galois A σ x ∈ U
    rw [← map_nsmul]
    exact step.2.1 σ _ hx.2
  · rcases step.2.2 with ⟨u,hu,hk,he⟩ | ⟨u,hu,hk,he⟩
    · exact Or.inl ⟨u.comp f,hu.comp surj,fun x ↦ (hk (f x)).trans (mem x),
        fun σ x y hy ↦ he σ (f x) (f y) (commute σ x y hy)⟩
    · exact Or.inr ⟨u.comp f,hu.comp surj,fun x ↦ (hk (f x)).trans (mem x),
        fun σ x y hy ↦ he σ (f x) (f y) (commute σ x y hy)⟩
private theorem pull_chain (H : AddSubgroup (geometricGroup A)) (n : ℕ) (hH : Stable H)
    {L U : AddSubgroup (geometricGroup A)} (h : Chain ℓ L U) (hU : U ≤ H.map (mult n)) :
    Chain ℓ (H ⊓ L.comap (mult n)) (H ⊓ U.comap (mult n)) := by
  induction h with
  | refl => exact .refl
  | tail _ step ih => exact (ih (step.1.trans hU)).tail (pull_layer H n hH hU step)
/-- Every finite-power geometric kernel admits the required filtration
as soon as its stable elementary abelian subgroups do. The induction
only uses elementary subgroups inside the original geometric group. -/
theorem chain_of_elementary (n : ℕ) (H : AddSubgroup (geometricGroup A)) (hH : Stable H)
    (killed : ∀ x ∈ H, ℓ^n • x = 0)
    (elementary : ∀ U ≤ H, Stable U → (∀ x ∈ U, ℓ • x = 0) → Chain ℓ ⊥ U) :
    Chain ℓ ⊥ H := by
  induction n generalizing H with
  | zero =>
    have hz : H = ⊥ := (AddSubgroup.eq_bot_iff_forall _).mpr fun x hx ↦ by simpa using killed x hx
    rw [hz]
  | succ n ih =>
    let f := mult (A := A) ℓ
    let K := H.map f
    have hKH : K ≤ H := by
      rintro _ ⟨x,hx,rfl⟩
      exact H.nsmul_mem hx ℓ
    have hK : Stable K := by
      rintro σ _ ⟨x,hx,rfl⟩
      exact ⟨galois A σ x,hH σ x hx,(map_nsmul (galois A σ) ℓ x).symm⟩
    have kt (x) (hx : x ∈ K) : ℓ^n • x = 0 := by
      obtain ⟨y,hy,rfl⟩ := hx
      change ℓ^n • ℓ • y = 0
      rw [← mul_smul, ← pow_succ]
      exact killed _ hy
    have hk := ih K hK kt (fun U hU ↦ elementary U (hU.trans hKH))
    let H0 := H ⊓ (⊥ : AddSubgroup (geometricGroup A)).comap f
    have h0 : Chain ℓ ⊥ H0 := by
      apply elementary H0 inf_le_left
      · intro σ x hx
        refine ⟨hH σ x hx.1,?_⟩
        change ℓ • galois A σ x = 0
        rw [← map_nsmul, show ℓ • x = 0 from hx.2, map_zero]
      · exact fun _ hx ↦ hx.2
    have he : H ⊓ K.comap f = H := inf_eq_left.mpr (fun x hx ↦ ⟨x,hx,rfl⟩)
    exact he ▸ h0.trans (pull_chain H ℓ hH hk le_rfl)
end
end Submission.Obl.Mazur__exists_primary_hecke_quotient_with_kernel_flag.PrimaryKernelFlag
