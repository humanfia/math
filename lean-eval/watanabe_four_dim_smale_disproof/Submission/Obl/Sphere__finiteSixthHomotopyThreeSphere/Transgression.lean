module

public import Mathlib
import all LeanPool.HopfProblem.HomologyTheory.SingularMayerVietoris
import all LeanPool.HopfProblem.TorusHomology.PeriodTorusHigherHomology4

/-! # Evaluating boundaries after projection

Suppose the coboundary of a functional upstairs comes from a cochain one degree
higher downstairs. A cycle killed by projection evaluates, modulo the
downstairs homology values, only through its upstairs homology class.
-/

namespace Submission.Obl.Sphere__finiteSixthHomotopyThreeSphere
open CategoryTheory Limits
open Mathoverflow1973 SingularMayerVietoris.ModuleHomology
open scoped Simplicial
noncomputable section

variable {A : Type} [AddCommGroup A]

/-- A chain-level transgression, evaluated on cycles in the kernel of a chain map. -/
public theorem finite_of_transgression {C D : ChainComplex (ModuleCat.{0} ℤ) ℕ}
    (n : ℕ) (p : C ⟶ D) (u : C.X (n+1) →ₗ[ℤ] A) (v : D.X (n+2) →ₗ[ℤ] A)
    (hδ : ∀ y, u ((C.d (n+2) (n+1)) y) = v (p.f (n+2) y))
    (hv : ∀ z, v ((D.d (n+3) (n+2)) z) = 0)
    (rep : ∀ a : A, ∃ c : C.X (n+1), (C.d (n+1) n) c = 0 ∧ p.f (n+1) c = 0 ∧ u c = a)
    [Finite (C.homology (n+1))]
    (himage : ∀ f : D.homology (n+2) →ₗ[ℤ] A, Finite f.range) : Finite A := by
  let f := PeriodTorusHigherHomology.homologyDesc D (n+2)
    (v.comp (Cycle D (n+2)).subtype) hv
  let z (a : A) := mkCycle C (n+1) (rep a).choose (rep a).choose_spec.1
  have hz (a : A) : p.f (n+1) (z a).val = 0 ∧ u (z a).val = a :=
    (rep a).choose_spec.2
  let b (a : A) := cycleClass C (n+1) (z a)
  have diff {a a' : A} (h : b a = b a') : a - a' ∈ f.range := by
    obtain ⟨t, ht⟩ := (cycleClass_eq_iff C (n+1) (z a) (z a')).mp h
    have hp : (D.d (n+2) (n+1)) (p.f (n+2) t) = 0 := by
      rw [← ModuleCat.comp_apply, p.comm, ModuleCat.comp_apply]
      change p.f (n+1) (((C.d (n+2) (n+1)).hom) t) = 0
      rw [ht, map_sub, (hz a).1, (hz a').1, sub_self]
    let y := mkCycle D (n+2) (p.f (n+2) t) hp
    refine ⟨cycleClass D (n+2) y, ?_⟩
    refine (PeriodTorusHigherHomology.homologyDesc_cycleClass D (n+2)
      (v.comp (Cycle D (n+2)).subtype) hv y).trans ?_
    change v (p.f (n+2) t) = _
    rw [← hδ, ht, map_sub, (hz a).2, (hz a').2]
  let a₀ (i : Set.range b) : A := i.property.choose
  have hb (i : Set.range b) : b (a₀ i) = i.val := i.property.choose_spec
  let g (a : A) : Set.range b × f.range :=
    let i : Set.range b := ⟨b a, a, rfl⟩
    (i, ⟨a - a₀ i, diff (hb i).symm⟩)
  have : Finite f.range := himage f
  apply Finite.of_injective g
  intro a a' he
  have h₁ := congrArg (fun t : Set.range b × f.range ↦ a₀ t.1) he
  have h₂ := congrArg (fun t : Set.range b × f.range ↦ t.2.val) he
  change a - _ = a' - _ at h₂
  rw [h₁] at h₂
  exact sub_left_inj.mp h₂

private abbrev R := ModuleCat.of ℤ ℤ

private abbrev gen (S : SSet.{0}) {m : ℕ} (s : S _⦋m⦌) := (S.ιChainComplex (R := R) s) 1

private def cochain (S : SSet.{0}) {m : ℕ} (u : S _⦋m⦌ → A) :
    (S.chainComplex R).X m ⟶ ModuleCat.of ℤ A :=
  Sigma.desc fun s ↦ ModuleCat.ofHom (LinearMap.toSpanSingleton ℤ A (u s))

private lemma cochain_gen (S : SSet.{0}) {m : ℕ} (u : S _⦋m⦌ → A) (s : S _⦋m⦌) :
    cochain S u (gen S s) = u s := by
  have h : S.ιChainComplex s ≫ cochain S u = ModuleCat.ofHom (LinearMap.toSpanSingleton ℤ A (u s)) :=
    Sigma.ι_comp_desc _ s
  exact (CategoryTheory.congr_fun h 1).trans (one_smul ℤ _)

private lemma gen_ext {S : SSet.{0}} {m : ℕ} {T : ModuleCat.{0} ℤ}
    {f g : (S.chainComplex R).X m ⟶ T} (h : ∀ s : S _⦋m⦌, f (gen S s) = g (gen S s)) : f = g := by
  apply SSet.chainComplex_hom_ext
  intro s
  exact ModuleCat.hom_ext (LinearMap.ext_ring (h s))

private lemma d_gen (S : SSet.{0}) {m : ℕ} (t : S _⦋m+1⦌) :
    ((S.chainComplex R).d (m+1) m) (gen S t) =
      ∑ i : Fin (m+2), (-1 : ℤ)^i.val • gen S (S.δ i t) := by
  let ev : (R ⟶ (S.chainComplex R).X m) →+ _ :=
    { toFun := fun f ↦ f.hom 1, map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
  exact (congrArg ev (S.ιChainComplex_d R t)).trans (by simp only [map_sum, map_zsmul]; rfl)

private lemma map_gen {S B : SSet.{0}} (p : S ⟶ B) {m : ℕ} (s : S _⦋m⦌) :
    (SSet.chainComplexMap p R).f m (gen S s) = gen B (p.app _ s) :=
  CategoryTheory.congr_fun (SSet.ι_chainComplexMap_f S B p R s) 1

/-- If the face sum of an upstairs cochain depends only on the projected simplex,
it transgresses to a downstairs cocycle. Values on differences with common projected
simplex and identical boundaries come from two finite homology groups. -/
public theorem finite_of_face_differences {S B : SSet.{0}} (p : S ⟶ B) (n : ℕ)
    (onto : ∀ m : ℕ, Function.Surjective (p.app (Opposite.op ⦋m⦌)))
    (u : S _⦋n+1⦌ → A)
    (hδ : ∀ s t : S _⦋n+2⦌, p.app _ s = p.app _ t →
      ∑ i : Fin (n+3), (-1 : ℤ)^i.val • u (S.δ i s) =
        ∑ i : Fin (n+3), (-1 : ℤ)^i.val • u (S.δ i t))
    (rep : ∀ a : A, ∃ s t : S _⦋n+1⦌, p.app _ s = p.app _ t ∧
      (∀ i, S.δ i s = S.δ i t) ∧ u s - u t = a)
    [Finite ((S.chainComplex (ModuleCat.of ℤ ℤ)).homology (n+1))]
    (himage : ∀ f : ((B.chainComplex (ModuleCat.of ℤ ℤ)).homology (n+2)) →ₗ[ℤ] A, Finite f.range) :
    Finite A := by
  let F := cochain S u
  let q := SSet.chainComplexMap p R
  let v (s : B _⦋n+2⦌) := ∑ i : Fin (n+3), (-1 : ℤ)^i.val • u (S.δ i ((onto _ s).choose))
  let G := cochain B v
  have hf : (S.chainComplex R).d (n+2) (n+1) ≫ F = q.f (n+2) ≫ G := by
    apply gen_ext
    intro s
    change F (((S.chainComplex R).d (n+2) (n+1)) (gen S s)) = G (q.f (n+2) (gen S s))
    simp only [d_gen, map_sum, map_zsmul, F, q, G, map_gen]
    simp only [cochain_gen S u, cochain_gen B v]
    exact hδ _ _ (onto _ _).choose_spec.symm
  have hg : (B.chainComplex R).d (n+3) (n+2) ≫ G = 0 := by
    apply gen_ext
    intro t
    obtain ⟨s, rfl⟩ := onto _ t
    have h : q.f (n+3) ≫ (B.chainComplex R).d (n+3) (n+2) ≫ G = 0 := by
      rw [← Category.assoc, q.comm, Category.assoc, ← hf, ← Category.assoc,
        HomologicalComplex.d_comp_d, Limits.zero_comp]
    exact (congrArg (fun z ↦ ((B.chainComplex R).d (n+3) (n+2) ≫ G) z) (map_gen p s).symm).trans
      (CategoryTheory.congr_fun h (gen S s))
  refine finite_of_transgression n q F.hom G.hom (CategoryTheory.congr_fun hf) (CategoryTheory.congr_fun hg) ?_ himage
  intro a
  obtain ⟨s,t,hp,hd,ha⟩ := rep a
  refine ⟨gen S s - gen S t, ?_, ?_, ?_⟩
  · simp only [map_sub, d_gen, hd, sub_self]
  · simp only [map_sub, q, map_gen, hp, sub_self]
  · change F (gen S s - gen S t) = a
    rw [map_sub, cochain_gen S u, cochain_gen S u, ha]


end
end Submission.Obl.Sphere__finiteSixthHomotopyThreeSphere
