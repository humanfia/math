import Submission.Obl.Mazur__hecke_translate_unramified_stalk.SchemeFrobenius
import Submission.Obl.Mazur__hecke_translate_unramified_stalk.FrobeniusDifferentials
import Submission.Lib.SmoothCurveExtension.CurveExtension
import Submission.Lib.SmoothCurveExtension.CurveStalk
namespace Submission.Obl.Mazur__hecke_translate_unramified_stalk
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
open Submission.Lib.SmoothCurveExtension
noncomputable section
/-- A root in the function field is regular wherever its positive integral
power is regular, provided the local rings are integrally closed. -/
theorem root_on_open {X : Scheme} [IsIntegral X] (V : X.Opens) [Nonempty V]
    (hN : ∀ x : V, IsIntegrallyClosed (X.presheaf.stalk x.val)) {p : ℕ} (hp : p ≠ 0)
    (a : Γ(X, V)) (u : X.functionField) (hu : u ^ p = X.germToFunctionField V a) :
    ∃ b : Γ(X, V), b ^ p = a := by
  classical
  have loc (x : V) : ∃ (W : X.Opens) (_ : W ≤ V) (hx : x.val ∈ W) (s : Γ(X, W)),
      X.presheaf.germ W (genericPoint X) ((genericPoint_specializes x.val).mem_open W.isOpen hx) s = u := by
    let t := X.presheaf.germ V x.val x.property a
    have hpow : u ^ p = algebraMap _ X.functionField t :=
      hu.trans (X.algebraMap_germ_eq_germToFunctionField x.property a).symm
    have hint : IsIntegral (X.presheaf.stalk x.val) u :=
      ⟨Polynomial.X ^ p - Polynomial.C t, Polynomial.monic_X_pow_sub_C _ hp, by simp [hpow]⟩
    obtain ⟨v, hv⟩ := (isIntegrallyClosed_iff X.functionField).mp (hN x) hint
    obtain ⟨W, hi, hx, s, hs⟩ := X.presheaf.exists_le_germ_eq v x.property
    have : Nonempty W := ⟨x.val, hx⟩
    exact ⟨W, hi, hx, s, (X.algebraMap_germ_eq_germToFunctionField hx s).symm.trans (hs ▸ hv)⟩
  choose W hi hx s hs using loc
  have hg (x : V) := (genericPoint_specializes x.val).mem_open (W x).isOpen (hx x)
  have hc : TopCat.Presheaf.IsCompatible X.presheaf W s := by
    intro x y
    apply germ_injective_of_isIntegral X (genericPoint X) (show genericPoint X ∈ W x ⊓ W y from ⟨hg x, hg y⟩)
    rw [X.presheaf.germ_res_apply, X.presheaf.germ_res_apply, hs, hs]
  have hcov : V ≤ iSup W := fun x h ↦ Opens.mem_iSup.mpr ⟨⟨x,h⟩, hx _⟩
  obtain ⟨b, hb, -⟩ := X.sheaf.existsUnique_gluing' W V (fun x ↦ homOfLE (hi x)) hcov s hc
  let x : V := Classical.arbitrary V
  have hbu : X.germToFunctionField V b = u := by
    change X.presheaf.germ V (genericPoint X) _ b = _
    rw [← X.presheaf.germ_res_apply (homOfLE (hi x)) (genericPoint X) (hg x)]
    exact (congrArg (X.presheaf.germ (W x) _ (hg x)) (hb x)).trans (hs x)
  exact ⟨b, X.germToFunctionField_injective V (by rw [map_pow, hbu, hu])⟩
/-- It suffices to check the generic differential when p-th roots of regular
functions extend over their entire domain. -/
theorem powers_of_generic_differential_of_root (p : ℕ) [Fact p.Prime] {k : Type} [Field k] [CharP k p]
    [PerfectField k] (X Y : Over (Spec (.of k))) [IsIntegral X.left]
    (f : X ⟶ Y) [Algebra k X.left.functionField]
    (hd : ∀ b, KaehlerDifferential.D k X.left.functionField ((f.left.stalkMap (genericPoint X.left)) b) = 0)
    (hr : ∀ (V : X.left.Opens) [Nonempty V] (s : Γ(X.left,V)) (u : X.left.functionField),
      u ^ p = X.left.germToFunctionField V s → ∃ t : Γ(X.left,V), t ^ p = s) :
    sectionsArePowers p f := by
  have : CharP X.left.functionField p := charP_of_injective_ringHom (algebraMap k _).injective p
  intro U s
  let V := f.left ⁻¹ᵁ U
  by_cases h : Nonempty V
  · let x := genericPoint X.left
    have hx : x ∈ V := (genericPoint_specializes h.some.val).mem_open V.isOpen h.some.property
    let b := Y.left.presheaf.germ U (f.left x) hx s
    have hh := congrArg (fun q : Γ(Y.left, U) ⟶ X.left.presheaf.stalk x ↦ q s)
      (f.left.germ_stalkMap U x hx)
    obtain ⟨u, hu⟩ := (differential_eq_zero_iff_pth p _).mp (hd b)
    exact hr V (f.left.app U s) u (hu.trans hh)
  · have e : V = ⊥ := by
      apply le_bot_iff.mp
      exact fun x hx ↦ False.elim (h ⟨x, hx⟩)
    have : Subsingleton Γ(X.left, V) := e ▸ inferInstanceAs (Subsingleton Γ(X.left, ⊥))
    exact ⟨0, Subsingleton.elim (0 ^ p : Γ(X.left, V)) _⟩
/-- It suffices to test the cusp chart map on rational functions at the
generic point of the curve. -/
theorem powers_of_generic_differential (p : ℕ) [Fact p.Prime] {k : Type} [Field k] [CharP k p]
    [PerfectField k] (X Y : Over (Spec (.of k))) [IsIntegral X.left]
    [SmoothOfRelativeDimension 1 X.hom] (f : X ⟶ Y) [Algebra k X.left.functionField]
    (hd : ∀ b, KaehlerDifferential.D k X.left.functionField ((f.left.stalkMap (genericPoint X.left)) b) = 0) :
    sectionsArePowers p f :=
  powers_of_generic_differential_of_root p X Y f hd fun V _ s u hu ↦
    root_on_open V (fun t ↦ by
      have := valuationRing_stalk_of_smooth_curve X.hom t.val
      infer_instance) (Nat.Prime.ne_zero Fact.out) s u hu
end
end Submission.Obl.Mazur__hecke_translate_unramified_stalk
